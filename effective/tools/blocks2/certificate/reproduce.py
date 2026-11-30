#!/usr/bin/env python3
"""Regenerate and check the E1 prime-log certificate; see --help.

This driver uses only Python 3.8+'s standard library. The selected --python must
provide the original verifier's dependencies (numpy and python-flint).
"""
from __future__ import annotations

import argparse
from decimal import Decimal, InvalidOperation
import hashlib
import json
import math
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys


HERE = Path(__file__).resolve().parent
SOURCE_DIGESTS = {
    "effective/tools/blocks2/theta_blocks2.c": "8902e3f958d467e1ffb0e0d94ac1f59926ba87bdb4e245f07bb3eb8c2528a767",
    "verify_assembly_e1.py": "536871fd7db2bec95e0bd9a4ffc520a4ef86c2ac8ec70b991d67bc700f25bf69",
}
RUNS = (
    dict(name="R1", args=(400000010, 10000000, 99999999, 10000, 1000001, 1000000),
         rows=2302587, calls=21338596,
         sha256="3b545163951faa9bf5f9d49b6dfcd4c4c4ade95a19f391a44065e5048bec46f2"),
    dict(name="R2", args=(400000000010, 100000000, 100000000000, 10000, 500001, 500000),
         rows=3453882, calls=15581057188,
         sha256="a729ef2c454913997c62929b61f94203f7596d1ece3d4d8649ee2238d5f93925"),
    dict(name="R3", args=(400000000010, 100000000001, 100000000000000, 10000, 1000003, 1000000),
         rows=2302589, calls=15581057188,
         sha256="8b6e9632ee40b5d0c82ad91579908b3a6f48a964393cf746ad7c9bd4eccc0e90"),
)


class CertificateError(Exception):
    pass


def require(ok, message):
    if not ok:
        raise CertificateError(message)


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def repo_root(path):
    path = path.resolve()
    for candidate in (path / "repo", path):
        if (candidate / "effective/tools/blocks2/theta_blocks2.c").is_file():
            return candidate
    raise CertificateError("--bundle must contain repo/effective/ or effective/")


def data_lines(path):
    with path.open("rb") as f:
        for line in f:
            if line.strip() and not line.startswith(b"#"):
                yield line


def check_table(path, spec, reference=None, allow_different=False):
    """Check every row, including integer ranges and window-selection metadata."""
    require(path.is_file(), f"Missing or unfinished table: {path}")
    h = hashlib.sha256()
    previous = spec["args"][1] - 1
    count = 0
    X, _, nlast, kmax, _, _ = spec["args"]
    reference_lines = data_lines(reference) if reference is not None else None
    for line in data_lines(path):
        if reference_lines is not None:
            require(line == next(reference_lines, None),
                    f"{path.name}: data row {count} differs byte for byte from {reference}")
        h.update(line)
        fields = line.split()
        require(len(fields) == 9, f"{path.name}: row {count} must have nine fields")
        try:
            j, lo, hi, k, psi, kb, kbp = map(int, fields[:7])
            upper, lower = map(Decimal, (x.decode("ascii") for x in fields[7:]))
        except (ValueError, InvalidOperation, UnicodeError) as exc:
            raise CertificateError(f"{path.name}: malformed row {count}") from exc
        require(j == count and lo == previous + 1 and lo <= hi <= nlast,
                f"{path.name}: bad index or noncontiguous range at row {count}")
        require(k == min(kmax, math.isqrt(lo) // 2) and 4 * k * k <= lo,
                f"{path.name}: inadmissible K at row {count}")
        # floor(b_k*hi)>X iff numerator*hi >= denominator*(X+1).
        expected_kb = min(k, max(0, (3 * hi // (X + 1) - 2) // 3 + 1))
        expected_kbp = min(k - 1, max(0, (5 * hi // (X + 1) - 1) // 5))
        require((psi, kb, kbp) == (int(4 * hi <= X), expected_kb, expected_kbp),
                f"{path.name}: incorrect hybrid metadata at row {count}")
        require(upper.is_finite() and lower.is_finite() and upper >= lower,
                f"{path.name}: invalid bound at row {count}")
        previous = hi
        count += 1
    require(count == spec["rows"] and previous == nlast,
            f"{path.name}: incomplete range/count: {count} rows, final n={previous}")
    if reference_lines is not None:
        require(next(reference_lines, None) is None, f"{reference}: extra reference rows")
    result = h.hexdigest()
    identical = result == spec["sha256"]
    require(identical or allow_different,
            f"{path.name}: digest differs from the archived run. A different libm may produce "
            "different, independently certified rows. Use a fresh complete run with "
            "--allow-different-data, including a new assembly; do not reuse its archived assembly log.")
    print(f"PASS {path.name}: {count} contiguous rows; SHA-256 {result}", flush=True)
    return dict(rows=count, data_sha256=result, matches_archived=identical)


def check_run_logs(output, spec):
    name = spec["name"]
    runlog = (output / f"{name}-run.log").read_text()
    report = (output / f"{name}-report.txt").read_text()
    m = re.search(r"MPFR (\S+); checked (\d+) prime-log calls; direct MPFR fallbacks (\d+)", runlog)
    require(m is not None, f"{name}: missing completion certificate; run may still be active")
    require(int(m[2]) == spec["calls"] and 0 <= int(m[3]) <= int(m[2]),
            f"{name}: unexpected prime-log call count")
    require("Log certificate failure" not in runlog and "TOTAL CPU " in report,
            f"{name}: failed or incomplete sieve")
    require(re.search(rf"blocks written: {spec['rows']}\b", report) is not None,
            f"{name}: report has wrong block count")
    first, last = spec["args"][1:3]
    require(f"NLO={first}  NHI={last}" in report, f"{name}: report range differs")
    require("near-ties flagged=0" in report, f"{name}: inspect flagged block-boundary ties")
    blockcheck = re.search(r"BLOCKCHECK summary: (\d+)/(\d+) identical", report)
    require(blockcheck is not None and blockcheck[1] == blockcheck[2],
            f"{name}: failed internal block cross-check")
    print(f"PASS {name}: {m[2]} checked prime-log calls, MPFR {m[1]}, {m[3]} fallbacks", flush=True)
    return dict(mpfr=m[1], calls=int(m[2]), fallbacks=int(m[3]))


def check_assembly(path):
    text = path.read_text()
    require(re.search(r"^done [\d.]+s\s*$", text, re.M) is not None,
            "Assembly has no completion line; it may still be active")
    require("Traceback" not in text and "AssertionError" not in text,
            "Assembly log contains an exception")
    require(re.search(r":\s*False\b", text) is None, "Assembly has a failed boolean check")
    for spec in RUNS:
        lo, hi = spec["args"][1:3]
        require(re.search(rf"{spec['rows']} blocks, n in \[{lo}, {hi}\]", text) is not None,
                f"Assembly is missing the {spec['name']} input range")
    require("# blocks: 8059058 contiguous, n in [10000000, 100000000000000]" in text,
            "Assembly total block range/count differs")
    require("N_A = 120000000000000" in text and "growth=Lean (cPS_lower/cPS_upper)" in text,
            "Assembly has incorrect cutoff or growth bounds")
    require("certified  max M_n <= 6.0455:  True" in text,
            "Assembly did not certify exponent 6.0455")
    require("certified Tsuf >= log 2B_L: True" in text,
            "Assembly did not certify the handoff to the Lean tail")
    require(re.search(r"ehat\(n\*-1\) > -log\(2 q_K\): True", text) is not None,
            "Assembly did not certify its starting index")
    m = re.search(r"max over n >= n\* in these nodes of M_n\s*<=\s*"
                  r"\[([\d.eE+-]+) \+/- ([\d.eE+-]+)\]", text)
    require(m is not None, "Missing rigorous Arb enclosure of the maximum")
    upper = Decimal(m[1]) + Decimal(m[2])
    require(upper < Decimal("6.0455"), f"E1 maximum is not strictly below 6.0455: {upper}")
    print(f"PASS E1: rigorous printed maximum upper endpoint {upper} < 6.0455; tail handoff passed", flush=True)
    return dict(maximum_upper=str(upper), log_sha256=digest(path))


def verify(args, root):
    output = args.output.resolve()
    manifest_path = output / "run-manifest.json"
    manifest = json.loads(manifest_path.read_text()) if manifest_path.is_file() else None
    if args.allow_different_data and args.verify_existing:
        require(manifest is not None and manifest.get("completed") is True,
                "Accepting different data in --verify-existing requires a completed driver manifest")
    if manifest:
        require(manifest.get("completed") is True, "Driver manifest says the run is incomplete")
        for rel, expected in manifest["sources"].items():
            path = root / rel if rel.startswith("effective/") else HERE / rel
            require(digest(path) == expected, f"Source changed since run: {path}")
    elif args.verify_existing:
        require(args.reference_dir is not None,
                "Existing external runs need --reference-dir to bind certified rows to the assembly inputs")
    # Reject unfinished live runs before reading hundreds of megabytes of data.
    log_results = {spec["name"]: check_run_logs(output, spec) for spec in RUNS}
    assembly = check_assembly(output / "assembly-e1.log")
    results = {}
    for spec in RUNS:
        name = spec["name"]
        logs = log_results[name]
        reference = args.reference_dir.resolve() / f"{name}.txt" if args.reference_dir else None
        table = check_table(output / f"{name}.txt", spec, reference, args.allow_different_data)
        if manifest:
            require(table["data_sha256"] == manifest.get("assembly_inputs", {}).get(name),
                    f"{name}: table differs from the input hashed immediately before assembly")
        if manifest and "results" in manifest:
            require(table["data_sha256"] == manifest["results"][name]["data_sha256"],
                    f"{name}: data changed after the recorded assembly")
        results[name] = dict(**logs, **table)
    if manifest and "assembly" in manifest:
        require(assembly == manifest["assembly"], "Assembly log changed after the completed run")
    if all(v["matches_archived"] for v in results.values()):
        print("PASS all certified data rows match the archived assembly inputs.", flush=True)
    else:
        print("PASS an independent new E1 run. Its certified data differ from the archived run; "
              "it does not retroactively certify the archived input tables.", flush=True)
    return results, assembly


def run_command(command, logfile=None, cwd=None, env=None):
    print("RUN " + shlex.join(map(str, command)), flush=True)
    if logfile is None:
        subprocess.run(list(map(str, command)), cwd=cwd, env=env, check=True)
    else:
        with logfile.open("w") as log:
            subprocess.run(list(map(str, command)), cwd=cwd, env=env, stdout=log, stderr=subprocess.STDOUT, check=True)


def library_environment(library):
    if library is None:
        return None
    env = os.environ.copy()
    # Some wheels encode absolute build-machine install names. Loader search
    # paths resolve them without modifying either bundled shared library.
    for key in ("DYLD_LIBRARY_PATH", "LD_LIBRARY_PATH"):
        env[key] = str(library.resolve().parent) + (os.pathsep + env[key] if env.get(key) else "")
    return env


def build(args, root):
    output = args.output.resolve()
    require(not output.exists() or not any(output.iterdir()),
            "Refusing to overwrite a nonempty output directory; choose a fresh --output or --verify-existing")
    output.mkdir(parents=True, exist_ok=True)
    source = root / "effective/tools/blocks2/theta_blocks2.c"
    shutil.copyfile(source, output / "theta_blocks2.c")
    run_command(["patch", "--batch", "--forward", "-p0", "-i", HERE / "prime-log-check.patch"], cwd=output)
    command = [args.cc, "-O3", "-std=c11", "-I", HERE]
    for path in args.mpfr_include:
        command.extend(["-I", path.resolve()])
    command.extend([output / "theta_blocks2.c", "-o", output / "checked_blocks"])
    if args.mpfr_library:
        library = args.mpfr_library.resolve()
        command.extend([library, "-Wl,-rpath," + str(library.parent)])
    else:
        command.extend(["-lmpfr", "-lgmp"])
    command.append("-lm")
    run_command(command, output / "compile.log")
    return output


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter,
        epilog="Normal mode runs three large checked sieves, then the original Arb E1 assembly. "
               "Expect roughly an hour of CPU work and about 1 GB of output. No output is overwritten.\n"
               "--verify-existing only reads files and rejects unfinished runs. For externally started "
               "runs, pass --reference-dir naming the exact cached R1.txt/R2.txt/R3.txt assembly inputs.\n"
               "MPFR can be a system installation, or use --mpfr-include and --mpfr-library for "
               "a gmpy2 wheel's bundled headers and shared library.")
    parser.add_argument("--bundle", type=Path, required=True,
                        help="submission bundle containing repo/, or public repository root containing effective/")
    parser.add_argument("--output", type=Path, default=Path("e1-output"), help="output directory (default: ./e1-output)")
    parser.add_argument("--python", default=sys.executable, help="Python with numpy and python-flint")
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    parser.add_argument("--mpfr-include", type=Path, action="append", default=[], help="repeatable include directory")
    parser.add_argument("--mpfr-library", type=Path, help="absolute MPFR shared library, otherwise link -lmpfr -lgmp")
    parser.add_argument("--reference-dir", type=Path, help="compare every data row with these R1.txt/R2.txt/R3.txt inputs")
    parser.add_argument("--allow-different-data", action="store_true",
                        help="accept a separately certified new run if libm differences change archived data digests")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--verify-existing", action="store_true", help="read-only checks; never run or overwrite anything")
    mode.add_argument("--prepare-only", action="store_true", help="apply patch and compile, without production runs")
    args = parser.parse_args(argv)
    root = repo_root(args.bundle)
    for relative, expected in SOURCE_DIGESTS.items():
        path = (root if relative.startswith("effective/") else HERE) / relative
        require(digest(path) == expected, f"Original audited source digest differs: {path}")
    if args.verify_existing:
        verify(args, root)
        return 0
    output = build(args, root)
    if args.prepare_only:
        print("PASS preparation only; no production sieve or assembly was run.")
        return 0
    run_command([args.python, "-c", "import numpy, flint; print('Verifier dependencies available')"],
                output / "python-check.log")
    sources = SOURCE_DIGESTS.copy()
    sources.update({name: digest(HERE / name) for name in ("checked_prime_log.h", "prime-log-check.patch")})
    manifest = dict(completed=False, sources=sources, commands=[])
    manifest_path = output / "run-manifest.json"
    def save():
        manifest_path.write_text(json.dumps(manifest, indent=2) + "\n")
    save()
    for spec in RUNS:
        name = spec["name"]
        command = [output / "checked_blocks", *spec["args"], output / f"{name}.txt", output / f"{name}-report.txt"]
        manifest["commands"].append(list(map(str, command)))
        save()
        run_command(command, output / f"{name}-run.log", env=library_environment(args.mpfr_library))
    # Bind the subsequent verifier invocation to the exact generated data.
    manifest["assembly_inputs"] = {}
    for spec in RUNS:
        h = hashlib.sha256()
        for line in data_lines(output / f"{spec['name']}.txt"):
            h.update(line)
        manifest["assembly_inputs"][spec["name"]] = h.hexdigest()
    assembly = [args.python, HERE / "verify_assembly_e1.py", "--blocks",
                *(output / f"{s['name']}.txt" for s in RUNS), "--logqk", "90109131.406",
                "--lean-log10", "122680112076457", "--mu1", "6.0455", "--mode", "e1", "--NA", "1.2e14"]
    manifest["commands"].append(list(map(str, assembly)))
    save()
    run_command(assembly, output / "assembly-e1.log", cwd=root)
    # Mark only subprocess completion here; full validation follows before success.
    manifest["completed"] = True
    save()
    try:
        manifest["results"], manifest["assembly"] = verify(args, root)
    except Exception:
        manifest["completed"] = False
        save()
        raise
    save()
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (CertificateError, OSError, subprocess.CalledProcessError, ValueError) as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        sys.exit(1)
