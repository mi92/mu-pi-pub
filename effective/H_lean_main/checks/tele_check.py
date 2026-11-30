import sympy as sp
from fractions import Fraction as F
x = sp.symbols('x')
# a-terms
h = sp.Rational(143,576); g = h/36
Ta = lambda t: sp.Rational(1,12)/(t + sp.Rational(5,24)) - g/(t + sp.Rational(5,24))**3
a = 3/(3*x+2) - 4/(4*x+3)
u = (x + sp.Rational(5,24))*(x + sp.Rational(29,24))
Da = sp.simplify(a - (Ta(x) - Ta(x+1)) - g*((3*h+1)*u + h)/(u**3*(u+h)))
print('a identity residual:', Da)
# b-terms
hp = sp.Rational(399,1600); gp = hp/60
Tb = lambda t: sp.Rational(1,20)/(t - sp.Rational(11,40)) - gp/(t - sp.Rational(11,40))**3
b = 5/(5*x+1) - 4/(4*x+1)
v = (x - sp.Rational(11,40))*(x + sp.Rational(29,40))
Db = sp.simplify(b - (Tb(x) - Tb(x+1)) - gp*((3*hp+1)*v + hp)/(v**3*(v+hp)))
print('b identity residual:', Db)
print('gamma_a =', g, ' gamma_b =', gp, ' 3h+1 =', 3*h+1, ' 3h\'+1 =', 3*hp+1)
# head N=20 and the resulting bound at K=2^19
N=20
head = sum(F(3,3*k+2)-F(4,4*k+3) for k in range(N)) + sum(F(5,5*k+1)-F(4,4*k+1) for k in range(1,N))
TaN = F(1,12)/(N+F(5,24)) - F(143,20736)/(N+F(5,24))**3
TbN = F(1,20)/(N-F(11,40)) - F(399,96000)/(N-F(11,40))**3
c = head + TaN + TbN
print('head_20 =', float(head), ' head+Ta(20)+Tb(20) =', float(c), ' (varpi_inf = 0.29395989921604)')
K = 2**19
lb = c - F(1,12)/(K+F(5,24)) - F(1,20)/(K-F(11,40))
print('sharp lower bound at 2^19 =', float(lb), ' exact varpi_K = 0.2939596449029')
import math
print('head as decimal (floor 12):', math.floor(head*10**12)/10**12, ' c floor 12:', math.floor(c*10**12)/10**12)
