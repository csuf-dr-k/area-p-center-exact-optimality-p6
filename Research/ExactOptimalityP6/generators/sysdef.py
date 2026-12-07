"""The p = 6 root system of SPEC.md in sympy form (own code; shared by the generators)."""
import sympy as sp
H = sp.Rational(1, 2)

def gpoly(a, u, c, v):
    return (8*a**2*u**2 - 24*a**2*u*v + 8*a**2*u + 12*a**2*v - 6*a**2 - 16*a*c*u**2 + 16*a*c*u*v + 20*a*c*u
            - 8*a*c*v**2 + 4*a*c*v - 14*a*c + 12*a*u**2 - 8*a*u*v - 20*a*u + 8*a*v**2 - 8*a*v + 15*a
            + 8*c**2*u**2 - 24*c**2*u*v + 4*c**2*u + 24*c**2*v - 12*c**2 - 12*c*u**2 + 40*c*u*v - 10*c*u
            - 40*c*v + 22*c + 4*u**2 - 16*u*v + 6*u + 16*v - 10)

def system(x):
    a, u, c, v, R = x
    return [a**2 + (1 - u)**2 - R**2, (a - c + H)**2 + (1 - v)**2 - R**2, (1 - c)**2 + (u - H)**2 - R**2,
            (1 - 2*a - c)**2 + (H + u - 2*v)**2 - R**2, gpoly(a, u, c, v)]

def centers(a, u, c, v):
    return [(a, u), (a + c - H, v), (c, 3*H - u), (1 - a, 1 - u), (3*H - a - c, 1 - v), (1 - c, u - H)]

MID = [sp.Rational(14164494363541019153198624419244764782230119213273, 10**50),
       sp.Rational(73698941531713663294271705102884373233123783465141, 10**50),
       sp.Rational(81813775889332635527133875342209785628708636582494, 10**50),
       sp.Rational(75898517913822136090559479664627018030934156148368, 10**50),
       sp.Rational(29872706223691915876730486837455698996259748493570, 10**50)]
RAD = sp.Rational(1, 10**40)
