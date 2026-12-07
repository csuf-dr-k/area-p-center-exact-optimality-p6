import mpmath as mp
mp.mp.dps = 60
def eqs(a,u,c,v,R):
    return [a**2+(1-u)**2-R**2,
            (a-c+mp.mpf(1)/2)**2+(1-v)**2-R**2,
            (1-c)**2+(u-mp.mpf(1)/2)**2-R**2,
            (1-2*a-c)**2+(mp.mpf(1)/2+u-2*v)**2-R**2]
def solve_given_a(a, guess):
    f=lambda u,c,v,R: eqs(a,u,c,v,R)
    return mp.findroot(f, guess)
g=[mp.mpf('0.7369894133651'),mp.mpf('0.8181377555965'),mp.mpf('0.7589851801640'),mp.mpf('0.2987270622')]
def Rof(a):
    s=solve_given_a(a,g); return s[3]
# minimize R(a): find zero of derivative
a0=mp.mpf('0.1416449378646')
dR=lambda a: mp.diff(Rof,a)
astar=mp.findroot(dR,a0)
s=solve_given_a(astar,g)
print('a',astar); print('u',s[0]); print('c',s[1]); print('v',s[2]); print('R',s[3])
print('d2R',mp.diff(Rof,astar,2))
