from fractions import Fraction as Q
import sys, time
sys.setrecursionlimit(100000)
a=Q('0.141644943635410191531986244192447647822301'); u=Q('0.736989415317136632942717051028843732331237')
c=Q('0.818137758893326355271338753422097856287086'); v=Q('0.758985179138221360905594796646270180309341')
FMS=[(a,u),(a+c-Q(1,2),v),(c,Q(3,2)-u),(1-a,1-u),(Q(3,2)-a-c,1-v),(1-c,u-Q(1,2))]
DEN=10**12
M=[(Q(round(x*DEN),DEN),Q(round(y*DEN),DEN)) for x,y in FMS]
RT=Q(298727083,10**9); RT2=RT*RT
def maxsq(r,p):
    x0,x1,y0,y1=r; dx=max(x1-p[0],p[0]-x0); dy=max(y1-p[1],p[1]-y0); return dx*dx+dy*dy
st={'S':0,'N':0,'d':0}
def build(r,d):
    st['d']=max(st['d'],d)
    for i in range(6):
        if maxsq(r,M[i])<RT2: st['S']+=1; return ('S',i)
    if d>40: raise Exception('too deep at %s'%(r,))
    x0,x1,y0,y1=r; mx=(x0+x1)/2; my=(y0+y1)/2; st['N']+=1
    return ('N',build((x0,mx,y0,my),d+1),build((mx,x1,y0,my),d+1),build((x0,mx,my,y1),d+1),build((mx,x1,my,y1),d+1))
t0=time.time(); t=build((Q(0),Q(1),Q(0),Q(1)),0)
print('leaves',st['S'],'internal',st['N'],'maxdepth',st['d'],'time',round(time.time()-t0,1))
import textwrap
def lean(t): return "(.S %d)"%t[1] if t[0]=='S' else "(.N "+" ".join(lean(x) for x in t[1:])+")"
def q(x): return "(%d/%d : ℚ)"%(x.numerator,x.denominator)
cen="def msCenterHi : Fin 6 → ℚ × ℚ :=\n  !["+",\n    ".join("(%s, %s)"%(q(x),q(y)) for x,y in M)+"]"
body=textwrap.fill(lean(t),96,break_long_words=False,break_on_hyphens=False,initial_indent="  ",subsequent_indent="  ")
open('tightcover.lean','w').write(r'''
/-! ## Part VII: tight explicit covering at Rt = 0.298727083 (unconditional)

Twelve-digit rational Melissen--Schuur centers; strict-only quadtree with
898 leaves (depth 25), checked by kernel evaluation. -/

'''+cen+r'''

/-- 0.298727083, about 2.08e-8 above the Melissen--Schuur radius. -/
def Rt : ℚ := 298727083 / 1000000000

def ptDataHi : CertData :=
  { msData with
    box := fun i => ⟨(msCenterHi i).1, (msCenterHi i).1, (msCenterHi i).2, (msCenterHi i).2⟩
    r2lo := Rt ^ 2 }

def coverTreeHi : QT :=
'''+body+r'''

theorem coverTreeHi_ok : check ptDataHi coverTreeHi unitRect = true := by decide +kernel

theorem coverTreeHi_noC : noC coverTreeHi = true := by decide +kernel

noncomputable def msPointHi (i : Fin 6) : RealPoint :=
  (((msCenterHi i).1 : ℝ), ((msCenterHi i).2 : ℝ))

theorem msPointHi_in_square : ∀ i, inUnitSquare (msPointHi i) := by
  intro i
  fin_cases i <;> simp [msPointHi, msCenterHi, inUnitSquare] <;> norm_num

/-- TIGHT AREA UPPER BOUND (unconditional): an explicit rational configuration
    covers the closed unit square with six closed disks of radius 0.298727083. -/
theorem area_cover_Rt :
    ∀ x : RealPoint, inUnitSquare x → ∃ i : Fin 6, sqDist x (msPointHi i) ≤ (Rt : ℝ) ^ 2 := by
  have hF : BoxesHold ptDataHi msPointHi := by
    intro i
    simp only [inRect, ptDataHi, msPointHi]
    exact ⟨le_refl _, le_refl _, le_refl _, le_refl _⟩
  intro x hx
  obtain ⟨i, hi⟩ := tree_cover ptDataHi coverTreeHi coverTreeHi_ok coverTreeHi_noC msPointHi hF x hx
  refine ⟨i, ?_⟩
  have : ((ptDataHi.r2lo : ℚ) : ℝ) = (Rt : ℝ) ^ 2 := by
    simp only [ptDataHi]
    push_cast
    rfl
  linarith

/-- Consequently R6* = rho6 Q ≤ 0.298727083. -/
theorem rho6_square_le_Rt : rho6 unitSquare ≤ (Rt : ℝ) := by
  have h0 : (0 : ℝ) ≤ Rt := by simp only [Rt]; norm_num
  exact csInf_le (coverRadii_bdd _) ⟨h0, msPointHi, msPointHi_in_square, fun x hx => area_cover_Rt x hx⟩
''')
print('written', len(open('tightcover.lean').read()))
