import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- MathOverflow 343485, Maximal symmetry at the speed of light.
Use the open convex Minkowski slab -1 < u < 1 in null coordinates.
Its global isometries are equivalently the bijections preserving squared
intervals: the interval is the squared speed of the unique affine geodesic
on [0,1]. The converse also follows from the affine classification below.
Functions represent maps by restriction to the slab. -/

namespace OMA.S_mo_343485

structure P where
  u : ℝ
  v : ℝ
  x : ℝ
  y : ℝ

def inside (p : P) : Prop := -1 < p.u ∧ p.u < 1

noncomputable def g (p q : P) : ℝ :=
  p.u*q.v + p.v*q.u - p.x*q.x - p.y*q.y

noncomputable def gap (p q : P) : ℝ :=
  2*(p.u-q.u)*(p.v-q.v) - (p.x-q.x)^2 - (p.y-q.y)^2

def Iso (f : P → P) : Prop :=
  (∀ p, inside p → inside (f p)) ∧
  (∀ q, inside q → ∃ p, inside p ∧ f p = q) ∧
  (∀ p q, inside p → inside q → f p = f q → p = q) ∧
  ∀ p q, inside p → inside q → gap (f p) (f q) = gap p q

/-- Two signs, a unit circle and five free real coordinates. -/
structure Param where
  e : ℝ
  s : ℝ
  a : ℝ
  b : ℝ
  i : ℝ
  j : ℝ
  k : ℝ
  l : ℝ
  m : ℝ

def valid (h : Param) : Prop :=
  h.e^2 = 1 ∧ h.s^2 = 1 ∧ h.a^2 + h.b^2 = 1

noncomputable def act (h : Param) (p : P) : P :=
  ⟨h.e*p.u, h.m + h.e*(p.v+h.i*p.x+h.j*p.y+(h.i^2+h.j^2)*p.u/2),
    h.k+h.a*(p.x+h.i*p.u)-h.s*h.b*(p.y+h.j*p.u),
    h.l+h.b*(p.x+h.i*p.u)+h.s*h.a*(p.y+h.j*p.u)⟩

/-- Polynomial inverse on the group, using only evaluations inside the slab. -/
noncomputable def readParam (f : P → P) : Param :=
  let o := f ⟨0,0,0,0⟩
  let X := f ⟨0,0,1,0⟩
  let Y := f ⟨0,0,0,1⟩
  let e := 2 * (f ⟨1/2,0,0,0⟩).u
  ⟨e, (X.x-o.x)*(Y.y-o.y)-(X.y-o.y)*(Y.x-o.x), X.x-o.x, X.y-o.y,
    e*(X.v-o.v), e*(Y.v-o.v), o.x, o.y, o.v⟩

/-- Stereographic charts. Fix the discrete signs e and s and choose
a chart sign r. The six real coordinates are t,i,j,k,l,m. -/
noncomputable def chart (e s r t i j k l m : ℝ) : Param :=
  ⟨e,s,r*((1-t^2)/(1+t^2)),2*t/(1+t^2),i,j,k,l,m⟩

def SixCharts : Prop :=
  (∀ e s r t i j k l m : ℝ, e^2 = 1 → s^2 = 1 → r^2 = 1 →
    let h := chart e s r t i j k l m
    valid h ∧ 1+r*h.a ≠ 0 ∧ h.b/(1+r*h.a) = t) ∧
  (∀ h : Param, valid h → ∃ r : ℝ, r^2 = 1 ∧ 1+r*h.a ≠ 0) ∧
  (∀ h : Param, valid h → ∀ r : ℝ, r^2 = 1 → 1+r*h.a ≠ 0 →
    chart h.e h.s r (h.b/(1+r*h.a)) h.i h.j h.k h.l h.m = h)

/-- The exact global group, its orbits and the radical on their tangent
hyperplane. The two possible values of u coincide at zero. -/
theorem main :
    (∀ f : P → P, Iso f ↔ valid (readParam f) ∧
      ∀ p, inside p → f p = act (readParam f) p) ∧
    (∀ h : Param, valid h → Iso (act h) ∧ readParam (act h) = h) ∧
    SixCharts ∧
    (∀ p q : P, inside p → inside q →
      ((∃ f : P → P, Iso f ∧ f p = q) ↔ q.u = p.u ∨ q.u = -p.u)) ∧
    (∀ w : P, (w.u = 0 ∧ ∀ z : P, z.u = 0 → g w z = 0) ↔
      w.u = 0 ∧ w.x = 0 ∧ w.y = 0) := by
  sorry

end OMA.S_mo_343485
