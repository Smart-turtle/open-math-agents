import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.FunProp
/- MathOverflow 331690. Work in any bundle chart over a coordinate ball,
reparametrized onto the whole of real n-space. L is the coefficient
of a weight-one density, including its coordinate Jacobian. We vary by
compactly supported smooth fields and integrate the action difference
so that the background need not have finite action. -/

namespace OMA.S_mo_331690

open MeasureTheory
open scoped ContDiff

abbrev Base (n : ℕ) := Fin n → ℝ
abbrev Fiber (m : ℕ) := Fin m → ℝ
abbrev Jet (n m : ℕ) := Base n × Fiber m × (Fin n → Fiber m)

variable {n m : ℕ}

noncomputable def axis (i : Fin n) : Base n := Pi.single i 1

noncomputable def jet (ψ : Base n → Fiber m) (x : Base n) : Jet n m :=
  (x,ψ x,fun i => fderiv ℝ ψ x (axis i))

noncomputable def action (L : Jet n m → ℝ) (ψ φ : Base n → Fiber m) (t : ℝ) : ℝ :=
  ∫ x, L (jet (fun y => ψ y + t • φ y) x) - L (jet ψ x)

def test (φ : Base n → Fiber m) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ

noncomputable def slot : Fiber m →L[ℝ] Jet n m :=
  (ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inl ℝ _ _)

noncomputable def gradientSlot (i : Fin n) : Fiber m →L[ℝ] Jet n m :=
  (ContinuousLinearMap.inr ℝ _ _).comp ((ContinuousLinearMap.inr ℝ _ _).comp
    (ContinuousLinearMap.single ℝ (fun _ : Fin n => Fiber m) i))

noncomputable def partialField (L : Jet n m → ℝ) (ψ : Base n → Fiber m)
    (x : Base n) : Fiber m →L[ℝ] ℝ := (fderiv ℝ L (jet ψ x)).comp slot

noncomputable def momentum (L : Jet n m → ℝ) (ψ : Base n → Fiber m)
    (i : Fin n) (x : Base n) : Fiber m →L[ℝ] ℝ :=
  (fderiv ℝ L (jet ψ x)).comp (gradientSlot i)

/-- Coefficient of the dual-fibre-valued Euler density. The derivative
acts on the momentum after substitution of the full first jet. -/
noncomputable def euler (L : Jet n m → ℝ) (ψ : Base n → Fiber m)
    (x : Base n) : Fiber m →L[ℝ] ℝ :=
  partialField L ψ x - ∑ i, fderiv ℝ (momentum L ψ i) x (axis i)

/-- First variation, stationarity, and uniqueness of the coefficient
in every frame. The integrated identity includes no boundary flux
because the tests are compactly supported in the chart interior. -/
theorem main : ∀ (n m : ℕ) (L : Jet n m → ℝ) (ψ : Base n → Fiber m),
    ContDiff ℝ ∞ L → ContDiff ℝ ∞ ψ →
    (∀ φ, test φ → HasDerivAt (action L ψ φ) (∫ x, euler L ψ x (φ x)) 0) ∧
    ((∀ φ, test φ → HasDerivAt (action L ψ φ) 0 0) ↔ ∀ x, euler L ψ x = 0) ∧
    (∀ w : Base n → Fiber m →L[ℝ] ℝ, Continuous w →
      (∀ φ, test φ → HasDerivAt (action L ψ φ) (∫ x, w x (φ x)) 0) →
      w = euler L ψ) := by
  sorry

end OMA.S_mo_331690
