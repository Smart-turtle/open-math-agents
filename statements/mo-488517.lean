import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- MathOverflow 488517, rolling characterization of the sphere.
The question asks which constraints free rolling imposes, not for a new
proof of the sphere characterization quoted as background. Use spatial
angular velocity w. The unit normal n points from the centre C to the
contact Q = C + r n. Thus u = C', d = n', v = Q'. No spin in the sense
of Nomizu is the additional equation w · n = 0 along the motion.
Compare Pamfilos (Proc. AMS 96, 648–650) and Raffaelli, arXiv:2506.22351 §1.
-/

namespace OMA.S_mo_488517

abbrev V := ℝ × ℝ × ℝ

noncomputable def dp (x y : V) : ℝ :=
  x.1*y.1 + x.2.1*y.2.1 + x.2.2*y.2.2

noncomputable def cp (x y : V) : V :=
  (x.2.1*y.2.2 - x.2.2*y.2.1, x.2.2*y.1 - x.1*y.2.2, x.1*y.2.1 - x.2.1*y.1)

def NoSlip (r : ℝ) (n u w : V) : Prop := u + r • cp w n = 0

/-- Unit homogeneous ball of mass one rolling on the inside of a fixed
cylindrical belt of radius 11. The only force is the reaction F applied
at contact. Its inward normal component is strictly positive. The belt
can be part of a smooth closed surface since the height stays within 2. -/
def FreeRoll (C Q N U Vq W : ℝ → V) : Prop :=
  ∃ A B D F : ℝ → V, ∀ t : ℝ,
    HasDerivAt C (U t) t ∧ HasDerivAt U (A t) t ∧
    HasDerivAt Q (Vq t) t ∧ HasDerivAt Vq (B t) t ∧ HasDerivAt W (D t) t ∧
    dp (N t) (N t) = 1 ∧ (N t).2.2 = 0 ∧
    (Q t).1 = 11 * (N t).1 ∧ (Q t).2.1 = 11 * (N t).2.1 ∧
    (Q t).2.2 ^ 2 ≤ 4 ∧ Q t = C t + N t ∧
    NoSlip 1 (N t) (U t) (W t) ∧ A t = F t ∧
    (2/5 : ℝ) • D t = cp (N t) (F t) ∧ dp (N t) (F t) < 0 ∧
    Vq t ≠ 0 ∧
    (t = 0 → dp (W t) (N t) ≠ 0 ∧ dp (W t) (Vq t) ≠ 0 ∧
      dp (cp (N t) (Vq t)) (B t) ≠ 0)

/-- Characterize no slip, distinguish centre and contact velocities,
derive the angular equation from differentiated no slip and Euler
(a is centre acceleration and b angular acceleration), and exhibit a free motion with spin, nonorthogonality to the contact
curve and nonzero geodesic curvature (the scalar triple product). -/
theorem main :
    (∀ (r : ℝ) (n u w d v : V), 0 < r → dp n n = 1 → dp n d = 0 → v = u + r • d →
      (NoSlip r n u w ↔ dp u n = 0 ∧
        w = (1/r) • cp u n + dp w n • n) ∧
      (NoSlip r n u w → dp w u = 0 ∧ dp w v = dp n (cp d v) ∧
        (dp w n = 0 ↔ w = (1/r) • cp u n))) ∧
    (∀ (r m I : ℝ) (n d w a b : V), 0 < r → 0 < m → 0 < I →
      dp n n = 1 → dp n d = 0 →
      a = (-r) • (cp b n + cp w d) → I • b = (m*r) • cp n a →
      (I + m*r^2) • b = (m*r^2 * dp w n) • d) ∧
    ∃ C Q N U Vq W : ℝ → V, FreeRoll C Q N U Vq W := by
  sorry

end OMA.S_mo_488517
