import OMAReductions.R_mo_498924_R1

-- Step mo-498924.R1.H2
-- Credit: @Smart-turtle

open Polynomial

theorem OMA.solution : OMA.R_mo_498924_R1.H2 := by
  intro P α h
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr (show P.IsRoot α from h)
  obtain ⟨x, _, hx⟩ :=
    (isCompact_Icc (a := α - 1) (b := α + 1)).exists_isMaxOn
      (Set.nonempty_Icc.mpr (by linarith)) Q.continuous.abs.continuousOn
  refine ⟨|Q.eval x| + 1, by positivity, ?_⟩
  intro t ht
  have ht' : t ∈ Set.Icc (α - 1) (α + 1) := by
    rcases abs_lt.mp ht with ⟨h₁, h₂⟩
    constructor <;> linarith
  have hb : |Q.eval t| ≤ |Q.eval x| := hx ht'
  rw [hQ, eval_mul, eval_sub, eval_X, eval_C, abs_mul, abs_sub_comm t α, mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
