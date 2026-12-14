import OMAStatements.S_mo_361461

-- Reduction mo-361461.R1 of What is known about the irrationality of ratios and products of logarithms of integers?
-- Credit: @Smart-turtle

namespace OMA.R_mo_361461_R1

open OMA.S_mo_361461

private lemma above_one {x : ℕ} (hx : 0 < x) (hn : ¬ IsPerfectPower x) : 1 < x := by
  have h : x ≠ 1 := fun e => hn ⟨1, 2, le_rfl, by simp [e]⟩
  omega

/-- Clear the rational denominator while keeping both exponents natural. -/
lemma nat_ratio {z : ℝ} (hz : 0 < z) (h : ¬ Irrational z) :
    ∃ m n : ℕ, n ≠ 0 ∧ z = (m : ℝ) / n := by
  obtain ⟨q, hq⟩ := exists_rat_of_not_irrational h
  refine ⟨q.num.natAbs, q.den, q.den_ne_zero, ?_⟩
  rw [← abs_of_pos hz, hq, Rat.cast_def, abs_div, Nat.cast_natAbs, Int.cast_abs,
    abs_of_nonneg (show (0 : ℝ) ≤ q.den by positivity)]

private lemma independent_pair (a b : ℝ) (hb : b ≠ 0) (h : Irrational (a / b)) :
    LinearIndependent ℚ ![(a : ℂ), (b : ℂ)] := by
  rw [linearIndependent_fin2]
  refine ⟨?_, ?_⟩
  · change (b : ℂ) ≠ 0
    exact_mod_cast hb
  · intro q e
    change q • (b : ℂ) = (a : ℂ) at e
    rw [Rat.smul_def] at e
    have f : (q : ℝ) * b = a := by exact_mod_cast e
    exact h ⟨q, (eq_div_iff hb).mpr f⟩

/-- The complex four exponentials theorem over the rationals. -/
def H1 : Prop :=
  ∀ x y : Fin 2 → ℂ, LinearIndependent ℚ x → LinearIndependent ℚ y →
    ∃ i j : Fin 2, Transcendental ℚ (Complex.exp (x i * y j))

/-- Primitive natural bases have incommensurable logarithms unless they coincide. -/
def H2 : Prop :=
  ∀ x y : ℕ, 1 < x → 1 < y → ¬ IsPerfectPower x → ¬ IsPerfectPower y →
    x ≠ y → Irrational (Real.log x / Real.log y)

lemma integer_case (four : H1) :
  ∀ (x y : ℕ) (t : ℝ), 1 < x → 1 < y →
    Irrational (Real.log x / Real.log y) → Irrational t →
    (∃ u : ℕ, Real.exp (Real.log x * t) = u) →
    (∃ v : ℕ, Real.exp (Real.log y * t) = v) → False := by
  rintro x y t hx hy hxy ht ⟨u, hu⟩ ⟨v, hv⟩
  have hlog : 0 < Real.log y := Real.log_pos (by exact_mod_cast hy)
  obtain ⟨i, j, tr⟩ := four _ _ (independent_pair _ _ hlog.ne' hxy)
    (independent_pair t 1 one_ne_zero (by simpa only [div_one] using ht))
  have ex : Real.exp (Real.log x) = x := Real.exp_log (by positivity)
  have ey : Real.exp (Real.log y) = y := Real.exp_log (by positivity)
  have integral : ∀ (r : ℝ) (n : ℕ), Real.exp r = n → IsAlgebraic ℚ (Complex.exp r) := by
    intro r n e
    rw [← Complex.ofReal_exp, e, Complex.ofReal_natCast]
    exact isAlgebraic_natCast n
  apply tr
  fin_cases i <;> fin_cases j
  · change IsAlgebraic ℚ (Complex.exp ((Real.log x : ℂ) * (t : ℂ)))
    rw [← Complex.ofReal_mul]
    exact integral _ u hu
  · change IsAlgebraic ℚ (Complex.exp ((Real.log x : ℂ) * ((1 : ℝ) : ℂ)))
    rw [Complex.ofReal_one, mul_one]
    exact integral _ x ex
  · change IsAlgebraic ℚ (Complex.exp ((Real.log y : ℂ) * (t : ℂ)))
    rw [← Complex.ofReal_mul]
    exact integral _ v hv
  · change IsAlgebraic ℚ (Complex.exp ((Real.log y : ℂ) * ((1 : ℝ) : ℂ)))
    rw [Complex.ofReal_one, mul_one]
    exact integral _ y ey

theorem main : H1 → H2 → type_of% @OMA.S_mo_361461.main := by
  intro four primitive a b c d ha hb hc hd na nb nc nd hsets
  have a1 := above_one ha na
  have b1 := above_one hb nb
  have c1 := above_one hc nc
  have d1 := above_one hd nd
  have pa : 0 < Real.log a := Real.log_pos (by exact_mod_cast a1)
  have pb : 0 < Real.log b := Real.log_pos (by exact_mod_cast b1)
  have pc : 0 < Real.log c := Real.log_pos (by exact_mod_cast c1)
  have pd : 0 < Real.log d := Real.log_pos (by exact_mod_cast d1)
  by_cases ac : a = c
  · subst a
    rw [mul_div_mul_left _ _ pc.ne']
    exact primitive b d b1 d1 nb nd (fun e => hsets (by rw [e]))
  by_cases bc : b = c
  · subst b
    rw [mul_comm (Real.log a), mul_div_mul_left _ _ pc.ne']
    exact primitive a d a1 d1 na nd (fun e => hsets (by rw [e, Finset.pair_comm]))
  by_contra hr
  obtain ⟨m, n, hn, he⟩ := nat_ratio (div_pos (mul_pos pa pb) (mul_pos pc pd)) hr
  have hcross := (div_eq_div_iff (mul_pos pc pd).ne' (Nat.cast_ne_zero.mpr hn)).mp he
  -- With t = n log a / log c, the two new exponentials are d^m and a^n.
  refine integer_case four b c (n * (Real.log a / Real.log c)) b1 c1
    (primitive b c b1 c1 nb nc bc) ((primitive a c a1 c1 na nc ac).natCast_mul hn) ?_ ?_
  · refine ⟨d ^ m, ?_⟩
    have hmul : Real.log b * (n * (Real.log a / Real.log c)) = m * Real.log d := by
      rw [← mul_div_assoc, ← mul_div_assoc, div_eq_iff pc.ne']
      linear_combination hcross
    rw [hmul, Real.exp_nat_mul, Real.exp_log (by positivity), Nat.cast_pow]
  · refine ⟨a ^ n, ?_⟩
    rw [mul_left_comm, mul_div_cancel₀ _ pc.ne', Real.exp_nat_mul,
      Real.exp_log (by positivity), Nat.cast_pow]

end OMA.R_mo_361461_R1
