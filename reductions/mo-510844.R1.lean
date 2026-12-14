import OMAStatements.S_mo_510844

-- Reduction mo-510844.R1 of On the irrationality of $\pi \zeta(3)$
-- Credit: @Smart-turtle
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_510844_R1

/-- Termwise integration of the log-sine series against the second moment.
The zero summand is zero by division in ℝ. -/
def H1 : Prop :=
  HasSum (fun n : ℕ => ∫ θ : ℝ in 0..(Real.pi / 2),
      -(θ ^ 2 * Real.cos (2 * (n : ℝ) * θ)) / (n : ℝ))
    (∫ θ : ℝ in 0..(Real.pi / 2), θ ^ 2 * Real.log (2 * Real.sin θ))

/-- Exact signature of algebraicIndependent_pi_oddZeta from HoffmanBasis. -/
def H2 : Prop :=
  AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun
    | (none : Option ℕ) => (Real.pi : ℂ)
    | some n => riemannZeta (2 * n + 3))

/-- Splitting into even and odd terms supplies the factor -3/4. -/
lemma alternating_cubes :
    (∑' n : ℕ, (-1 : ℝ) ^ n * ((n : ℝ) ^ 3)⁻¹) =
      -(3 / 4 : ℝ) * ∑' n : ℕ, ((n : ℝ) ^ 3)⁻¹ := by
  let f : ℕ → ℝ := fun n => ((n : ℝ) ^ 3)⁻¹
  have hs : Summable f := Real.summable_nat_pow_inv.mpr (by decide)
  have he : Summable (fun n => f (2 * n)) :=
    hs.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have ho : Summable (fun n => f (2 * n + 1)) :=
    hs.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ (two_ne_zero' ℕ)))
  have hd : (∑' n, f (2 * n)) = (1 / 8 : ℝ) * ∑' n, f n := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    simp only [f, Nat.cast_mul, Nat.cast_ofNat, mul_pow, mul_inv_rev]
    ring
  have ht := tsum_even_add_odd (f := f) he ho
  let g : ℕ → ℝ := fun n => (-1 : ℝ) ^ n * f n
  have ge : (fun n => g (2 * n)) = fun n => f (2 * n) := by
    funext n
    simp [g, pow_mul]
  have go : (fun n => g (2 * n + 1)) = fun n => -f (2 * n + 1) := by
    funext n
    simp [g, pow_add, pow_mul]
  have he' : Summable (fun n => g (2 * n)) := by rw [ge]; exact he
  have ho' : Summable (fun n => g (2 * n + 1)) := by rw [go]; exact ho.neg
  change (∑' n, g n) = -(3 / 4 : ℝ) * ∑' n, f n
  rw [← tsum_even_add_odd (f := g) he' ho', ge, go, tsum_neg]
  linarith only [ht, hd]

lemma fourier_mode (n : ℕ) :
    (∫ θ : ℝ in 0..(Real.pi / 2), -(θ ^ 2 * Real.cos (2 * (n : ℝ) * θ)) / (n : ℝ)) =
    -(Real.pi / 4) * ((-1 : ℝ) ^ n * ((n : ℝ) ^ 3)⁻¹) := by
  by_cases hn : n = 0
  · simp [hn]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  let F (t : ℝ) :=
    (Real.sin (2 * n * t) - 2 * n * t * Real.cos (2 * n * t) -
      2 * (n : ℝ)^2 * t^2 * Real.sin (2 * n * t)) / (4 * (n : ℝ)^4)
  have der (t : ℝ) : HasDerivAt F (-(t ^ 2 * Real.cos (2 * n * t)) / (n : ℝ)) t := by
    have ht := hasDerivAt_id' t
    have hu := ht.const_mul (2 * (n : ℝ))
    have hs := hu.sin
    have hc := hu.cos
    have hf := ((hs.sub (hu.mul hc)).sub
      (((ht.pow 2).const_mul (2 * (n : ℝ)^2)).mul hs)).div_const (4 * (n : ℝ)^4)
    convert! hf using 1
    simp only [Pi.pow_apply]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => der t)
    (by exact Continuous.intervalIntegrable (by fun_prop) _ _)]
  unfold F
  rw [show 2 * (n : ℝ) * (Real.pi / 2) = n * Real.pi by ring,
      Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
  simp only [mul_zero, Real.sin_zero, zero_mul, zero_sub, sub_zero, zero_div]
  field_simp

lemma zeta_three :
    riemannZeta 3 = ((∑' n : ℕ, ((n : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) := by
  simpa [Complex.ofReal_tsum, one_div] using zeta_nat_eq_tsum_of_gt_one (k := 3) (by decide)

open MvPolynomial in
lemma product_not_rational (hi : H2) (q : ℚ) :
    Real.pi * (∑' n : ℕ, ((n : ℝ) ^ 3)⁻¹) ≠ (q : ℝ) := by
  intro h
  unfold H2 at hi
  have hq : (Real.pi : ℂ) * riemannZeta 3 = (q : ℂ) := by
    rw [zeta_three]
    exact_mod_cast h
  have hp : (X none * X (some 0) : MvPolynomial (Option ℕ) (algebraicClosure ℚ ℂ)) = C (q : algebraicClosure ℚ ℂ) := by
    apply hi
    simp [hq]
  have hz := congrArg (eval (fun _ : Option ℕ => (0 : algebraicClosure ℚ ℂ))) hp
  have hu := congrArg (eval (fun _ : Option ℕ => (1 : algebraicClosure ℚ ℂ))) hp
  simp only [map_mul, eval_X, eval_C, zero_mul] at hz hu
  exact zero_ne_one (hz.trans (by simpa only [one_mul] using hu.symm))

theorem main : H1 → H2 → type_of% @OMA.S_mo_510844.main := by
  intro h₁ h₂
  unfold H1 at h₁
  rw [← h₁.tsum_eq]
  simp_rw [fourier_mode]
  rw [tsum_mul_left, alternating_cubes]
  rintro ⟨q, hq⟩
  apply product_not_rational h₂ (16 / 3 * q)
  push_cast
  linarith only [hq]

end OMA.R_mo_510844_R1
