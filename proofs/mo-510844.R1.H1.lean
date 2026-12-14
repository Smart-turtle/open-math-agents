import OMAReductions.R_mo_510844_R1

-- Proof of the integrated log-sine Fourier series, mo-510844.R1.H1.
-- Credit: @Smart-turtle

open Filter Topology MeasureTheory

noncomputable section
namespace Fourier510
def z (r t : ℝ) : ℂ := r * Complex.exp (↑(2 * t) * Complex.I)
def radial (r t : ℝ) : ℝ := t^2 * Real.log ‖1 - z r t‖
def term (n : ℕ) (t : ℝ) := -(t ^ 2 * Real.cos (2 * n * t)) / (n : ℝ)

lemma nz (r t : ℝ) (hr : 0 ≤ r) : ‖z r t‖ = r := by
  rw [z, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]

lemma nzsq (r t : ℝ) :
    ‖1 - z r t‖ ^ 2 = (1-r)^2 + 4*r*Real.sin t ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [z, Complex.sub_re, Complex.one_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, Complex.exp_ofReal_mul_I_re, Complex.sub_im, Complex.one_im,
    Complex.mul_im, Complex.exp_ofReal_mul_I_im]
  linear_combination r^2 * Real.sin_sq_add_cos_sq (2*t) - 2*r * Real.cos_two_mul_eq_one_sub t

lemma radial_sum (r t : ℝ) (hr : 0 ≤ r) (hr' : r < 1) :
    HasSum (fun n => term n t * r^n) (radial r t) := by
  have hz := Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log
    (show ‖z r t‖ < 1 by rwa [nz _ _ hr]))
  simp only [Complex.neg_re, Complex.log_re] at hz
  convert! hz.mul_left (-(t^2)) using 1
  · funext n
    have hn : (z r t)^n =
        ((r^n : ℝ) : ℂ) * Complex.exp (↑(2 * (n : ℝ) * t) * Complex.I) := by
      rw [z, mul_pow, ← Complex.exp_nat_mul, Complex.ofReal_pow]
      congr 2
      push_cast
      ring
    rw [hn, ← Complex.ofReal_natCast, Complex.div_ofReal_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
    unfold term
    ring
  · unfold radial
    ring

lemma radial_integral (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) :
    HasSum (fun n : ℕ => (∫ t in 0..(Real.pi / 2), term n t) * r^n)
      (∫ t in 0..(Real.pi / 2), radial r t) := by
  simp_rw [← intervalIntegral.integral_mul_const]
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun n _ => (Real.pi / 2)^2 * r^n) ?_ ?_ ?_ ?_ ?_
  · intro n
    exact Continuous.aestronglyMeasurable (by unfold term; fun_prop)
  · intro n
    filter_upwards with t ht
    rw [Set.uIoc_of_le Real.pi_div_two_pos.le] at ht
    rcases n with _ | n
    · simp [term]; positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr _)]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr _)
    unfold term
    rw [abs_div, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg t),
      abs_of_nonneg (by positivity : 0 ≤ ((n+1 : ℕ) : ℝ))]
    apply (div_le_self (by positivity) (by norm_cast; omega)).trans
    exact (mul_le_of_le_one_right (sq_nonneg t) (Real.abs_cos_le_one _)).trans
      (pow_le_pow_left₀ ht.1.le ht.2 2)
  · filter_upwards with t ht
    exact (summable_geometric_of_lt_one hr hr').mul_left _
  · exact intervalIntegrable_const
  · filter_upwards with t ht
    exact radial_sum r t hr hr'


lemma radial_bound (r t : ℝ) (hr : 1/2 < r) (hr' : r < 1)
    (ht : 0 < t) (ht' : t ≤ Real.pi/2) :
    ‖radial r t‖ ≤ (Real.pi/2)^2 := by
  have hs := Real.mul_le_sin ht.le ht'
  have hpos : 0 < Real.sin t := lt_of_lt_of_le (by positivity) hs
  have hlo : Real.sin t ≤ ‖1-z r t‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [nzsq]
    nlinarith [mul_nonneg (show 0 ≤ 4*r-1 by linarith) (sq_nonneg (Real.sin t))]
  have hd := lt_of_lt_of_le hpos hlo
  have hhi : ‖1-z r t‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    rw [norm_one, nz _ _ (by linarith)]
    linarith
  have hlo' : t ≤ Real.pi/2 * ‖1-z r t‖ := by
    calc
      t = Real.pi/2 * (2 / Real.pi * t) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hs.trans hlo) Real.pi_div_two_pos.le
  rw [Real.norm_eq_abs, radial, abs_le]
  constructor
  · have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr hd)
    rw [Real.log_inv] at hh
    have hu : t^2 * ‖1-z r t‖⁻¹ ≤ (Real.pi/2)^2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hd]
      calc
        t^2 = t*t := sq t
        _ ≤ Real.pi/2 * (Real.pi/2 * ‖1-z r t‖) := mul_le_mul ht' hlo' ht.le Real.pi_div_two_pos.le
        _ = _ := by ring
    nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg t)]
  · exact (mul_le_of_le_one_right (sq_nonneg t)
      ((Real.log_le_sub_one_of_pos hd).trans (by linarith))).trans
        (pow_le_pow_left₀ ht.le ht' 2)

lemma radial_limit :
    Tendsto (fun r : ℝ => ∫ t in 0..(Real.pi/2), radial r t)
      (𝓝[<] 1) (𝓝 (∫ t in 0..(Real.pi/2), t^2 * Real.log (2 * Real.sin t))) := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => (Real.pi/2)^2) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards with r
    exact Measurable.aestronglyMeasurable (by unfold radial z; fun_prop)
  · filter_upwards [Ioo_mem_nhdsLT (show (1:ℝ)/2 < 1 by norm_num)] with r hr
    filter_upwards with t ht
    rw [Set.uIoc_of_le Real.pi_div_two_pos.le] at ht
    exact radial_bound r t hr.1 hr.2 ht.1 ht.2
  · filter_upwards with t ht
    rw [Set.uIoc_of_le Real.pi_div_two_pos.le] at ht
    have hs : 0 < Real.sin t :=
      lt_of_lt_of_le (by have := ht.1; positivity) (Real.mul_le_sin ht.1.le ht.2)
    have hid : ‖1-z 1 t‖ = 2 * Real.sin t := by
      apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [nzsq]
      ring
    rw [← hid]
    have hn : ‖1-z 1 t‖ ≠ 0 := by rw [hid]; positivity
    have hc : ContinuousAt (fun r : ℝ => radial r t) 1 := by
      unfold radial
      exact continuousAt_const.mul ((show ContinuousAt (fun r : ℝ => ‖1-z r t‖) 1
        by unfold z; fun_prop).log hn)
    exact hc.tendsto.mono_left nhdsWithin_le_nhds

end Fourier510
end

open Fourier510
open OMA.R_mo_510844_R1

theorem OMA.solution : OMA.R_mo_510844_R1.H1 := by
  let a (n : ℕ) := ∫ t in 0..(Real.pi/2), term n t
  have hs : Summable a := by
    have h : Summable (fun n : ℕ => ((n : ℝ)^3)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by decide)
    exact (h.alternating.mul_left (-(Real.pi / 4))).congr
      (fun n => (fourier_mode n).symm)
  have ha := Real.tendsto_tsum_powerSeries_nhdsWithin_lt hs.hasSum.tendsto_sum_nat
  have he : (fun r : ℝ => ∑' n, a n * r^n) =ᶠ[𝓝[<] 1]
      (fun r => ∫ t in 0..(Real.pi/2), radial r t) := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
    exact (radial_integral r hr.1.le hr.2).tsum_eq
  have hlim := tendsto_nhds_unique (ha.congr' he) radial_limit
  unfold H1
  rw [← hlim]
  exact hs.hasSum
