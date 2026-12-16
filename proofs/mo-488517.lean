import OMAStatements.S_mo_488517
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_488517

private theorem expandW {r : ℝ} (hr : 0 < r) (n w : V) (hn : dp n n = 1) :
    w = (1/r) • cp (-(r • cp w n)) n + dp w n • n := by
  unfold dp at hn
  ext <;> simp [cp, dp] <;> field_simp
  · linear_combination -w.1 * hn
  · linear_combination -w.2.1 * hn
  · linear_combination -w.2.2 * hn

private theorem converse {r : ℝ} (hr : 0 < r) (n u : V) (b : ℝ)
    (hn : dp n n = 1) (hu : dp u n = 0) :
    NoSlip r n u ((1/r) • cp u n + b • n) := by
  unfold dp at hn hu
  unfold NoSlip
  ext <;> simp [cp] <;> field_simp
  · linear_combination n.1 * hu - u.1 * hn
  · linear_combination n.2.1 * hu - u.2.1 * hn
  · linear_combination n.2.2 * hu - u.2.2 * hn

private theorem contact (r : ℝ) (n w d : V) (hn : dp n n = 1) (hd : dp n d = 0) :
    let v := -(r • cp w n) + r • d
    dp w v = dp n (cp d v) := by
  have e : dp w (-(r • cp w n) + r • d) =
      dp n (cp d (-(r • cp w n) + r • d)) +
      r * (dp w d * (1 - dp n n) + dp w n * dp n d) := by
    simp [dp, cp]
    ring
  simpa [hd, hn] using e

private theorem frame (r : ℝ) (n u w d v : V) (hr : 0 < r) (hn : dp n n = 1)
    (hd : dp n d = 0) (hv : v = u + r • d) :
    (NoSlip r n u w ↔ dp u n = 0 ∧ w = (1/r) • cp u n + dp w n • n) ∧
    (NoSlip r n u w → dp w u = 0 ∧ dp w v = dp n (cp d v) ∧
      (dp w n = 0 ↔ w = (1/r) • cp u n)) := by
  have f (h : NoSlip r n u w) : u = -(r • cp w n) := eq_neg_of_add_eq_zero_left h
  constructor
  · constructor
    · intro h
      rw [f h]
      refine ⟨?_, expandW hr n w hn⟩
      simp [cp, dp]
      ring
    · rintro ⟨hu, hw⟩
      exact hw.symm ▸ converse hr n u (dp w n) hn hu
  · intro h
    rw [hv, f h]
    refine ⟨?_, contact r n w d hn hd, ?_⟩
    · simp [cp, dp]
      ring
    · constructor
      · intro hs
        simpa [hs] using expandW hr n w hn
      · intro hw
        have h0 (x : V) : dp ((1/r) • cp x n) n = 0 := by
          simp [dp, cp]
          ring
        exact (congrArg (fun x => dp x n) hw).trans (h0 _)

private theorem motion (r m I : ℝ) (n d w a b : V)
    (hI : 0 < I) (hn : dp n n = 1) (hd : dp n d = 0)
    (ha : a = (-r) • (cp b n + cp w d))
    (he : I • b = (m*r) • cp n a) :
    (I + m*r^2) • b = (m*r^2 * dp w n) • d := by
  have hb : dp b n = 0 := by
    have eq : I * dp b n = 0 := by
      calc
        _ = dp (I • b) n := by simp [dp]; ring
        _ = 0 := by rw [he]; simp [dp, cp]; ring
    exact (mul_eq_zero.mp eq).resolve_left hI.ne'
  have tr : cp n a = (-r) • (dp n n • b - dp b n • n + dp n d • w - dp w n • d) := by
    rw [ha]
    ext <;> simp [dp, cp] <;> ring
  rw [hn, hd, hb, one_smul, zero_smul, zero_smul, sub_zero, add_zero] at tr
  rw [add_smul, he, tr]
  ext <;> simp <;> ring

open Real

private theorem wave :
    ∃ z y : ℝ → ℝ, z 0 ≠ 0 ∧ y 0 ≠ 0 ∧ ∀ t : ℝ,
      HasDerivAt z (y t) t ∧ HasDerivAt y (-(2/7) * z t) t ∧ z t ^ 2 ≤ 4 := by
  let k := Real.sqrt (2/7)
  have hk : k ^ 2 = 2 / 7 := Real.sq_sqrt (by norm_num)
  have hp : 0 < k := by unfold k; positivity
  refine ⟨fun t => cos (k*t) + sin (k*t), fun t => k * (cos (k*t) - sin (k*t)),
    by simp, by simpa using hp.ne', fun t => ?_⟩
  have h := (hasDerivAt_id' t).const_mul k
  refine ⟨?_, ?_, ?_⟩
  · convert h.cos.add h.sin using 1
    <;> first | rfl | ring
  · convert (h.cos.sub h.sin).const_mul k using 1
    <;> first | rfl | linear_combination (cos (k*t) + sin (k*t)) * hk
  · nlinarith [sin_sq_add_cos_sq (k*t), sq_nonneg (sin (k*t) - cos (k*t))]

set_option maxHeartbeats 1000000 in
private theorem orbit : ∃ C Q N U Vq W : ℝ → V, FreeRoll C Q N U Vq W := by
  obtain ⟨z,y,hz,hy,h⟩ := wave
  refine ⟨fun t => (10*cos t,10*sin t,z t), fun t => (11*cos t,11*sin t,z t),
    fun t => (cos t,sin t,0), fun t => (10*(-sin t),10*cos t,y t),
    fun t => (11*(-sin t),11*cos t,y t),
    fun t => (z t*cos t-y t*sin t,z t*sin t+y t*cos t,-10),
    fun t => (10*(-cos t),10*(-sin t),-(2/7)*z t),
    fun t => (11*(-cos t),11*(-sin t),-(2/7)*z t),
    fun t => (-(5/7)*z t*sin t,(5/7)*z t*cos t,0),
    fun t => (10*(-cos t),10*(-sin t),-(2/7)*z t), fun t => ?_⟩
  obtain ⟨dz,dy,bound⟩ := h t
  have c := Real.hasDerivAt_cos t
  have s := Real.hasDerivAt_sin t
  have unit := sin_sq_add_cos_sq t
  refine ⟨(c.const_mul 10).prodMk ((s.const_mul 10).prodMk dz),
    (s.neg.const_mul 10).prodMk ((c.const_mul 10).prodMk dy),
    (c.const_mul 11).prodMk ((s.const_mul 11).prodMk dz),
    (s.neg.const_mul 11).prodMk ((c.const_mul 11).prodMk dy),
    ?_, ?_, rfl, rfl, rfl, bound, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · have dw := ((dz.mul c).sub (dy.mul s)).prodMk
      (((dz.mul s).add (dy.mul c)).prodMk (hasDerivAt_const t (-10 : ℝ)))
    convert dw using 1
    <;> ext <;> simp <;> ring
  · simp [dp]
    nlinarith
  · ext <;> simp <;> ring
  · unfold NoSlip
    ext <;> simp [cp]
    linear_combination -y t * unit
  · ext <;> simp [cp] <;> ring
  · simp [dp]
    nlinarith
  · intro he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg (fun x : V => x.2.1) he
    simp at h₁ h₂
    simp [h₁, h₂] at unit
  · rintro rfl
    norm_num [dp, cp, hz, hy]
    intro he
    exact hy (by linarith)

theorem OMA.solution : type_of% @OMA.S_mo_488517.main := by
  exact ⟨frame, fun r m I n d w a b _ _ => motion r m I n d w a b, orbit⟩
