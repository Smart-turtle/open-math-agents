import OMAStatements.S_mo_331690

open OMA.S_mo_331690 MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
variable {n m : ℕ} {L : Jet n m → ℝ} {ψ φ : Base n → Fiber m}

private theorem smoothJet (h : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (jet ψ) := by
  have d : ContDiff ℝ ∞ (fderiv ℝ ψ) := h.fderiv_right (by simp)
  exact contDiff_id.prodMk (h.prodMk (contDiff_pi.mpr fun i => d.clm_apply contDiff_const))

private theorem smoothD (hl : ContDiff ℝ ∞ L) (h : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ L (jet ψ x)) :=
  (hl.fderiv_right (m := ∞) (by simp)).comp (smoothJet h)

private theorem smoothP (hl : ContDiff ℝ ∞ L) (h : ContDiff ℝ ∞ ψ) (i : Fin n) :
    ContDiff ℝ ∞ (momentum L ψ i) :=
  (smoothD hl h).clm_comp contDiff_const

private theorem smoothA (hl : ContDiff ℝ ∞ L) (h : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (partialField L ψ) :=
  (smoothD hl h).clm_comp contDiff_const

private theorem smoothDiv (hl : ContDiff ℝ ∞ L) (h : ContDiff ℝ ∞ ψ) (i : Fin n) :
    Continuous (fun x => fderiv ℝ (momentum L ψ i) x (axis i)) :=
  ((smoothP hl h i).continuous_fderiv (by simp)).clm_apply continuous_const

private theorem contE (hl : ContDiff ℝ ∞ L) (h : ContDiff ℝ ∞ ψ) :
    Continuous (euler L ψ) :=
  (smoothA hl h).continuous.sub (continuous_finsetSum _ fun i _ => smoothDiv hl h i)

private theorem pairInt {w : Base n → Fiber m →L[ℝ] ℝ}
    (hw : Continuous w) (hc : Continuous φ) (hs : HasCompactSupport φ) :
    Integrable (fun x => w x (φ x)) := by
  apply (hw.clm_apply hc).integrable_of_hasCompactSupport
  exact HasCompactSupport.intro hs.isCompact fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport hx]

private theorem detect {w : Base n → Fiber m →L[ℝ] ℝ} (hw : Continuous w)
    (h : ∀ φ, test φ → (∫ x, w x (φ x)) = 0) : ∀ x, w x = 0 := by
  intro x
  apply ContinuousLinearMap.ext
  intro v
  have c : Continuous (fun y => w y v) := hw.clm_apply continuous_const
  have a : (fun y => w y v) =ᵐ[volume] (fun _ => (0 : ℝ)) := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero c.locallyIntegrable
    intro g hg hs
    have hv : test (fun y => g y • v) :=
      ⟨hg.smul contDiff_const, HasCompactSupport.intro hs.isCompact fun y hy => by
        simp [image_eq_zero_of_notMem_tsupport hy]⟩
    simpa only [map_smul] using h _ hv
  exact congrFun (Measure.eq_of_ae_eq a c continuous_const) x

private theorem ibp (hl : ContDiff ℝ ∞ L) (h : ContDiff ℝ ∞ ψ) (t : test φ) :
    (∫ x, partialField L ψ x (φ x) +
      ∑ i, momentum L ψ i x (fderiv ℝ φ x (axis i))) =
    ∫ x, euler L ψ x (φ x) := by
  let P := momentum L ψ
  let B := fun (i : Fin n) x => P i x (fderiv ℝ φ x (axis i))
  let C := fun (i : Fin n) x => fderiv ℝ (P i) x (axis i) (φ x)
  have ia := pairInt (smoothA hl h).continuous t.1.continuous t.2
  have ib (i : Fin n) : Integrable (B i) :=
    pairInt (smoothP hl h i).continuous
      ((t.1.continuous_fderiv (by simp)).clm_apply continuous_const) (t.2.fderiv_apply ℝ (axis i))
  have ic (i : Fin n) : Integrable (C i) := pairInt (smoothDiv hl h i) t.1.continuous t.2
  have step (i : Fin n) : (∫ x, B i x) = -∫ x, C i x := by
    exact integral_bilinear_fderiv_right_eq_neg_left_of_integrable
      (B := ContinuousLinearMap.id ℝ (Fiber m →L[ℝ] ℝ)) (f := P i) (g := φ) (v := axis i)
      (ic i) (ib i) (pairInt (smoothP hl h i).continuous t.1.continuous t.2)
      (fun x _ => (smoothP hl h i).differentiable (by simp) x)
      (fun x _ => t.1.differentiable (by simp) x)
  simp only [euler, sub_apply, sum_apply]
  change (∫ x, partialField L ψ x (φ x) + ∑ i, B i x) =
    ∫ x, partialField L ψ x (φ x) - ∑ i, C i x
  rw [integral_add ia (integrable_finsetSum _ (fun i _ => ib i)),
      integral_sub ia (integrable_finsetSum _ (fun i _ => ic i)),
      integral_finsetSum _ (fun i _ => ib i), integral_finsetSum _ (fun i _ => ic i)]
  simp only [step, Finset.sum_neg_distrib, sub_eq_add_neg]

private theorem vary (hl : ContDiff ℝ ∞ L) {u d : Base n → Jet n m}
    (hu : Continuous u) (hd : Continuous d) (hc : HasCompactSupport d) :
    HasDerivAt (fun t : ℝ => ∫ x, L (u x + t • d x) - L (u x))
      (∫ x, fderiv ℝ L (u x) (d x)) 0 := by
  let F := fun (t : ℝ) (x : Base n) => L (u x + t • d x) - L (u x)
  let G := fun (t : ℝ) (x : Base n) => fderiv ℝ L (u x + t • d x) (d x)
  have cl := hl.continuous
  have cd := hl.continuous_fderiv (by simp)
  have cg : Continuous (fun z : ℝ × Base n => G z.1 z.2) :=
    (cd.comp ((hu.comp continuous_snd).add
      (continuous_fst.smul (hd.comp continuous_snd)))).clm_apply (hd.comp continuous_snd)
  have cs := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod hc.isCompact
  obtain ⟨C,hC⟩ := cs.exists_bound_of_continuousOn cg.continuousOn
  let b := (tsupport d).indicator (fun _ => C)
  have ib : Integrable b volume :=
    (integrableOn_const hc.isCompact.measure_lt_top.ne).integrable_indicator hc.isCompact.measurableSet
  have bound : ∀ᵐ x ∂volume, ∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖G t x‖ ≤ b x := by
    apply Eventually.of_forall
    intro x t ht
    by_cases hx : x ∈ tsupport d
    · simpa [b,hx] using hC (t,x) ⟨ht,hx⟩
    · simp [b,hx,G,image_eq_zero_of_notMem_tsupport hx]
  have diff : ∀ᵐ x ∂volume, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivAt (fun s => F s x) (G t x) t := by
    apply Eventually.of_forall
    intro x t _
    have hz : HasDerivAt (fun s : ℝ => u x + s • d x) (d x) t := by
      simpa using (((hasDerivAt_id' t).smul_const (d x)).const_add (u x))
    exact (((hl.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hz).sub_const (L (u x)))
  have hF (t : ℝ) : Continuous (F t) :=
    (cl.comp (hu.add ((show Continuous (fun _ : Base n => t) from continuous_const).smul hd))).sub (cl.comp hu)
  have hG : Continuous (G 0) := cg.comp (continuous_const.prodMk continuous_id)
  have hi : Integrable (F 0) volume := by simp [F]
  have res := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (x₀ := 0) (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
    (Eventually.of_forall fun t => (hF t).aestronglyMeasurable) hi hG.aestronglyMeasurable
    bound ib diff).2
  simpa [F,G] using res

private def tangentJet (φ : Base n → Fiber m) (x : Base n) : Jet n m :=
  (0, φ x, fun i => fderiv ℝ φ x (axis i))

private theorem decompose (φ : Base n → Fiber m) (x : Base n) :
    tangentJet φ x = slot (φ x) + ∑ i, gradientSlot i (fderiv ℝ φ x (axis i)) := by
  apply Prod.ext
  · simp [tangentJet,slot,gradientSlot,Prod.fst_sum]
  apply Prod.ext
  · simp [tangentJet,slot,gradientSlot,Prod.snd_sum,Prod.fst_sum]
  funext i
  simp [tangentJet,slot,gradientSlot,Prod.snd_sum,Finset.sum_apply,Pi.single_apply]

private theorem variation (hl : ContDiff ℝ ∞ L) (h : ContDiff ℝ ∞ ψ) (t : test φ) :
    HasDerivAt (action L ψ φ) (∫ x, euler L ψ x (φ x)) 0 := by
  have hc : Continuous (tangentJet φ) :=
    continuous_const.prodMk (smoothJet t.1).continuous.snd
  have hs : HasCompactSupport (tangentJet φ) := by
    apply HasCompactSupport.intro t.2.isCompact
    intro x hx
    simp [tangentJet,image_eq_zero_of_notMem_tsupport hx,fderiv_of_notMem_tsupport ℝ hx]
    rfl
  have eq (s : ℝ) (x : Base n) :
      jet (fun y => ψ y + s • φ y) x = jet ψ x + s • tangentJet φ x := by
    have hp := h.differentiable (by simp) x
    have hq := t.1.differentiable (by simp) x
    apply Prod.ext
    · simp [jet,tangentJet]
    apply Prod.ext
    · rfl
    funext i
    exact congrArg (fun f : Base n →L[ℝ] Fiber m => f (axis i))
      (hp.hasFDerivAt.add (hq.hasFDerivAt.const_smul s)).fderiv
  have idL (x : Base n) : fderiv ℝ L (jet ψ x) (tangentJet φ x) =
      partialField L ψ x (φ x) + ∑ i, momentum L ψ i x (fderiv ℝ φ x (axis i)) := by
    rw [decompose,map_add,map_sum]
    rfl
  have v := vary hl (smoothJet h).continuous hc hs
  simp only [idL] at v
  have act : action L ψ φ = fun s : ℝ =>
      ∫ x, L (jet ψ x + s • tangentJet φ x) - L (jet ψ x) := by
    funext s
    unfold action
    simp only [eq]
  rw [act,← ibp hl h t]
  exact v

theorem OMA.solution : type_of% @OMA.S_mo_331690.main := by
  intro n m L ψ hl h
  have c := contE hl h
  refine ⟨fun _ t => variation hl h t, ⟨?_,?_⟩,?_⟩
  · intro stat
    exact detect c fun φ t => (variation hl h t).unique (stat φ t)
  · intro e φ t
    simpa [e] using variation hl h t
  · intro w hw hw'
    have hz : ∀ x, (w x - euler L ψ x) = 0 := by
      apply detect (hw.sub c)
      intro φ t
      change (∫ x, w x (φ x) - euler L ψ x (φ x)) = 0
      rw [integral_sub (pairInt hw t.1.continuous t.2) (pairInt c t.1.continuous t.2)]
      exact sub_eq_zero.mpr ((hw' φ t).unique (variation hl h t))
    exact funext fun x => sub_eq_zero.mp (hz x)

end
