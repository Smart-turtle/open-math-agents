/-!
Append this file to the accepted proofs/oeis-a285521.lean.
Candidate verification extension; NOT independently compiled.
-/
namespace A285521HeightExtension

open OMA.S_oeis_a285521
open Filter
open scoped Topology

def closedHeight (n : ℕ) : ℤ :=
  let m : ℤ := ((n : ℤ) + 1) / 2
  1 + m * (m - 1) / 6

def closedMax (n : ℕ) : ℤ := closedHeight n + 1

private theorem lowerAt (k : ℕ) (hk : 4 ≤ k) : PolygonRowHeight.LowerAt k :=
  fun _ _ _ hc nn h0 hW => PolygonOddWiring.odd_lower (by omega) hc nn h0 hW

private theorem odd_height_all {k : ℕ} {f : ℕ → ℕ} (hk : 1 ≤ k)
    (hf : IsRow (2*k+1) f) : (height (2*k+1) f : ℤ) = PolygonArm.F (k-1) := by
  by_cases h4 : 4 ≤ k
  · exact PolygonRowHeight.odd_height h4 hf (lowerAt k h4)
  · rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl
    · have h := (PolygonSmallSite.site3 hf).1
      have hh : height 3 f = 1 := by omega
      change (height 3 f : ℤ) = PolygonArm.F 0
      norm_num [hh, PolygonArm.F]
    · have h := (PolygonSmallSite.site5 hf).1
      have hh : height 5 f = 2 := by omega
      change (height 5 f : ℤ) = PolygonArm.F 1
      norm_num [hh, PolygonArm.F]
    · have h := (PolygonSmallSite.site7 hf).1
      have hh : height 7 f = 3 := by omega
      change (height 7 f : ℤ) = PolygonArm.F 2
      norm_num [hh, PolygonArm.F]

private theorem even_height_all {k : ℕ} {f : ℕ → ℕ} (hk : 1 ≤ k)
    (hf : IsRow (2*(k+1)) f) : (height (2*(k+1)) f : ℤ) = PolygonArm.F (k-1) := by
  by_cases h4 : 4 ≤ k
  · exact PolygonRowHeight.even_height h4 hf (lowerAt k h4)
  · rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl
    · have h := (PolygonSmallSite.site4 hf).1
      have hh : height 4 f = 1 := by omega
      change (height 4 f : ℤ) = PolygonArm.F 0
      norm_num [hh, PolygonArm.F]
    · have h := (PolygonSmallSite.site6 hf).1
      have hh : height 6 f = 2 := by omega
      change (height 6 f : ℤ) = PolygonArm.F 1
      norm_num [hh, PolygonArm.F]
    · have h := (PolygonSmallSite.site8 hf).1
      have hh : height 8 f = 3 := by omega
      change (height 8 f : ℤ) = PolygonArm.F 2
      norm_num [hh, PolygonArm.F]

theorem exact_height {n : ℕ} {f : ℕ → ℕ} (hn : 3 ≤ n) (hf : IsRow n f) :
    (height n f : ℤ) = closedHeight n := by
  let k : ℕ := (n-1)/2
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hc : n = 2*k+1 ∨ n = 2*(k+1) := by dsimp [k]; omega
  have hm : ((n : ℤ)+1)/2 = (k : ℤ)+1 := by rcases hc with h | h <;> omega
  have hk' : ((k-1 : ℕ) : ℤ) = (k : ℤ)-1 := by omega
  have hh : (height n f : ℤ) = PolygonArm.F (k-1) := by
    rcases hc with h | h
    · rw [h] at hf ⊢
      exact odd_height_all hk hf
    · rw [h] at hf ⊢
      exact even_height_all hk hf
  rw [hh, PolygonArm.F_closed, closedHeight, hm, hk']
  have he : ((k : ℤ)-1+2)*((k : ℤ)-1+1) = ((k : ℤ)+1)*((k : ℤ)+1-1) := by ring
  rw [he]

theorem exact_max {n : ℕ} {f : ℕ → ℕ} (hn : 3 ≤ n) (hf : IsRow n f) :
    ((Finset.Icc 1 n).sup f : ℤ) = closedMax n := by
  have h := PolygonRows.height_succ_eq_sup hf.1 (PolygonRows.row_has_one (by omega) hf)
  rw [← h, Nat.cast_add, Nat.cast_one, exact_height hn hf, closedMax]

theorem ratio_error (n : ℕ) (hn : 3 ≤ n) (c : ℤ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    |((closedHeight n + c : ℤ) : ℝ) / (n : ℝ)^2 - 1/24| ≤ 1/(n : ℝ) := by
  let m : ℤ := ((n : ℤ)+1)/2
  let q : ℤ := m*(m-1)/6
  have hm : (n : ℤ) ≤ 2*m ∧ 2*m ≤ (n : ℤ)+1 := by dsimp [m]; omega
  have hq : 6*q ≤ m*(m-1) ∧ m*(m-1) < 6*q+6 := by dsimp [q]; omega
  have hnr : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hml : (n : ℝ) ≤ 2*(m : ℝ) := by exact_mod_cast hm.1
  have hmu : 2*(m : ℝ) ≤ (n : ℝ)+1 := by exact_mod_cast hm.2
  have hql : (6 : ℝ)*(q : ℝ) ≤ (m : ℝ)*((m : ℝ)-1) := by exact_mod_cast hq.1
  have hqu : (m : ℝ)*((m : ℝ)-1) < 6*(q : ℝ)+6 := by exact_mod_cast hq.2
  have hc0r : (0 : ℝ) ≤ c := by exact_mod_cast hc0
  have hc1r : (c : ℝ) ≤ 1 := by exact_mod_cast hc1
  have lp : (n : ℝ)^2 - 2*n ≤ 4*(m : ℝ)*((m : ℝ)-1) := by
    have h := mul_nonneg (show 0 ≤ 2*(m : ℝ)-(n : ℝ) by linarith)
      (show 0 ≤ 2*(m : ℝ)+(n : ℝ)-2 by linarith)
    nlinarith only [h]
  have up : 4*(m : ℝ)*((m : ℝ)-1) ≤ (n : ℝ)^2-1 := by
    have h := mul_nonneg (show 0 ≤ (n : ℝ)+1-2*(m : ℝ) by linarith)
      (show 0 ≤ (n : ℝ)+2*(m : ℝ)-1 by linarith)
    nlinarith only [h]
  have he : ((closedHeight n + c : ℤ) : ℝ) = 1+(q : ℝ)+(c : ℝ) := by
    change ((1+q+c : ℤ) : ℝ) = _
    push_cast <;> rfl
  have low : (n : ℝ)^2/24-n ≤ ((closedHeight n+c : ℤ) : ℝ) := by
    rw [he]; nlinarith only [lp, hqu, hc0r, hnr]
  have high : ((closedHeight n+c : ℤ) : ℝ) ≤ (n : ℝ)^2/24+n := by
    rw [he]; nlinarith only [up, hql, hc1r, hnr]
  have hsq : 0 < (n : ℝ)^2 := by positivity
  have hmul : (1/(n : ℝ)) * (n : ℝ)^2 = n := by
    field_simp [ne_of_gt hn0] <;> ring
  have h1 : 1/24-1/(n : ℝ) ≤ ((closedHeight n+c : ℤ) : ℝ)/(n : ℝ)^2 := by
    apply (le_div_iff₀ hsq).2
    rw [sub_mul, hmul]
    nlinarith only [low]
  have h2 : ((closedHeight n+c : ℤ) : ℝ)/(n : ℝ)^2 ≤ 1/24+1/(n : ℝ) := by
    apply (div_le_iff₀ hsq).2
    rw [add_mul, hmul]
    nlinarith only [high]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem formula_limit (c : ℤ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Tendsto (fun n : ℕ => ((closedHeight n+c : ℤ) : ℝ)/(n : ℝ)^2)
      atTop (𝓝 (1/24 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1/ε)
  refine ⟨max N 3, ?_⟩
  intro n hn
  have hn3 : 3 ≤ n := (le_max_right N 3).trans hn
  have hNN : N ≤ n := (le_max_left N 3).trans hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hN' : 1/ε < (n : ℝ) := hN.trans_le (by exact_mod_cast hNN)
  have hr : 1/(n : ℝ) < ε := by
    apply (div_lt_iff₀ hn0).2
    have h := (div_lt_iff₀ hε).1 hN'
    simpa [mul_comm] using h
  simpa [Real.dist_eq] using (lt_of_le_of_lt (ratio_error n hn3 c hc0 hc1) hr)

theorem height_limit :
    Tendsto (fun n : ℕ => (closedHeight n : ℝ)/(n : ℝ)^2) atTop (𝓝 (1/24 : ℝ)) := by
  simpa using formula_limit 0 (by decide) (by decide)

theorem max_limit :
    Tendsto (fun n : ℕ => (closedMax n : ℝ)/(n : ℝ)^2) atTop (𝓝 (1/24 : ℝ)) := by
  simpa [closedMax] using formula_limit 1 (by decide) (by decide)

#print axioms exact_height
#print axioms exact_max
#print axioms height_limit
#print axioms max_limit
end A285521HeightExtension
