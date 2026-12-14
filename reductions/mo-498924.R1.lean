import OMAStatements.S_mo_498924

-- Reduction mo-498924.R1 of Diophantine approximation with powers
-- Credit: @Smart-turtle

namespace OMA.R_mo_498924_R1

open UniqueFactorizationMonoid

private theorem radical_bound (x : ℤ) (hx : x ≠ 0) :
    ((radical x.natAbs : ℕ) : ℝ) ≤ |(x : ℝ)| := by
  have hd : radical x.natAbs ≤ x.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hx) radical_dvd_self
  have he : (x.natAbs : ℝ) = |(x : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [← he]
  exact_mod_cast hd

private theorem numerator_bound (α x y : ℝ) (m n : ℕ)
    (hm : 2 ≤ m) (hy : 0 < y) (ht : |α - x ^ m / y ^ n| < 1) :
    |x| ≤ (|α| + 1) * y ^ ((n : ℝ) / m) := by
  have hm0 : m ≠ 0 := by omega
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
  have h : |x ^ m / y ^ n| ≤ |α| + 1 := by
    calc
      _ = |α - (α - x ^ m / y ^ n)| := by rw [sub_sub_cancel]
      _ ≤ |α| + |α - x ^ m / y ^ n| := abs_sub _ _
      _ ≤ _ := by gcongr
  rw [abs_div, abs_pow, abs_of_pos (pow_pos hy n)] at h
  have hc : |α| + 1 ≤ (|α| + 1) ^ m := by
    simpa using pow_le_pow_right₀ (show 1 ≤ |α| + 1 by simp) (show 1 ≤ m by omega)
  apply le_of_pow_le_pow_left₀ hm0 (by positivity)
  rw [mul_pow, ← Real.rpow_natCast (y ^ ((n : ℝ) / m)),
    ← Real.rpow_mul hy.le, div_mul_cancel₀ _ hmR, Real.rpow_natCast]
  exact ((div_le_iff₀ (pow_pos hy n)).mp h).trans
    (mul_le_mul_of_nonneg_right hc (pow_pos hy n).le)

private lemma reduce_pair (A B : ℤ) (ha : A ≠ 0) (hb : 0 < B) :
    ∃ a b : ℤ, a ≠ 0 ∧ 0 < b ∧ Nat.Coprime a.natAbs b.natAbs ∧
      (a : ℝ) / b = (A : ℝ) / B ∧ a.natAbs ∣ A.natAbs ∧
      b.natAbs ∣ B.natAbs ∧ b ≤ B := by
  let q := Rat.divInt A B
  have hn : q.num ∣ A := Rat.num_dvd A hb.ne'
  have hd : (q.den : ℤ) ∣ B := Rat.den_dvd A B
  have hp : 0 < (q.den : ℤ) := Int.natCast_pos.mpr q.den_pos
  refine ⟨q.num, q.den, ?_, hp, ?_, ?_, Int.natAbs_dvd_natAbs.mpr hn,
    Int.natAbs_dvd_natAbs.mpr hd, ?_⟩
  · intro e
    rw [e, zero_dvd_iff] at hn
    exact ha hn
  · rw [Int.natAbs_natCast]
    exact q.reduced
  · rw [Int.cast_natCast, ← Rat.cast_def]
    exact Rat.cast_divInt_of_ne_zero A (Int.cast_ne_zero.mpr hb.ne')
  · have h := Nat.le_of_dvd (show 0 < B.natAbs by omega) (Int.natAbs_dvd_natAbs.mpr hd)
    omega

private lemma natRadCast_mono {x y : ℕ} (hd : x ∣ y) (hy : y ≠ 0) :
    ((radical x : ℕ) : ℝ) ≤ ((radical y : ℕ) : ℝ) := by
  have h : radical x ≤ radical y :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero radical_ne_zero) (radical_dvd_radical hd hy)
  exact_mod_cast h

/-- A fixed-form radical estimate restricted to fractions in lowest terms.
The degree factor is absorbed by evaluating the minimal polynomial in the affine chart. -/
def H1 : Prop :=
  ∀ α : ℝ, IsIntegral ℤ α → 2 ≤ (minpoly ℚ α).natDegree →
    ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧
      ∀ A B : ℤ, A ≠ 0 → 0 < B → Nat.Coprime A.natAbs B.natAbs →
        |α - (A : ℝ) / (B : ℝ)| < 1 →
        c ≤ |((minpoly ℚ α).map (algebraMap ℚ ℝ)).eval ((A : ℝ) / (B : ℝ))| *
          ((radical A.natAbs : ℕ) : ℝ) * ((radical B.natAbs : ℕ) : ℝ) * (B : ℝ) ^ δ

/-- A root gives a uniform linear upper bound on a unit neighbourhood. -/
def H2 : Prop :=
  ∀ (P : Polynomial ℝ) (α : ℝ), P.eval α = 0 →
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |α - t| < 1 → |P.eval t| ≤ C * |α - t|

/-- Passing to lowest terms leaves the evaluation unchanged and can only
    decrease the radical factors and the positive denominator penalty. -/
lemma lift_bound (h : H1) :
    ∀ α : ℝ, IsIntegral ℤ α → 2 ≤ (minpoly ℚ α).natDegree →
      ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧
        ∀ A B : ℤ, A ≠ 0 → 0 < B → |α - (A : ℝ) / (B : ℝ)| < 1 →
          c ≤ |((minpoly ℚ α).map (algebraMap ℚ ℝ)).eval ((A : ℝ) / (B : ℝ))| *
            ((radical A.natAbs : ℕ) : ℝ) * ((radical B.natAbs : ℕ) : ℝ) * (B : ℝ) ^ δ := by
  intro α hi hd δ hδ
  obtain ⟨c, hc, hmin⟩ := h α hi hd δ hδ
  refine ⟨c, hc, ?_⟩
  intro A B ha hb hnear
  obtain ⟨a, b, ha', hb', cop, heq, da, db, hle⟩ := reduce_pair A B ha hb
  have low := hmin a b ha' hb' cop (by rw [heq]; exact hnear)
  rw [heq] at low
  have hA := natRadCast_mono da (Int.natAbs_pos.mpr ha).ne'
  have hB := natRadCast_mono db (Int.natAbs_pos.mpr hb.ne').ne'
  have hpow : (b : ℝ) ^ δ ≤ (B : ℝ) ^ δ :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hle) hδ.le
  apply low.trans
  exact mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_left hA (abs_nonneg _)) hB
      (by positivity) (by positivity)) hpow (by positivity) (by positivity)

theorem main : H1 → H2 → type_of% @OMA.S_mo_498924.main := by
  intro hform hroot m n hm hn _
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hm0 : 0 < (m : ℝ) := by linarith
  have heta : 1 + (n : ℝ) / m < 2 * (n : ℝ) := by
    have h : (n : ℝ) / m ≤ n := (div_le_self hn0.le (by linarith))
    linarith
  refine ⟨1 + (n : ℝ) / m, heta, ?_⟩
  intro α hi hd ε hε
  have ha : α ≠ 0 := by
    intro h
    rw [h, minpoly.zero, Polynomial.natDegree_X] at hd
    omega
  let P := (minpoly ℚ α).map (algebraMap ℚ ℝ)
  have hz : P.eval α = 0 := by
    unfold P
    rw [← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def]
    exact minpoly.aeval ℚ α
  obtain ⟨C, hC, hL⟩ := hroot P α hz
  obtain ⟨c, hc, hD⟩ := lift_bound hform α hi hd (ε / n) (by positivity)
  let K := C * (|α| + 1)
  have hK : 0 < K := by unfold K; positivity
  let u := min (min 1 |α|) (c / K)
  have hu : 0 < u := lt_min (lt_min zero_lt_one (abs_pos.mpr ha)) (by positivity)
  refine ⟨u, hu, ?_⟩
  intro x y hy
  have hyR : (1 : ℝ) ≤ y := by exact_mod_cast (show (1 : ℤ) ≤ y by omega)
  have hy0 : (0 : ℝ) < y := by linarith
  have hu1 : u ≤ min 1 |α| := min_le_left _ _
  have hu2 : u ≤ c / K := min_le_right _ _
  have hu3 : u / Real.rpow (y : ℝ) (1 + (n : ℝ) / m + ε) ≤ u :=
    div_le_self hu.le (Real.one_le_rpow hyR (by positivity))
  by_cases hx : x = 0
  · rw [hx, Int.cast_zero, zero_pow (by omega : m ≠ 0), zero_div, sub_zero]
    exact hu3.trans (hu1.trans (min_le_right _ _))
  let t : ℝ := (x : ℝ) ^ m / (y : ℝ) ^ n
  by_cases ht : |α - t| < 1
  · have h₀ := hD (x ^ m) (y ^ n) (pow_ne_zero _ hx) (pow_pos hy n)
        (by simpa only [Int.cast_pow] using ht)
    rw [Int.natAbs_pow, Int.natAbs_pow, radical_pow _ (by omega : m ≠ 0),
      radical_pow _ (by omega : n ≠ 0), Int.cast_pow, Int.cast_pow] at h₀
    have he : ((y : ℝ) ^ n) ^ (ε / (n : ℝ)) = (y : ℝ) ^ ε := by
      rw [← Real.rpow_natCast (y : ℝ) n, ← Real.rpow_mul hy0.le,
        mul_div_cancel₀ _ hn0.ne']
    rw [he] at h₀
    have hb := (radical_bound x hx).trans (numerator_bound α x y m n hm hy0 ht)
    have hb' := radical_bound y hy.ne'
    rw [abs_of_pos hy0] at hb'
    have hLc := hL t ht
    have hfinal : c ≤ |α - t| * ((y : ℝ) ^ (1 + (n : ℝ) / m + ε)) * K := by
      calc
        c ≤ |P.eval t| * ((radical x.natAbs : ℕ) : ℝ) * ((radical y.natAbs : ℕ) : ℝ) *
              (y : ℝ) ^ ε := h₀
        _ ≤ C * |α - t| * ((|α| + 1) * (y : ℝ) ^ ((n : ℝ) / m)) * y *
              (y : ℝ) ^ ε := by gcongr
        _ = _ := by
          rw [Real.rpow_add hy0, Real.rpow_add hy0, Real.rpow_one]
          unfold K
          ring
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hy0 (1 + (n : ℝ) / m + ε))).mpr
      (hu2.trans ((div_le_iff₀ hK).mpr hfinal))
  · exact hu3.trans ((hu1.trans (min_le_left _ _)).trans (le_of_not_gt ht))

end OMA.R_mo_498924_R1
