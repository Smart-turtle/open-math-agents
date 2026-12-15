import OMAReductions.R_mo_506044_R3
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Finset.BooleanAlgebra

/-!
# Transporting two-class moment ratios across complementary slices

Step mo-506044.R3.H2. Complementation preserves all moments if both
within-class weights are free. Normalize either nonzero one. In the
pure crossing case, shift every block score by a constant. If no
nonzero shift is as good, stationarity forces all positive scores to
agree, and a single crossing edge gives a ratio at least as large.
-/

open OMA.S_mo_506044
namespace SliceTransfer
noncomputable section
def tri {v : ℕ} (A : Finset (Fin v)) (a b c : ℝ) (e : Finset (Fin v)) : ℝ :=
  if e ⊆ A then a else if Disjoint e A then c else b
def score {v : ℕ} (w : Finset (Fin v) → ℝ) (s : Finset (Fin v)) : ℝ :=
  ∑ e ∈ s.powersetCard 2, w e
def M {ι : Type} (S : Finset ι) (p : ℕ) (x : ι → ℝ) : ℝ := ∑ i ∈ S, x i ^ p
end
end SliceTransfer

open OMA.S_mo_506044
namespace SliceTransfer

private lemma subCount {v : ℕ} (s A : Finset (Fin v)) (t : ℝ) :
    (∑ e ∈ s.powersetCard 2, if e ⊆ A then t else 0) =
      ((s ∩ A).card.choose 2 : ℝ) * t := by
  rw [← Finset.sum_filter]
  have hf : (s.powersetCard 2).filter (fun e => e ⊆ A) = (s ∩ A).powersetCard 2 := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_inter_iff]
    tauto
  rw [hf, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]

lemma tri_eval {v : ℕ} (s A : Finset (Fin v)) (a b c : ℝ) :
    (∑ e ∈ s.powersetCard 2, tri A a b c e) =
      (s.card.choose 2 : ℝ) * b + ((s ∩ A).card.choose 2 : ℝ) * (a-b) +
      ((s ∩ Aᶜ).card.choose 2 : ℝ) * (c-b) := by
  classical
  rw [← subCount, ← subCount, ← Finset.card_powersetCard, ← nsmul_eq_mul,
    ← Finset.sum_const, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  unfold tri
  simp only [Finset.subset_compl_iff_disjoint_right]
  by_cases h : e ⊆ A
  · have h' : ¬Disjoint e A := by
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < e.card by rw [(Finset.mem_powersetCard.mp he).2]; decide)
      exact fun hd => Finset.disjoint_left.mp hd hi (h hi)
    simp [h, h']
  · by_cases hd : Disjoint e A <;> simp [h, hd]

private lemma splitSize {v : ℕ} (s A : Finset (Fin v)) :
    ((s ∩ A).card : ℝ) + ((s ∩ Aᶜ).card : ℝ) = (s.card : ℝ) := by
  rw [← Finset.sdiff_eq_inter_compl, ← Nat.cast_add, Finset.card_inter_add_card_sdiff]

private lemma changeSize {v : ℕ} (s A : Finset (Fin v)) :
    ((sᶜ ∩ A).card : ℝ) = A.card - ((s ∩ A).card : ℝ) := by
  rw [Finset.inter_comm, Finset.inter_comm s A]
  exact eq_sub_of_add_eq (by rw [add_comm]; exact splitSize A s)

theorem transfer {v k : ℕ} (hk : 2 ≤ k) (hv : k ≤ v)
    (A : Finset (Fin v)) (α β : ℝ) :
    ∃ a b c, ∀ p, moment k p (tri A a b c) = moment (v-k) p (twoClass A α β) := by
  classical
  let D := ((v-k).choose 2 : ℝ) * α + (A.card.choose 2 : ℝ) * (1-α) +
    (Aᶜ.card.choose 2 : ℝ) * (β-α)
  let U := (1-α) * (1-(A.card : ℝ))
  let V := (β-α) * (1-(Aᶜ.card : ℝ))
  let b := D / (k.choose 2 : ℝ) + (U+V) / (k-1 : ℝ)
  let d := (U-V) / (k-1 : ℝ)
  refine ⟨b+d+(1-α), b, b-d+(β-α), fun p => ?_⟩
  unfold moment
  apply Finset.sum_nbij' (fun s => sᶜ) (fun s => sᶜ)
  · intro s hs
    simp [Finset.card_compl, (Finset.mem_powersetCard.mp hs).2]
  · intro s hs
    simp [Finset.card_compl, (Finset.mem_powersetCard.mp hs).2, Nat.sub_sub_self hv]
  · simp
  · simp
  · intro s hs
    have h := (Finset.mem_powersetCard.mp hs).2
    have hc : sᶜ.card = v-k := by simp [Finset.card_compl, h]
    rw [show twoClass A α β = tri A 1 α β from rfl, tri_eval, tri_eval, h, hc]
    congr 1
    have hK : 1 < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
    have hS := splitSize s A
    rw [h] at hS
    have hY := eq_sub_of_add_eq' hS
    dsimp only [b,d,D,U,V]
    simp only [Nat.cast_choose_two, changeSize s, hY]
    have h0 : (k : ℝ) ≠ 0 := by linarith
    have h1 : (k : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
end SliceTransfer

namespace SliceTransfer
noncomputable section

private theorem shifted_moment_deriv {ι : Type} (S : Finset ι) (x : ι → ℝ) (p : ℕ) :
    HasDerivAt (fun t : ℝ => M S p (fun i => x i + t)) (p * M S (p-1) x) 0 := by
  unfold M
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum (A := fun i t => (x i + t)^p)
  intro i _
  simpa using (((hasDerivAt_id' (0 : ℝ)).const_add (x i)).fun_pow p)

theorem shift_or_flat {ι : Type} (S : Finset ι) (x : ι → ℝ)
    (hn : ∀ i ∈ S, 0 ≤ x i) (hp : 0 < M S 2 x) :
    (∃ t : ℝ, t ≠ 0 ∧ 0 < M S 2 (fun i => x i + t) ∧
      M S 4 x / M S 2 x ^ 2 ≤
        M S 4 (fun i => x i + t) / M S 2 (fun i => x i + t) ^ 2) ∨
      ∀ i ∈ S, ∀ j ∈ S, 0 < x i → 0 < x j → x i = x j := by
  classical
  refine or_iff_not_imp_left.mpr ?_
  intro h
  have d₂ := shifted_moment_deriv S x 2
  have d₄ := shifted_moment_deriv S x 4
  have hmax : IsLocalMax (fun t : ℝ =>
      M S 4 (fun i => x i + t) / M S 2 (fun i => x i + t) ^ 2) 0 := by
    have he := d₂.continuousAt.eventually (Ioi_mem_nhds (show (0:ℝ) < M S 2 (fun i => x i + 0) by simpa))
    filter_upwards [he] with t ht
    by_cases ht0 : t = 0
    · subst t; exact le_rfl
    simp only [add_zero]
    exact (lt_of_not_ge (fun hw => h ⟨t, ht0, ht, hw⟩)).le
  have he := hmax.hasDerivAt_eq_zero (d₄.fun_div (d₂.pow 2) (by simp [hp.ne']))
  norm_num [hp.ne', div_eq_zero_iff] at he
  have hm : M S 4 x * M S 1 x = M S 3 x * M S 2 x := by
    apply mul_left_cancel₀ (show (4:ℝ) * M S 2 x ≠ 0 by positivity)
    linear_combination -he
  let g := fun i j => x i * x j * (x i + x j) * (x i - x j)^2
  have gn : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ g i j := by
    intro i hi j hj
    have hi' := hn i hi
    have hj' := hn j hj
    unfold g
    positivity
  have hz : ∑ i ∈ S, ∑ j ∈ S, g i j = 0 := by
    calc
      _ = M S 4 x * M S 1 x + M S 1 x * M S 4 x -
          (M S 3 x * M S 2 x + M S 2 x * M S 3 x) := by
        simp only [M, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        unfold g
        ring
      _ = 0 := by linear_combination 2 * hm
  intro i hi j hj hi' hj'
  have hi0 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun u hu => Finset.sum_nonneg (gn u hu))).mp hz i hi
  have hij := (Finset.sum_eq_zero_iff_of_nonneg (gn i hi)).mp hi0 j hj
  by_contra hne
  have hh : 0 < g i j := by
    unfold g
    have ht := sub_ne_zero.mpr hne
    positivity
  exact hh.ne' hij

end
end SliceTransfer

open OMA.S_mo_506044
namespace SliceTransfer

theorem flat_bound {v k : ℕ} (_hk : 2 ≤ k) (_hv : k ≤ v) (A : Finset (Fin v))
    (hp : 0 < moment k 2 (tri A 0 1 0))
    (hf : ∀ i ∈ (Finset.univ : Finset (Fin v)).powersetCard k,
      ∀ j ∈ (Finset.univ : Finset (Fin v)).powersetCard k,
        0 < score (tri A 0 1 0) i → 0 < score (tri A 0 1 0) j →
        score (tri A 0 1 0) i = score (tri A 0 1 0) j) :
    ∃ B : Finset (Fin v), 0 < moment k 2 (twoClass B 0 0) ∧
      moment k 4 (tri A 0 1 0) / moment k 2 (tri A 0 1 0)^2 ≤
        moment k 4 (twoClass B 0 0) / moment k 2 (twoClass B 0 0)^2 := by
  classical
  let S := (Finset.univ : Finset (Fin v)).powersetCard k
  let x := score (tri A 0 1 0)
  have hn (e : Finset (Fin v)) : 0 ≤ tri A 0 1 0 e := by
    unfold tri
    split_ifs <;> norm_num
  have nx (i : Finset (Fin v)) : 0 ≤ x i := Finset.sum_nonneg fun e _ => hn e
  change 0 < ∑ i ∈ S, x i ^ 2 at hp
  obtain ⟨i, hi, xi⟩ : ∃ i ∈ S, 0 < x i := by
    by_contra! h
    have hz : (∑ i ∈ S, x i ^ 2) = 0 := Finset.sum_eq_zero fun j hj => by
      rw [le_antisymm (h j hj) (nx j)]
      norm_num
    exact hp.ne hz.symm
  obtain ⟨B,hB,hpos⟩ : ∃ B ∈ i.powersetCard 2, 0 < tri A 0 1 0 B := by
    by_contra! h
    exact xi.not_ge (Finset.sum_nonpos h)
  let y := score (twoClass B 0 0)
  have y_eq (j : Finset (Fin v)) : y j = if B ∈ j.powersetCard 2 then 1 else 0 := by
    have wt : ∀ e ∈ j.powersetCard 2, twoClass B 0 0 e = if B = e then 1 else 0 := by
      intro e he
      by_cases h : e ⊆ B
      · have heq := Finset.eq_of_subset_of_card_le h
          (le_of_eq ((Finset.mem_powersetCard.mp hB).2.trans
            (Finset.mem_powersetCard.mp he).2.symm))
        simp [twoClass,heq]
      · have hne : B ≠ e := by rintro rfl; exact h (Finset.Subset.refl _)
        simp [twoClass,h,hne]
    unfold y score
    rw [Finset.sum_congr rfl wt]
    simp
  have py : 0 < ∑ j ∈ S, y j ^ 2 := by
    apply Finset.sum_pos' (fun j _ => sq_nonneg _)
    exact ⟨i, hi, by simp [y_eq, hB]⟩
  refine ⟨B,py,?_⟩
  have h4 : (∑ j ∈ S, x j ^ 4) = x i ^ 2 * (∑ j ∈ S, x j ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rcases (nx j).eq_or_lt with h|h
    · rw [← h]; ring
    · have hx : x i = x j := hf i hi j hj xi h
      rw [hx]; ring
  have p4 : (∑ j ∈ S, y j ^ 4) = ∑ j ∈ S, y j ^ 2 := by
    apply Finset.sum_congr rfl
    intro j _
    rw [y_eq]; split <;> norm_num
  have bound : x i ^ 2 * (∑ j ∈ S, y j ^ 2) ≤ ∑ j ∈ S, x j ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    rw [y_eq]
    split
    · rename_i h
      have xj : 0 < x j := hpos.trans_le (Finset.single_le_sum
        (f := tri A 0 1 0) (fun e _ => hn e) h)
      have hx : x i = x j := hf i hi j hj xi xj
      simp [hx]
    · simpa using sq_nonneg (x j)
  change (∑ j ∈ S, x j ^ 4) / (∑ j ∈ S, x j ^ 2)^2 ≤
    (∑ j ∈ S, y j ^ 4) / (∑ j ∈ S, y j ^ 2)^2
  rw [h4,p4,div_le_div_iff₀ (pow_pos hp 2) (pow_pos py 2)]
  calc
    _ = (x i ^ 2 * (∑ j ∈ S, y j ^ 2)) *
          ((∑ j ∈ S, x j ^ 2) * (∑ j ∈ S, y j ^ 2)) := by ring
    _ ≤ (∑ j ∈ S, x j ^ 2) * ((∑ j ∈ S, x j ^ 2) * (∑ j ∈ S, y j ^ 2)) :=
      mul_le_mul_of_nonneg_right bound (mul_pos hp py).le
    _ = _ := by ring
end SliceTransfer

open OMA.S_mo_506044
namespace SliceTransfer
noncomputable section

def Wins {v : ℕ} (k : ℕ) (r : ℝ) : Prop :=
  ∃ (B : Finset (Fin v)) (γ δ : ℝ), 0 < moment k 2 (twoClass B γ δ) ∧
    r ≤ moment k 4 (twoClass B γ δ) / moment k 2 (twoClass B γ δ)^2

lemma scaled {ι : Type} {S : Finset ι} {x y : ι → ℝ} {d : ℝ}
    (hp : 0 < M S 2 x) (he : ∀ i ∈ S, x i = d * y i) :
    0 < M S 2 y ∧ M S 4 x / M S 2 x ^ 2 = M S 4 y / M S 2 y ^ 2 := by
  have hm (p : ℕ) : M S p x = d ^ p * M S p y := by
    unfold M
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [he i hi, mul_pow]
  rw [hm 2] at hp
  have hd : d ≠ 0 := by intro h; simp [h] at hp
  have hy := pos_of_mul_pos_right hp (sq_nonneg d)
  refine ⟨hy, ?_⟩
  rw [hm 4, hm 2]
  field_simp

lemma normalizeA {v k : ℕ} (A : Finset (Fin v)) (a b c : ℝ)
    (ha : a ≠ 0) (hp : 0 < moment k 2 (tri A a b c)) :
    Wins (v := v) k (moment k 4 (tri A a b c) / moment k 2 (tri A a b c)^2) := by
  let S := (Finset.univ : Finset (Fin v)).powersetCard k
  obtain ⟨h, e⟩ := scaled (S := S) (x := score (tri A a b c))
    (y := score (twoClass A (b/a) (c/a))) (d := a) hp (by
      intro i _
      unfold score
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro f _
      unfold tri twoClass
      split_ifs <;> field_simp)
  exact ⟨A, b/a, c/a, h, e.le⟩

lemma flipTri {v k : ℕ} (A : Finset (Fin v)) (a b c : ℝ) (p : ℕ) :
    moment k p (tri A a b c) = moment k p (tri Aᶜ c b a) := by
  unfold moment
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  apply Finset.sum_congr rfl
  intro e he
  have h : e.Nonempty := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp he).2]; decide)
  have f (B : Finset (Fin v)) : e ⊆ Bᶜ ↔ Disjoint e B := by
    simp [Finset.subset_iff, Finset.disjoint_left]
  have g := f Aᶜ
  rw [compl_compl] at g
  have ht : e ⊆ A → ¬ Disjoint e A := by
    obtain ⟨i, hi⟩ := h
    exact fun sub dis => Finset.disjoint_left.mp dis hi (sub hi)
  unfold tri
  rw [if_congr (f A) rfl rfl, if_congr g.symm rfl rfl]
  split_ifs <;> tauto
end
end SliceTransfer

open OMA.S_mo_506044
namespace SliceTransfer

lemma crossWins {v k : ℕ} (hk : 2 ≤ k) (hv : k ≤ v) (A : Finset (Fin v))
    (hp : 0 < moment k 2 (tri A 0 1 0)) :
    Wins (v := v) k (moment k 4 (tri A 0 1 0) / moment k 2 (tri A 0 1 0)^2) := by
  let S := (Finset.univ : Finset (Fin v)).powersetCard k
  let x := score (tri A 0 1 0)
  have hn : ∀ i ∈ S, 0 ≤ x i := by
    intro i _
    apply Finset.sum_nonneg
    intro f _
    unfold tri
    split_ifs <;> norm_num
  rcases shift_or_flat S x hn hp with ⟨t, ht, hpos, hle⟩ | hf
  · let d := t / (k.choose 2 : ℝ)
    have hc : (k.choose 2 : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
    have hd : d ≠ 0 := div_ne_zero ht hc
    obtain ⟨h,e⟩ := scaled (S := S) (x := fun i => x i + t)
      (y := score (twoClass A ((1+d)/d) 1)) (d := d) hpos (by
        intro i hi
        have ht' : t = ∑ _f ∈ i.powersetCard 2, d := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard,
            (Finset.mem_powersetCard.mp hi).2]
          exact (mul_div_cancel₀ t hc).symm
        change score (tri A 0 1 0) i + t = _
        unfold score
        rw [ht', ← Finset.sum_add_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro f _
        unfold tri twoClass
        split_ifs <;> field_simp <;> ring)
    exact ⟨A, (1+d)/d, 1, h, hle.trans e.le⟩
  · obtain ⟨B, hb, hle⟩ := flat_bound hk hv A hp hf
    exact ⟨B, 0, 0, hb, hle⟩

lemma triWins {v k : ℕ} (hk : 2 ≤ k) (hv : k ≤ v) (A : Finset (Fin v)) (a b c : ℝ)
    (hp : 0 < moment k 2 (tri A a b c)) :
    Wins (v := v) k (moment k 4 (tri A a b c) / moment k 2 (tri A a b c)^2) := by
  by_cases ha : a = 0
  · subst a
    by_cases hc : c = 0
    · subst c
      let S := (Finset.univ : Finset (Fin v)).powersetCard k
      obtain ⟨hp',he⟩ := scaled (S := S) (x := score (tri A 0 b 0))
        (y := score (tri A 0 1 0)) (d := b) hp (by
          intro i _
          unfold score
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro f _
          unfold tri
          split_ifs <;> ring)
      exact he.symm ▸ (show Wins (v := v) k (M S 4 (score (tri A 0 1 0)) /
        M S 2 (score (tri A 0 1 0)) ^ 2) from crossWins hk hv A hp')
    · rw [flipTri A 0 b c 4, flipTri A 0 b c 2]
      exact normalizeA Aᶜ c b 0 hc ((flipTri A 0 b c 2) ▸ hp)
  · exact normalizeA A a b c ha hp
end SliceTransfer

open SliceTransfer

theorem OMA.solution : OMA.R_mo_506044_R3.H2 := by
  intro v k hl hlt hv A α β hp
  have hk : 2 ≤ k := by omega
  obtain ⟨a,b,c,hm⟩ := transfer hk hv A α β
  rw [← hm 2] at hp
  rw [← hm 4, ← hm 2]
  exact triWins hk hv A a b c hp
