import Lean

/-!
A proof of the original OEIS A255348 permutation conjecture.
https://oeis.org/A255348
-/
namespace A255348

def Prime (p : Nat) : Prop :=
  1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

def SupportSubset (x y : Nat) : Prop :=
  ∀ p, Prime p → p ∣ x → p ∣ y

def Comparable (x y : Nat) : Prop :=
  SupportSubset x y ∨ SupportSubset y x

def Eligible (a : Nat → Nat) (n m : Nat) : Prop :=
  0 < m ∧ (∀ i ≤ n, a i ≠ m) ∧ Comparable (a n) m

/-- Zero-indexed statement of the OEIS algorithm, including the two initial terms. -/
def Greedy (a : Nat → Nat) : Prop :=
  a 0 = 1 ∧ a 1 = 2 ∧
    ∀ n, 1 ≤ n →
      Eligible a n (a (n + 1)) ∧ ∀ m, Eligible a n m → a (n + 1) ≤ m

private theorem primeTwo : Prime 2 := by
  refine ⟨by decide, ?_⟩
  intro d hd
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
  have hp := Nat.pos_of_dvd_of_pos hd (by decide : 0 < 2)
  omega

private theorem primeDivisor {n : Nat} (hn : 1 < n) : ∃ p, Prime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    classical
    by_cases hp : Prime n
    · exact ⟨n, hp, Nat.dvd_refl n⟩
    · rw [Prime] at hp
      have small : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        apply Classical.byContradiction
        intro miss
        apply hp
        refine ⟨hn, ?_⟩
        intro d hd
        by_cases h1 : d = 1
        · exact Or.inl h1
        · exact Or.inr (Classical.byContradiction (fun h2 => miss ⟨d, hd, h1, h2⟩))
      obtain ⟨d, hd, hd1, hdn⟩ := small
      have hdpos := Nat.pos_of_dvd_of_pos hd (by omega : 0 < n)
      have hdle := Nat.le_of_dvd (by omega : 0 < n) hd
      obtain ⟨p, hpp, hpd⟩ := ih d (by omega) (by omega)
      exact ⟨p, hpp, Nat.dvd_trans hpd hd⟩

private theorem primeCoprime {p q : Nat} (hp : Prime p) (hq : Prime q) (hne : p ≠ q) :
    Nat.Coprime p q := by
  rw [Nat.coprime_iff_gcd_eq_one]
  rcases hp.2 _ (Nat.gcd_dvd_left p q) with hg | hg
  · exact hg
  · have hd : p ∣ q := hg ▸ Nat.gcd_dvd_right p q
    rcases hq.2 _ hd with he | he
    · have := hp.1
      omega
    · exact False.elim (hne he)

private theorem primePowerSupport {p q k : Nat} (hp : Prime p) (hq : Prime q)
    (hd : q ∣ p ^ k) : q = p := by
  induction k with
  | zero =>
    simp only [Nat.pow_zero] at hd
    have := Nat.le_of_dvd (by decide : 0 < 1) hd
    exact False.elim (by have := hq.1; omega)
  | succ k ih =>
    by_cases he : q = p
    · exact he
    · rw [Nat.pow_succ] at hd
      exact ih ((primeCoprime hq hp he).dvd_of_dvd_mul_right hd)

private theorem dividesOwnPower (p k : Nat) : p ∣ p ^ (k + 1) := by
  rw [Nat.pow_succ]
  exact Nat.dvd_mul_left _ _

private theorem finiteUniform (P : Nat → Nat → Prop)
    (h : ∀ k, ∃ N, ∀ n ≥ N, P k n) :
    ∀ B, ∃ N, ∀ k ≤ B, ∀ n ≥ N, P k n := by
  intro B
  induction B with
  | zero =>
    obtain ⟨N, hN⟩ := h 0
    exact ⟨N, fun k hk n hn => (show k = 0 by omega) ▸ hN n hn⟩
  | succ B ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨M, hM⟩ := h (B + 1)
    refine ⟨max N M, ?_⟩
    intro k hk n hn
    by_cases he : k = B + 1
    · subst k
      exact hM n (by omega)
    · exact hN k (by omega) n (by omega)

private theorem eventuallyAbove (a : Nat → Nat) (ha : Function.Injective a) (B : Nat) :
    ∃ N, ∀ n ≥ N, B < a n := by
  classical
  have h : ∀ k, ∃ N, ∀ n ≥ N, a n ≠ k := by
    intro k
    by_cases hk : ∃ i, a i = k
    · obtain ⟨i, hi⟩ := hk
      refine ⟨i + 1, ?_⟩
      intro n hn he
      have := ha (he.trans hi.symm)
      omega
    · exact ⟨0, fun n _ he => hk ⟨n, he⟩⟩
  obtain ⟨N, hN⟩ := finiteUniform (fun k n => a n ≠ k) h B
  refine ⟨N, ?_⟩
  intro n hn
  apply Classical.byContradiction
  intro he
  exact hN (a n) (by omega) n hn rfl

private theorem prefixBound (a : Nat → Nat) (N : Nat) :
    ∃ B, 2 ≤ B ∧ ∀ i < N, a i ≤ B := by
  induction N with
  | zero => exact ⟨2, Nat.le_refl _, fun i h => False.elim (by omega)⟩
  | succ N ih =>
    obtain ⟨B, hB, h⟩ := ih
    refine ⟨max B (a N), by omega, ?_⟩
    intro i hi
    by_cases he : i = N
    · subst i
      omega
    · have := h i (by omega)
      omega

private theorem greedyPositive {a : Nat → Nat} (h : Greedy a) : ∀ n, 0 < a n := by
  intro n
  rcases n with _ | n
  · rw [h.1]; decide
  rcases n with _ | n
  · rw [h.2.1]; decide
  · exact (h.2.2 (n + 1) (by omega)).1.1

private theorem greedyInjective {a : Nat → Nat} (h : Greedy a) : Function.Injective a := by
  have different : ∀ {i j}, i < j → a i ≠ a j := by
    intro i j hij
    rcases j with _ | j
    · exact False.elim (by omega)
    rcases j with _ | j
    · have he : i = 0 := by omega
      subst i
      rw [h.1, h.2.1]
      decide
    · exact (h.2.2 (j + 1) (by omega)).1.2.1 i (by omega)
  intro i j hij
  rcases Nat.lt_trichotomy i j with hlt | he | hgt
  · exact False.elim (different hlt hij)
  · exact he
  · exact False.elim (different hgt hij.symm)

/-- A prime occurs in arbitrarily late sequence terms. -/
def Recurs (a : Nat → Nat) (p : Nat) : Prop :=
  ∀ N, ∃ n, N ≤ n ∧ p ∣ a n

private theorem somePrimeRecurs {a : Nat → Nat} (h : Greedy a) :
    ∃ p, Prime p ∧ Recurs a p := by
  classical
  apply Classical.byContradiction
  intro hn
  have vanishes : ∀ p, Prime p → ∃ N, ∀ n ≥ N, ¬ p ∣ a n := by
    intro p hp
    apply Classical.byContradiction
    intro hv
    apply hn
    refine ⟨p, hp, ?_⟩
    intro N
    apply Classical.byContradiction
    intro hN
    exact hv ⟨N, fun n hn hd => hN ⟨n, hn, hd⟩⟩
  obtain ⟨N2, hN2⟩ := vanishes 2 primeTwo
  obtain ⟨B, hB, early⟩ := prefixBound a N2
  have disappear : ∀ p, ∃ S, ∀ n ≥ S, Prime p → ¬ p ∣ a n := by
    intro p
    by_cases hp : Prime p
    · obtain ⟨S, hS⟩ := vanishes p hp
      exact ⟨S, fun n hn _ => hS n hn⟩
    · exact ⟨0, fun n hn hpp => False.elim (hp hpp)⟩
  obtain ⟨T1, hT1⟩ := finiteUniform (fun p n => Prime p → ¬ p ∣ a n) disappear B
  obtain ⟨T2, hT2⟩ := eventuallyAbove a (greedyInjective h) 1
  let T := max 1 (max T1 T2)
  have decreases : ∀ n ≥ T, SupportSubset (a (n + 1)) (a n) := by
    intro n hnT
    have hn1 : 1 ≤ n := by dsimp [T] at hnT; omega
    have hnT1 : T1 ≤ n := by dsimp [T] at hnT; omega
    have hnT2 : T2 ≤ n := by dsimp [T] at hnT; omega
    have hx : 1 < a n := hT2 n hnT2
    rcases (h.2.2 n hn1).1.2.2 with expand | shrink
    · intro q hq hqNext
      apply Classical.byContradiction
      intro hqOld
      obtain ⟨w, hw⟩ := hqNext
      have hqB : B < q := by
        apply Classical.byContradiction
        intro hbq
        exact hT1 q (by omega) (n+1) (by omega) hq ⟨w, hw⟩
      have hw0 : 0 < w := by
        apply Classical.byContradiction
        intro hwz
        have hzero : w = 0 := by omega
        rw [hzero, Nat.mul_zero] at hw
        have := greedyPositive h (n+1)
        omega
      have originalInW : SupportSubset (a n) w := by
        intro p hp hpOld
        have hne : p ≠ q := by
          intro he
          exact hqOld (he ▸ hpOld)
        have hpNext := expand p hp hpOld
        rw [hw] at hpNext
        exact (primeCoprime hp hq hne).dvd_of_dvd_mul_left hpNext
      let candidate := 2 * w
      have cpos : 0 < candidate := Nat.mul_pos (by decide) hw0
      have cLarge : B < candidate := by
        obtain ⟨p, hp, hpOld⟩ := primeDivisor hx
        have hpB : B < p := by
          apply Classical.byContradiction
          intro hbp
          exact hT1 p (by omega) n hnT1 hp hpOld
        have hpd : p ∣ candidate :=
          Nat.dvd_trans (originalInW p hp hpOld) (Nat.dvd_mul_left _ _)
        have := Nat.le_of_dvd cpos hpd
        omega
      have unused : ∀ i ≤ n, a i ≠ candidate := by
        intro i hi he
        by_cases hit : N2 ≤ i
        · apply hN2 i hit
          rw [he]
          exact Nat.dvd_mul_right _ _
        · have := early i (by omega)
          omega
      have candidateLinked : SupportSubset (a n) candidate :=
        fun p hp hpd => Nat.dvd_trans (originalInW p hp hpd) (Nat.dvd_mul_left _ _)
      have hle := (h.2.2 n hn1).2 candidate ⟨cpos, unused, Or.inl candidateLinked⟩
      have hlt : candidate < a (n+1) := by
        rw [hw]
        exact Nat.mul_lt_mul_of_pos_right (by omega) hw0
      omega
    · exact shrink
  have allLater : ∀ k, SupportSubset (a (T + k)) (a T) := by
    intro k
    induction k with
    | zero => exact fun p hp hd => hd
    | succ k ih =>
      intro p hp hd
      exact ih p hp (decreases (T + k) (by omega) p hp hd)
  obtain ⟨U, hU⟩ := finiteUniform (fun p n => Prime p → ¬ p ∣ a n) disappear (a T)
  let k := U + T2
  have late : 1 < a (T + k) := hT2 (T+k) (by dsimp [k]; omega)
  obtain ⟨p, hp, hpd⟩ := primeDivisor late
  have atT := allLater k p hp hpd
  have hle := Nat.le_of_dvd (greedyPositive h T) atT
  exact hU p hle (T + k) (by dsimp [k]; omega) hp hpd

private theorem visitedOfFrequentCandidate {a : Nat → Nat} (h : Greedy a) {m : Nat}
    (hm : 0 < m) (frequent : ∀ N, ∃ n, N ≤ n ∧ Comparable (a n) m) :
    ∃ n, a n = m := by
  classical
  apply Classical.byContradiction
  intro missing
  obtain ⟨N, hN⟩ := eventuallyAbove a (greedyInjective h) m
  obtain ⟨n, hn, hcomp⟩ := frequent (max 1 N)
  have hle := (h.2.2 n (by omega)).2 m ⟨hm, fun i _ he => missing ⟨i, he⟩, hcomp⟩
  have hgt := hN (n+1) (by omega)
  omega

private theorem visitedPowers {a : Nat → Nat} (h : Greedy a) {p : Nat}
    (hp : Prime p) (hr : Recurs a p) (k : Nat) :
    ∃ n, a n = p ^ (k + 1) := by
  apply visitedOfFrequentCandidate h (Nat.pow_pos (by have := hp.1; omega))
  intro N
  obtain ⟨n, hn, hd⟩ := hr N
  refine ⟨n, hn, Or.inr ?_⟩
  intro q hq hpow
  have he := primePowerSupport hp hq hpow
  exact he ▸ hd

private theorem visitedMultiples {a : Nat → Nat} (h : Greedy a) {p m : Nat}
    (hp : Prime p) (hr : Recurs a p) (hm : 0 < m) (hd : p ∣ m) :
    ∃ n, a n = m := by
  apply visitedOfFrequentCandidate h hm
  intro N
  obtain ⟨B, _, hB⟩ := prefixBound a N
  have largePower : ∀ k, k < p ^ (k + 1) := by
    intro k
    induction k with
    | zero => simp [Nat.pow_succ]; have := hp.1; omega
    | succ k ih =>
      have := Nat.pow_lt_pow_succ (n := k + 1) hp.1
      omega
  obtain ⟨n, hn⟩ := visitedPowers h hp hr B
  have hnN : N ≤ n := by
    apply Classical.byContradiction
    intro hlt
    have := hB n (by omega)
    have := largePower B
    omega
  refine ⟨n, hnN, Or.inl ?_⟩
  rw [hn]
  intro q hq hpow
  have he := primePowerSupport hp hq hpow
  exact he ▸ hd

/-- Every sequence obeying the exact greedy rule is a permutation of the positive integers. -/
theorem permutation_of_greedy {a : Nat → Nat} (h : Greedy a) :
    (∀ n, 0 < a n) ∧ Function.Injective a ∧ ∀ m, 0 < m → ∃ n, a n = m := by
  refine ⟨greedyPositive h, greedyInjective h, ?_⟩
  intro m hm
  by_cases h1 : m = 1
  · exact ⟨0, h.1.trans h1.symm⟩
  obtain ⟨p, hp, hr⟩ := somePrimeRecurs h
  obtain ⟨q, hq, hqm⟩ := primeDivisor (by omega : 1 < m)
  have hqRecurs : Recurs a q := by
    intro N
    obtain ⟨B, _, hB⟩ := prefixBound a N
    have largePower : ∀ k, k < q ^ (k + 1) := by
      intro k
      induction k with
      | zero => simp [Nat.pow_succ]; have := hq.1; omega
      | succ k ih =>
        have := Nat.pow_lt_pow_succ (n := k + 1) hq.1
        omega
    let t := p * q ^ (B + 1)
    have hp0 : 0 < p := by have := hp.1; omega
    have ht0 : 0 < t :=
      Nat.mul_pos hp0 (Nat.pow_pos (by have := hq.1; omega))
    obtain ⟨n, hn⟩ := visitedMultiples h hp hr ht0 (Nat.dvd_mul_right _ _)
    have htB : B < t := by
      have hle := Nat.le_of_dvd ht0 (Nat.dvd_mul_left (q ^ (B + 1)) p)
      have := largePower B
      omega
    have hnN : N ≤ n := by
      apply Classical.byContradiction
      intro hlt
      have := hB n (by omega)
      omega
    refine ⟨n, hnN, ?_⟩
    rw [hn]
    exact Nat.dvd_trans (dividesOwnPower q B) (Nat.dvd_mul_left _ _)

  exact visitedMultiples h hq hqRecurs hm hqm

private def Admissible (x : Nat) (seen : List Nat) (m : Nat) : Prop :=
  0 < m ∧ m ∉ seen ∧ Comparable x m

private theorem listBound (seen : List Nat) : ∃ B, ∀ m ∈ seen, m ≤ B := by
  induction seen with
  | nil => exact ⟨0, fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons x xs ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨max x B, ?_⟩
    intro m hm
    rcases List.mem_cons.mp hm with he | ht
    · omega
    · have := hB m ht
      omega

private theorem existsAdmissible (x : Nat) (hx : 0 < x) (seen : List Nat) :
    ∃ m, Admissible x seen m := by
  obtain ⟨B, hB⟩ := listBound seen
  let m := x * (B + 1)
  have hm0 : 0 < m := Nat.mul_pos hx (by omega)
  have hxm : x ∣ m := Nat.dvd_mul_right _ _
  have hBm : B + 1 ≤ m := Nat.le_of_dvd hm0 (Nat.dvd_mul_left _ _)
  refine ⟨m, hm0, ?_, Or.inl (fun p _ hd => Nat.dvd_trans hd hxm)⟩
  intro hm
  have := hB m hm
  omega

private theorem existsMinimum (P : Nat → Prop) (hex : ∃ m, P m) :
    ∃ m, P m ∧ ∀ j, P j → m ≤ j := by
  classical
  obtain ⟨n, hn⟩ := hex
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ m, m < n ∧ P m
    · obtain ⟨m, hmn, hm⟩ := h
      exact ih m hmn hm
    · refine ⟨n, hn, ?_⟩
      intro m hm
      apply Classical.byContradiction
      intro hh
      exact h ⟨m, by omega, hm⟩

private noncomputable def next (x : Nat) (seen : List Nat) : Nat :=
  if h : 0 < x then Classical.choose (existsMinimum _ (existsAdmissible x h seen)) else 1

private theorem next_spec (x : Nat) (seen : List Nat) (hx : 0 < x) :
    Admissible x seen (next x seen) ∧ ∀ m, Admissible x seen m → next x seen ≤ m := by
  unfold next
  rw [dif_pos hx]
  exact Classical.choose_spec (existsMinimum _ (existsAdmissible x hx seen))

/-- State after position k+1, counting the initial 1 as position 0. -/
private noncomputable def state : Nat → Nat × List Nat
  | 0 => (2, [2, 1])
  | k + 1 =>
    let previous := state k
    let value := next previous.1 previous.2
    (value, value :: previous.2)

/-- OEIS A255348, with its first term at index 0. -/
noncomputable def sequence : Nat → Nat
  | 0 => 1
  | k+1 => (state k).1

private theorem positiveState : ∀ k, 0 < (state k).1 := by
  intro k
  induction k with
  | zero => decide
  | succ k ih =>
    exact (next_spec (state k).1 (state k).2 ih).1.1

private theorem memState (x k : Nat) :
    x ∈ (state k).2 ↔ ∃ i, i ≤ k + 1 ∧ sequence i = x := by
  induction k with
  | zero =>
    constructor
    · intro h
      simp [state] at h
      rcases h with rfl | rfl
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨0, by omega, rfl⟩
    · rintro ⟨i, hi, hx⟩
      have he : i = 0 ∨ i = 1 := by omega
      rcases he with rfl | rfl
      · simp [sequence, state] at hx ⊢
        exact Or.inr hx.symm
      · simp [sequence, state] at hx ⊢
        exact Or.inl hx.symm
  | succ k ih =>
    change x ∈ sequence (k+2) :: (state k).2 ↔ ∃ i, i ≤ k + 2 ∧ sequence i = x
    constructor
    · intro h
      rcases List.mem_cons.mp h with he | ht
      · exact ⟨k+2, Nat.le_refl _, he.symm⟩
      · obtain ⟨i, hi, hx⟩ := ih.mp ht
        exact ⟨i, by omega, hx⟩
    · rintro ⟨i, hi, hx⟩
      apply List.mem_cons.mpr
      by_cases he : i = k + 2
      · subst i
        exact Or.inl hx.symm
      · exact Or.inr (ih.mpr ⟨i, by omega, hx⟩)

theorem sequence_obeys_greedy : Greedy sequence := by
  refine ⟨rfl, rfl, ?_⟩
  intro n hn
  rcases n with _ | k
  · exact False.elim (by omega)
  have hnext := next_spec (state k).1 (state k).2 (positiveState k)
  change Eligible sequence (k+1) (next (state k).1 (state k).2) ∧
    ∀ m, Eligible sequence (k+1) m → next (state k).1 (state k).2 ≤ m
  have equivalent (m : Nat) :
      Eligible sequence (k+1) m ↔ Admissible (state k).1 (state k).2 m := by
    change (0 < m ∧ (∀ i ≤ k+1, sequence i ≠ m) ∧ Comparable (state k).1 m) ↔
      (0 < m ∧ m ∉ (state k).2 ∧ Comparable (state k).1 m)
    constructor
    · rintro ⟨hm, fresh, rel⟩
      refine ⟨hm, ?_, rel⟩
      intro member
      obtain ⟨i, hi, he⟩ := (memState m k).mp member
      exact fresh i hi he
    · rintro ⟨hm, fresh, rel⟩
      exact ⟨hm, fun i hi he => fresh ((memState m k).mpr ⟨i, hi, he⟩), rel⟩
  exact ⟨(equivalent _).mpr hnext.1, fun m hm => hnext.2 m ((equivalent m).mp hm)⟩

/-- The actual OEIS A255348 sequence lists each positive integer exactly once. -/
theorem conjecture :
    (∀ n, 0 < sequence n) ∧ Function.Injective sequence ∧
      ∀ m, 0 < m → ∃ n, sequence n = m :=
  permutation_of_greedy sequence_obeys_greedy

end A255348

#print axioms A255348.permutation_of_greedy

#print axioms A255348.conjecture
