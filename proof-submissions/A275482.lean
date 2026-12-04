import Lean

/-!
# OEIS A275482 — the greedy decimal-concatenation sequence

https://oeis.org/A275482

The permutation theorem is proved for the positive-integer convention of
the OEIS table and for the nonnegative-integer convention of its comment.
Both start at 1 and differ at the second term.
The proof uses the Lean standard library only.
-/

namespace A275482

def Frequent (p : Nat → Prop) : Prop :=
  ∀ threshold, ∃ n, threshold ≤ n ∧ p n

theorem Frequent.mono {p q : Nat → Prop} (h : Frequent p)
    (imp : ∀ n, p n → q n) : Frequent q := by
  intro threshold
  obtain ⟨n, hn, hp⟩ := h threshold
  exact ⟨n, hn, imp n hp⟩

/-- Among finitely many labels, one label occurs at arbitrarily late positions. -/
theorem frequent_color {p : Nat → Prop} (color : Nat → Nat) (bound : Nat)
    (hp : Frequent p) (hbound : ∀ n, p n → color n ≤ bound) :
    ∃ c, c ≤ bound ∧ Frequent (fun n => p n ∧ color n = c) := by
  classical
  induction bound generalizing p with
  | zero =>
    exact ⟨0, Nat.le_refl _, hp.mono fun n hn =>
      ⟨hn, Nat.eq_zero_of_le_zero (hbound n hn)⟩⟩
  | succ b ih =>
    by_cases htop : Frequent (fun n => p n ∧ color n = b + 1)
    · exact ⟨b + 1, Nat.le_refl _, htop⟩
    · obtain ⟨cutoff, hcutoff⟩ := Classical.not_forall.mp htop
      have htail : Frequent (fun n => p n ∧ cutoff ≤ n) := by
        intro threshold
        obtain ⟨n, hn, hpn⟩ := hp (max threshold cutoff)
        exact ⟨n, by omega, hpn, by omega⟩
      have hsmall (n) (hn : p n ∧ cutoff ≤ n) : color n ≤ b := by
        have hle := hbound n hn.1
        have hne : color n ≠ b + 1 :=
          fun h => hcutoff ⟨n, hn.2, hn.1, h⟩
        omega
      obtain ⟨c, hc, hfreq⟩ := ih htail hsmall
      exact ⟨c, by omega, hfreq.mono fun _ h => ⟨h.1.1, h.2⟩⟩

private theorem not_bounded_injective (bound : Nat) (f : Nat → Nat)
    (hinj : ∀ i j, f i = f j → i = j)
    (hbound : ∀ n, f n ≤ bound) : False := by
  classical
  induction bound generalizing f with
  | zero =>
    have heq : f 0 = f 1 := by have := hbound 0; have := hbound 1; omega
    exact Nat.zero_ne_one (hinj 0 1 heq)
  | succ b ih =>
    by_cases htop : ∃ i, f i = b + 1
    · obtain ⟨i, hi⟩ := htop
      apply ih (fun j => f (i + 1 + j))
      · intro j k hjk
        have := hinj (i + 1 + j) (i + 1 + k) hjk
        omega
      · intro j
        have hle := hbound (i + 1 + j)
        have hne : f (i + 1 + j) ≠ b + 1 := by
          intro he
          have := hinj (i + 1 + j) i (he.trans hi.symm)
          omega
        omega
    · apply ih f hinj
      intro i
      have hle := hbound i
      have hne : f i ≠ b + 1 := fun he => htop ⟨i, he⟩
      omega

private theorem exceeds (f : Nat → Nat)
    (hinj : ∀ i j, f i = f j → i = j) (bound : Nat) :
    ∃ n, bound < f n := by
  classical
  by_cases h : ∃ n, bound < f n
  · exact h
  · exact False.elim (not_bounded_injective bound f hinj fun n =>
      Nat.le_of_not_gt fun hgt => h ⟨n, hgt⟩)

structure GreedyChain (allowed : Nat → Prop) (adjacent : Nat → Nat → Prop)
    (a : Nat → Nat) : Prop where
  injective : ∀ i j, a i = a j → i = j
  least : ∀ n c, allowed c → (∀ i, i ≤ n → a i ≠ c) →
    adjacent (a n) c → a (n + 1) ≤ c

/-- An admissible value legal after arbitrarily late terms must occur. -/
theorem appears_of_frequent {allowed : Nat → Prop} {adjacent : Nat → Nat → Prop}
    {a : Nat → Nat} (g : GreedyChain allowed adjacent a)
    {c : Nat} (hc : allowed c) (hfreq : Frequent (fun n => adjacent (a n) c)) :
    ∃ n, a n = c := by
  classical
  by_cases h : ∃ n, a n = c
  · exact h
  · have hbound : ∀ n, adjacent (a n) c → a (n + 1) ≤ c := by
      intro n hn
      exact g.least n c hc (fun i _ he => h ⟨i, he⟩) hn
    have hs : ∀ threshold, ∃ n, threshold ≤ n ∧ adjacent (a n) c := hfreq
    let pick : Nat → Nat := fun threshold => Classical.choose (hs threshold)
    have hpick (threshold) : threshold ≤ pick threshold ∧ adjacent (a (pick threshold)) c :=
      Classical.choose_spec (hs threshold)
    let indices : Nat → Nat := fun n =>
      Nat.rec (pick 0) (fun _ previous => pick (previous + 1)) n
    have hinc (n) : indices n < indices (n + 1) :=
      (hpick (indices n + 1)).1
    have hordered (i j : Nat) (hij : i < j) : indices i < indices j := by
      induction j with
      | zero => omega
      | succ j ih =>
        by_cases he : i = j
        · simpa only [he] using hinc j
        · exact Nat.lt_trans (ih (by omega)) (hinc j)
    let f := fun i => a (indices i + 1)
    have finj : ∀ i j, f i = f j → i = j := by
      intro i j he
      have hsame := g.injective (indices i + 1) (indices j + 1) he
      by_cases hij : i < j
      · have := hordered i j hij
        omega
      · by_cases hji : j < i
        · have := hordered j i hji
          omega
        · omega
    have hf (i) : f i ≤ c := by
      apply hbound
      cases i with
      | zero => exact (hpick 0).2
      | succ i => exact (hpick (indices i + 1)).2
    exact False.elim (not_bounded_injective c f finj hf)

private def prefixMaximum (a : Nat → Nat) : Nat → Nat
  | 0 => a 0
  | n + 1 => max (prefixMaximum a n) (a (n + 1))

private theorem bounded_prefix (a : Nat → Nat) (i n : Nat) (h : i ≤ n) :
    a i ≤ prefixMaximum a n := by
  induction n with
  | zero =>
    have : i = 0 := by omega
    simp [this, prefixMaximum]
  | succ n ih =>
    by_cases he : i = n + 1
    · rw [he, prefixMaximum]
      exact Nat.le_max_right _ _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

/-- The double bridge suffices for surjectivity onto the chosen range. -/
theorem surjective_of_bridges {allowed : Nat → Prop} {adjacent : Nat → Nat → Prop}
    {a : Nat → Nat} (g : GreedyChain allowed adjacent a)
    (bridge : ∀ target, allowed target → ∀ bound,
      ∃ middle, bound < middle ∧ allowed middle ∧ adjacent middle target ∧
        Frequent (fun n => adjacent (a n) middle)) :
    ∀ target, allowed target → ∃ n, a n = target := by
  intro target ht
  apply appears_of_frequent g ht
  intro threshold
  obtain ⟨middle, hlarge, hm, hmt, hfreq⟩ := bridge target ht (prefixMaximum a threshold)
  obtain ⟨i, hi⟩ := appears_of_frequent g hm hfreq
  refine ⟨i, ?_, ?_⟩
  · by_cases h : i ≤ threshold
    · have hsmall := bounded_prefix a i threshold h
      omega
    · omega
  · change adjacent (a i) target
    rw [hi]
    exact hmt

private theorem least_from_witness (p : Nat → Prop) (n : Nat) (hn : p n) :
    ∃ k, p k ∧ ∀ j, p j → k ≤ j := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ k, k < n ∧ p k
    · obtain ⟨k, hkn, hk⟩ := h
      exact ih k hkn hk
    · exact ⟨n, hn, fun j hj => Nat.le_of_not_gt fun hlt => h ⟨j, hlt, hj⟩⟩

private def listMaximum : List Nat → Nat
  | [] => 0
  | a :: rest => max a (listMaximum rest)

private theorem le_listMaximum {a : Nat} {l : List Nat} (h : a ∈ l) :
    a ≤ listMaximum l := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rcases List.mem_cons.mp h with h | h
    · subst b
      exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

section Construct

variable {allowed : Nat → Prop} {adjacent : Nat → Nat → Prop}

def Extends (allowed : Nat → Prop) (adjacent : Nat → Nat → Prop) : Prop :=
  ∀ current bound, ∃ candidate, bound < candidate ∧ allowed candidate ∧ adjacent current candidate

private def Candidate (allowed : Nat → Prop) (adjacent : Nat → Nat → Prop)
    (history : List Nat) (candidate : Nat) : Prop :=
  allowed candidate ∧ candidate ∉ history ∧ adjacent (history.headD 0) candidate

private theorem has_candidate (extension : Extends allowed adjacent) (h : List Nat) :
    ∃ k, Candidate allowed adjacent h k ∧
      ∀ j, Candidate allowed adjacent h j → k ≤ j := by
  obtain ⟨x, hx, hvalid, hadj⟩ := extension (h.headD 0) (listMaximum h)
  exact least_from_witness (Candidate allowed adjacent h) x
    ⟨hvalid, fun hin => (Nat.not_le_of_lt hx) (le_listMaximum hin), hadj⟩

private noncomputable def chooseNext (extension : Extends allowed adjacent) (h : List Nat) :
    Nat := Classical.choose (has_candidate extension h)

private theorem chooseNext_spec (extension : Extends allowed adjacent) (h : List Nat) :
    Candidate allowed adjacent h (chooseNext extension h) ∧
      ∀ j, Candidate allowed adjacent h j → chooseNext extension h ≤ j :=
  Classical.choose_spec (has_candidate extension h)

private noncomputable def history (extension : Extends allowed adjacent) (start : Nat) :
    Nat → List Nat
  | 0 => [start]
  | n + 1 =>
    let h := history extension start n
    chooseNext extension h :: h

/-- The process begins at `start`, then takes the least unused admissible neighbor. -/
noncomputable def term (extension : Extends allowed adjacent) (start n : Nat) : Nat :=
  (history extension start n).headD 0

theorem term_zero (extension : Extends allowed adjacent) (start : Nat) :
    term extension start 0 = start := rfl

private theorem term_succ (extension : Extends allowed adjacent) (start n : Nat) :
    term extension start (n + 1) = chooseNext extension (history extension start n) := rfl

private theorem mem_history (extension : Extends allowed adjacent) (start value n : Nat) :
    value ∈ history extension start n ↔ ∃ i, i ≤ n ∧ term extension start i = value := by
  induction n with
  | zero =>
    constructor
    · intro h
      have : value = start := by simpa [history] using h
      exact ⟨0, Nat.le_refl _, this.symm⟩
    · rintro ⟨i, hi, he⟩
      have : i = 0 := by omega
      subst i
      simpa [history, term_zero] using he.symm
  | succ n ih =>
    rw [history, List.mem_cons, ih]
    constructor
    · rintro (hlast | ⟨i, hi, he⟩)
      · exact ⟨n + 1, Nat.le_refl _, hlast.symm⟩
      · exact ⟨i, by omega, he⟩
    · rintro ⟨i, hi, he⟩
      by_cases hlast : i = n + 1
      · subst i
        exact Or.inl he.symm
      · exact Or.inr ⟨i, by omega, he⟩

theorem term_allowed (extension : Extends allowed adjacent) {start : Nat}
    (hstart : allowed start) (n : Nat) : allowed (term extension start n) := by
  cases n with
  | zero => exact hstart
  | succ n => exact (chooseNext_spec extension (history extension start n)).1.1

theorem term_step (extension : Extends allowed adjacent) (start n : Nat) :
    adjacent (term extension start n) (term extension start (n + 1)) :=
  (chooseNext_spec extension (history extension start n)).1.2.2

theorem term_is_greedy (extension : Extends allowed adjacent) (start : Nat) :
    GreedyChain allowed adjacent (term extension start) := by
  have hstrict (i j : Nat) (hlt : i < j) : term extension start i ≠ term extension start j := by
    cases j with
    | zero => omega
    | succ j =>
      intro he
      apply (chooseNext_spec extension (history extension start j)).1.2.1
      exact (mem_history extension start _ j).mpr ⟨i, by omega, he⟩
  refine ⟨?_, ?_⟩
  · intro i j he
    by_cases hij : i < j
    · exact False.elim (hstrict i j hij he)
    · by_cases hji : j < i
      · exact False.elim (hstrict j i hji he.symm)
      · omega
  · intro n c hc hnot hstep
    refine (chooseNext_spec extension (history extension start n)).2 c ⟨hc, ?_, hstep⟩
    intro hmem
    obtain ⟨i, hi, he⟩ := (mem_history extension start _ _).mp hmem
    exact hnot i hi he

/-- The least-neighbor prescription uniquely determines the infinite chain. -/
theorem term_unique (extension : Extends allowed adjacent) (start : Nat)
    (hstart : allowed start) (a : Nat → Nat)
    (ha0 : a 0 = start) (hrange : ∀ i, allowed (a i))
    (hstep : ∀ i, adjacent (a i) (a (i + 1))) (hg : GreedyChain allowed adjacent a) :
    a = term extension start := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact ha0
    | succ n =>
      have prev : a n = term extension start n := ih n (by omega)
      have g' := term_is_greedy extension start
      apply Nat.le_antisymm
      · apply hg.least n _ (term_allowed extension hstart (n + 1))
        · intro i hi hei
          have same := ih i (by omega)
          have := g'.injective i (n + 1) (same.symm.trans hei)
          omega
        · rw [prev]
          exact term_step extension start n
      · apply g'.least n _ (hrange (n + 1))
        · intro i hi hei
          have same := ih i (by omega)
          have := hg.injective i (n + 1) (same.trans hei)
          omega
        · rw [← prev]
          exact hstep n

end Construct

end A275482

/-!
# Decimal notation for OEIS A275482

Decimal width counts digits in the usual representation with no leading zeroes.
The representation of zero consists of one digit. We define width by successive
division by 10 and verify both directions of the leading-digit block criterion.
-/
namespace A275482Decimal

/-- The number of digits after the leading digit. -/
def exponent (n : Nat) : Nat :=
  if h : n < 10 then 0 else exponent (n / 10) + 1
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

def digits (n : Nat) : Nat := exponent n + 1

def firstDigit (n : Nat) : Nat := n / 10 ^ exponent n

def lastDigit (n : Nat) : Nat := n % 10

/-- Write the ordinary decimal representation of b after that of a. -/
def concatenate (a b : Nat) : Nat := a * 10 ^ digits b + b

@[simp] theorem digits_zero : digits 0 = 1 := by simp [digits, exponent]
@[simp] theorem firstDigit_zero : firstDigit 0 = 0 := by simp [firstDigit]
@[simp] theorem lastDigit_zero : lastDigit 0 = 0 := by simp [lastDigit]
@[simp] theorem concatenate_zero_right (a : Nat) : concatenate a 0 = 10 * a := by
  simp [concatenate, Nat.mul_comm]

theorem digits_pos (n : Nat) : 0 < digits n := by simp [digits]

theorem lastDigit_lt_ten (n : Nat) : lastDigit n < 10 :=
  Nat.mod_lt _ (by decide)

theorem exponent_bounds {n : Nat} (hn : 0 < n) :
    10 ^ exponent n ≤ n ∧ n < 10 ^ (exponent n + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 10
    · rw [exponent, dif_pos h]
      simpa using And.intro (show 1 ≤ n by omega) h
    · have hq : 0 < n / 10 := by omega
      have hlt : n / 10 < n := Nat.div_lt_self hn (by decide)
      obtain ⟨hlo, hhi⟩ := ih (n / 10) hlt hq
      have hsplit := Nat.div_add_mod n 10
      have hrem := Nat.mod_lt n (by decide : 0 < 10)
      rw [exponent, dif_neg h, Nat.pow_succ, Nat.pow_succ]
      constructor <;> omega

theorem exponent_of_bounds {n k : Nat} (hlo : 10 ^ k ≤ n)
    (hhi : n < 10 ^ (k + 1)) : exponent n = k := by
  have hk0 : 0 < (10 : Nat) ^ k := Nat.pow_pos (by decide)
  obtain ⟨lo, hi⟩ := exponent_bounds (by omega : 0 < n)
  rcases Nat.lt_trichotomy (exponent n) k with lt | eq | gt
  · have hpow := Nat.pow_le_pow_right (show (0 : Nat) < 10 by decide)
      (show exponent n + 1 ≤ k by omega)
    omega
  · exact eq
  · have hpow := Nat.pow_le_pow_right (show (0 : Nat) < 10 by decide)
      (show k + 1 ≤ exponent n by omega)
    omega

private theorem block_bounds {d k r : Nat} (hd : 1 ≤ d) (hd9 : d ≤ 9)
    (hr : r < 10 ^ k) : 10 ^ k ≤ d * 10 ^ k + r ∧ d * 10 ^ k + r < 10 ^ (k + 1) := by
  have hlo := Nat.mul_le_mul_right (10 ^ k) hd
  have hhi := Nat.mul_le_mul_right (10 ^ k) (show d + 1 ≤ 10 by omega)
  rw [Nat.one_mul] at hlo
  rw [Nat.add_mul, Nat.one_mul] at hhi
  rw [Nat.pow_succ]
  omega

theorem exponent_of_block {d k r : Nat} (hd : 1 ≤ d) (hd9 : d ≤ 9)
    (hr : r < 10 ^ k) : exponent (d * 10 ^ k + r) = k :=
  exponent_of_bounds (block_bounds hd hd9 hr).1 (block_bounds hd hd9 hr).2

theorem digits_of_block {d k r : Nat} (hd : 1 ≤ d) (hd9 : d ≤ 9)
    (hr : r < 10 ^ k) : digits (d * 10 ^ k + r) = k + 1 := by
  rw [digits, exponent_of_block hd hd9 hr]

theorem firstDigit_of_block {d k r : Nat} (hd : 1 ≤ d) (hd9 : d ≤ 9)
    (hr : r < 10 ^ k) : firstDigit (d * 10 ^ k + r) = d := by
  rw [firstDigit, exponent_of_block hd hd9 hr, Nat.mul_comm d,
    Nat.mul_add_div (Nat.pow_pos (show 0 < (10 : Nat) by decide)),
    Nat.div_eq_of_lt hr, Nat.add_zero]

theorem concatenate_of_block (a : Nat) {d k r : Nat} (hd : 1 ≤ d) (hd9 : d ≤ 9)
    (hr : r < 10 ^ k) :
    concatenate a (d * 10 ^ k + r) = a * 10 ^ (k + 1) + (d * 10 ^ k + r) := by
  rw [concatenate, digits_of_block hd hd9 hr]

theorem firstDigit_bounds {n : Nat} (hn : 0 < n) :
    1 ≤ firstDigit n ∧ firstDigit n ≤ 9 := by
  obtain ⟨hlo, hhi⟩ := exponent_bounds hn
  unfold firstDigit
  have hp : 0 < 10 ^ exponent n := Nat.pow_pos (by decide)
  constructor
  · apply (Nat.le_div_iff_mul_le hp).2
    simpa using hlo
  · have : n / 10 ^ exponent n < 10 := by
      apply (Nat.div_lt_iff_lt_mul hp).2
      simpa [Nat.pow_succ, Nat.mul_comm] using hhi
    omega

/-- A positive number splits into its nonzero leading digit and a shorter tail. -/
theorem leading_block {n : Nat} (hn : 0 < n) :
    ∃ k d r, 1 ≤ d ∧ d ≤ 9 ∧ r < 10 ^ k ∧
      n = d * 10 ^ k + r ∧ firstDigit n = d ∧ digits n = k + 1 := by
  refine ⟨exponent n, firstDigit n, n % 10 ^ exponent n,
    (firstDigit_bounds hn).1, (firstDigit_bounds hn).2,
    Nat.mod_lt _ (Nat.pow_pos (by decide)), ?_, rfl, rfl⟩
  unfold firstDigit
  rw [Nat.mul_comm (n / 10 ^ exponent n)]
  exact (Nat.div_add_mod n (10 ^ exponent n)).symm

/-- The suffix 10*z+ell is short enough below the indicated leading place. -/
theorem tail_bound {k z ell : Nat} (hz : z < 10 ^ k) (hl : ell < 10) :
    10 * z + ell < 10 ^ (k + 1) := by
  rw [Nat.pow_succ]
  omega

/-- Any block with an explicitly imposed final digit has that last digit. -/
theorem lastDigit_of_tail {d k z ell : Nat} (hl : ell < 10) :
    lastDigit (d * 10 ^ (k + 1) + 10 * z + ell) = ell := by
  unfold lastDigit
  have h₁ : (d * 10 ^ (k + 1)) % 10 = 0 := by
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_mod]
    simp
  have h₂ : (10 * z) % 10 = 0 := by
    rw [Nat.mul_mod]
    simp
  rw [Nat.add_mod, Nat.add_mod (d * 10 ^ (k + 1)) (10 * z), h₁, h₂]
  simp [Nat.mod_eq_of_lt hl]

end A275482Decimal

namespace A275482CRT

def Good (p : Nat) : Prop := p = 3 ∨ p = 7 ∨ p = 11 ∨ p = 13

def chooseT (e : Nat) : Nat := if e < 3 then 3 else if e < 7 then 7 else 11

def chooseS (f t : Nat) : Nat :=
  let lo := if f ≤ 3 then 3 else if f ≤ 7 then 7 else 11
  let hi := if f ≤ 3 then 7 else if f ≤ 7 then 11 else 13
  if lo = t then hi else lo

theorem chooseT_spec {e : Nat} (he : e < 10) :
    Good (chooseT e) ∧ e < chooseT e ∧ chooseT e ≤ e + 9 := by
  unfold chooseT
  by_cases h₃ : e < 3
  · simp [h₃, Good]
  · by_cases h₇ : e < 7 <;> simp [h₃, h₇, Good] <;> omega

theorem chooseS_spec {f t : Nat} (hf : f < 10) :
    Good (chooseS f t) ∧ f ≤ chooseS f t ∧ chooseS f t ≤ f + 9 ∧ chooseS f t ≠ t := by
  unfold chooseS
  by_cases h₃ : f ≤ 3
  · by_cases ht : t = 3 <;> simp [h₃, ht, Ne.symm, Good] <;> omega
  · by_cases h₇ : f ≤ 7
    · by_cases ht : t = 7 <;> simp [h₃, h₇, ht, Ne.symm, Good] <;> omega
    · by_cases ht : t = 11 <;> simp [h₃, h₇, ht, Ne.symm, Good] <;> omega

def invTen (p : Nat) : Nat :=
  if p = 3 then 1 else if p = 7 then 5 else if p = 11 then 10 else 4

theorem good_gt_one {p : Nat} (hp : Good p) : 1 < p := by
  rcases hp with rfl | rfl | rfl | rfl <;> decide

theorem invTen_spec {p : Nat} (hp : Good p) : (10 * invTen p) % p = 1 := by
  rcases hp with rfl | rfl | rfl | rfl <;> decide

theorem invPow {p : Nat} (hp : Good p) (l : Nat) :
    (10 ^ l * invTen p ^ l) % p = 1 := by
  rw [← Nat.mul_pow]
  induction l with
  | zero =>
    simp only [Nat.pow_zero]
    exact Nat.mod_eq_of_lt (good_gt_one hp)
  | succ l ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih, invTen_spec hp]
    exact Nat.mod_eq_of_lt (good_gt_one hp)

theorem complement_mod (p x : Nat) (hp : 0 < p) :
    (x + (p - x % p)) % p = 0 := by
  have hlt := Nat.mod_lt x hp
  rw [← Nat.mod_add_div x p]
  have h : x % p + p * (x / p) + (p - (x % p + p * (x / p)) % p) =
      p * (x / p + 1) := by
    have hmod : (x % p + p * (x / p)) % p = x % p := by
      rw [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod, Nat.mod_mod]
    rw [hmod, Nat.mul_succ]
    omega
  rw [h, Nat.mul_mod_right]

def crtFactor (p : Nat) : Nat :=
  if p = 3 then 20020 else if p = 7 then 25740 else if p = 11 then 16380 else 6930

private theorem mod_30030 {p : Nat} (hp : Good p) : p ∣ 30030 := by
  rcases hp with rfl | rfl | rfl | rfl <;> decide

private theorem scale_mod {k j p : Nat} (h : k % p = j % p) (a : Nat) :
    (a*k) % p = (a*j) % p := by
  rw [Nat.mul_mod a k p, Nat.mul_mod a j p, h]

private theorem sum_mod {a b c x y z p : Nat}
    (ha : a % p = x % p) (hb : b % p = y % p) (hc : c % p = z % p) :
    (a+b+c)%p = (x+y+z)%p := by
  rw [Nat.add_mod (a+b) c p, Nat.add_mod (x+y) z p, hc,
    Nat.add_mod a b p, Nat.add_mod x y p, ha, hb]

private theorem linear_mod {A B C X Y Z p : Nat} (a b c : Nat)
    (hA : A % p = X % p) (hB : B % p = Y % p) (hC : C % p = Z % p) :
    (a*A+b*B+c*C)%p = (a*X+b*Y+c*Z)%p :=
  sum_mod (scale_mod hA a) (scale_mod hB b) (scale_mod hC c)

theorem crt_mod {t s : Nat} (ht : Good t) (hs : Good s) (h : t ≠ s)
    (last rt rs : Nat) :
    let x := last * 21021 + rt * crtFactor t + rs * crtFactor s
    x % 10 = last % 10 ∧ x % t = rt % t ∧ x % s = rs % s := by
  rcases ht with rfl | rfl | rfl | rfl <;>
    rcases hs with rfl | rfl | rfl | rfl <;>
    simp [crtFactor] at h ⊢ <;>
    refine ⟨?_, ?_, ?_⟩
  all_goals
    first
    | simpa using linear_mod (X := 1) (Y := 0) (Z := 0) last rt rs (by decide) (by decide) (by decide)
    | simpa using linear_mod (X := 0) (Y := 1) (Z := 0) last rt rs (by decide) (by decide) (by decide)
    | simpa using linear_mod (X := 0) (Y := 0) (Z := 1) last rt rs (by decide) (by decide) (by decide)

theorem placeInBlock (b x : Nat) :
    ∃ a < 30030, (b + a) % 30030 = x % 30030 := by
  refine ⟨(x % 30030 + 30030 - b % 30030) % 30030, Nat.mod_lt _ (by decide), ?_⟩
  have hb := Nat.mod_lt b (by decide : 0 < 30030)
  have hx := Nat.mod_lt x (by decide : 0 < 30030)
  omega

theorem keepResidue {a b p : Nat} (h : a % 30030 = b % 30030) (hp : p ∣ 30030) :
    a % p = b % p := by
  have h' := congrArg (fun k : Nat => k % p) h
  simpa only [Nat.mod_mod_of_dvd _ hp] using h'

theorem lt_powTen (B : Nat) : B + 30030 < 10 ^ (B + 6) := by
  induction B with
  | zero => decide
  | succ B ih =>
    rw [show B + 1 + 6 = (B + 6) + 1 by omega, Nat.pow_succ]
    omega

theorem build {e f : Nat} (he : e < 10) (hf : f < 10) (A m L B : Nat) :
    let t := chooseT e
    let s := chooseS f t
    ∃ k d r c : Nat,
      B < c ∧ 1 ≤ d ∧ d < 10 ∧ r < 10 ^ k ∧ c = d * 10 ^ k + r ∧
      e + d = t ∧ c % 10 + f = s ∧
      (A * 10 ^ (k + 1) + c) % t = 0 ∧ (c * 10 ^ L + m) % s = 0 := by
  dsimp only
  let t := chooseT e
  let s := chooseS f t
  change ∃ k d r c : Nat, B < c ∧ 1 ≤ d ∧ d < 10 ∧ r < 10 ^ k ∧
    c = d * 10 ^ k + r ∧ e+d=t ∧ c%10+f=s ∧
    (A * 10^(k+1)+c)%t=0 ∧ (c*10^L+m)%s=0
  obtain ⟨ht, het, hte⟩ := chooseT_spec he
  obtain ⟨hs, hfs, hsf, hst⟩ := chooseS_spec (t := t) hf
  change Good t at ht
  change Good s at hs
  let k := B + 6
  let d := t - e
  let l := s - f
  have hd : 1 ≤ d ∧ d < 10 := by
    change e < t at het
    change t ≤ e + 9 at hte
    dsimp [d]
    omega
  have hl : l < 10 := by
    change s ≤ f + 9 at hsf
    dsimp [l]
    omega
  let rt := t - (A * 10 ^ (k + 1)) % t
  let rs := (s - m % s) * invTen s ^ L
  let X := l*21021 + rt*crtFactor t + rs*crtFactor s
  obtain ⟨a, ha, hac⟩ := placeInBlock (d * 10 ^ k) X
  let c := d * 10^k + a
  have hcmod : c % 30030 = X % 30030 := hac
  obtain ⟨h10, htm, hsm⟩ := crt_mod ht hs (Ne.symm hst) l rt rs
  have h10' : c % 10 = l :=
    (keepResidue hcmod (by decide : 10 ∣ 30030)).trans (h10.trans (Nat.mod_eq_of_lt hl))
  have ht' : c % t = rt % t := (keepResidue hcmod (mod_30030 ht)).trans htm
  have hs' : c % s = rs % s := (keepResidue hcmod (mod_30030 hs)).trans hsm
  have hlarge : B + 30030 < 10 ^ k := lt_powTen B
  have hmul : 10 ^ k ≤ d * 10 ^ k := by
    simpa using Nat.mul_le_mul_right (10 ^ k) hd.1
  refine ⟨k, d, a, c, by dsimp [c]; omega, hd.1, hd.2, by omega, rfl,
    ?_, ?_, ?_, ?_⟩
  · change e < t at het
    dsimp [d]
    omega
  · rw [h10']
    change f ≤ s at hfs
    dsimp [l]
    omega
  · have ht0 := complement_mod t (A * 10 ^ (k + 1)) (by have := good_gt_one ht; omega)
    change (A * 10 ^ (k + 1) + rt) % t = 0 at ht0
    rw [Nat.add_mod] at ht0 ⊢
    rw [ht']
    exact ht0
  · have hcprod : (c * 10^L) % s = (rs * 10^L) % s := by
      calc
        _ = ((c % s) * (10^L % s)) % s := Nat.mul_mod ..
        _ = ((rs % s) * (10^L % s)) % s := by rw [hs']
        _ = _ := (Nat.mul_mod ..).symm
    have hcomp : (rs*10^L) % s = (s - m % s) % s := by
      dsimp [rs]
      rw [Nat.mul_assoc, Nat.mul_comm (invTen s ^ L), Nat.mul_mod, invPow hs, Nat.mul_one, Nat.mod_mod]
    have hm := complement_mod s m (by have := good_gt_one hs; omega)
    rw [Nat.add_comm] at hm
    rw [Nat.add_mod] at hm ⊢
    rw [hcprod, hcomp]
    exact hm

end A275482CRT

namespace A275482

open A275482Decimal

/-- The sum of the two boundary digits is a positive divisor of the concatenation. -/
def Adjacent (a b : Nat) : Prop :=
  let divisor := lastDigit a + firstDigit b
  0 < divisor ∧ divisor ∣ concatenate a b

private theorem firstDigit_lt_ten (m : Nat) : firstDigit m < 10 := by
  cases m with
  | zero => simp
  | succ m => have := (firstDigit_bounds (n := m + 1) (by omega)).2; omega

private theorem orderedBridge {e : Nat} (he : e < 10) (A target bound : Nat) :
    let t := A275482CRT.chooseT e
    ∃ middle, bound < middle ∧ 0 < middle ∧ Adjacent middle target ∧
      ∀ current, lastDigit current = e → current % t = A % t → Adjacent current middle := by
  let t := A275482CRT.chooseT e
  let f := firstDigit target
  let s := A275482CRT.chooseS f t
  have hf : f < 10 := firstDigit_lt_ten target
  have ht := (A275482CRT.chooseT_spec he).1
  have hs := (A275482CRT.chooseS_spec (t := t) hf).1
  obtain ⟨k, d, r, middle, hlarge, hd, hd10, hr, hm, htDigits, hsDigits, htMod, hsMod⟩ :=
    A275482CRT.build he hf A target (digits target) bound
  have hd9 : d ≤ 9 := by omega
  have hfirst : firstDigit middle = d := by
    rw [hm]
    exact firstDigit_of_block hd hd9 hr
  have hlen : digits middle = k + 1 := by
    rw [hm]
    exact digits_of_block hd hd9 hr
  refine ⟨middle, hlarge, by omega, ?_, ?_⟩
  · unfold Adjacent A275482Decimal.lastDigit
    change 0 < middle % 10 + f ∧ (middle % 10 + f) ∣ concatenate middle target
    rw [hsDigits]
    refine ⟨Nat.lt_trans (by decide : 0 < 1) (A275482CRT.good_gt_one hs), ?_⟩
    exact Nat.dvd_iff_mod_eq_zero.mpr hsMod
  · intro current hlast hresidue
    unfold Adjacent
    dsimp only
    rw [hlast, hfirst, htDigits, concatenate, hlen]
    refine ⟨by have := A275482CRT.good_gt_one ht; omega, Nat.dvd_iff_mod_eq_zero.mpr ?_⟩
    rw [Nat.add_mod (current * 10 ^ (k + 1)) middle t,
      Nat.mul_mod current (10 ^ (k + 1)) t, hresidue,
      ← Nat.mul_mod A (10 ^ (k + 1)) t, ← Nat.add_mod]
    exact htMod

private theorem extension {allowed : Nat → Prop} (includePositive : ∀ m, 0 < m → allowed m) :
    Extends allowed Adjacent := by
  intro current bound
  obtain ⟨middle, hlarge, hpos, _, hstep⟩ :=
    orderedBridge (lastDigit_lt_ten current) current 1 bound
  exact ⟨middle, hlarge, includePositive middle hpos, hstep current rfl rfl⟩

private theorem complete {allowed : Nat → Prop} (includePositive : ∀ m, 0 < m → allowed m)
    {a : Nat → Nat} (g : GreedyChain allowed Adjacent a) :
    ∀ target, allowed target → ∃ n, a n = target := by
  apply surjective_of_bridges g
  intro target _ bound
  have all : Frequent (fun _ => True) := fun n => ⟨n, Nat.le_refl n, trivial⟩
  obtain ⟨e, he, heOften⟩ := frequent_color (fun n => lastDigit (a n)) 9 all
    (fun n _ => by have := lastDigit_lt_ten (a n); omega)
  let t := A275482CRT.chooseT e
  have ht : 0 < t := by
    have := A275482CRT.good_gt_one (A275482CRT.chooseT_spec (e := e) (by omega)).1
    omega
  obtain ⟨A, hA, hAOften⟩ := frequent_color (fun n => a n % t) (t - 1) heOften
    (fun n _ => by have := Nat.mod_lt (a n) ht; omega)
  obtain ⟨middle, hlarge, hm, htarget, hcurrent⟩ := orderedBridge (e := e) (by omega) A target bound
  refine ⟨middle, hlarge, includePositive middle hm, htarget, hAOften.mono ?_⟩
  intro n hn
  apply hcurrent (a n) hn.1.2
  exact hn.2.trans (Nat.mod_eq_of_lt (by omega : A < t)).symm

/-- Greedy sequence using the OEIS comment's nonnegative-integer domain. -/
noncomputable def nonnegativeSequence : Nat → Nat :=
  term (extension (allowed := fun _ => True) (fun _ _ => trivial)) 1

/-- Greedy sequence using the positive-integer domain of the OEIS table and program. -/
noncomputable def positiveSequence : Nat → Nat :=
  term (extension (allowed := fun m => 0 < m) (fun _ h => h)) 1

theorem nonnegative_initial : nonnegativeSequence 0 = 1 := by rfl
theorem positive_initial : positiveSequence 0 = 1 := by rfl

theorem nonnegative_greedy : GreedyChain (fun _ => True) Adjacent nonnegativeSequence :=
  term_is_greedy _ _

theorem positive_greedy : GreedyChain (fun m => 0 < m) Adjacent positiveSequence :=
  term_is_greedy _ _

theorem nonnegative_steps (n : Nat) : Adjacent (nonnegativeSequence n) (nonnegativeSequence (n+1)) :=
  term_step _ _ _

theorem positive_steps (n : Nat) : Adjacent (positiveSequence n) (positiveSequence (n+1)) :=
  term_step _ _ _

theorem nonnegative_second : nonnegativeSequence 1 = 0 := by
  have h := nonnegative_greedy.least 0 0 trivial (by
    intro i hi
    have : i = 0 := by omega
    rw [this, nonnegative_initial]
    decide) (by rw [nonnegative_initial]; simp [Adjacent, lastDigit])
  change nonnegativeSequence 1 ≤ 0 at h
  omega

theorem positive_second : positiveSequence 1 = 2 := by
  have h := positive_greedy.least 0 2 (by decide) (by
    intro i hi
    have : i = 0 := by omega
    rw [this, positive_initial]
    decide) (by
      rw [positive_initial]
      have e : exponent 2 = 0 := by simp [exponent]
      simp [Adjacent, firstDigit, lastDigit, concatenate, digits, e])
  change positiveSequence 1 ≤ 2 at h
  have hp : 0 < positiveSequence 1 := term_allowed _ (by decide) _
  have hne : positiveSequence 1 ≠ 1 := by
    intro he
    have := positive_greedy.injective 1 0 (he.trans positive_initial.symm)
    omega
  omega

theorem nonnegative_permutation :
    (∀ i j, nonnegativeSequence i = nonnegativeSequence j → i = j) ∧
    ∀ m, ∃ n, nonnegativeSequence n = m :=
  ⟨nonnegative_greedy.injective, fun m => complete (fun _ _ => trivial) nonnegative_greedy m trivial⟩

theorem positive_permutation :
    (∀ n, 0 < positiveSequence n) ∧
    (∀ i j, positiveSequence i = positiveSequence j → i = j) ∧
    ∀ m, 0 < m → ∃ n, positiveSequence n = m :=
  ⟨term_allowed _ (by decide), positive_greedy.injective,
    complete (fun _ h => h) positive_greedy⟩

end A275482

#print axioms A275482.nonnegative_permutation
#print axioms A275482.positive_permutation
