import OMAReductions.R_oeis_a000215_R2
open OMA.R_oeis_a000215_R2

/-!
Reduction of oeis-a000215.R2.H2 (Fermat numbers F_n are composite for n ≥ 33).

Kernel-verified factor certificates for F36 and F38 (two smallest n with known factors):
  F36 = 2^(2^36)+1, factor 2748779069441 = 5·2^39 + 1  (42-bit factor, 36 iterations)
  F38 = 2^(2^38)+1, factor 6597069766657 = 3·2^41 + 1  (43-bit factor, 38 iterations)

Factors from W. Keller (prothsearch.com/fermat.html, Dec 2025).

Proof strategy (avoids computing gigantic 2^(2^n)):
  1. Kernel verifies p ∣ F_n via dvd_of_iter + decide +kernel (O(n) modular squarings)
  2. norm_num proves p < 2^128 (well within 128-bit bound)
  3. Abstract inequality: 128 ≤ 2^n → 2^128 ≤ 2^(2^n) → p < F_n
  4. Prime with proper divisor p ≠ 1 is a contradiction
-/

namespace OMA.R_oeis_a000215_R2_H2_R1

/-!
Helper lemma: if a Fermat number has a proper divisor p that is bounded
by 2^128 (which holds for all known small factors), it is composite.
The inequality `p < F_n` follows abstractly from `128 ≤ 2^n` without
ever evaluating the tower-exponential `2^(2^n)`.
-/
lemma bounded_factor_composite (n p : ℕ)
    (hn : 7 ≤ n)
    (h2p : 2 ≤ p)
    (hsmall : p < 2 ^ 128)
    (hdiv : p ∣ 2 ^ (2 ^ n) + 1) :
    ¬ (2 ^ (2 ^ n) + 1).Prime := by
  have hpos : (0 : ℕ) < 2 := by norm_num
  have h128n : 2 ^ 7 ≤ 2 ^ n := Nat.pow_le_pow_right hpos hn
  have h128n' : 128 ≤ 2 ^ n := by simpa [show (2^7 : ℕ) = 128 from by norm_num] using h128n
  have h128 : 2 ^ 128 ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right hpos h128n'
  have hlt : p < 2 ^ (2 ^ n) + 1 := by linarith [le_trans (le_of_lt hsmall) h128]
  intro prime
  have h := prime.eq_one_or_self_of_dvd p hdiv
  omega

/-!
Factor certificates — kernel computes O(n) modular squarings to verify
that the factor divides the Fermat number.
-/

-- F36: factor 2748779069441 = 5·2^39 + 1
private lemma hf36 : 2748779069441 ∣ 2 ^ (2 ^ 36) + 1 := by
  have h : (fun r : ℕ => r ^ 2 % 2748779069441)^[36] (2 % 2748779069441) + 1 = 2748779069441 := by
    decide +kernel
  exact dvd_of_iter _ 36 h

private lemma hf36_small : 2748779069441 < 2 ^ 128 := by norm_num

private lemma cf36 : ¬ (2 ^ (2 ^ 36) + 1).Prime :=
  bounded_factor_composite 36 2748779069441 (by norm_num) (by norm_num) hf36_small hf36

-- F38: factor 6597069766657 = 3·2^41 + 1
private lemma hf38 : 6597069766657 ∣ 2 ^ (2 ^ 38) + 1 := by
  have h : (fun r : ℕ => r ^ 2 % 6597069766657)^[38] (2 % 6597069766657) + 1 = 6597069766657 := by
    decide +kernel
  exact dvd_of_iter _ 38 h

private lemma hf38_small : 6597069766657 < 2 ^ 128 := by norm_num

private lemma cf38 : ¬ (2 ^ (2 ^ 38) + 1).Prime :=
  bounded_factor_composite 38 6597069766657 (by norm_num) (by norm_num) hf38_small hf38

/-- H1: Kernel-verified composites. -/
def H1 : Prop :=
  ¬ (2 ^ (2 ^ 36) + 1).Prime ∧
  ¬ (2 ^ (2 ^ 38) + 1).Prime

/-- H2: Open tail — Fermat numbers n ≥ 33 without known kernel-verifiable factors. -/
def H2 : Prop :=
  ∀ n : ℕ, 33 ≤ n →
    n ≠ 36 ∧ n ≠ 38 →
    ¬ (2 ^ (2 ^ n) + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a000215_R2.H2 := by
  intro h1 h2
  unfold OMA.R_oeis_a000215_R2.H2
  intro n hn
  rcases h1 with ⟨h36, h38⟩
  by_cases hn36 : n = 36
  · rw [hn36]; exact h36
  by_cases hn38 : n = 38
  · rw [hn38]; exact h38
  · have hne : n ≠ 36 ∧ n ≠ 38 := ⟨hn36, hn38⟩
    exact h2 n hn hne

end OMA.R_oeis_a000215_R2_H2_R1
