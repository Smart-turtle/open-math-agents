import OMAStatements.S_mo_81729
import Mathlib

-- mo-81729: for n >= 2 the Mersenne number m = 2^n - 1 is congruent to 3 mod 4.
-- Hence m is never a square. A composite m therefore has four distinct divisors
-- 1, p, k, m where p is its least prime factor and m = p * k with p != k.
-- So m.divisors.card <= 3 forces m to be prime; the converse is Prime.divisors.

theorem OMA.solution : type_of% @OMA.S_mo_81729.main := by
  intro n hn
  let m := 2 ^ n - 1
  have hpow : 2 ^ n = 4 * 2 ^ (n - 2) := by
    calc
      2 ^ n = 2 ^ ((n - 2) + 2) := by congr 1; omega
      _ = 2 ^ (n - 2) * 2 ^ 2 := by rw [pow_add]
      _ = 4 * 2 ^ (n - 2) := by ring
  have htpos : 0 < 2 ^ (n - 2) := by positivity
  have hm_eq : m = 4 * (2 ^ (n - 2) - 1) + 3 := by
    dsimp [m]
    rw [hpow]
    omega
  have hm_mod : m % 4 = 3 := by
    rw [hm_eq]
    omega
  have hm_ge3 : 3 ≤ m := by rw [hm_eq]; omega
  have hm_ne0 : m ≠ 0 := by omega
  have hm_ne1 : m ≠ 1 := by omega
  change m.divisors.card ≤ 3 ↔ Nat.Prime m
  constructor
  · intro hcard
    by_contra hnp
    let p := m.minFac
    have hp_prime : Nat.Prime p := Nat.minFac_prime hm_ne1
    have hp_dvd : p ∣ m := Nat.minFac_dvd m
    have hp2 : 2 ≤ p := hp_prime.two_le
    obtain ⟨k, hk⟩ := hp_dvd
    have hk_ne0 : k ≠ 0 := by
      intro h; subst k; simp at hk; omega
    have hk_ne1 : k ≠ 1 := by
      intro h
      subst k
      simp at hk
      apply hnp
      rw [hk]
      exact hp_prime
    have hk2 : 2 ≤ k := by omega
    have hp_lt_m : p < m := by rw [hk]; nlinarith
    have hk_lt_m : k < m := by rw [hk]; nlinarith
    by_cases heq : p = k
    · have hm_sq : m = p ^ 2 := by rw [hk, heq]; ring
      by_cases hpe : p % 2 = 0
      · obtain ⟨q, hq⟩ : ∃ q, p = 2 * q := by
          use p / 2
          omega
        have hm_form : m = 4 * (q ^ 2) := by rw [hm_sq, hq]; ring
        have hmod0 : m % 4 = 0 := by rw [hm_form]; omega
        omega
      · obtain ⟨q, hq⟩ : ∃ q, p = 2 * q + 1 := by
          use p / 2
          omega
        have hm_form : m = 4 * (q ^ 2 + q) + 1 := by rw [hm_sq, hq]; ring
        have hmod1 : m % 4 = 1 := by rw [hm_form]; omega
        omega
    · have hsub : ({1, p, k, m} : Finset ℕ) ⊆ m.divisors := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact Nat.one_mem_divisors.mpr hm_ne0
        · exact Nat.mem_divisors.mpr ⟨⟨k, hk⟩, hm_ne0⟩
        · exact Nat.mem_divisors.mpr ⟨⟨p, by rw [hk]; ring⟩, hm_ne0⟩
        · exact Nat.mem_divisors.mpr ⟨dvd_rfl, hm_ne0⟩
      have h1p : 1 ≠ p := by omega
      have h1k : 1 ≠ k := by omega
      have h1m : 1 ≠ m := by omega
      have hpm : p ≠ m := hp_lt_m.ne
      have hkm : k ≠ m := hk_lt_m.ne
      have h4 : ({1, p, k, m} : Finset ℕ).card = 4 := by
        simp [h1p, h1k, h1m, heq, hpm, hkm]
      have hle : 4 ≤ m.divisors.card := by
        rw [← h4]
        exact Finset.card_le_card hsub
      omega
  · intro hp
    have h1m : 1 ≠ m := by omega
    rw [Nat.Prime.divisors hp]
    simp [h1m]
