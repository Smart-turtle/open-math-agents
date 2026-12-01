import OMAReductions.R_oeis_a000215_R2

-- Reduction oeis-a000215.R3 of A000215: splits R2.H3 by index class so that the
-- finite (but huge-index) open cases F20/F24 are isolated from the completely
-- open tail n ≥ 33.
-- Credit: @Smart-turtle

namespace OMA.R_oeis_a000215_R3
open OMA.R_oeis_a000215_R2

-- If F_20 is a product of two primes, the smaller one must be below the RHS bound.
-- Same for F_24. These are huge (≈ 10^3945 and ≈ 10^15782 digits) so no factor
-- is known, but Pepin's test (R2.H1) proves both are composite.
-- cube_bound already handles any F_n with ≥ 3 prime factors, so only the
-- semiprime case needs a direct bound.
def H1 : Prop :=
    (∀ p q : ℕ, p.Prime → q.Prime → p ≤ q →
      p * q = 2 ^ (2 ^ 20) + 1 → p < 3 * 2 ^ ((2 ^ 20) / 2 - 20 - 2)) ∧
    (∀ p q : ℕ, p.Prime → q.Prime → p ≤ q →
      p * q = 2 ^ (2 ^ 24) + 1 → p < 3 * 2 ^ ((2 ^ 24) / 2 - 24 - 2))

-- The open tail: for every n ≥ 33, if F_n is composite and happens to be a
-- product of two primes, the smaller one must be below the RHS bound.
-- Combined with R2.H2 (no Fermat primes for n ≥ 33) and cube_bound, this
-- yields the minFac bound for all n ≥ 33.
def H2 : Prop := ∀ n p q : ℕ, 33 ≤ n → p.Prime → q.Prime → p ≤ q →
    p * q = 2 ^ (2 ^ n) + 1 → p < 3 * 2 ^ ((2 ^ n) / 2 - n - 2)

theorem main : H1 → H2 → R2.H3 := by
  intro h1 h2 n p q hn hp hq hpq prod
  rcases hn with rfl | rfl | tail
  · exact h1.1 p q hp hq hpq prod
  · exact h1.2 p q hp hq hpq prod
  · exact h2 n p q tail hp hq hpq prod

end OMA.R_oeis_a000215_R3
