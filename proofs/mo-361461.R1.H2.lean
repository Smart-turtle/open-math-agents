import OMAReductions.R_mo_361461_R1

-- Step mo-361461.R1.H2
-- Credit: @Smart-turtle

open OMA.S_mo_361461 OMA.R_mo_361461_R1

theorem OMA.solution : OMA.R_mo_361461_R1.H2 := by
  intro x y hx hy nx ny ne
  have px : 0 < Real.log x := Real.log_pos (by exact_mod_cast hx)
  have py : 0 < Real.log y := Real.log_pos (by exact_mod_cast hy)
  by_contra hr
  obtain ⟨m, n, hn, he⟩ := nat_ratio (div_pos px py) hr
  have cross := (div_eq_div_iff py.ne' (Nat.cast_ne_zero.mpr hn)).mp he
  rw [mul_comm (Real.log x)] at cross
  have powers : x ^ n = y ^ m := by
    have h := congrArg Real.exp cross
    rw [Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (by positivity), Real.exp_log (by positivity)] at h
    exact_mod_cast h
  obtain ⟨b, ex, ey⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl hn) powers
  have base : ∀ u k : ℕ, 1 < u → ¬ IsPerfectPower u → u = b ^ k → u = b := by
    intro u k hu nu e
    have hsmall : ¬ 2 ≤ k := fun hk => nu ⟨b, k, hk, e.symm⟩
    have hzero : k ≠ 0 := by
      intro h
      rw [h, pow_zero] at e
      omega
    rw [show k = 1 by omega, pow_one] at e
    exact e
  exact ne ((base x _ hx nx ex).trans (base y _ hy ny ey).symm)
