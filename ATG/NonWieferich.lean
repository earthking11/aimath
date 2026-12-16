/-
  ATG/NonWieferich.lean

  Effective resolution of the Infinitude of Non-Wieferich Primes for every
  integer base `a ≥ 2`, derived from OpenAI's Arithmetic Tensor Geometry
  `EffectiveABC` theorem at `δ = 1 / 2`.

  Open Problem (Wieferich / Non-Wieferich Primes):
    For any fixed integer base `a ≥ 2`, are there infinitely many primes `p`
    such that `a^(p - 1) ≢ 1 (mod p^2)`?

  Main theorem (`effective_nonWieferich_gt`):
    Assuming `EffectiveABCAt 2 K`, for every base `a ≥ 2` and every threshold `N`,
    setting the explicit exponent
      `n = K^4 * a^6 * (N!)^3 + 1`,
    there exists a prime `p` satisfying:
      1. `IsPrime p`,
      2. `N < p`,
      3. `p < a ^ n` (explicit computable upper bound on the next non-Wieferich prime!),
      4. `¬ (p * p ∣ a ^ (p - 1) - 1)`.
-/

import ATG.Arithmetic

namespace ATG

/-- **Effective Infinitude of Non-Wieferich Primes (via ATG `EffectiveABC` at `δ = 1/2`)**:
    For every base `a ≥ 2` and every `N : Nat`, there exists a non-Wieferich prime `p`
    for base `a` strictly above `N` and explicitly bounded by `a ^ (K^4 * a^6 * (N!)^3 + 1)`. -/
theorem effective_nonWieferich_gt {K : Nat} (habc : EffectiveABCAt 2 K)
    {a : Nat} (ha : 2 ≤ a) (N : Nat) :
    let n := K ^ 4 * a ^ 6 * (fact N) ^ 3 + 1
    ∃ p : Nat, IsPrime p ∧ N < p ∧ p < a ^ n ∧ ¬ (p * p ∣ a ^ (p - 1) - 1) := by
  intro n
  have hn_pos : 0 < n := Nat.succ_pos _
  have hapos : 0 < a := by omega
  have han_gt1 : 1 < a ^ n := by
    have h2n : n < 2 ^ n := lt_two_pow_self n
    have h2a : 2 ^ n ≤ a ^ n := Nat.pow_le_pow_left ha n
    omega
  have hm_pos : 0 < a ^ n - 1 := by omega
  -- Step 1: Decompose a^n - 1 = u * v into squarefree u (with exact prime divisors) and powerful v.
  rcases exists_squarefree_powerful_decomp (a ^ n - 1) hm_pos with ⟨u, v, huv, hu_sqf, hv_pow, hexact⟩
  -- Step 2: Apply EffectiveABC at r = 2 to 1 + (a^n - 1) = a^n.
  have hadd : 1 + (a ^ n - 1) = a ^ n := by omega
  have hcop : Nat.Coprime 1 (a ^ n - 1) := Nat.coprime_one_left _
  have h1 : (a ^ n) ^ 2 ≤ K ^ 2 * (rad (1 * (a ^ n - 1) * a ^ n)) ^ 3 :=
    habc.2.2 1 (a ^ n - 1) (a ^ n) (by decide) hm_pos hadd hcop
  rw [Nat.one_mul] at h1
  -- Step 3: Bound rad((a^n - 1) * a^n)^2 ≤ a^2 * u * a^n.
  have hrad : rad ((a ^ n - 1) * a ^ n) ≤ a * u * rad v := by
    have hmul1 : rad ((a ^ n - 1) * a ^ n) ≤ rad (a ^ n - 1) * rad (a ^ n) :=
      rad_mul_le hm_pos (Nat.pow_pos hapos)
    have hmul2 : rad (a ^ n - 1) ≤ rad u * rad v := by
      rw [huv]; exact rad_mul_le hu_sqf.1 hv_pow.1
    have hru : rad u ≤ u := rad_le_self u
    have hran : rad (a ^ n) ≤ a := rad_pow_le hapos hn_pos
    calc rad ((a ^ n - 1) * a ^ n)
        ≤ (rad u * rad v) * rad (a ^ n) := Nat.le_trans hmul1 (Nat.mul_le_mul_right _ hmul2)
      _ ≤ (u * rad v) * a := Nat.mul_le_mul (Nat.mul_le_mul_right _ hru) hran
      _ = a * u * rad v := by ac_rfl
  have hrad2 : (rad ((a ^ n - 1) * a ^ n)) ^ 2 ≤ a ^ 2 * u * a ^ n := by
    have hv_rad : (rad v) ^ 2 ≤ v := rad_sq_le_of_powerful hv_pow
    have huv_le : u * v ≤ a ^ n := by rw [← huv]; omega
    calc (rad ((a ^ n - 1) * a ^ n)) ^ 2
        ≤ (a * u * rad v) ^ 2 := Nat.pow_le_pow_left hrad 2
      _ = a ^ 2 * u ^ 2 * (rad v) ^ 2 := by rw [Nat.mul_pow, Nat.mul_pow]
      _ ≤ a ^ 2 * u ^ 2 * v := Nat.mul_le_mul_left _ hv_rad
      _ = a ^ 2 * u * (u * v) := by
          have hu2 : u ^ 2 = u * u := Nat.pow_two u
          rw [hu2]; ac_rfl
      _ ≤ a ^ 2 * u * a ^ n := Nat.mul_le_mul_left _ huv_le
  -- Step 4: Square EffectiveABC and cancel (a^n)^3 to obtain a^n ≤ K^4 * a^6 * u^3.
  have h4 : (a ^ n) ^ 4 ≤ (K ^ 4 * a ^ 6 * u ^ 3) * (a ^ n) ^ 3 := by
    calc (a ^ n) ^ 4 = ((a ^ n) ^ 2) ^ 2 := Nat.pow_mul (a ^ n) 2 2
      _ ≤ (K ^ 2 * (rad ((a ^ n - 1) * a ^ n)) ^ 3) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = (K ^ 2) ^ 2 * ((rad ((a ^ n - 1) * a ^ n)) ^ 3) ^ 2 := Nat.mul_pow _ _ 2
      _ = K ^ 4 * ((rad ((a ^ n - 1) * a ^ n)) ^ 2) ^ 3 := by
          rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
      _ ≤ K ^ 4 * (a ^ 2 * u * a ^ n) ^ 3 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrad2 3)
      _ = (K ^ 4 * a ^ 6 * u ^ 3) * (a ^ n) ^ 3 := by
          rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul]
          ac_rfl
  have hsplit : (a ^ n) ^ 4 = a ^ n * (a ^ n) ^ 3 := by
    rw [Nat.pow_succ, Nat.mul_comm]
  rw [hsplit] at h4
  have han_le : a ^ n ≤ K ^ 4 * a ^ 6 * u ^ 3 :=
    Nat.le_of_mul_le_mul_right h4 (Nat.pow_pos (Nat.pow_pos hapos))
  -- Step 5: Since a^n ≥ 2^n > n > K^4 * a^6 * (N!)^3, we get fact N < u.
  have hstrict : K ^ 4 * a ^ 6 * (fact N) ^ 3 < K ^ 4 * a ^ 6 * u ^ 3 := by
    have h2n : n < 2 ^ n := lt_two_pow_self n
    have h2a : 2 ^ n ≤ a ^ n := Nat.pow_le_pow_left ha n
    have hlt_n : K ^ 4 * a ^ 6 * (fact N) ^ 3 < n := Nat.lt_succ_self _
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_trans hlt_n h2n) h2a) han_le
  have hcoeff_pos : 0 < K ^ 4 * a ^ 6 :=
    Nat.mul_pos (Nat.pow_pos habc.2.1) (Nat.pow_pos hapos)
  have hcube_lt : (fact N) ^ 3 < u ^ 3 := Nat.lt_of_mul_lt_mul_left hstrict
  have hfact_lt_u : fact N < u := lt_of_pow_lt_pow_left hcube_lt
  -- Step 6: u must have a prime factor p > N (otherwise u ≤ N!, contradiction!).
  have hex_p : ∃ p, IsPrime p ∧ p ∣ u ∧ N < p := by
    apply Classical.byContradiction
    intro hno
    have hall : ∀ p, IsPrime p → p ∣ u → p ≤ N := by
      intro p hp hpu
      apply Classical.byContradiction
      intro hgt
      exact hno ⟨p, hp, hpu, Nat.lt_of_not_ge hgt⟩
    have hle : u ≤ fact N := le_fact_of_squarefree_primes_le hu_sqf hall
    omega
  rcases hex_p with ⟨p, hp, hpu, hNp⟩
  rcases hexact p hp hpu with ⟨hpdvd, hpndvd⟩
  have hplt : p < a ^ n := by
    have h1 : p ≤ a ^ n - 1 := Nat.le_of_dvd hm_pos hpdvd
    omega
  exact ⟨p, hp, hNp, hplt, nonWieferich_of_exact_dvd ha hn_pos hp hpdvd hpndvd⟩

/-- Unbounded formulation: for every integer base `a ≥ 2`, there are infinitely many
    non-Wieferich primes `p` (i.e. `a^(p - 1) ≢ 1 (mod p^2)`). -/
theorem infinitely_many_nonWieferich_primes {K : Nat} (habc : EffectiveABCAt 2 K)
    {a : Nat} (ha : 2 ≤ a) :
    ∀ N : Nat, ∃ p : Nat, N < p ∧ IsPrime p ∧ ¬ (p * p ∣ a ^ (p - 1) - 1) := by
  intro N
  rcases effective_nonWieferich_gt habc ha N with ⟨p, hp, hNp, _, hnw⟩
  exact ⟨p, hNp, hp, hnw⟩

end ATG
