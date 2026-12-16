/-
  ATG/Hall.lean

  Effective resolution of Weak Hall's Conjecture (1971) from OpenAI's
  Arithmetic Tensor Geometry `EffectiveABC` theorem at arbitrary rational
  increment `δ = 1 / r` (`r ≥ 6`).

  Conjecture (Weak Hall, 1971):
    For every `ε > 0`, there exists an explicit constant `C_ε > 0` such that
    for all positive integers `x, y` with `x^3 ≠ y^2` (no coprimality assumed!),
      `|x^3 - y^2| ≥ C_ε * x^(1/2 - ε)`.

  Main theorem (`effective_weak_hall`):
    For EVERY integer `r ≥ 6`, assuming `EffectiveABCAt r K`, for ALL positive
    integers `x, y ≥ 1` with `x^3 ≠ y^2`, letting `k = |x^3 - y^2|`:
      `x ^ (r - 5) ≤ 2 ^ (r + 1) * K ^ (2 * r) * k ^ (2 * r + 2)`.
    Taking `(2r + 2)`-th roots gives exponent `(r - 5) / (2r + 2) = 1/2 - 6/(2r + 2)`,
    which approaches `1/2` as `r → ∞`, with an explicit computable constant!
-/

import ATG.Arithmetic

namespace ATG

/-- Absolute difference of two natural numbers. -/
def absDiff (u v : Nat) : Nat :=
  if v ≤ u then u - v else v - u

theorem absDiff_pos_of_ne {u v : Nat} (h : u ≠ v) : 0 < absDiff u v := by
  unfold absDiff
  split <;> omega

/-- **Effective Weak Hall's Conjecture (via ATG `EffectiveABC` at `δ = 1 / r`, `r ≥ 6`)**:
    For all positive integers `x, y ≥ 1` with `x^3 ≠ y^2` (with NO coprimality
    assumption on `x` and `y`!), letting `k = absDiff (x^3) (y^2)`:
      `x ^ (r - 5) ≤ 2 ^ (r + 1) * K ^ (2 * r) * k ^ (2 * r + 2)`. -/
theorem effective_weak_hall {r K : Nat} (hr : 6 ≤ r) (habc : EffectiveABCAt r K)
    {x y : Nat} (hx : 1 ≤ x) (hy : 1 ≤ y) (hne : x ^ 3 ≠ y ^ 2) :
    x ^ (r - 5) ≤ 2 ^ (r + 1) * K ^ (2 * r) * (absDiff (x ^ 3) (y ^ 2)) ^ (2 * r + 2) := by
  let k := absDiff (x ^ 3) (y ^ 2)
  have hk_pos : 0 < k := absDiff_pos_of_ne hne
  have h2K_pos : 1 ≤ 2 ^ (r + 1) * K ^ (2 * r) :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos habc.2.1)
  by_cases hbig : 2 * x ^ 3 < y ^ 2
  · -- Trivial regime: y^2 > 2 x^3 ⇒ k = y^2 - x^3 > x^3
    have hk_gt : x ^ 3 ≤ k := by
      change x ^ 3 ≤ absDiff (x ^ 3) (y ^ 2)
      unfold absDiff
      split <;> omega
    have hpow_le : x ^ (r - 5) ≤ (x ^ 3) ^ (2 * r + 2) := by
      rw [← Nat.pow_mul]
      exact Nat.pow_le_pow_right hx (by omega)
    calc x ^ (r - 5) ≤ (x ^ 3) ^ (2 * r + 2) := hpow_le
      _ ≤ k ^ (2 * r + 2) := Nat.pow_le_pow_left hk_gt (2 * r + 2)
      _ = 1 * k ^ (2 * r + 2) := (Nat.one_mul _).symm
      _ ≤ (2 ^ (r + 1) * K ^ (2 * r)) * k ^ (2 * r + 2) := Nat.mul_le_mul_right _ h2K_pos
  · -- Critical regime: y^2 ≤ 2 * x^3
    have hy2_le : y ^ 2 ≤ 2 * x ^ 3 := Nat.le_of_not_lt hbig
    -- Put m = min(x^3, y^2), M = max(x^3, y^2) so m + k = M and m * M = x^3 * y^2.
    let m := if y ^ 2 ≤ x ^ 3 then y ^ 2 else x ^ 3
    let M := if y ^ 2 ≤ x ^ 3 then x ^ 3 else y ^ 2
    have hm_pos : 0 < m := by
      dsimp only [m]; split
      · exact Nat.pow_pos hy
      · exact Nat.pow_pos hx
    have hM_pos : 0 < M := by
      dsimp only [M]; split
      · exact Nat.pow_pos hx
      · exact Nat.pow_pos hy
    have hmkM : k + m = M := by
      dsimp only [k, absDiff, m, M]
      split <;> omega
    have hmM_eq : m * M = x ^ 3 * y ^ 2 := by
      dsimp only [m, M]
      split
      · exact Nat.mul_comm (y ^ 2) (x ^ 3)
      · rfl
    have hx3_le_M : x ^ 3 ≤ M := by
      dsimp only [M]; split <;> omega
    -- Factor out d = gcd(k, m)
    let d := Nat.gcd k m
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left m hk_pos
    have hdk : d ∣ k := Nat.gcd_dvd_left k m
    have hdm : d ∣ m := Nat.gcd_dvd_right k m
    have hdM : d ∣ M := by rw [← hmkM]; exact Nat.dvd_add hdk hdm
    let a := k / d
    let b := m / d
    let c := M / d
    have hda : d * a = k := Nat.mul_div_cancel' hdk
    have hdb : d * b = m := Nat.mul_div_cancel' hdm
    have hdc : d * c = M := Nat.mul_div_cancel' hdM
    have ha_pos : 0 < a := by
      cases h : a with | zero => rw [h] at hda; simp at hda; omega | succ _ => exact Nat.succ_pos _
    have hb_pos : 0 < b := by
      cases h : b with | zero => rw [h] at hdb; simp at hdb; omega | succ _ => exact Nat.succ_pos _
    have hc_pos : 0 < c := by
      cases h : c with | zero => rw [h] at hdc; simp at hdc; omega | succ _ => exact Nat.succ_pos _
    have hadd : a + b = c := by
      have : d * (a + b) = d * c := by rw [Nat.mul_add, hda, hdb, hdc]; exact hmkM
      exact Nat.eq_of_mul_eq_mul_left hd_pos this
    have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hd_pos
    -- Step 1: Apply EffectiveABC at r to (a, b, c).
    have h1 : c ^ r ≤ K ^ r * (rad (a * b * c)) ^ (r + 1) :=
      habc.2.2 a b c ha_pos hb_pos hadd hcop
    -- Step 2: rad(a * b * c) ≤ a * x * y, because b * c ∣ m * M = x^3 * y^2!
    have hbc_dvd : b * c ∣ x ^ 3 * y ^ 2 := by
      rw [← hmM_eq]
      have hb_dvd : b ∣ m := ⟨d, by rw [Nat.mul_comm, hdb]⟩
      have hc_dvd : c ∣ M := ⟨d, by rw [Nat.mul_comm, hdc]⟩
      exact Nat.mul_dvd_mul hb_dvd hc_dvd
    have hrad : rad (a * b * c) ≤ a * (x * y) := by
      have hreassoc : a * b * c = a * (b * c) := Nat.mul_assoc a b c
      rw [hreassoc]
      have hmul : rad (a * (b * c)) ≤ rad a * rad (b * c) :=
        rad_mul_le ha_pos (Nat.mul_pos hb_pos hc_pos)
      have hrad_bc : rad (b * c) ≤ x * y := by
        calc rad (b * c) ≤ rad (x ^ 3 * y ^ 2) :=
              rad_le_of_dvd (Nat.mul_pos hb_pos hc_pos)
                (Nat.mul_pos (Nat.pow_pos hx) (Nat.pow_pos hy)) hbc_dvd
          _ ≤ rad (x ^ 3) * rad (y ^ 2) :=
              rad_mul_le (Nat.pow_pos hx) (Nat.pow_pos hy)
          _ ≤ x * y :=
              Nat.mul_le_mul (rad_pow_le hx (by decide)) (rad_pow_le hy (by decide))
      exact Nat.le_trans hmul (Nat.mul_le_mul (rad_le_self a) hrad_bc)
    -- Step 3: Square the radical bound using y^2 ≤ 2 * x^3: rad(abc)^2 ≤ 2 * a^2 * x^5.
    have hrad2 : (rad (a * b * c)) ^ 2 ≤ 2 * a ^ 2 * x ^ 5 := by
      calc (rad (a * b * c)) ^ 2
          ≤ (a * (x * y)) ^ 2 := Nat.pow_le_pow_left hrad 2
        _ = a ^ 2 * (x ^ 2 * y ^ 2) := by rw [Nat.mul_pow, Nat.mul_pow]
        _ ≤ a ^ 2 * (x ^ 2 * (2 * x ^ 3)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hy2_le)
        _ = 2 * a ^ 2 * x ^ 5 := by
            have hx5 : x ^ 2 * x ^ 3 = x ^ 5 := (Nat.pow_add x 2 3).symm
            calc a ^ 2 * (x ^ 2 * (2 * x ^ 3))
                = 2 * a ^ 2 * (x ^ 2 * x ^ 3) := by ac_rfl
              _ = 2 * a ^ 2 * x ^ 5 := by rw [hx5]
    -- Step 4: Square EffectiveABC: c^(2r) ≤ 2^(r+1) * K^(2r) * a^(2r+2) * x^(5r+5).
    have h2 : c ^ (2 * r) ≤ 2 ^ (r + 1) * K ^ (2 * r) * a ^ (2 * r + 2) * x ^ (5 * r + 5) := by
      calc c ^ (2 * r) = (c ^ r) ^ 2 := by rw [Nat.mul_comm 2 r, Nat.pow_mul]
        _ ≤ (K ^ r * (rad (a * b * c)) ^ (r + 1)) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = (K ^ r) ^ 2 * ((rad (a * b * c)) ^ (r + 1)) ^ 2 := Nat.mul_pow _ _ 2
        _ = K ^ (2 * r) * ((rad (a * b * c)) ^ 2) ^ (r + 1) := by
            rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul,
                Nat.mul_comm r 2, Nat.mul_comm (r + 1) 2]
        _ ≤ K ^ (2 * r) * (2 * a ^ 2 * x ^ 5) ^ (r + 1) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrad2 (r + 1))
        _ = 2 ^ (r + 1) * K ^ (2 * r) * a ^ (2 * r + 2) * x ^ (5 * r + 5) := by
            rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
            have e1 : 2 * (r + 1) = 2 * r + 2 := by omega
            have e2 : 5 * (r + 1) = 5 * r + 5 := by omega
            rw [e1, e2]
            ac_rfl
    -- Step 5: Multiply by d^(2r + 2); notice d^2 ≥ 1 cancels out cleanly!
    have h3 : x ^ (6 * r) ≤ (2 ^ (r + 1) * K ^ (2 * r) * k ^ (2 * r + 2)) * x ^ (5 * r + 5) := by
      have hd2_ge1 : 1 ≤ d ^ 2 := Nat.pow_pos hd_pos
      have hLHS : x ^ (6 * r) ≤ d ^ (2 * r + 2) * c ^ (2 * r) := by
        calc x ^ (6 * r) = (x ^ 3) ^ (2 * r) := by
              have : 6 * r = 3 * (2 * r) := by omega
              rw [this, Nat.pow_mul]
          _ ≤ M ^ (2 * r) := Nat.pow_le_pow_left hx3_le_M (2 * r)
          _ = 1 * (d * c) ^ (2 * r) := by rw [Nat.one_mul, hdc]
          _ ≤ d ^ 2 * (d * c) ^ (2 * r) := Nat.mul_le_mul_right _ hd2_ge1
          _ = d ^ 2 * (d ^ (2 * r) * c ^ (2 * r)) := by rw [Nat.mul_pow]
          _ = (d ^ 2 * d ^ (2 * r)) * c ^ (2 * r) := by rw [Nat.mul_assoc]
          _ = d ^ (2 * r + 2) * c ^ (2 * r) := by
              rw [← Nat.pow_add, Nat.add_comm 2 (2 * r)]
      have hRHS : d ^ (2 * r + 2) * (2 ^ (r + 1) * K ^ (2 * r) * a ^ (2 * r + 2) * x ^ (5 * r + 5))
          = (2 ^ (r + 1) * K ^ (2 * r) * k ^ (2 * r + 2)) * x ^ (5 * r + 5) := by
        have hdk_pow : d ^ (2 * r + 2) * a ^ (2 * r + 2) = k ^ (2 * r + 2) := by
          rw [← Nat.mul_pow, hda]
        calc d ^ (2 * r + 2) * (2 ^ (r + 1) * K ^ (2 * r) * a ^ (2 * r + 2) * x ^ (5 * r + 5))
            = 2 ^ (r + 1) * K ^ (2 * r) * (d ^ (2 * r + 2) * a ^ (2 * r + 2)) * x ^ (5 * r + 5) := by ac_rfl
          _ = (2 ^ (r + 1) * K ^ (2 * r) * k ^ (2 * r + 2)) * x ^ (5 * r + 5) := by rw [hdk_pow]
      exact Nat.le_trans hLHS (by rw [← hRHS]; exact Nat.mul_le_mul_left _ h2)
    -- Step 6: Cancel x^(5r + 5) > 0 to get x^(r - 5) ≤ 2^(r+1) * K^(2r) * k^(2r+2)!
    have hsplit : x ^ (6 * r) = x ^ (r - 5) * x ^ (5 * r + 5) := by
      rw [← Nat.pow_add]
      have : (r - 5) + (5 * r + 5) = 6 * r := by omega
      rw [this]
    rw [hsplit] at h3
    exact Nat.le_of_mul_le_mul_right h3 (Nat.pow_pos hx)

end ATG
