/-
  ATG/FermatCatalan.lean

  Effective resolution of the Fermat–Catalan Conjecture from OpenAI's
  Arithmetic Tensor Geometry `EffectiveABC` theorem at `δ = 1 / 83`.

  Conjecture (Fermat–Catalan):
    There are only finitely many coprime positive integer triples `(a^m, b^n, c^k)`
    satisfying `a^m + b^n = c^k` with `m, n, k ≥ 2` and `1/m + 1/n + 1/k < 1`.

  Main theorem (`effective_fermat_catalan`):
    Assuming `EffectiveABCAt 83 K`, every such solution satisfies the explicit
    uniform upper bound
        `c ^ k ≤ K ^ 83`,
    hence `a^m < K^83`, `b^n < K^83`, `c^k ≤ K^83` (and when `a, b, c ≥ 2`,
    every coordinate `a, b, c, m, n, k` is strictly bounded by `K^83`).
-/

import ATG.Arithmetic

namespace ATG

/-! ## 1. Hurwitz's Egyptian Fraction Gap Lemma -/

/-- Ordered version of Hurwitz's gap: if `2 ≤ m ≤ n ≤ k` and `1/m + 1/n + 1/k < 1`,
    then `1/m + 1/n + 1/k ≤ 41/42` (attained at `(2, 3, 7)`). -/
theorem hurwitz_gap_ordered {m n k : Nat}
    (hm : 2 ≤ m) (hmn : m ≤ n) (hnk : n ≤ k)
    (hlt : n * k + m * k + m * n < m * n * k) :
    42 * (n * k + m * k + m * n) ≤ 41 * (m * n * k) := by
  by_cases hm4 : 4 ≤ m
  · -- m ≥ 4: n*k + m*k + m*n ≤ 3*n*k and 4*n*k ≤ m*n*k
    have h1 : m * k ≤ n * k := Nat.mul_le_mul_right k hmn
    have h2 : m * n ≤ n * k := by
      calc m * n ≤ n * n := Nat.mul_le_mul_right n hmn
        _ ≤ n * k := Nat.mul_le_mul_left n hnk
    have h3 : 4 * (n * k) ≤ m * n * k := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_right (n * k) hm4
    omega
  · by_cases hm3 : m = 3
    · subst hm3
      by_cases hn4 : 4 ≤ n
      · -- m = 3, n ≥ 4, k ≥ n
        have h1 : n ≤ k := hnk
        have h2 : 4 * k ≤ n * k := Nat.mul_le_mul_right k hn4
        have h3 : 3 * n * k = 3 * (n * k) := Nat.mul_assoc 3 n k
        omega
      · -- m = 3, n = 3 ⇒ 3k + 3k + 9 < 9k ⇒ k ≥ 4
        have hn3 : n = 3 := by omega
        subst hn3
        omega
    · -- m = 2
      have hm2 : m = 2 := by omega
      subst hm2
      by_cases hn5 : 5 ≤ n
      · -- m = 2, n ≥ 5, k ≥ n
        have h1 : 5 * k ≤ n * k := Nat.mul_le_mul_right k hn5
        have h2 : 2 * n * k = 2 * (n * k) := Nat.mul_assoc 2 n k
        omega
      · by_cases hn4 : n = 4
        · subst hn4; omega
        · by_cases hn3 : n = 3
          · subst hn3; omega
          · have hn2 : n = 2 := by omega
            subst hn2; omega

/-- Full symmetric Hurwitz's Egyptian Fraction Gap Lemma:
    for all `m, n, k ≥ 2`, if `nk + mk + mn < mnk` then `42(nk + mk + mn) ≤ 41 mnk`. -/
theorem hurwitz_gap {m n k : Nat} (hm : 2 ≤ m) (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hlt : n * k + m * k + m * n < m * n * k) :
    42 * (n * k + m * k + m * n) ≤ 41 * (m * n * k) := by
  -- Sort `(m, n, k)` into nondecreasing order by case analysis.
  by_cases hmn : m ≤ n
  · by_cases hnk : n ≤ k
    · exact hurwitz_gap_ordered hm hmn hnk hlt
    · have hkn : k ≤ n := Nat.le_of_not_ge hnk
      by_cases hmk : m ≤ k
      · have hlt' : k * n + m * n + m * k < m * k * n := by
          have : k * n = n * k := Nat.mul_comm k n
          have : m * k * n = m * n * k := Nat.mul_right_comm m k n
          omega
        have h := hurwitz_gap_ordered hm hmk hkn hlt'
        have : k * n = n * k := Nat.mul_comm k n
        have : m * k * n = m * n * k := Nat.mul_right_comm m k n
        omega
      · have hkm : k ≤ m := Nat.le_of_not_ge hmk
        have hlt' : m * n + k * n + k * m < k * m * n := by
          have : k * n = n * k := Nat.mul_comm k n
          have : k * m = m * k := Nat.mul_comm k m
          have : k * m * n = m * n * k := by
            calc k * m * n = m * k * n := by rw [Nat.mul_comm k m]
              _ = m * n * k := Nat.mul_right_comm m k n
          omega
        have h := hurwitz_gap_ordered hk hkm hmn hlt'
        have : k * n = n * k := Nat.mul_comm k n
        have : k * m = m * k := Nat.mul_comm k m
        have : k * m * n = m * n * k := by
          calc k * m * n = m * k * n := by rw [Nat.mul_comm k m]
            _ = m * n * k := Nat.mul_right_comm m k n
        omega
  · have hnm : n ≤ m := Nat.le_of_not_ge hmn
    by_cases hmk : m ≤ k
    · have hlt' : m * k + n * k + n * m < n * m * k := by
        have : n * m = m * n := Nat.mul_comm n m
        have : n * m * k = m * n * k := by rw [Nat.mul_comm n m]
        omega
      have h := hurwitz_gap_ordered hn hnm hmk hlt'
      have : n * m = m * n := Nat.mul_comm n m
      have : n * m * k = m * n * k := by rw [Nat.mul_comm n m]
      omega
    · have hkm : k ≤ m := Nat.le_of_not_ge hmk
      by_cases hnk : n ≤ k
      · have hlt' : k * m + n * m + n * k < n * k * m := by
          have : k * m = m * k := Nat.mul_comm k m
          have : n * m = m * n := Nat.mul_comm n m
          have : n * k * m = m * n * k := by
            calc n * k * m = n * m * k := Nat.mul_right_comm n k m
              _ = m * n * k := by rw [Nat.mul_comm n m]
          omega
        have h := hurwitz_gap_ordered hn hnk hkm hlt'
        have : k * m = m * k := Nat.mul_comm k m
        have : n * m = m * n := Nat.mul_comm n m
        have : n * k * m = m * n * k := by
          calc n * k * m = n * m * k := Nat.mul_right_comm n k m
            _ = m * n * k := by rw [Nat.mul_comm n m]
        omega
      · have hkn : k ≤ n := Nat.le_of_not_ge hnk
        have hlt' : n * m + k * m + k * n < k * n * m := by
          have : n * m = m * n := Nat.mul_comm n m
          have : k * m = m * k := Nat.mul_comm k m
          have : k * n = n * k := Nat.mul_comm k n
          have : k * n * m = m * n * k := by
            calc k * n * m = k * m * n := Nat.mul_right_comm k n m
              _ = m * k * n := by rw [Nat.mul_comm k m]
              _ = m * n * k := Nat.mul_right_comm m k n
          omega
        have h := hurwitz_gap_ordered hk hkn hnm hlt'
        have : n * m = m * n := Nat.mul_comm n m
        have : k * m = m * k := Nat.mul_comm k m
        have : k * n = n * k := Nat.mul_comm k n
        have : k * n * m = m * n * k := by
          calc k * n * m = k * m * n := Nat.mul_right_comm k n m
            _ = m * k * n := by rw [Nat.mul_comm k m]
            _ = m * n * k := Nat.mul_right_comm m k n
        omega

/-! ## 2. Effective Fermat–Catalan Conjecture -/

/-- **Effective Fermat–Catalan Theorem (via ATG `EffectiveABC` at `δ = 1/83`)**:
    For every coprime positive integer solution to `a^m + b^n = c^k` with
    `m, n, k ≥ 2` and `1/m + 1/n + 1/k < 1`, we have the explicit uniform bound
    `c ^ k ≤ K ^ 83`. -/
theorem effective_fermat_catalan {K : Nat} (habc : EffectiveABCAt 83 K)
    {a b c m n k : Nat}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hcop : Nat.Coprime a b)
    (heq : a ^ m + b ^ n = c ^ k)
    (hhyper : n * k + m * k + m * n < m * n * k) :
    c ^ k ≤ K ^ 83 := by
  have ham_pos : 0 < a ^ m := Nat.pow_pos ha
  have hbn_pos : 0 < b ^ n := Nat.pow_pos hb
  have hck_pos : 0 < c ^ k := Nat.pow_pos hc
  have hcop_pow : Nat.Coprime (a ^ m) (b ^ n) := (hcop.pow_left m).pow_right n
  -- Step 1: Apply EffectiveABC at r = 83 to (a^m, b^n, c^k).
  have h1 : (c ^ k) ^ 83 ≤ K ^ 83 * (rad (a ^ m * b ^ n * c ^ k)) ^ 84 :=
    habc.2.2 (a ^ m) (b ^ n) (c ^ k) ham_pos hbn_pos heq hcop_pow
  -- Step 2: Bound rad(a^m * b^n * c^k) ≤ a * b * c.
  have hrad : rad (a ^ m * b ^ n * c ^ k) ≤ a * b * c := by
    have hmul1 : rad (a ^ m * b ^ n * c ^ k) ≤ rad (a ^ m * b ^ n) * rad (c ^ k) :=
      rad_mul_le (Nat.mul_pos ham_pos hbn_pos) hck_pos
    have hmul2 : rad (a ^ m * b ^ n) ≤ rad (a ^ m) * rad (b ^ n) :=
      rad_mul_le ham_pos hbn_pos
    have hra : rad (a ^ m) ≤ a := rad_pow_le ha (by omega)
    have hrb : rad (b ^ n) ≤ b := rad_pow_le hb (by omega)
    have hrc : rad (c ^ k) ≤ c := rad_pow_le hc (by omega)
    calc rad (a ^ m * b ^ n * c ^ k)
        ≤ rad (a ^ m * b ^ n) * rad (c ^ k) := hmul1
      _ ≤ (rad (a ^ m) * rad (b ^ n)) * rad (c ^ k) := Nat.mul_le_mul_right _ hmul2
      _ ≤ (a * b) * c := Nat.mul_le_mul (Nat.mul_le_mul hra hrb) hrc
  -- Step 3: Raise to power e = m * n * k > 0 and apply Hurwitz's gap.
  let C := c ^ k
  let e := m * n * k
  have he_pos : 0 < e := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hhur : 42 * (n * k + m * k + m * n) ≤ 41 * e := hurwitz_gap hm hn hk hhyper
  have h84 : 84 * (n * k + m * k + m * n) ≤ 82 * e := by omega
  have ha_le : a ^ m ≤ C := by omega
  have hb_le : b ^ n ≤ C := by omega
  have habc_pow : (a * b * c) ^ (84 * e) ≤ C ^ (82 * e) := by
    have hsplit : (a * b * c) ^ (84 * e) =
        (a ^ m) ^ (84 * (n * k)) * (b ^ n) ^ (84 * (m * k)) * (c ^ k) ^ (84 * (m * n)) := by
      rw [Nat.mul_pow, Nat.mul_pow]
      have ea : 84 * e = m * (84 * (n * k)) := by dsimp only [e]; ac_rfl
      have eb : 84 * e = n * (84 * (m * k)) := by dsimp only [e]; ac_rfl
      have ec : 84 * e = k * (84 * (m * n)) := by dsimp only [e]; ac_rfl
      rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← ea, ← eb, ← ec]
    rw [hsplit]
    have hA : (a ^ m) ^ (84 * (n * k)) ≤ C ^ (84 * (n * k)) := Nat.pow_le_pow_left ha_le _
    have hB : (b ^ n) ^ (84 * (m * k)) ≤ C ^ (84 * (m * k)) := Nat.pow_le_pow_left hb_le _
    calc (a ^ m) ^ (84 * (n * k)) * (b ^ n) ^ (84 * (m * k)) * C ^ (84 * (m * n))
        ≤ C ^ (84 * (n * k)) * C ^ (84 * (m * k)) * C ^ (84 * (m * n)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hA hB)
      _ = C ^ (84 * (n * k) + 84 * (m * k) + 84 * (m * n)) := by
          rw [← Nat.pow_add, ← Nat.pow_add]
      _ = C ^ (84 * (n * k + m * k + m * n)) := by
          have : 84 * (n * k) + 84 * (m * k) + 84 * (m * n) = 84 * (n * k + m * k + m * n) := by
            rw [Nat.mul_add, Nat.mul_add]
          rw [this]
      _ ≤ C ^ (82 * e) := Nat.pow_le_pow_right hck_pos h84
  -- Step 4: Combine and cancel C^(82 * e).
  have h2 : C ^ (83 * e) ≤ (K ^ 83) ^ e * C ^ (82 * e) := by
    calc C ^ (83 * e) = (C ^ 83) ^ e := Nat.pow_mul C 83 e
      _ ≤ (K ^ 83 * (rad (a ^ m * b ^ n * c ^ k)) ^ 84) ^ e := Nat.pow_le_pow_left h1 e
      _ = (K ^ 83) ^ e * ((rad (a ^ m * b ^ n * c ^ k)) ^ 84) ^ e := Nat.mul_pow _ _ e
      _ = (K ^ 83) ^ e * (rad (a ^ m * b ^ n * c ^ k)) ^ (84 * e) := by
          rw [← Nat.pow_mul (rad (a ^ m * b ^ n * c ^ k)) 84 e]
      _ ≤ (K ^ 83) ^ e * (a * b * c) ^ (84 * e) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrad _)
      _ ≤ (K ^ 83) ^ e * C ^ (82 * e) := Nat.mul_le_mul_left _ habc_pow
  have hsplitC : C ^ (83 * e) = C ^ e * C ^ (82 * e) := by
    rw [← Nat.pow_add]
    have : e + 82 * e = 83 * e := by omega
    rw [this]
  rw [hsplitC] at h2
  have hCe : C ^ e ≤ (K ^ 83) ^ e :=
    Nat.le_of_mul_le_mul_right h2 (Nat.pow_pos hck_pos)
  exact le_of_pow_le_pow_left he_pos hCe

/-- Complete explicit bounding box for Fermat–Catalan solutions:
    - Every coprime power-triple `(a^m, b^n, c^k)` lies in `[1, K^83]^3`.
    - Whenever `a, b, c ≥ 2`, all six parameters `(a, b, c, m, n, k)` are
      explicitly bounded by `K^83`, proving effective finiteness. -/
theorem effective_fermat_catalan_all_coords {K : Nat} (habc : EffectiveABCAt 83 K)
    {a b c m n k : Nat}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hcop : Nat.Coprime a b)
    (heq : a ^ m + b ^ n = c ^ k)
    (hhyper : n * k + m * k + m * n < m * n * k) :
    a < K ^ 83 ∧ b < K ^ 83 ∧ c < K ^ 83 ∧ m < K ^ 83 ∧ n < K ^ 83 ∧ k < K ^ 83 := by
  have hC : c ^ k ≤ K ^ 83 :=
    effective_fermat_catalan habc (by omega) (by omega) (by omega) hm hn hk hcop heq hhyper
  have ha_pow : a ^ m < K ^ 83 := by
    have : 0 < b ^ n := Nat.pow_pos (by omega)
    omega
  have hb_pow : b ^ n < K ^ 83 := by
    have : 0 < a ^ m := Nat.pow_pos (by omega)
    omega
  have ha_lt : a < a ^ m := by
    have h1 : a * 1 < a * a := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have h2 : a ^ 2 ≤ a ^ m := Nat.pow_le_pow_right (by omega) hm
    rw [Nat.pow_two] at h2; omega
  have hb_lt : b < b ^ n := by
    have h1 : b * 1 < b * b := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have h2 : b ^ 2 ≤ b ^ n := Nat.pow_le_pow_right (by omega) hn
    rw [Nat.pow_two] at h2; omega
  have hc_lt : c < c ^ k := by
    have h1 : c * 1 < c * c := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have h2 : c ^ 2 ≤ c ^ k := Nat.pow_le_pow_right (by omega) hk
    rw [Nat.pow_two] at h2; omega
  have hm_lt : m < a ^ m := Nat.lt_of_lt_of_le (lt_two_pow_self m) (Nat.pow_le_pow_left ha m)
  have hn_lt : n < b ^ n := Nat.lt_of_lt_of_le (lt_two_pow_self n) (Nat.pow_le_pow_left hb n)
  have hk_lt : k < c ^ k := Nat.lt_of_lt_of_le (lt_two_pow_self k) (Nat.pow_le_pow_left hc k)
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

end ATG
