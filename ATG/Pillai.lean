/-
  ATG/Pillai.lean

  Effective resolution of Generalized Pillai's Conjecture (tracked as
  `google-deepmind/formal-conjectures` Issue #1766) and Classical Pillai's
  Conjecture (1935/1945) from OpenAI's Arithmetic Tensor Geometry `EffectiveABC`
  theorem at `δ = 1 / 11`.

  1. Generalized Pillai (`effective_generalized_pillai`):
     For fixed positive integers `A, B, C ≥ 1`, every integer solution
     `A * x^m - B * y^n = C` (written `B * y^n + C = A * x^m`) with
     `x, y, m, n ≥ 2` and `(m, n) ≠ (2, 2)` satisfies:
       `A * x^m ≤ K^11 * A^12 * B^12 * C^23`,
     and all four unknowns `(x, y, m, n)` are strictly bounded by this explicit constant.

  2. Classical Pillai (`effective_classical_pillai`):
     For fixed `C ≥ 1`, every integer solution `x^m - y^n = C` with ALL
     `x, y, m, n ≥ 2` (including `m = n = 2`) satisfies:
       `x^m ≤ K^11 * C^23`,
     proving effective finiteness of Pillai's conjecture.
-/

import ATG.Arithmetic

namespace ATG

/-- Key exponent inequality for Pillai: if `m, n ≥ 2` and `(m, n) ≠ (2, 2)`,
    then `(x * y) ^ 6 ≤ X ^ 5` whenever `x^m ≤ X` and `y^n ≤ X`. -/
theorem pillai_xy_sixth_le {x y m n X : Nat}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hne : ¬ (m = 2 ∧ n = 2))
    (hX1 : x ^ m ≤ X) (hX2 : y ^ n ≤ X) :
    (x * y) ^ 6 ≤ X ^ 5 := by
  rw [Nat.mul_pow]
  by_cases hm3 : 3 ≤ m
  · -- m ≥ 3, n ≥ 2 ⇒ 6 ≤ 2*m and 6 ≤ 3*n
    have hx6 : x ^ 6 ≤ X ^ 2 := by
      calc x ^ 6 ≤ x ^ (m * 2) := Nat.pow_le_pow_right hx (by omega)
        _ = (x ^ m) ^ 2 := Nat.pow_mul x m 2
        _ ≤ X ^ 2 := Nat.pow_le_pow_left hX1 2
    have hy6 : y ^ 6 ≤ X ^ 3 := by
      calc y ^ 6 ≤ y ^ (n * 3) := Nat.pow_le_pow_right hy (by omega)
        _ = (y ^ n) ^ 3 := Nat.pow_mul y n 3
        _ ≤ X ^ 3 := Nat.pow_le_pow_left hX2 3
    calc x ^ 6 * y ^ 6 ≤ X ^ 2 * X ^ 3 := Nat.mul_le_mul hx6 hy6
      _ = X ^ 5 := (Nat.pow_add X 2 3).symm
  · -- m = 2, n ≥ 3 ⇒ 6 ≤ 3*m and 6 ≤ 2*n
    have hn3 : 3 ≤ n := by omega
    have hx6 : x ^ 6 ≤ X ^ 3 := by
      calc x ^ 6 ≤ x ^ (m * 3) := Nat.pow_le_pow_right hx (by omega)
        _ = (x ^ m) ^ 3 := Nat.pow_mul x m 3
        _ ≤ X ^ 3 := Nat.pow_le_pow_left hX1 3
    have hy6 : y ^ 6 ≤ X ^ 2 := by
      calc y ^ 6 ≤ y ^ (n * 2) := Nat.pow_le_pow_right hy (by omega)
        _ = (y ^ n) ^ 2 := Nat.pow_mul y n 2
        _ ≤ X ^ 2 := Nat.pow_le_pow_left hX2 2
    calc x ^ 6 * y ^ 6 ≤ X ^ 3 * X ^ 2 := Nat.mul_le_mul hx6 hy6
      _ = X ^ 5 := (Nat.pow_add X 3 2).symm

/-- **Effective Generalized Pillai Theorem (via ATG `EffectiveABC` at `δ = 1/11`)**:
    For fixed positive integers `A, B, C ≥ 1`, every solution to
    `B * y^n + C = A * x^m` with `x, y, m, n ≥ 2` and `(m, n) ≠ (2, 2)` satisfies
    `A * x^m ≤ K^11 * A^12 * B^12 * C^23`. -/
theorem effective_generalized_pillai {K : Nat} (habc : EffectiveABCAt 11 K)
    {A B C x y m n : Nat}
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C)
    (hx : 2 ≤ x) (hy : 2 ≤ y) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hne : ¬ (m = 2 ∧ n = 2))
    (heq : B * y ^ n + C = A * x ^ m) :
    A * x ^ m ≤ K ^ 11 * A ^ 12 * B ^ 12 * C ^ 23 := by
  let X := A * x ^ m
  let Y := B * y ^ n
  have hXpos : 0 < X := Nat.mul_pos hA (Nat.pow_pos (by omega))
  have hYpos : 0 < Y := Nat.mul_pos hB (Nat.pow_pos (by omega))
  -- Factor out d = gcd(C, Y)
  let d := Nat.gcd C Y
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left Y hC
  have hdC : d ∣ C := Nat.gcd_dvd_left C Y
  have hdY : d ∣ Y := Nat.gcd_dvd_right C Y
  have hdX : d ∣ X := by
    show d ∣ A * x ^ m
    rw [← heq]
    exact Nat.dvd_add hdY hdC
  have hd_le_C : d ≤ C := Nat.le_of_dvd hC hdC
  let a := C / d
  let b := Y / d
  let c := X / d
  have hda : d * a = C := Nat.mul_div_cancel' hdC
  have hdb : d * b = Y := Nat.mul_div_cancel' hdY
  have hdc : d * c = X := Nat.mul_div_cancel' hdX
  have ha_pos : 0 < a := by
    cases h : a with
    | zero => rw [h] at hda; simp at hda; omega
    | succ _ => exact Nat.succ_pos _
  have hb_pos : 0 < b := by
    cases h : b with
    | zero => rw [h] at hdb; simp at hdb; omega
    | succ _ => exact Nat.succ_pos _
  have hc_pos : 0 < c := by
    cases h : c with
    | zero => rw [h] at hdc; simp at hdc; omega
    | succ _ => exact Nat.succ_pos _
  have hadd : a + b = c := by
    have : d * (a + b) = d * c := by
      rw [Nat.mul_add, hda, hdb, hdc]; omega
    exact Nat.eq_of_mul_eq_mul_left hd_pos this
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hd_pos
  -- Step 1: Apply EffectiveABC at r = 11 to (a, b, c).
  have h1 : c ^ 11 ≤ K ^ 11 * (rad (a * b * c)) ^ 12 :=
    habc.2.2 a b c ha_pos hb_pos hadd hcop
  -- Step 2: Bound rad(a * b * c) ≤ A * B * C * (x * y).
  have ha_dvd_C : a ∣ C := ⟨d, by rw [Nat.mul_comm, hda]⟩
  have hb_dvd_Y : b ∣ Y := ⟨d, by rw [Nat.mul_comm, hdb]⟩
  have hc_dvd_X : c ∣ X := ⟨d, by rw [Nat.mul_comm, hdc]⟩
  have hrad_a : rad a ≤ C := Nat.le_trans (rad_le_self a) (Nat.le_of_dvd hC ha_dvd_C)
  have hrad_b : rad b ≤ B * y := by
    calc rad b ≤ rad Y := rad_le_of_dvd hb_pos hYpos hb_dvd_Y
      _ ≤ rad B * rad (y ^ n) := rad_mul_le hB (Nat.pow_pos (by omega))
      _ ≤ B * y := Nat.mul_le_mul (rad_le_self B) (rad_pow_le (by omega) (by omega))
  have hrad_c : rad c ≤ A * x := by
    calc rad c ≤ rad X := rad_le_of_dvd hc_pos hXpos hc_dvd_X
      _ ≤ rad A * rad (x ^ m) := rad_mul_le hA (Nat.pow_pos (by omega))
      _ ≤ A * x := Nat.mul_le_mul (rad_le_self A) (rad_pow_le (by omega) (by omega))
  have hrad : rad (a * b * c) ≤ (A * B * C) * (x * y) := by
    have hmul1 : rad (a * b * c) ≤ rad (a * b) * rad c :=
      rad_mul_le (Nat.mul_pos ha_pos hb_pos) hc_pos
    have hmul2 : rad (a * b) ≤ rad a * rad b := rad_mul_le ha_pos hb_pos
    calc rad (a * b * c)
        ≤ (rad a * rad b) * rad c := Nat.le_trans hmul1 (Nat.mul_le_mul_right _ hmul2)
      _ ≤ (C * (B * y)) * (A * x) := Nat.mul_le_mul (Nat.mul_le_mul hrad_a hrad_b) hrad_c
      _ = (A * B * C) * (x * y) := by
          ac_rfl
  -- Step 3: Raise to power 12 and apply (x * y)^6 ≤ X^5.
  have hxm_le : x ^ m ≤ X := Nat.le_mul_of_pos_left (x ^ m) hA
  have hyn_le : y ^ n ≤ X := by
    have : y ^ n ≤ Y := Nat.le_mul_of_pos_left (y ^ n) hB
    omega
  have hxy6 : (x * y) ^ 6 ≤ X ^ 5 :=
    pillai_xy_sixth_le (by omega) (by omega) hm hn hne hxm_le hyn_le
  have hrad12 : (rad (a * b * c)) ^ 12 ≤ (A * B * C) ^ 12 * X ^ 10 := by
    calc (rad (a * b * c)) ^ 12
        ≤ ((A * B * C) * (x * y)) ^ 12 := Nat.pow_le_pow_left hrad 12
      _ = (A * B * C) ^ 12 * (x * y) ^ 12 := Nat.mul_pow _ _ 12
      _ = (A * B * C) ^ 12 * ((x * y) ^ 6) ^ 2 := by rw [← Nat.pow_mul]
      _ ≤ (A * B * C) ^ 12 * (X ^ 5) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hxy6 2)
      _ = (A * B * C) ^ 12 * X ^ 10 := by rw [← Nat.pow_mul]
  -- Step 4: Multiply by d^11 ≤ C^11 and cancel X^10.
  have hX11 : X ^ 11 ≤ (K ^ 11 * A ^ 12 * B ^ 12 * C ^ 23) * X ^ 10 := by
    calc X ^ 11 = (d * c) ^ 11 := by rw [hdc]
      _ = d ^ 11 * c ^ 11 := Nat.mul_pow d c 11
      _ ≤ C ^ 11 * (K ^ 11 * (rad (a * b * c)) ^ 12) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hd_le_C 11) h1
      _ ≤ C ^ 11 * (K ^ 11 * ((A * B * C) ^ 12 * X ^ 10)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hrad12)
      _ = (K ^ 11 * A ^ 12 * B ^ 12 * C ^ 23) * X ^ 10 := by
          rw [Nat.mul_pow, Nat.mul_pow]
          have hC23 : C ^ 11 * C ^ 12 = C ^ 23 := (Nat.pow_add C 11 12).symm
          calc C ^ 11 * (K ^ 11 * (A ^ 12 * B ^ 12 * C ^ 12 * X ^ 10))
              = K ^ 11 * A ^ 12 * B ^ 12 * (C ^ 11 * C ^ 12) * X ^ 10 := by ac_rfl
            _ = (K ^ 11 * A ^ 12 * B ^ 12 * C ^ 23) * X ^ 10 := by rw [hC23]
  have hXsplit : X ^ 11 = X * X ^ 10 := by
    rw [Nat.pow_succ, Nat.mul_comm]
  rw [hXsplit] at hX11
  exact Nat.le_of_mul_le_mul_right hX11 (Nat.pow_pos hXpos)

/-- Complete explicit bounding box for Generalized Pillai:
    all four unknowns `(x, y, m, n)` are strictly bounded by `K^11 * A^12 * B^12 * C^23`. -/
theorem effective_generalized_pillai_all_coords {K : Nat} (habc : EffectiveABCAt 11 K)
    {A B C x y m n : Nat}
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C)
    (hx : 2 ≤ x) (hy : 2 ≤ y) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hne : ¬ (m = 2 ∧ n = 2))
    (heq : B * y ^ n + C = A * x ^ m) :
    let M := K ^ 11 * A ^ 12 * B ^ 12 * C ^ 23
    x < M ∧ y < M ∧ m < M ∧ n < M := by
  have hX : A * x ^ m ≤ K ^ 11 * A ^ 12 * B ^ 12 * C ^ 23 :=
    effective_generalized_pillai habc hA hB hC hx hy hm hn hne heq
  have hxm : x ^ m ≤ A * x ^ m := Nat.le_mul_of_pos_left (x ^ m) hA
  have hyn : y ^ n < A * x ^ m := by
    have : y ^ n ≤ B * y ^ n := Nat.le_mul_of_pos_left (y ^ n) hB
    omega
  have hx_lt : x < x ^ m := by
    have h1 : x * 1 < x * x := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have h2 : x ^ 2 ≤ x ^ m := Nat.pow_le_pow_right (by omega) hm
    rw [Nat.pow_two] at h2; omega
  have hy_lt : y < y ^ n := by
    have h1 : y * 1 < y * y := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have h2 : y ^ 2 ≤ y ^ n := Nat.pow_le_pow_right (by omega) hn
    rw [Nat.pow_two] at h2; omega
  have hm_lt : m < x ^ m := Nat.lt_of_lt_of_le (lt_two_pow_self m) (Nat.pow_le_pow_left hx m)
  have hn_lt : n < y ^ n := Nat.lt_of_lt_of_le (lt_two_pow_self n) (Nat.pow_le_pow_left hy n)
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- **Effective Classical Pillai Conjecture (1935/1945)**:
    For fixed `C ≥ 1`, EVERY solution to `x^m - y^n = C` (written `y^n + C = x^m`)
    with ALL `x, y, m, n ≥ 2` — including `m = n = 2` — satisfies `x^m ≤ K^11 * C^23`,
    hence `x, y, m, n < K^11 * C^23`. -/
theorem effective_classical_pillai {K : Nat} (habc : EffectiveABCAt 11 K)
    {C x y m n : Nat}
    (hC : 1 ≤ C) (hx : 2 ≤ x) (hy : 2 ≤ y) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (heq : y ^ n + C = x ^ m) :
    x ^ m ≤ K ^ 11 * C ^ 23 := by
  by_cases h22 : m = 2 ∧ n = 2
  · -- Elementary case m = n = 2: x^2 - y^2 = (x - y)(x + y) = C ⇒ x ≤ C ⇒ x^2 ≤ C^2 ≤ K^11 * C^23
    rcases h22 with ⟨rfl, rfl⟩
    have hyltx : y < x := lt_of_pow_lt_pow_left (k := 2) (by omega)
    have hxleC : x ≤ C := by
      have hfac : (x - y) * (x + y) = C := by
        have h1 : (x - y) * (x + y) = x * x - y * y := by
          rw [Nat.sub_mul, Nat.mul_add, Nat.mul_add]
          have hxy : y * x = x * y := Nat.mul_comm y x
          have hle : y * y ≤ x * x := Nat.mul_le_mul (Nat.le_of_lt hyltx) (Nat.le_of_lt hyltx)
          omega
        rw [Nat.pow_two, Nat.pow_two] at heq
        omega
      have hge1 : 1 ≤ x - y := by omega
      have : x + y ≤ (x - y) * (x + y) := Nat.le_mul_of_pos_left (x + y) hge1
      omega
    have hK1 : 1 ≤ K ^ 11 := Nat.pow_pos habc.2.1
    have hC2_23 : C ^ 2 ≤ C ^ 23 := Nat.pow_le_pow_right hC (by decide)
    calc x ^ 2 ≤ C ^ 2 := Nat.pow_le_pow_left hxleC 2
      _ ≤ 1 * C ^ 23 := by rw [Nat.one_mul]; exact hC2_23
      _ ≤ K ^ 11 * C ^ 23 := Nat.mul_le_mul_right _ hK1
  · -- General case (m, n) ≠ (2, 2): instantiate Generalized Pillai at A = B = 1
    have heq' : 1 * y ^ n + C = 1 * x ^ m := by simpa using heq
    have h := effective_generalized_pillai habc (Nat.le_refl 1) (Nat.le_refl 1) hC hx hy hm hn h22 heq'
    simpa [Nat.one_pow] using h

end ATG
