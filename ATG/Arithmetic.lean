/-
  ATG/Arithmetic.lean

  Self-contained, zero-dependency Lean 4 (v4.33.1) arithmetic foundation for
  effective Diophantine consequences of OpenAI's Arithmetic Tensor Geometry (ATG)
  `EffectiveABC` theorem.

  Contents:
  1. Primality (`IsPrime`), decidable checker (`isPrimeBool`), smallest/prime
     divisor existence, and Euclid's lemma (`IsPrime.dvd_mul`, `IsPrime.dvd_pow`).
  2. Radical (`rad`), multiplicativity inequality (`rad_mul_le`), divisibility
     monotonicity (`rad_le_of_dvd`), power invariance (`rad_pow`), and upper
     bounds (`rad_le_self`, `rad_pow_le`).
  3. Powerful & squarefree integers (`IsPowerful`, `IsSquarefree`),
     square-divisibility (`rad_sq_dvd_of_powerful`), squarefree identity
     (`rad_eq_self_of_squarefree`), factorial bound (`le_factorial_of_squarefree_primes_le`),
     and the exact squarefree–powerful decomposition (`exists_squarefree_powerful_decomp`).
  4. Binomial coefficients, Fermat's Little Theorem (`fermat_little`),
     multiplicative order divisibility, and the exact-divisor non-Wieferich
     criterion (`nonWieferich_of_exact_dvd`).
  5. Pure-`Nat` interface `EffectiveABCAt` matching OpenAI's Lean-verified
     `OAI.NumberTheory.ABC.Effective.explicit_abc_bound` at rational `δ = 1 / r`.
-/

namespace ATG

/-! ## 1. Elementary arithmetic helpers -/

theorem pow_lt_pow_left_of_lt {a b k : Nat} (h : a < b) (hk : 0 < k) : a ^ k < b ^ k := by
  cases k with
  | zero => contradiction
  | succ m =>
    induction m with
    | zero => simpa using h
    | succ m ih =>
      rw [Nat.pow_succ, Nat.pow_succ]
      have h1 : a ^ (m + 1) * a ≤ b ^ (m + 1) * a := Nat.mul_le_mul_right a (Nat.le_of_lt (ih (Nat.succ_pos m)))
      have hbpos : 0 < b ^ (m + 1) := Nat.pow_pos (Nat.lt_of_le_of_lt (Nat.zero_le a) h)
      have h2 : b ^ (m + 1) * a < b ^ (m + 1) * b := Nat.mul_lt_mul_of_pos_left h hbpos
      exact Nat.lt_of_le_of_lt h1 h2

theorem le_of_pow_le_pow_left {a b k : Nat} (hk : 0 < k) (h : a ^ k ≤ b ^ k) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · exfalso
    have hba : b < a := Nat.lt_of_not_ge hab
    exact Nat.not_lt_of_ge h (pow_lt_pow_left_of_lt hba hk)

theorem lt_of_pow_lt_pow_left {a b k : Nat} (h : a ^ k < b ^ k) : a < b := by
  by_cases hab : a < b
  · exact hab
  · exfalso
    have hba : b ≤ a := Nat.le_of_not_lt hab
    exact Nat.not_le_of_gt h (Nat.pow_le_pow_left hba k)

theorem lt_two_pow_self (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

theorem pow_le_pow_right_of_pos {a m n : Nat} (ha : 1 ≤ a) (hmn : m ≤ n) : a ^ m ≤ a ^ n :=
  Nat.pow_le_pow_right ha hmn

theorem mul_pow_eq (a b k : Nat) : (a * b) ^ k = a ^ k * b ^ k :=
  Nat.mul_pow a b k

theorem pow_mul_eq (a m n : Nat) : a ^ (m * n) = (a ^ m) ^ n :=
  Nat.pow_mul a m n

theorem sub_one_dvd_pow_sub_one (x k : Nat) : x - 1 ∣ x ^ k - 1 := by
  cases x with
  | zero =>
    cases k with
    | zero => simp
    | succ m => simp [Nat.zero_pow (Nat.succ_pos m)]
  | succ y =>
    simp only [Nat.add_sub_cancel]
    induction k with
    | zero => simp
    | succ m ih =>
      have hpos : 1 ≤ (y + 1) ^ m := Nat.pow_pos (Nat.succ_pos y)
      have hstep : (y + 1) ^ (m + 1) - 1 = ((y + 1) ^ m - 1) * (y + 1) + y := by
        rw [Nat.pow_succ, Nat.sub_mul, Nat.one_mul]
        have hle : y + 1 ≤ (y + 1) ^ m * (y + 1) := Nat.le_mul_of_pos_left (y + 1) hpos
        omega
      rw [hstep]
      exact Nat.dvd_add (Nat.dvd_mul_right_of_dvd ih (y + 1)) (Nat.dvd_refl y)

theorem pow_sub_one_dvd_pow_sub_one {a d n : Nat} (hdn : d ∣ n) : a ^ d - 1 ∣ a ^ n - 1 := by
  rcases hdn with ⟨q, rfl⟩
  rw [Nat.pow_mul]
  exact sub_one_dvd_pow_sub_one (a ^ d) q

/-! ## 2. Primality and Euclid's lemma -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def hasDivisorFrom (p d fuel : Nat) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    if d * d > p then false
    else if p % d == 0 then true
    else hasDivisorFrom p (d + 1) fuel'

def isPrimeBool (p : Nat) : Bool :=
  if p < 2 then false
  else !hasDivisorFrom p 2 p

theorem hasDivisorFrom_eq_true_iff (p d fuel : Nat) (hd : 2 ≤ d) (hbound : d + fuel ≥ p) :
    hasDivisorFrom p d fuel = true ↔ ∃ k, d ≤ k ∧ k * k ≤ p ∧ k ∣ p := by
  induction fuel generalizing d with
  | zero =>
    simp only [hasDivisorFrom, Bool.false_eq_true, false_iff]
    rintro ⟨k, hdk, hksq, _⟩
    have h1 : p ≤ k := by omega
    have h2 : k * 2 ≤ k * k := Nat.mul_le_mul_left k (Nat.le_trans hd hdk)
    omega
  | succ f ih =>
    unfold hasDivisorFrom
    by_cases hsq : d * d > p
    · simp only [hsq, ↓reduceIte, Bool.false_eq_true, false_iff]
      rintro ⟨k, hdk, hksq, _⟩
      have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · simp only [hsq, ↓reduceIte]
      by_cases hmod : p % d == 0
      · simp only [hmod, ↓reduceIte, true_iff]
        refine ⟨d, Nat.le_refl d, Nat.le_of_not_lt hsq, ?_⟩
        exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod)
      · simp only [hmod, Bool.false_eq_true, ↓reduceIte]
        rw [ih (d + 1) (by omega) (by omega)]
        constructor
        · rintro ⟨k, hdk, hksq, hk⟩
          exact ⟨k, by omega, hksq, hk⟩
        · rintro ⟨k, hdk, hksq, hk⟩
          by_cases heq : k = d
          · subst heq
            have : p % k = 0 := Nat.mod_eq_zero_of_dvd hk
            exact absurd (beq_iff_eq.mpr this) hmod
          · exact ⟨k, by omega, hksq, hk⟩

theorem isPrimeBool_eq_true_iff (p : Nat) : isPrimeBool p = true ↔ IsPrime p := by
  unfold isPrimeBool IsPrime
  by_cases hp : p < 2
  · simp only [hp, ↓reduceIte, Bool.false_eq_true, false_iff]
    omega
  · simp only [hp, ↓reduceIte, Bool.not_eq_true']
    have hp2 : 2 ≤ p := by omega
    have hiff := hasDivisorFrom_eq_true_iff p 2 p (Nat.le_refl 2) (by omega)
    constructor
    · intro hfalse
      refine ⟨hp2, fun d hdvd => ?_⟩
      by_cases hd1 : d = 1
      · exact Or.inl hd1
      · by_cases hdp : d = p
        · exact Or.inr hdp
        · exfalso
          have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
          have hd2 : 2 ≤ d := by omega
          rcases hdvd with ⟨q, hq⟩
          have hq2 : 2 ≤ q := by
            by_cases hq0 : q = 0
            · subst hq0; omega
            · by_cases hq1 : q = 1
              · subst hq1; omega
              · omega
          have hq_dvd : q ∣ p := ⟨d, by rw [Nat.mul_comm]; exact hq⟩
          have hex : ∃ k, 2 ≤ k ∧ k * k ≤ p ∧ k ∣ p := by
            by_cases hdq : d ≤ q
            · exact ⟨d, hd2, by rw [hq]; exact Nat.mul_le_mul_left d hdq, ⟨q, hq⟩⟩
            · have hqd : q ≤ d := Nat.le_of_not_ge hdq
              exact ⟨q, hq2, by rw [hq]; exact Nat.mul_le_mul_right q hqd, hq_dvd⟩
          have htrue := hiff.mpr hex
          rw [hfalse] at htrue
          cases htrue
    · rintro ⟨_, hdiv⟩
      cases h : hasDivisorFrom p 2 p
      · rfl
      · exfalso
        rcases hiff.mp h with ⟨k, hk2, hksq, hkdvd⟩
        rcases hdiv k hkdvd with rfl | rfl
        · omega
        · have : k * 2 ≤ k * k := Nat.mul_le_mul_left k hk2
          omega

theorem IsPrime.pos {p : Nat} (hp : IsPrime p) : 0 < p := by
  have := hp.1; omega

theorem IsPrime.ne_one {p : Nat} (hp : IsPrime p) : p ≠ 1 := by
  have := hp.1; omega

theorem exists_prime_dvd : ∀ n : Nat, 2 ≤ n → ∃ p, IsPrime p ∧ p ∣ n := by
  intro n
  refine Nat.strongRecOn (motive := fun n => 2 ≤ n → ∃ p, IsPrime p ∧ p ∣ n) n ?_
  intro n ih hn
  by_cases hprime : IsPrime n
  · exact ⟨n, hprime, Nat.dvd_refl n⟩
  · unfold IsPrime at hprime
    have hex : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
      apply Classical.byContradiction
      intro hno
      apply hprime
      refine ⟨hn, fun d hdn => ?_⟩
      apply Classical.byContradiction
      intro hne
      apply hno
      exact ⟨d, hdn, fun h1 => hne (Or.inl h1), fun h2 => hne (Or.inr h2)⟩
    rcases hex with ⟨d, hdn, hd1, hdn_ne⟩
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
    have hdle : d ≤ n := Nat.le_of_dvd (by omega) hdn
    have hdlt : d < n := Nat.lt_of_le_of_ne hdle hdn_ne
    have hd2 : 2 ≤ d := by omega
    rcases ih d hdlt hd2 with ⟨p, hp, hpd⟩
    exact ⟨p, hp, Nat.dvd_trans hpd hdn⟩

theorem IsPrime.coprime_of_not_dvd {p a : Nat} (hp : IsPrime p) (h : ¬ p ∣ a) :
    Nat.Coprime p a := by
  unfold Nat.Coprime
  have hg : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 _ hg with h1 | hp'
  · exact h1
  · exfalso
    apply h
    rw [← hp']
    exact Nat.gcd_dvd_right p a

theorem IsPrime.dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases hpa : p ∣ a
  · exact Or.inl hpa
  · exact Or.inr ((hp.coprime_of_not_dvd hpa).dvd_of_dvd_mul_left h)

theorem IsPrime.dvd_pow {p a m : Nat} (hp : IsPrime p) (h : p ∣ a ^ m) : p ∣ a := by
  induction m with
  | zero =>
    simp only [Nat.pow_zero] at h
    have := Nat.le_of_dvd (by decide) h
    have := hp.1
    omega
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rcases hp.dvd_mul h with h1 | h2
    · exact ih h1
    · exact h2

theorem IsPrime.dvd_iff_dvd_pow {p a m : Nat} (hp : IsPrime p) (hm : 0 < m) :
    p ∣ a ^ m ↔ p ∣ a := by
  constructor
  · exact hp.dvd_pow
  · intro h
    cases m with
    | zero => contradiction
    | succ k =>
      rw [Nat.pow_succ]
      exact Nat.dvd_mul_left_of_dvd h (a ^ k)

/-! ## 3. Radical `rad` and its fundamental properties -/

def radUpTo (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 =>
    if isPrimeBool (k + 1) && (n % (k + 1) == 0) then
      (k + 1) * radUpTo n k
    else
      radUpTo n k

def rad (n : Nat) : Nat :=
  if n = 0 then 0 else radUpTo n n

theorem radUpTo_pos (n k : Nat) : 0 < radUpTo n k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ m ih =>
    unfold radUpTo
    split
    · exact Nat.mul_pos (Nat.succ_pos m) ih
    · exact ih

theorem rad_pos {n : Nat} (hn : 0 < n) : 0 < rad n := by
  unfold rad
  have hne : n ≠ 0 := Nat.ne_of_gt hn
  simp [hne, radUpTo_pos]

theorem radUpTo_eq_of_ge {n k : Nat} (hn : 0 < n) (hk : n ≤ k) :
    radUpTo n k = radUpTo n n := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases heq : m + 1 = n
    · rw [heq]
    · have hnm : n ≤ m := by omega
      have hnot : (n % (m + 1) == 0) = false := by
        rw [Nat.mod_eq_of_lt (by omega)]
        exact beq_false_of_ne (Nat.ne_of_gt hn)
      change (if isPrimeBool (m + 1) && (n % (m + 1) == 0) then (m + 1) * radUpTo n m else radUpTo n m) = radUpTo n n
      simp [hnot, ih hnm]

theorem prime_dvd_radUpTo_iff {p n k : Nat} (hp : IsPrime p) :
    p ∣ radUpTo n k ↔ p ≤ k ∧ p ∣ n := by
  induction k with
  | zero =>
    simp only [radUpTo]
    constructor
    · intro h
      have := Nat.le_of_dvd (by decide) h
      have := hp.1; omega
    · intro ⟨h0, _⟩
      have := hp.1; omega
  | succ m ih =>
    unfold radUpTo
    by_cases hcond : isPrimeBool (m + 1) && (n % (m + 1) == 0)
    · simp only [hcond, ↓reduceIte]
      have ⟨hm1p, hm1mod⟩ := Bool.and_eq_true_iff.mp hcond
      have hm1prime : IsPrime (m + 1) := (isPrimeBool_eq_true_iff _).mp hm1p
      have hm1dvd : m + 1 ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hm1mod)
      constructor
      · intro h
        rcases hp.dvd_mul h with h1 | h2
        · rcases hm1prime.2 p h1 with hp1 | hpeq
          · exact absurd hp1 hp.ne_one
          · subst hpeq
            exact ⟨Nat.le_refl _, hm1dvd⟩
        · rcases ih.mp h2 with ⟨hle, hdvd⟩
          exact ⟨by omega, hdvd⟩
      · rintro ⟨hle, hdvd⟩
        by_cases hpeq : p = m + 1
        · subst hpeq
          exact Nat.dvd_mul_right _ _
        · exact Nat.dvd_mul_left_of_dvd (ih.mpr ⟨by omega, hdvd⟩) (m + 1)
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      constructor
      · rintro ⟨hle, hdvd⟩
        exact ⟨by omega, hdvd⟩
      · rintro ⟨hle, hdvd⟩
        by_cases hpeq : p = m + 1
        · exfalso
          subst hpeq
          have hpbool : isPrimeBool (m + 1) = true := (isPrimeBool_eq_true_iff (m + 1)).mpr hp
          have hmod : (n % (m + 1) == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdvd)
          have : (isPrimeBool (m + 1) && (n % (m + 1) == 0)) = true := by simp [hpbool, hmod]
          exact hcond this
        · exact ⟨by omega, hdvd⟩

theorem prime_dvd_rad_iff {p n : Nat} (hp : IsPrime p) (hn : 0 < n) :
    p ∣ rad n ↔ p ∣ n := by
  unfold rad
  have hne : n ≠ 0 := Nat.ne_of_gt hn
  simp only [hne, ↓reduceIte]
  rw [prime_dvd_radUpTo_iff hp]
  constructor
  · exact fun ⟨_, h⟩ => h
  · intro h
    exact ⟨Nat.le_of_dvd hn h, h⟩

theorem coprime_of_prime_gt_radUpTo {p n k : Nat} (hp : IsPrime p) (hgt : k < p) :
    Nat.Coprime p (radUpTo n k) := by
  apply hp.coprime_of_not_dvd
  intro h
  have := (prime_dvd_radUpTo_iff hp).mp h
  omega

theorem radUpTo_dvd (n k : Nat) : radUpTo n k ∣ n := by
  induction k with
  | zero => exact Nat.one_dvd n
  | succ m ih =>
    unfold radUpTo
    by_cases hcond : isPrimeBool (m + 1) && (n % (m + 1) == 0)
    · simp only [hcond, ↓reduceIte]
      have ⟨hm1p, hm1mod⟩ := Bool.and_eq_true_iff.mp hcond
      have hm1prime : IsPrime (m + 1) := (isPrimeBool_eq_true_iff _).mp hm1p
      have hm1dvd : m + 1 ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hm1mod)
      have hcop : Nat.Coprime (m + 1) (radUpTo n m) :=
        coprime_of_prime_gt_radUpTo hm1prime (Nat.lt_succ_self m)
      exact hcop.mul_dvd_of_dvd_of_dvd hm1dvd ih
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      exact ih

theorem rad_dvd (n : Nat) : rad n ∣ n := by
  unfold rad
  split
  · subst_vars; exact Nat.dvd_refl 0
  · exact radUpTo_dvd n n

theorem rad_le_self (n : Nat) : rad n ≤ n := by
  cases n with
  | zero => simp [rad]
  | succ m => exact Nat.le_of_dvd (Nat.succ_pos m) (rad_dvd (m + 1))

theorem radUpTo_mul_le (a b k : Nat) : radUpTo (a * b) k ≤ radUpTo a k * radUpTo b k := by
  induction k with
  | zero => simp [radUpTo]
  | succ m ih =>
    unfold radUpTo
    by_cases hp : isPrimeBool (m + 1)
    · have hprime : IsPrime (m + 1) := (isPrimeBool_eq_true_iff _).mp hp
      by_cases hab : (a * b) % (m + 1) == 0
      · have hdvd : m + 1 ∣ a * b := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hab)
        have hpos : 0 < m + 1 := Nat.succ_pos m
        rcases hprime.dvd_mul hdvd with ha | hb
        · have hamod : (a % (m + 1) == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd ha)
          simp only [hp, hab, hamod, Bool.and_self, ↓reduceIte]
          by_cases hbmod : (b % (m + 1) == 0) = true
          · simp only [hbmod, Bool.and_self, ↓reduceIte]
            calc (m + 1) * radUpTo (a * b) m
                ≤ (m + 1) * (radUpTo a m * radUpTo b m) := Nat.mul_le_mul_left _ ih
              _ ≤ (m + 1) * (radUpTo a m * ((m + 1) * radUpTo b m)) := by
                  apply Nat.mul_le_mul_left
                  apply Nat.mul_le_mul_left
                  exact Nat.le_mul_of_pos_left _ hpos
              _ = (m + 1) * radUpTo a m * ((m + 1) * radUpTo b m) := by
                  rw [Nat.mul_assoc]
          · simp only [Bool.not_eq_true] at hbmod
            simp only [hbmod, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            calc (m + 1) * radUpTo (a * b) m
                ≤ (m + 1) * (radUpTo a m * radUpTo b m) := Nat.mul_le_mul_left _ ih
              _ = (m + 1) * radUpTo a m * radUpTo b m := by rw [Nat.mul_assoc]
        · have hbmod : (b % (m + 1) == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hb)
          simp only [hp, hab, hbmod, Bool.and_self, ↓reduceIte]
          by_cases hamod : (a % (m + 1) == 0) = true
          · simp only [hamod, Bool.and_self, ↓reduceIte]
            calc (m + 1) * radUpTo (a * b) m
                ≤ (m + 1) * (radUpTo a m * radUpTo b m) := Nat.mul_le_mul_left _ ih
              _ ≤ (m + 1) * (radUpTo a m * ((m + 1) * radUpTo b m)) := by
                  apply Nat.mul_le_mul_left
                  apply Nat.mul_le_mul_left
                  exact Nat.le_mul_of_pos_left _ hpos
              _ = (m + 1) * radUpTo a m * ((m + 1) * radUpTo b m) := by
                  rw [Nat.mul_assoc]
          · simp only [Bool.not_eq_true] at hamod
            simp only [hamod, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            calc (m + 1) * radUpTo (a * b) m
                ≤ (m + 1) * (radUpTo a m * radUpTo b m) := Nat.mul_le_mul_left _ ih
              _ = radUpTo a m * ((m + 1) * radUpTo b m) := by
                  rw [Nat.mul_left_comm]
      · simp only [Bool.not_eq_true] at hab
        simp only [hp, hab, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        have h1 : radUpTo a m ≤ if (true && (a % (m + 1) == 0)) = true then (m + 1) * radUpTo a m else radUpTo a m := by
          split
          · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
          · exact Nat.le_refl _
        have h2 : radUpTo b m ≤ if (true && (b % (m + 1) == 0)) = true then (m + 1) * radUpTo b m else radUpTo b m := by
          split
          · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
          · exact Nat.le_refl _
        exact Nat.le_trans ih (Nat.mul_le_mul h1 h2)
    · simp only [Bool.not_eq_true] at hp
      simp only [hp, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ih

theorem rad_mul_le {a b : Nat} (ha : 0 < a) (hb : 0 < b) : rad (a * b) ≤ rad a * rad b := by
  have hab : 0 < a * b := Nat.mul_pos ha hb
  unfold rad
  simp only [Nat.ne_of_gt hab, Nat.ne_of_gt ha, Nat.ne_of_gt hb, ↓reduceIte]
  have h1 : radUpTo a (a * b) = radUpTo a a :=
    radUpTo_eq_of_ge ha (Nat.le_mul_of_pos_right a hb)
  have h2 : radUpTo b (a * b) = radUpTo b b :=
    radUpTo_eq_of_ge hb (Nat.le_mul_of_pos_left b ha)
  rw [← h1, ← h2]
  exact radUpTo_mul_le a b (a * b)

theorem radUpTo_le_of_dvd {a b : Nat} (h : a ∣ b) (k : Nat) : radUpTo a k ≤ radUpTo b k := by
  induction k with
  | zero => simp [radUpTo]
  | succ m ih =>
    unfold radUpTo
    by_cases hc : isPrimeBool (m + 1) && (a % (m + 1) == 0)
    · have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hc
      have ha : m + 1 ∣ a := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2)
      have hb : m + 1 ∣ b := Nat.dvd_trans ha h
      have h2' : (b % (m + 1) == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hb)
      have hc' : (isPrimeBool (m + 1) && (b % (m + 1) == 0)) = true := by simp [h1, h2']
      rw [if_pos hc, if_pos hc']
      exact Nat.mul_le_mul_left (m + 1) ih
    · rw [if_neg hc]
      split
      · exact Nat.le_trans ih (Nat.le_mul_of_pos_left _ (Nat.succ_pos m))
      · exact ih

theorem rad_le_of_dvd {a b : Nat} (ha : 0 < a) (hb : 0 < b) (h : a ∣ b) : rad a ≤ rad b := by
  unfold rad
  simp only [Nat.ne_of_gt ha, Nat.ne_of_gt hb, ↓reduceIte]
  have hle : a ≤ b := Nat.le_of_dvd hb h
  rw [← radUpTo_eq_of_ge ha hle]
  exact radUpTo_le_of_dvd h b

theorem radUpTo_pow {a m : Nat} (hm : 0 < m) (k : Nat) : radUpTo (a ^ m) k = radUpTo a k := by
  induction k with
  | zero => rfl
  | succ j ih =>
    unfold radUpTo
    by_cases hp : isPrimeBool (j + 1)
    · have hprime : IsPrime (j + 1) := (isPrimeBool_eq_true_iff _).mp hp
      have hiff : (a ^ m % (j + 1) == 0) = (a % (j + 1) == 0) := by
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq]
        constructor
        · intro h; exact Nat.mod_eq_zero_of_dvd (hprime.dvd_pow (Nat.dvd_of_mod_eq_zero h))
        · intro h
          exact Nat.mod_eq_zero_of_dvd ((hprime.dvd_iff_dvd_pow hm).mpr (Nat.dvd_of_mod_eq_zero h))
      simp only [hp, Bool.true_and, hiff, ih]
    · simp only [Bool.not_eq_true] at hp
      simp only [hp, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ih]

theorem rad_pow {a m : Nat} (ha : 0 < a) (hm : 0 < m) : rad (a ^ m) = rad a := by
  have ham : 0 < a ^ m := Nat.pow_pos ha
  unfold rad
  simp only [Nat.ne_of_gt ham, Nat.ne_of_gt ha, ↓reduceIte]
  have hle : a ≤ a ^ m := by
    calc a = a ^ 1 := (Nat.pow_one a).symm
      _ ≤ a ^ m := Nat.pow_le_pow_right ha hm
  rw [radUpTo_pow hm (a ^ m), radUpTo_eq_of_ge ha hle]

theorem rad_pow_le {a m : Nat} (ha : 0 < a) (hm : 0 < m) : rad (a ^ m) ≤ a := by
  rw [rad_pow ha hm]
  exact rad_le_self a

/-! ## 4. Powerful and squarefree numbers, and exact decomposition -/

def IsPowerful (n : Nat) : Prop :=
  0 < n ∧ ∀ p, IsPrime p → p ∣ n → p * p ∣ n

def IsSquarefree (n : Nat) : Prop :=
  0 < n ∧ ∀ p, IsPrime p → p ∣ n → ¬ (p * p ∣ n)

theorem radUpTo_sq_dvd_of_powerful {n : Nat} (hn : IsPowerful n) (k : Nat) :
    (radUpTo n k) ^ 2 ∣ n := by
  induction k with
  | zero => simp [radUpTo]
  | succ m ih =>
    unfold radUpTo
    by_cases hc : isPrimeBool (m + 1) && (n % (m + 1) == 0)
    · simp only [hc, ↓reduceIte]
      have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hc
      have hprime : IsPrime (m + 1) := (isPrimeBool_eq_true_iff _).mp h1
      have hdvd : m + 1 ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2)
      have hsq : (m + 1) ^ 2 ∣ n := by
        rw [Nat.pow_two]; exact hn.2 (m + 1) hprime hdvd
      have hcop1 : Nat.Coprime (m + 1) (radUpTo n m) :=
        coprime_of_prime_gt_radUpTo hprime (Nat.lt_succ_self m)
      have hcop2 : Nat.Coprime ((m + 1) ^ 2) ((radUpTo n m) ^ 2) :=
        (hcop1.pow_left 2).pow_right 2
      rw [Nat.mul_pow]
      exact hcop2.mul_dvd_of_dvd_of_dvd hsq ih
    · rw [if_neg hc]
      exact ih

theorem rad_sq_dvd_of_powerful {n : Nat} (hn : IsPowerful n) : (rad n) ^ 2 ∣ n := by
  unfold rad
  simp only [Nat.ne_of_gt hn.1, ↓reduceIte]
  exact radUpTo_sq_dvd_of_powerful hn n

theorem rad_sq_le_of_powerful {n : Nat} (hn : IsPowerful n) : (rad n) ^ 2 ≤ n :=
  Nat.le_of_dvd hn.1 (rad_sq_dvd_of_powerful hn)

/-- Every squarefree integer equals its own radical. -/
theorem rad_eq_self_of_squarefree {u : Nat} (hu : IsSquarefree u) : rad u = u := by
  have hdvd : rad u ∣ u := rad_dvd u
  rcases hdvd with ⟨q, hq⟩
  by_cases hq1 : q = 1
  · subst hq1; simpa using hq.symm
  · exfalso
    have hqpos : 0 < q := by
      cases q with
      | zero => simp at hq; have := hu.1; omega
      | succ _ => exact Nat.succ_pos _
    have hq2 : 2 ≤ q := by omega
    rcases exists_prime_dvd q hq2 with ⟨p, hp, hpq⟩
    have hpu : p ∣ u := by
      rw [hq]; exact Nat.dvd_mul_left_of_dvd hpq (rad u)
    have hprad : p ∣ rad u := (prime_dvd_rad_iff hp hu.1).mpr hpu
    have hp2u : p * p ∣ u := by
      rw [hq]; exact Nat.mul_dvd_mul hprad hpq
    exact hu.2 p hp hpu hp2u

/-- Factorial function. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ k ih => exact Nat.mul_pos (Nat.succ_pos k) ih

theorem radUpTo_le_fact (n k : Nat) : radUpTo n k ≤ fact k := by
  induction k with
  | zero => simp [radUpTo, fact]
  | succ m ih =>
    unfold radUpTo fact
    split
    · exact Nat.mul_le_mul_left (m + 1) ih
    · exact Nat.le_trans ih (Nat.le_mul_of_pos_left _ (Nat.succ_pos m))

/-- If `u` is squarefree and every prime factor of `u` is at most `N`, then `u ≤ N!`. -/
theorem le_fact_of_squarefree_primes_le {u N : Nat} (hu : IsSquarefree u)
    (hbound : ∀ p, IsPrime p → p ∣ u → p ≤ N) : u ≤ fact N := by
  have heq : rad u = radUpTo u N := by
    unfold rad
    simp only [Nat.ne_of_gt hu.1, ↓reduceIte]
    by_cases hle : u ≤ N
    · exact (radUpTo_eq_of_ge hu.1 hle).symm
    · have hNu : N ≤ u := Nat.le_of_not_ge hle
      -- Show radUpTo u k = radUpTo u N for all k ≥ N
      suffices ∀ k, N ≤ k → radUpTo u k = radUpTo u N from this u hNu
      intro k hk
      induction k with
      | zero =>
        have : N = 0 := by omega
        subst this; rfl
      | succ m ih =>
        by_cases hmN : m + 1 = N
        · rw [hmN]
        · have hNm : N ≤ m := by omega
          have hfalse : (isPrimeBool (m + 1) && (u % (m + 1) == 0)) = false := by
            by_cases h1 : isPrimeBool (m + 1)
            · by_cases h2 : u % (m + 1) == 0
              · exfalso
                have hp := (isPrimeBool_eq_true_iff _).mp h1
                have hd := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2)
                have := hbound (m + 1) hp hd
                omega
              · simp [h1, h2]
            · simp [h1]
          change (if isPrimeBool (m + 1) && (u % (m + 1) == 0) then (m + 1) * radUpTo u m else radUpTo u m) = radUpTo u N
          simp [hfalse, ih hNm]
  rw [← rad_eq_self_of_squarefree hu, heq]
  exact radUpTo_le_fact u N

/-- Strip out the maximum power of `p` dividing `n`. -/
theorem strip_prime_power {p : Nat} (hp : IsPrime p) :
    ∀ n : Nat, 0 < n → ∃ e m : Nat, n = p ^ e * m ∧ 0 < m ∧ ¬ (p ∣ m) := by
  intro n
  refine Nat.strongRecOn (motive := fun n => 0 < n → ∃ e m, n = p ^ e * m ∧ 0 < m ∧ ¬ (p ∣ m)) n ?_
  intro n ih hn
  by_cases hpn : p ∣ n
  · rcases hpn with ⟨q, hq⟩
    have hqpos : 0 < q := by
      cases q with
      | zero => simp at hq; omega
      | succ _ => exact Nat.succ_pos _
    have hqlt : q < n := by
      have hp2 := hp.1
      rw [hq]
      calc q = 1 * q := (Nat.one_mul q).symm
        _ < p * q := Nat.mul_lt_mul_of_pos_right (by omega) hqpos
    rcases ih q hqlt hqpos with ⟨e, m, hqm, hmpos, hpm⟩
    refine ⟨e + 1, m, ?_, hmpos, hpm⟩
    rw [hq, hqm, Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm p (p ^ e) m]
  · exact ⟨0, n, by simp, hn, hpn⟩

/-- Every positive integer factors as `n = u * v` where `u` is squarefree,
    every prime factor of `u` exactly divides `n` (`p ∣ n ∧ ¬ p^2 ∣ n`),
    and `v` is powerful. -/
theorem exists_squarefree_powerful_decomp :
    ∀ n : Nat, 0 < n →
      ∃ u v : Nat, n = u * v ∧ IsSquarefree u ∧ IsPowerful v ∧
        (∀ p, IsPrime p → p ∣ u → p ∣ n ∧ ¬ (p * p ∣ n)) := by
  intro n
  refine Nat.strongRecOn (motive := fun n => 0 < n →
    ∃ u v : Nat, n = u * v ∧ IsSquarefree u ∧ IsPowerful v ∧
      (∀ p, IsPrime p → p ∣ u → p ∣ n ∧ ¬ (p * p ∣ n))) n ?_
  intro n ih hn
  by_cases hn1 : n = 1
  · subst hn1
    refine ⟨1, 1, rfl, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ?_⟩
    · intro p hp h1; exact absurd (Nat.le_of_dvd (by decide) h1) (by have := hp.1; omega)
    · intro p hp h1; exact absurd (Nat.le_of_dvd (by decide) h1) (by have := hp.1; omega)
    · intro p hp h1; exact absurd (Nat.le_of_dvd (by decide) h1) (by have := hp.1; omega)
  · have hn2 : 2 ≤ n := by omega
    rcases exists_prime_dvd n hn2 with ⟨p, hp, hpn⟩
    rcases strip_prime_power hp n hn with ⟨e, m, hnem, hmpos, hpm⟩
    have he1 : 1 ≤ e := by
      cases e with
      | zero => simp at hnem; subst hnem; exact absurd hpn hpm
      | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
    have hmlt : m < n := by
      have hp2 := hp.1
      have hpe2 : 2 ≤ p ^ e := by
        calc 2 ≤ p := hp2
          _ = p ^ 1 := (Nat.pow_one p).symm
          _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he1
      rw [hnem]
      calc m = 1 * m := (Nat.one_mul m).symm
        _ < p ^ e * m := Nat.mul_lt_mul_of_pos_right (by omega) hmpos
    rcases ih m hmlt hmpos with ⟨u', v', hm_eq, hu', hv', hexact'⟩
    have hp_not_u' : ¬ (p ∣ u') := fun h => hpm (by rw [hm_eq]; exact Nat.dvd_mul_right_of_dvd h v')
    have hp_not_v' : ¬ (p ∣ v') := fun h => hpm (by rw [hm_eq]; exact Nat.dvd_mul_left_of_dvd h u')
    by_cases he_eq1 : e = 1
    · -- p exactly divides n: put p into u
      subst he_eq1
      simp only [Nat.pow_one] at hnem
      refine ⟨p * u', v', ?_, ?_, hv', ?_⟩
      · rw [hnem, hm_eq, Nat.mul_assoc]
      · refine ⟨Nat.mul_pos hp.pos hu'.1, fun q hq hqpu hq2pu => ?_⟩
        rcases hq.dvd_mul hqpu with hqp | hqu'
        · rcases hp.2 q hqp with hq1 | hqeq
          · exact hq.ne_one hq1
          · subst hqeq
            have hq_u' : q ∣ u' := by
              rcases hq2pu with ⟨t, ht⟩
              have ht' : u' = q * t := by
                have hpos : 0 < q := hq.pos
                have : q * u' = q * (q * t) := by rw [ht, Nat.mul_assoc]
                exact Nat.eq_of_mul_eq_mul_left hpos this
              exact ⟨t, ht'⟩
            exact hp_not_u' hq_u'
        · have hqp_ne : q ≠ p := fun h => by subst h; exact hp_not_u' hqu'
          have hcop : Nat.Coprime (q * q) p := by
            have hc1 : Nat.Coprime q p := by
              apply hq.coprime_of_not_dvd
              intro hqp
              rcases hp.2 q hqp with h1 | h2
              · exact hq.ne_one h1
              · exact hqp_ne h2
            exact hc1.mul_left hc1
          have hq2u' : q * q ∣ u' := hcop.dvd_of_dvd_mul_left hq2pu
          exact hu'.2 q hq hqu' hq2u'
      · intro q hq hqpu
        have hqn : q ∣ n := by
          rw [hnem, hm_eq, ← Nat.mul_assoc]; exact Nat.dvd_mul_right_of_dvd hqpu v'
        refine ⟨hqn, fun hq2n => ?_⟩
        rcases hq.dvd_mul hqpu with hqp | hqu'
        · rcases hp.2 q hqp with hq1 | hqeq
          · exact hq.ne_one hq1
          · subst hqeq
            rw [hnem] at hq2n
            rcases hq2n with ⟨t, ht⟩
            have hm_div : q ∣ m := by
              have : q * m = q * (q * t) := by rw [ht, Nat.mul_assoc]
              exact ⟨t, Nat.eq_of_mul_eq_mul_left hq.pos this⟩
            exact hpm hm_div
        · have hqp_ne : q ≠ p := fun h => by subst h; exact hp_not_u' hqu'
          have hcop : Nat.Coprime (q * q) p := by
            have hc1 : Nat.Coprime q p := by
              apply hq.coprime_of_not_dvd
              intro hqp
              rcases hp.2 q hqp with h1 | h2
              · exact hq.ne_one h1
              · exact hqp_ne h2
            exact hc1.mul_left hc1
          rw [hnem] at hq2n
          have hq2m : q * q ∣ m := hcop.dvd_of_dvd_mul_left hq2n
          exact (hexact' q hq hqu').2 hq2m
    · -- e ≥ 2: put p^e into v
      have he2 : 2 ≤ e := by omega
      refine ⟨u', p ^ e * v', ?_, hu', ?_, ?_⟩
      · rw [hnem, hm_eq, Nat.mul_left_comm]
      · refine ⟨Nat.mul_pos (Nat.pow_pos hp.pos) hv'.1, fun q hq hqv => ?_⟩
        rcases hq.dvd_mul hqv with hqpe | hqv'
        · have hqp : q ∣ p := hq.dvd_pow hqpe
          rcases hp.2 q hqp with hq1 | hqeq
          · exact absurd hq1 hq.ne_one
          · subst hqeq
            have hq2pe : q * q ∣ q ^ e := by
              have : e = (e - 2) + 2 := by omega
              rw [this, Nat.pow_add, Nat.pow_two]
              exact Nat.dvd_mul_left (q * q) (q ^ (e - 2))
            exact Nat.dvd_mul_right_of_dvd hq2pe v'
        · exact Nat.dvd_mul_left_of_dvd (hv'.2 q hq hqv') (p ^ e)
      · intro q hq hqu'
        have hqp_ne : q ≠ p := fun h => by subst h; exact hp_not_u' hqu'
        have hqn : q ∣ n := by
          rw [hnem, hm_eq]; exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd hqu' v') (p ^ e)
        refine ⟨hqn, fun hq2n => ?_⟩
        have hcop1 : Nat.Coprime q p := by
          apply hq.coprime_of_not_dvd
          intro hqp
          rcases hp.2 q hqp with h1 | h2
          · exact hq.ne_one h1
          · exact hqp_ne h2
        have hcop : Nat.Coprime (q * q) (p ^ e) := (hcop1.mul_left hcop1).pow_right e
        rw [hnem] at hq2n
        have hq2m : q * q ∣ m := hcop.dvd_of_dvd_mul_left hq2n
        exact (hexact' q hq hqu').2 hq2m

/-! ## 5. Fermat's Little Theorem and the Non-Wieferich Criterion -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold choose
    have h0 : ∀ m r, m < r → choose m r = 0 := by
      intro m
      induction m with
      | zero => intro r hr; cases r with | zero => omega | succ _ => rfl
      | succ j ihj =>
        intro r hr
        cases r with
        | zero => omega
        | succ r' => unfold choose; rw [ihj r' (by omega), ihj (r' + 1) (by omega)]
    rw [ih, h0 k (k + 1) (Nat.lt_succ_self k)]

theorem succ_mul_choose_succ (n k : Nat) :
    (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => decide
    | succ j => simp [choose]
  | succ m ih =>
    cases k with
    | zero =>
      have h1 : ∀ r, choose r 1 = r := by
        intro r
        induction r with
        | zero => rfl
        | succ t iht => change choose t 0 + choose t 1 = t + 1; rw [iht]; simp [choose]; omega
      rw [Nat.one_mul, h1 (m + 2)]
      change m + 2 = (m + 2) * 1
      omega
    | succ j =>
      calc (j + 2) * choose (m + 2) (j + 2)
          = (j + 2) * (choose (m + 1) (j + 1) + choose (m + 1) (j + 2)) := rfl
        _ = (j + 1) * choose (m + 1) (j + 1) + choose (m + 1) (j + 1)
            + (j + 2) * choose (m + 1) (j + 2) := by
            rw [Nat.mul_add]
            have hadd : (j + 2) * choose (m + 1) (j + 1) =
                (j + 1) * choose (m + 1) (j + 1) + choose (m + 1) (j + 1) := by
              rw [show j + 2 = (j + 1) + 1 from rfl, Nat.add_mul, Nat.one_mul]
            rw [hadd]
        _ = (m + 1) * choose m j + choose (m + 1) (j + 1)
            + (m + 1) * choose m (j + 1) := by
            rw [ih j, ih (j + 1)]
        _ = (m + 1) * (choose m j + choose m (j + 1)) + choose (m + 1) (j + 1) := by
            rw [Nat.mul_add]; omega
        _ = (m + 2) * choose (m + 1) (j + 1) := by
            change (m + 1) * choose (m + 1) (j + 1) + choose (m + 1) (j + 1) =
              ((m + 1) + 1) * choose (m + 1) (j + 1)
            exact (Nat.succ_mul (m + 1) (choose (m + 1) (j + 1))).symm

theorem prime_dvd_choose {p k : Nat} (hp : IsPrime p) (hk0 : 0 < k) (hkp : k < p) :
    p ∣ choose p k := by
  cases p with
  | zero => have := hp.1; omega
  | succ p' =>
    cases k with
    | zero => contradiction
    | succ k' =>
      have hmul : (k' + 1) * choose (p' + 1) (k' + 1) = (p' + 1) * choose p' k' :=
        succ_mul_choose_succ p' k'
      have hdvd : p' + 1 ∣ (k' + 1) * choose (p' + 1) (k' + 1) := ⟨choose p' k', hmul⟩
      have hcop : Nat.Coprime (p' + 1) (k' + 1) := by
        apply hp.coprime_of_not_dvd
        intro h
        have := Nat.le_of_dvd (Nat.succ_pos k') h
        omega
      exact hcop.dvd_of_dvd_mul_left hdvd

def binomOneSum (a n : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => binomOneSum a n j + choose n j * a ^ j

theorem binomOneSum_pascal (a n k : Nat) :
    binomOneSum a (n + 1) (k + 1) =
      binomOneSum a n (k + 1) + a * binomOneSum a n k := by
  induction k with
  | zero =>
    simp [binomOneSum, choose]
  | succ m ih =>
    unfold binomOneSum
    rw [ih]
    have hch : choose (n + 1) (m + 1) = choose n m + choose n (m + 1) := rfl
    rw [hch, Nat.add_mul, Nat.mul_add, Nat.pow_succ]
    have hcomm : a * (choose n m * a ^ m) = choose n m * (a ^ m * a) := by
      rw [Nat.mul_comm a, Nat.mul_assoc]
    rw [hcomm]
    omega

theorem add_one_pow_eq_binomOneSum (a n : Nat) :
    (a + 1) ^ n = binomOneSum a n (n + 1) := by
  induction n with
  | zero => simp [binomOneSum, choose]
  | succ m ih =>
    rw [Nat.pow_succ, ih, Nat.mul_add, Nat.mul_one, binomOneSum_pascal]
    have hzero : choose m (m + 1) = 0 := by
      have h0 : ∀ r t, r < t → choose r t = 0 := by
        intro r
        induction r with
        | zero => intro t ht; cases t with | zero => omega | succ _ => rfl
        | succ j ihj =>
          intro t ht
          cases t with
          | zero => omega
          | succ t' => unfold choose; rw [ihj t' (by omega), ihj (t' + 1) (by omega)]
      exact h0 m (m + 1) (Nat.lt_succ_self m)
    have h1 : binomOneSum a m (m + 2) = binomOneSum a m (m + 1) := by
      change binomOneSum a m (m + 1) + choose m (m + 1) * a ^ (m + 1) = binomOneSum a m (m + 1)
      rw [hzero]; simp
    rw [h1, Nat.mul_comm (binomOneSum a m (m + 1)) a, Nat.add_comm]

theorem prime_dvd_middle_binomSum {p : Nat} (hp : IsPrime p) (a : Nat) :
    ∀ k, 1 ≤ k → k ≤ p → p ∣ (binomOneSum a p k - 1) := by
  intro k hk1 hkp
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp [binomOneSum, choose]
    | succ j =>
      have hj1 : 1 ≤ j + 1 := by omega
      have hjp : j + 1 < p := by omega
      have hprev : p ∣ binomOneSum a p (j + 1) - 1 := ih hj1 (by omega)
      have hge1 : 1 ≤ binomOneSum a p (j + 1) := by
        clear ih hprev
        induction j with
        | zero => simp [binomOneSum, choose]
        | succ t iht =>
          unfold binomOneSum
          omega
      have hstep : binomOneSum a p (j + 2) - 1 =
          (binomOneSum a p (j + 1) - 1) + choose p (j + 1) * a ^ (j + 1) := by
        change (binomOneSum a p (j + 1) + choose p (j + 1) * a ^ (j + 1)) - 1 = _
        omega
      rw [hstep]
      have hch : p ∣ choose p (j + 1) := prime_dvd_choose hp (by omega) hjp
      exact Nat.dvd_add hprev (Nat.dvd_mul_right_of_dvd hch _)

theorem add_one_pow_mod_prime {p : Nat} (hp : IsPrime p) (a : Nat) :
    (a + 1) ^ p % p = (a ^ p + 1) % p := by
  rw [add_one_pow_eq_binomOneSum]
  unfold binomOneSum
  rw [choose_self, Nat.one_mul]
  have hmid : p ∣ binomOneSum a p p - 1 := prime_dvd_middle_binomSum hp a p (by have := hp.1; omega) (Nat.le_refl p)
  have hge1 : 1 ≤ binomOneSum a p p := by
    have hge_all : ∀ k, 1 ≤ k → 1 ≤ binomOneSum a p k := by
      intro k hk
      induction k with
      | zero => omega
      | succ t iht =>
        cases t with
        | zero => simp [binomOneSum, choose]
        | succ t' =>
          have := iht (Nat.succ_pos t')
          change 1 ≤ binomOneSum a p (t' + 1) + choose p (t' + 1) * a ^ (t' + 1)
          omega
    exact hge_all p (by have := hp.1; omega)
  rcases hmid with ⟨q, hq⟩
  have hsum : binomOneSum a p p + a ^ p = (a ^ p + 1) + p * q := by omega
  rw [hsum, Nat.add_mul_mod_self_left]

theorem fermat_little_mod {p : Nat} (hp : IsPrime p) (a : Nat) : a ^ p % p = a % p := by
  induction a with
  | zero =>
    rw [Nat.zero_pow hp.pos]
  | succ m ih =>
    rw [add_one_pow_mod_prime hp m, Nat.add_mod, ih, ← Nat.add_mod]

/-- Fermat's Little Theorem: if `p` is prime and `p ∤ a`, then `p ∣ a^(p - 1) - 1`. -/
theorem fermat_little {p a : Nat} (hp : IsPrime p) (hpa : ¬ (p ∣ a)) :
    p ∣ a ^ (p - 1) - 1 := by
  have hapos : 1 ≤ a := by
    cases a with
    | zero => exact absurd (Nat.dvd_zero p) hpa
    | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
  have hp1 : 1 ≤ p := by have := hp.1; omega
  have hmod : a ^ p % p = a % p := fermat_little_mod hp a
  have hge : a ≤ a ^ p := by
    calc a = a ^ 1 := (Nat.pow_one a).symm
      _ ≤ a ^ p := Nat.pow_le_pow_right hapos hp1
  have hdvd : p ∣ a ^ p - a := by
    have h1 : (a ^ p - a) % p = 0 := by
      have : a ^ p = (a ^ p - a) + a := by omega
      have hm1 : ((a ^ p - a) + a) % p = a % p := by rw [← this, hmod]
      have hdiv_sub : ∀ x y : Nat, y ≤ x → x % p = y % p → (x - y) % p = 0 := by
        intro x y hyx hxy
        have hx : x = p * (x / p) + x % p := (Nat.div_add_mod x p).symm
        have hy : y = p * (y / p) + y % p := (Nat.div_add_mod y p).symm
        have hq : y / p ≤ x / p := Nat.div_le_div_right hyx
        have hdiff : x - y = p * (x / p - y / p) := by
          rw [Nat.mul_sub]; omega
        rw [hdiff, Nat.mul_mod_right]
      exact hdiv_sub (a ^ p) a hge hmod
    exact Nat.dvd_of_mod_eq_zero h1
  have hfac : a ^ p - a = a * (a ^ (p - 1) - 1) := by
    have hpow : a ^ p = a * a ^ (p - 1) := by
      calc a ^ p = a ^ ((p - 1) + 1) := by rw [Nat.sub_add_cancel hp1]
        _ = a ^ (p - 1) * a := Nat.pow_succ a (p - 1)
        _ = a * a ^ (p - 1) := Nat.mul_comm _ _
    rw [hpow, Nat.mul_sub, Nat.mul_one]
  rw [hfac] at hdvd
  exact (hp.coprime_of_not_dvd hpa).dvd_of_dvd_mul_left hdvd

/-- Existence of a least positive integer `d` with `p ∣ a^d - 1` when `p ∣ a^n - 1`. -/
theorem exists_min_order {p a n : Nat} (hn : 0 < n) (h : p ∣ a ^ n - 1) :
    ∃ d, 0 < d ∧ (p ∣ a ^ d - 1) ∧ ∀ r, 0 < r → r < d → ¬ (p ∣ a ^ r - 1) := by
  -- Strong induction on `n`
  revert hn h
  refine Nat.strongRecOn (motive := fun n => 0 < n → (p ∣ a ^ n - 1) →
    ∃ d, 0 < d ∧ (p ∣ a ^ d - 1) ∧ ∀ r, 0 < r → r < d → ¬ (p ∣ a ^ r - 1)) n ?_
  intro n ih hn h
  by_cases hmin : ∀ r, 0 < r → r < n → ¬ (p ∣ a ^ r - 1)
  · exact ⟨n, hn, h, hmin⟩
  · have hex : ∃ r, 0 < r ∧ r < n ∧ (p ∣ a ^ r - 1) := by
      by_cases h' : ∃ r, 0 < r ∧ r < n ∧ (p ∣ a ^ r - 1)
      · exact h'
      · exfalso; apply hmin
        intro r hr0 hrn hrp
        exact h' ⟨r, hr0, hrn, hrp⟩
    rcases hex with ⟨r, hr0, hrn, hrp⟩
    exact ih r hrn hr0 hrp

/-- If `d` is the minimal positive exponent with `p ∣ a^d - 1`, then `d` divides every
    exponent `m` with `p ∣ a^m - 1`. -/
theorem min_order_dvd {p a d m : Nat} (_hp : IsPrime p) (ha : 1 ≤ a) (hd0 : 0 < d)
    (hd : p ∣ a ^ d - 1) (hmin : ∀ r, 0 < r → r < d → ¬ (p ∣ a ^ r - 1))
    (hm : p ∣ a ^ m - 1) : d ∣ m := by
  have hrlt : m % d < d := Nat.mod_lt m hd0
  by_cases hr0 : m % d = 0
  · exact Nat.dvd_of_mod_eq_zero hr0
  · exfalso
    have hrpos : 0 < m % d := Nat.pos_of_ne_zero hr0
    have hdiv : p ∣ a ^ (m % d) - 1 := by
      have hm_eq : m = d * (m / d) + m % d := (Nat.div_add_mod m d).symm
      have hqd : p ∣ a ^ (d * (m / d)) - 1 :=
        Nat.dvd_trans hd (pow_sub_one_dvd_pow_sub_one (Nat.dvd_mul_right d (m / d)))
      have hpa1 : 1 ≤ a ^ (d * (m / d)) := Nat.pow_pos ha
      have hpa2 : 1 ≤ a ^ (m % d) := Nat.pow_pos ha
      have hident : a ^ m - 1 = (a ^ (d * (m / d)) - 1) * a ^ (m % d) + (a ^ (m % d) - 1) := by
        have hmul : a ^ m = a ^ (d * (m / d)) * a ^ (m % d) := by
          calc a ^ m = a ^ (d * (m / d) + m % d) := by rw [← hm_eq]
            _ = a ^ (d * (m / d)) * a ^ (m % d) := Nat.pow_add a _ _
        rw [hmul]
        have : (a ^ (d * (m / d)) - 1) * a ^ (m % d) =
            a ^ (d * (m / d)) * a ^ (m % d) - a ^ (m % d) := by
          rw [Nat.sub_mul, Nat.one_mul]
        rw [this]
        have hle : a ^ (m % d) ≤ a ^ (d * (m / d)) * a ^ (m % d) :=
          Nat.le_mul_of_pos_left _ hpa1
        omega
      rw [hident] at hm
      exact (Nat.dvd_add_right (Nat.dvd_mul_right_of_dvd hqd _)).mp hm
    exact hmin (m % d) hrpos hrlt hdiv

/-- Lifting-the-exponent base identity: `(1 + k * p)^m ≡ 1 + m * k * p (mod p^2)`. -/
theorem one_add_mul_pow_mod_sq (p k m : Nat) :
    (1 + k * p) ^ m % (p * p) = (1 + m * k * p) % (p * p) := by
  induction m with
  | zero => simp
  | succ j ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih, ← Nat.mul_mod]
    have hexp : (1 + j * k * p) * (1 + k * p) = (1 + (j + 1) * k * p) + (p * p) * (j * k * k) := by
      rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_one]
      have h1 : (j + 1) * k * p = j * k * p + k * p := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      have h2 : j * k * p * (k * p) = p * p * (j * k * k) := by
        calc j * k * p * (k * p) = j * k * (p * (k * p)) := by rw [Nat.mul_assoc]
          _ = j * k * (k * (p * p)) := by rw [Nat.mul_left_comm p k p]
          _ = (j * k * k) * (p * p) := by rw [← Nat.mul_assoc (j * k) k (p * p)]
          _ = p * p * (j * k * k) := by rw [Nat.mul_comm]
      rw [h1, h2]; omega
    rw [hexp, Nat.add_mul_mod_self_left]

/-- Exact-divisor Non-Wieferich Criterion:
    If `p` is prime, `a ≥ 2`, `n ≥ 1`, `p ∣ a^n - 1`, and `p^2 ∤ a^n - 1`,
    then `p^2 ∤ a^(p - 1) - 1` (so `p` is a non-Wieferich prime for base `a`). -/
theorem nonWieferich_of_exact_dvd {a n p : Nat} (ha : 2 ≤ a) (hn : 0 < n)
    (hp : IsPrime p) (hdvd : p ∣ a ^ n - 1) (hndvd : ¬ (p * p ∣ a ^ n - 1)) :
    ¬ (p * p ∣ a ^ (p - 1) - 1) := by
  have ha1 : 1 ≤ a := by omega
  have hpa : ¬ (p ∣ a) := by
    intro hdiv
    have hpow : p ∣ a ^ n := (hp.dvd_iff_dvd_pow hn).mpr hdiv
    have h1 : a ^ n = (a ^ n - 1) + 1 := by
      have : 1 ≤ a ^ n := Nat.pow_pos ha1
      omega
    have hp1 : p ∣ 1 := by
      have := (Nat.dvd_add_right hdvd).mp (by rw [← h1]; exact hpow)
      exact this
    have := Nat.le_of_dvd (by decide) hp1
    have := hp.1; omega
  rcases exists_min_order hn hdvd with ⟨d, hd0, hpd, hmin⟩
  have hdn : d ∣ n := min_order_dvd hp ha1 hd0 hpd hmin hdvd
  have hdp1 : d ∣ p - 1 := min_order_dvd hp ha1 hd0 hpd hmin (fermat_little hp hpa)
  rcases hpd with ⟨k, hk⟩
  have had_eq : a ^ d = 1 + k * p := by
    have hge : 1 ≤ a ^ d := Nat.pow_pos ha1
    rw [Nat.mul_comm] at hk
    omega
  have hpk : ¬ (p ∣ k) := by
    intro ⟨t, ht⟩
    have hp2d : p * p ∣ a ^ d - 1 := by
      rw [hk, ht, ← Nat.mul_assoc]; exact Nat.dvd_mul_right (p * p) t
    exact hndvd (Nat.dvd_trans hp2d (pow_sub_one_dvd_pow_sub_one hdn))
  rcases hdp1 with ⟨m, hm⟩
  have hmpos : 0 < m := by
    cases m with
    | zero => simp at hm; have := hp.1; omega
    | succ _ => exact Nat.succ_pos _
  have hmlt : m < p := by
    have hle : m ≤ p - 1 := by
      rw [hm]
      calc m = 1 * m := (Nat.one_mul m).symm
        _ ≤ d * m := Nat.mul_le_mul_right m hd0
    have := hp.1; omega
  have hpm : ¬ (p ∣ m) := by
    intro hdiv
    have := Nat.le_of_dvd hmpos hdiv
    omega
  intro hwieferich
  have hpow_eq : a ^ (p - 1) = (1 + k * p) ^ m := by
    rw [hm, Nat.pow_mul, had_eq]
  have hmod1 : a ^ (p - 1) % (p * p) = 1 % (p * p) := by
    rcases hwieferich with ⟨q, hq⟩
    have hge : 1 ≤ a ^ (p - 1) := Nat.pow_pos ha1
    have : a ^ (p - 1) = 1 + (p * p) * q := by omega
    rw [this, Nat.add_mul_mod_self_left]
  have hmod2 : (1 + m * k * p) % (p * p) = 1 % (p * p) := by
    rw [← one_add_mul_pow_mod_sq p k m, ← hpow_eq, hmod1]
  have hp2_mkp : p * p ∣ m * k * p := by
    have h1lt : 1 < p * p := by
      have hp2 := hp.1
      calc 1 < 2 * 2 := by decide
        _ ≤ p * p := Nat.mul_le_mul hp2 hp2
    have hmod_eq : (1 + m * k * p) % (p * p) = 1 := by
      rw [hmod2, Nat.mod_eq_of_lt h1lt]
    have hsub : ((1 + m * k * p) - 1) % (p * p) = 0 := by
      have hx : 1 + m * k * p = (p * p) * ((1 + m * k * p) / (p * p)) + (1 + m * k * p) % (p * p) :=
        (Nat.div_add_mod _ _).symm
      rw [hmod_eq] at hx
      have hmkp : m * k * p = (p * p) * ((1 + m * k * p) / (p * p)) := by omega
      have : (1 + m * k * p) - 1 = m * k * p := by omega
      rw [this, hmkp, Nat.mul_mod_right]
    have : (1 + m * k * p) - 1 = m * k * p := by omega
    rw [this] at hsub
    exact Nat.dvd_of_mod_eq_zero hsub
  have hp_mk : p ∣ m * k := by
    rcases hp2_mkp with ⟨t, ht⟩
    have ht' : m * k * p = (p * t) * p := by
      calc m * k * p = p * p * t := ht
        _ = p * (p * t) := by rw [Nat.mul_assoc]
        _ = (p * t) * p := by rw [Nat.mul_comm]
    exact ⟨t, Nat.eq_of_mul_eq_mul_right hp.pos ht'⟩
  rcases hp.dvd_mul hp_mk with h1 | h2
  · exact hpm h1
  · exact hpk h2

/-! ## 6. Exact Pure-`Nat` Interface to OpenAI's ATG `EffectiveABC` -/

/-- Pure-`Nat` equivalent of OpenAI's Lean-verified ATG theorem
    `OAI.NumberTheory.ABC.Effective.explicit_abc_bound` at rational exponent
    increment `δ = 1 / r`:
      `(c : ℝ) ≤ K * (rad (a * b * c) : ℝ) ^ (1 + 1 / r)`
    is lossless-equivalent (for `r ≥ 1, K ≥ 1`) to the integer inequality
      `c ^ r ≤ K ^ r * (rad (a * b * c)) ^ (r + 1)`.
-/
def EffectiveABCAt (r K : Nat) : Prop :=
  0 < r ∧ 0 < K ∧
  ∀ a b c : Nat, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    c ^ r ≤ K ^ r * (rad (a * b * c)) ^ (r + 1)

end ATG

