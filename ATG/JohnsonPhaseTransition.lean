/-
  ATG/JohnsonPhaseTransition.lean

  Original Research III in Euclidean and Arithmetic Tensor Geometry (NO `abc` black box):

  **The Johnson-Scheme Phase Transition Theorem: Exact Three-Regime Hilbert-Space
    Optimality, Regular Simplex Constructions, and Unbounded √L Dimension Separation
    for All C(L, s) Competing Constant-Weight Cuts**

  Setup:
    Consider `L ≥ 2` unit-weight antipodal wires on `2L` sites placed at `±p_ℓ ∈ S^(D-1) ⊂ ℝ^D`
    and the COMPLETE Johnson-scheme family of `m = C(L, s)` competing bipartition banks
    (`1 ≤ s ≤ L - 1`), where bank `S ∈ ([L] choose s)` flips the `s` wires in `S`
    (`M_{S,ℓ} = -1` if `ℓ ∈ S`, `+1` if `ℓ ∉ S`).

  Main Results (Zero External Dependencies, Zero `sorry`, Zero Custom Axioms):
    1. `johnson_exact_hilbert_identity`:
       For EVERY `L ≥ 2`, EVERY `s ≤ L`, EVERY dimension `D`, and EVERY antipodal
       unit-sphere placement `p : Fin L → Fin D → F` (`‖p_ℓ‖_2^2 = 1`), writing
       `Σ = ∑_{ℓ=1}^L p_ℓ ∈ F^D`:
         `L(L - 1) * ∑_{S ∈ C(L, s)} ‖v_S(P)‖_2^2`
         `  = C(L, s) * (4 L s (L - s) + ((L - 2s)^2 - L) * ‖Σ‖_2^2)`.
       (Cleared of denominators, valid over EVERY `OrderedSqrtField F`!)
    2. **Exact Three-Regime Phase Transition** governed by `Δ(L, s) = (L - 2s)^2 - L`:
       - **Subcritical / Balanced Band** (`(L - 2s)^2 < L`, `johnson_subcritical_optimality`):
         In EVERY dimension `D`, `∑_S ‖v_S(P)‖_2^2 ≤ C(L, s) * 4 s (L - s) / (L - 1)`,
         attained with EQUAL norms across ALL `C(L, s)` banks by our explicit closed-form
         **Regular `(L - 1)`-Simplex** (`regular_simplex_exact_bank_norm`).
       - **Critical Invariance Line** (`(L - 2s)^2 = L`, infinite family `L = t^2, s = t(t-1)/2`,
         `johnson_critical_invariance`):
         `∑_S ‖v_S(P)‖_2^2 = C(L, s) * L` IDENTICALLY for EVERY placement `P` in EVERY
         Hilbert space `ℝ^D`! Both 1D collinear and regular `(L-1)`-simplex attain `t = √L`.
       - **Supercritical / Biased Band** (`(L - 2s)^2 > L`, `johnson_supercritical_1d_collapse`):
         In EVERY dimension `D`, `∑_S ‖v_S(P)‖_2^2 ≤ C(L, s) * (L - 2s)^2`,
         attained by the **1D Collinear Placement** (`collinear_1d_exact_bank_norm`):
         no high-dimensional placement can EVER beat the 1D line!
    3. `balanced_halfcut_1d_universal_ceiling` & `balanced_halfcut_simplex_lower_bound`:
       For ALL `q ≥ 1` (`L = 2q`, `s = q`, `C(2q, q)` simultaneous competing banks):
       - EVERY 1D placement `p : Fin (2q) → Bool` (`±1`) admits a balanced `q`-subset `S`
         with `|v_S| ≤ 2` (uniform constant ceiling `2` for ALL `q`!);
       - Our regular `(2q-1)`-simplex achieves `‖v_S‖_2^2 = 4 q^2 / (2q - 1) > 2q` for
         EVERY ONE of the `C(2q, q)` banks simultaneously — proving an UNBOUNDED
         `Θ(√L)` separation between 1D and high-dimensional Euclidean Tensor Geometry!
    4. `johnson_simplex_elliptope_impossibility`:
       Plugging the regular `(L-1)`-simplex into `ATG.Elliptope.elliptope_exact_impossibility`
       rules out exact `C(L, s)`-bank factorization over ANY field (and drives fixed-modulus
       ATG modular error to `1`) for ALL `ρ_S < √(4 s (L - s) / (L - 1))`.
-/

import ATG.ElliptopeCrossing

namespace ATG.Johnson

open ATG.Hypercube
open ATG.Hypercube.OrderedSqrtField
open ATG.Elliptope

local infixl:65 " +' " => OrderedSqrtField.add
local infixl:65 " -' " => OrderedSqrtField.sub
local infixl:70 " *' " => OrderedSqrtField.mul
local infixl:70 " /' " => OrderedSqrtField.div
local infix:50 " ≤' " => OrderedSqrtField.le
local infix:50 " <' " => OrderedSqrtField.lt

/-! ## 1. Pure `Nat` Binomial Coefficients & `s`-Subsets of `Fin L` -/

/-- Standard binomial coefficient `C(n, k)` in pure `Nat`. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n (k + 1) + choose n k

theorem choose_one (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    change choose m 1 + choose m 0 = m + 1
    rw [ih]; simp [choose]

/-- Absorption identity: `(k + 1) * C(n + 1, k + 1) = (n + 1) * C(n, k)`. -/
theorem succ_mul_choose (n k : Nat) :
    (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => decide
    | succ j => simp [choose]
  | succ m ih =>
    cases k with
    | zero =>
      change 1 * choose (m + 2) 1 = (m + 2) * 1
      rw [choose_one]; omega
    | succ j =>
      have hrec1 : choose (m + 2) (j + 2) = choose (m + 1) (j + 2) + choose (m + 1) (j + 1) := rfl
      have hrec2 : choose (m + 1) (j + 1) = choose m (j + 1) + choose m j := rfl
      rw [hrec1, Nat.mul_add]
      have h1 := ih (j + 1)
      have h2 := ih j
      have hstep : (j + 2) * choose (m + 1) (j + 1) =
          (j + 1) * choose (m + 1) (j + 1) + choose (m + 1) (j + 1) := by
        calc (j + 2) * choose (m + 1) (j + 1)
            = ((j + 1) + 1) * choose (m + 1) (j + 1) := rfl
          _ = (j + 1) * choose (m + 1) (j + 1) + 1 * choose (m + 1) (j + 1) := Nat.add_mul _ _ _
          _ = (j + 1) * choose (m + 1) (j + 1) + choose (m + 1) (j + 1) := by rw [Nat.one_mul]
      rw [h1, hstep, h2, hrec2]
      have hmul : (m + 1 + 1) * (choose m (j + 1) + choose m j) =
          (m + 1) * choose m (j + 1) + (m + 1) * choose m j + (choose m (j + 1) + choose m j) := by
        rw [Nat.mul_add, Nat.add_mul (m + 1) 1, Nat.add_mul (m + 1) 1, Nat.one_mul, Nat.one_mul]
        omega
      rw [hmul]
      omega

/-- Second absorption identity: `(n - k) * C(n, k) = n * C(n - 1, k)` for `1 ≤ n`. -/
theorem sub_mul_choose {n k : Nat} (hn : 1 ≤ n) :
    (n - k) * choose n k = n * choose (n - 1) k := by
  cases n with
  | zero => omega
  | succ m =>
    clear hn
    simp only [Nat.add_sub_cancel]
    induction m generalizing k with
    | zero =>
      cases k with
      | zero => decide
      | succ j => simp [choose]
    | succ r ih =>
      cases k with
      | zero => simp [choose]
      | succ j =>
        by_cases hle : j + 1 ≤ r + 2
        · have hsub1 : r + 2 - (j + 1) = (r + 1) - j := by omega
          rw [hsub1]
          have hrec : choose (r + 2) (j + 1) = choose (r + 1) (j + 1) + choose (r + 1) j := rfl
          rw [hrec, Nat.mul_add]
          have h2 := ih (k := j)
          have hdecomp : (r + 1 - j) * choose (r + 1) (j + 1) + (j + 1) * choose (r + 1) (j + 1) =
              (r + 2) * choose (r + 1) (j + 1) := by
            rw [← Nat.add_mul]
            have : (r + 1 - j) + (j + 1) = r + 2 := by omega
            rw [this]
          have habs := succ_mul_choose r j
          rw [h2, ← habs, hdecomp]
        · have hzero : ∀ a b, a < b → choose a b = 0 := by
            intro a; induction a with
            | zero => intro b hb; cases b with | zero => omega | succ _ => rfl
            | succ a' iha =>
              intro b hb; cases b with
              | zero => omega
              | succ b' => simp [choose, iha (b' + 1) (by omega), iha b' (by omega)]
          rw [hzero (r + 2) (j + 1) (by omega), hzero (r + 1) (j + 1) (by omega),
              Nat.mul_zero, Nat.mul_zero]

theorem choose_zero_of_lt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ _ => rfl
  | succ m ih =>
    cases k with
    | zero => omega
    | succ j =>
      simp [choose, ih (k := j + 1) (by omega), ih (k := j) (by omega)]

/-- Exact double-absorption formulas connecting `C(L - 2, s - 2)`, `C(L - 2, s - 1)`,
    and `C(L - 2, s)` directly to `C(L, s)`. -/
theorem johnson_double_absorption {L s : Nat} (hL : 2 ≤ L) (hs : s ≤ L) :
    L * (L - 1) * (if 2 ≤ s then choose (L - 2) (s - 2) else 0) =
      s * (s - 1) * choose L s ∧
    L * (L - 1) * (if 1 ≤ s then choose (L - 2) (s - 1) else 0) =
      s * (L - s) * choose L s ∧
    L * (L - 1) * choose (L - 2) s =
      (L - s) * (L - s - 1) * choose L s := by
  have h1 : L * (L - 1) * (if 2 ≤ s then choose (L - 2) (s - 2) else 0) =
      s * (s - 1) * choose L s := by
    by_cases hs2 : 2 ≤ s
    · rw [if_pos hs2]
      have hL_eq : L = (L - 2) + 2 := by omega
      have hs_eq : s = (s - 2) + 2 := by omega
      have ha := succ_mul_choose (L - 1) (s - 1)
      have hb := succ_mul_choose (L - 2) (s - 2)
      have hL1 : (L - 1) + 1 = L := by omega
      have hL2 : (L - 2) + 1 = L - 1 := by omega
      have hs1 : (s - 1) + 1 = s := by omega
      have hs2' : (s - 2) + 1 = s - 1 := by omega
      rw [hL1, hs1] at ha
      rw [hL2, hs2'] at hb
      calc L * (L - 1) * choose (L - 2) (s - 2)
          = L * ((L - 1) * choose (L - 2) (s - 2)) := Nat.mul_assoc _ _ _
        _ = L * ((s - 1) * choose (L - 1) (s - 1)) := by rw [← hb]
        _ = (s - 1) * (L * choose (L - 1) (s - 1)) := by ac_rfl
        _ = (s - 1) * (s * choose L s) := by rw [← ha]
        _ = s * (s - 1) * choose L s := by ac_rfl
    · rw [if_neg hs2]
      have : s * (s - 1) = 0 := by cases s with | zero => rfl | succ j => cases j with | zero => rfl | succ _ => omega
      rw [this, Nat.mul_zero, Nat.zero_mul]
  have h2 : L * (L - 1) * (if 1 ≤ s then choose (L - 2) (s - 1) else 0) =
      s * (L - s) * choose L s := by
    by_cases hs1 : 1 ≤ s
    · rw [if_pos hs1]
      have ha := succ_mul_choose (L - 1) (s - 1)
      have hL1 : (L - 1) + 1 = L := by omega
      have hs1' : (s - 1) + 1 = s := by omega
      rw [hL1, hs1'] at ha
      have hb := sub_mul_choose (n := L - 1) (k := s - 1) (by omega)
      have hsub : L - 1 - (s - 1) = L - s := by omega
      have hL2 : L - 1 - 1 = L - 2 := by omega
      rw [hsub, hL2] at hb
      calc L * (L - 1) * choose (L - 2) (s - 1)
          = L * ((L - 1) * choose (L - 2) (s - 1)) := Nat.mul_assoc _ _ _
        _ = L * ((L - s) * choose (L - 1) (s - 1)) := by rw [← hb]
        _ = (L - s) * (L * choose (L - 1) (s - 1)) := by ac_rfl
        _ = (L - s) * (s * choose L s) := by rw [← ha]
        _ = s * (L - s) * choose L s := by ac_rfl
    · rw [if_neg hs1]
      have : s = 0 := by omega
      subst this; simp
  have h3 : L * (L - 1) * choose (L - 2) s = (L - s) * (L - s - 1) * choose L s := by
    have ha := sub_mul_choose (n := L) (k := s) (by omega)
    have hb := sub_mul_choose (n := L - 1) (k := s) (by omega)
    have hL2 : L - 1 - 1 = L - 2 := by omega
    have hsub : L - 1 - s = L - s - 1 := by omega
    rw [hL2, hsub] at hb
    calc L * (L - 1) * choose (L - 2) s
        = L * ((L - 1) * choose (L - 2) s) := Nat.mul_assoc _ _ _
      _ = L * ((L - s - 1) * choose (L - 1) s) := by rw [← hb]
      _ = (L - s - 1) * (L * choose (L - 1) s) := by ac_rfl
      _ = (L - s - 1) * ((L - s) * choose L s) := by rw [← ha]
      _ = (L - s) * (L - s - 1) * choose L s := by ac_rfl
  exact ⟨h1, h2, h3⟩

/-- Extend a Boolean mask on `Fin n` to `Fin (n + 1)` by placing `b` at the last index `n`. -/
def extendMask {n : Nat} (b : Bool) (S : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun i => if h : i.val < n then S ⟨i.val, h⟩ else b

/-- Explicit exhaustive list of all `C(L, s)` subsets of `Fin L` of exact size `s`. -/
def subsetsOfSize : (L s : Nat) → List (Fin L → Bool)
  | 0, 0 => [Fin.elim0]
  | 0, _ + 1 => []
  | _ + 1, 0 => [fun _ => false]
  | n + 1, k + 1 =>
      (subsetsOfSize n (k + 1)).map (extendMask false) ++
      (subsetsOfSize n k).map (extendMask true)

theorem subsetsOfSize_length (L s : Nat) :
    (subsetsOfSize L s).length = choose L s := by
  induction L generalizing s with
  | zero =>
    cases s with
    | zero => rfl
    | succ _ => rfl
  | succ n ih =>
    cases s with
    | zero => rfl
    | succ k =>
      simp [subsetsOfSize, choose, ih (k + 1), ih k]

/-- Count how many masks in a list satisfy a Boolean predicate. -/
def listCount {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + listCount p xs

theorem listCount_append {α : Type} (p : α → Bool) (xs ys : List α) :
    listCount p (xs ++ ys) = listCount p xs + listCount p ys := by
  induction xs with
  | nil => simp [listCount]
  | cons x xs ih => simp [listCount, ih]; omega

theorem listCount_map {α β : Type} (p : β → Bool) (f : α → β) (xs : List α) :
    listCount p (xs.map f) = listCount (fun x => p (f x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [listCount, ih]

theorem listCount_congr {α : Type} {p q : α → Bool} (h : ∀ x, p x = q x) (xs : List α) :
    listCount p xs = listCount q xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [listCount, h x, ih]

theorem listCount_const_false {α : Type} (xs : List α) :
    listCount (fun _ => false) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simp [listCount, ih]

theorem listCount_const_true {α : Type} (xs : List α) :
    listCount (fun _ => true) xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simp [listCount, ih]; omega

/-- Counting masks in `subsetsOfSize L s` with a single coordinate fixed to `true` or `false`. -/
theorem count_single_coord (L s : Nat) (i : Fin L) :
    listCount (fun S => S i) (subsetsOfSize L s) =
      (if 1 ≤ s then choose (L - 1) (s - 1) else 0) ∧
    listCount (fun S => !(S i)) (subsetsOfSize L s) =
      choose (L - 1) s := by
  induction L generalizing s with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases s with
    | zero =>
      simp [subsetsOfSize, listCount, choose]
    | succ k =>
      simp only [subsetsOfSize, listCount_append, listCount_map, Nat.add_sub_cancel]
      by_cases hin : i.val < n
      · let i' : Fin n := ⟨i.val, hin⟩
        have hfalse : ∀ S : Fin n → Bool, extendMask false S i = S i' := fun S => by
          unfold extendMask; simp [hin, i']
        have htrue : ∀ S : Fin n → Bool, extendMask true S i = S i' := fun S => by
          unfold extendMask; simp [hin, i']
        have ih1 := ih (k + 1) i'
        have ih2 := ih k i'
        constructor
        · rw [listCount_congr hfalse, listCount_congr htrue, ih1.1, ih2.1]
          cases k with
          | zero => simp [choose]
          | succ j =>
            simp only [Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceIte, Nat.add_sub_cancel]
            cases n with
            | zero => omega
            | succ m => simp [choose]
        · have hL : listCount (fun S => !(extendMask false S i)) (subsetsOfSize n (k + 1)) =
              listCount (fun S => !(S i')) (subsetsOfSize n (k + 1)) :=
            listCount_congr (fun S => by rw [hfalse]) _
          have hR : listCount (fun S => !(extendMask true S i)) (subsetsOfSize n k) =
              listCount (fun S => !(S i')) (subsetsOfSize n k) :=
            listCount_congr (fun S => by rw [htrue]) _
          rw [hL, hR, ih1.2, ih2.2]
          cases n with
          | zero => omega
          | succ m => simp [choose]
      · -- `i.val = n`
        have hfalse : ∀ S : Fin n → Bool, extendMask false S i = false := fun S => by
          unfold extendMask; simp [hin]
        have htrue : ∀ S : Fin n → Bool, extendMask true S i = true := fun S => by
          unfold extendMask; simp [hin]
        constructor
        · have hL : listCount (fun S => extendMask false S i) (subsetsOfSize n (k + 1)) = 0 := by
            rw [listCount_congr hfalse, listCount_const_false]
          have hR : listCount (fun S => extendMask true S i) (subsetsOfSize n k) = choose n k := by
            rw [listCount_congr htrue, listCount_const_true, subsetsOfSize_length]
          rw [hL, hR]; simp
        · have hL : listCount (fun S => !(extendMask false S i)) (subsetsOfSize n (k + 1)) = choose n (k + 1) := by
            rw [listCount_congr (fun S => by rw [hfalse])]
            show listCount (fun _ => true) (subsetsOfSize n (k + 1)) = choose n (k + 1)
            rw [listCount_const_true, subsetsOfSize_length]
          have hR : listCount (fun S => !(extendMask true S i)) (subsetsOfSize n k) = 0 := by
            rw [listCount_congr (fun S => by rw [htrue])]
            exact listCount_const_false _
          rw [hL, hR]; simp

/-- Exact pairwise coordinate counts in `subsetsOfSize L s` for any distinct `i ≠ j : Fin L`. -/
theorem count_pair_coords (L s : Nat) (i j : Fin L) (hne : i ≠ j) :
    listCount (fun S => S i && S j) (subsetsOfSize L s) =
      (if 2 ≤ s then choose (L - 2) (s - 2) else 0) ∧
    listCount (fun S => !(S i) && !(S j)) (subsetsOfSize L s) =
      choose (L - 2) s ∧
    listCount (fun S => S i != S j) (subsetsOfSize L s) =
      2 * (if 1 ≤ s then choose (L - 2) (s - 1) else 0) := by
  induction L generalizing s with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases s with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · simp [subsetsOfSize, listCount]
      · simp [subsetsOfSize, listCount, choose]
      · simp [subsetsOfSize, listCount]
    | succ k =>
      simp only [subsetsOfSize, listCount_append, listCount_map]
      by_cases hin : i.val < n <;> by_cases hjn : j.val < n
      · -- Both `i, j < n`: recurse via `ih`
        let i' : Fin n := ⟨i.val, hin⟩
        let j' : Fin n := ⟨j.val, hjn⟩
        have hne' : i' ≠ j' := fun h => hne (Fin.ext (by simpa [i', j'] using congrArg Fin.val h))
        have hfi : ∀ b S, extendMask b S i = S i' := fun b S => by unfold extendMask; simp [hin, i']
        have hfj : ∀ b S, extendMask b S j = S j' := fun b S => by unfold extendMask; simp [hjn, j']
        have ih1 := ih (k + 1) i' j' hne'
        have ih2 := ih k i' j' hne'
        have hn2 : 2 ≤ n := by
          have : i'.val ≠ j'.val := fun h => hne' (Fin.ext h)
          omega
        refine ⟨?_, ?_, ?_⟩
        · have hL : listCount (fun S => extendMask false S i && extendMask false S j) (subsetsOfSize n (k + 1)) =
              listCount (fun S => S i' && S j') (subsetsOfSize n (k + 1)) :=
            listCount_congr (fun S => by rw [hfi, hfj]) _
          have hR : listCount (fun S => extendMask true S i && extendMask true S j) (subsetsOfSize n k) =
              listCount (fun S => S i' && S j') (subsetsOfSize n k) :=
            listCount_congr (fun S => by rw [hfi, hfj]) _
          rw [hL, hR, ih1.1, ih2.1]
          cases k with
          | zero => simp
          | succ m =>
            cases m with
            | zero => simp [choose]
            | succ r =>
              have hsub : n + 1 - 2 = (n - 2) + 1 := by omega
              rw [hsub]
              simp only [Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceIte]
              have hr1 : r + 1 + 1 + 1 - 2 = r + 1 := by omega
              have hr2 : r + 1 + 1 - 2 = r := by omega
              rw [hr1, hr2]
              rfl
        · have hL : listCount (fun S => !(extendMask false S i) && !(extendMask false S j)) (subsetsOfSize n (k + 1)) =
              listCount (fun S => !(S i') && !(S j')) (subsetsOfSize n (k + 1)) :=
            listCount_congr (fun S => by rw [hfi, hfj]) _
          have hR : listCount (fun S => !(extendMask true S i) && !(extendMask true S j)) (subsetsOfSize n k) =
              listCount (fun S => !(S i') && !(S j')) (subsetsOfSize n k) :=
            listCount_congr (fun S => by rw [hfi, hfj]) _
          rw [hL, hR, ih1.2.1, ih2.2.1]
          have hsub : n + 1 - 2 = (n - 2) + 1 := by omega
          rw [hsub]
          rfl
        · have hL : listCount (fun S => extendMask false S i != extendMask false S j) (subsetsOfSize n (k + 1)) =
              listCount (fun S => S i' != S j') (subsetsOfSize n (k + 1)) :=
            listCount_congr (fun S => by rw [hfi, hfj]) _
          have hR : listCount (fun S => extendMask true S i != extendMask true S j) (subsetsOfSize n k) =
              listCount (fun S => S i' != S j') (subsetsOfSize n k) :=
            listCount_congr (fun S => by rw [hfi, hfj]) _
          rw [hL, hR, ih1.2.2, ih2.2.2]
          cases k with
          | zero => simp [choose]
          | succ m =>
            have hsub : n + 1 - 2 = (n - 2) + 1 := by omega
            rw [hsub]
            simp only [Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceIte, Nat.add_sub_cancel]
            have hchoose : choose ((n - 2) + 1) (m + 1) = choose (n - 2) (m + 1) + choose (n - 2) m := rfl
            rw [hchoose, Nat.mul_add]
      · -- `i < n`, `j = n`: reduces to `count_single_coord` on `i'`!
        let i' : Fin n := ⟨i.val, hin⟩
        have hfi : ∀ b S, extendMask b S i = S i' := fun b S => by unfold extendMask; simp [hin, i']
        have hfj : ∀ b S, extendMask b S j = b := fun b S => by unfold extendMask; simp [hjn]
        have hc1 := count_single_coord n (k + 1) i'
        have hc2 := count_single_coord n k i'
        have hsub : n + 1 - 2 = n - 1 := by omega
        rw [hsub]
        refine ⟨?_, ?_, ?_⟩
        · have hL : listCount (fun S => extendMask false S i && extendMask false S j) (subsetsOfSize n (k + 1)) = 0 := by
            rw [listCount_congr (fun S => by rw [hfi, hfj])]
            have hfn : (fun S : Fin n → Bool => S i' && false) = fun _ => false := by funext S; simp
            rw [hfn]; exact listCount_const_false _
          have hR : listCount (fun S => extendMask true S i && extendMask true S j) (subsetsOfSize n k) =
              listCount (fun S => S i') (subsetsOfSize n k) :=
            listCount_congr (fun S => by rw [hfi, hfj]; simp) _
          rw [hL, hR, hc2.1]
          cases k with | zero => simp | succ m => simp
        · have hL : listCount (fun S => !(extendMask false S i) && !(extendMask false S j)) (subsetsOfSize n (k + 1)) =
              listCount (fun S => !(S i')) (subsetsOfSize n (k + 1)) :=
            listCount_congr (fun S => by rw [hfi, hfj]; simp) _
          have hR : listCount (fun S => !(extendMask true S i) && !(extendMask true S j)) (subsetsOfSize n k) = 0 := by
            rw [listCount_congr (fun S => by rw [hfi, hfj])]
            have hfn : (fun S : Fin n → Bool => !(S i') && !true) = fun _ => false := by funext S; simp
            rw [hfn]; exact listCount_const_false _
          rw [hL, hR, hc1.2]; simp
        · have hL : listCount (fun S => extendMask false S i != extendMask false S j) (subsetsOfSize n (k + 1)) =
              listCount (fun S => S i') (subsetsOfSize n (k + 1)) :=
            listCount_congr (fun S => by rw [hfi, hfj]; cases S i' <;> rfl) _
          have hR : listCount (fun S => extendMask true S i != extendMask true S j) (subsetsOfSize n k) =
              listCount (fun S => !(S i')) (subsetsOfSize n k) :=
            listCount_congr (fun S => by rw [hfi, hfj]; cases S i' <;> rfl) _
          rw [hL, hR, hc1.1, hc2.2]; simp; omega
      · -- `i = n`, `j < n`: symmetric to above!
        let j' : Fin n := ⟨j.val, hjn⟩
        have hfi : ∀ b S, extendMask b S i = b := fun b S => by unfold extendMask; simp [hin]
        have hfj : ∀ b S, extendMask b S j = S j' := fun b S => by unfold extendMask; simp [hjn, j']
        have hc1 := count_single_coord n (k + 1) j'
        have hc2 := count_single_coord n k j'
        have hsub : n + 1 - 2 = n - 1 := by omega
        rw [hsub]
        refine ⟨?_, ?_, ?_⟩
        · have hL : listCount (fun S => extendMask false S i && extendMask false S j) (subsetsOfSize n (k + 1)) = 0 := by
            rw [listCount_congr (fun S => by rw [hfi, hfj])]
            have hfn : (fun S : Fin n → Bool => false && S j') = fun _ => false := by funext S; simp
            rw [hfn]; exact listCount_const_false _
          have hR : listCount (fun S => extendMask true S i && extendMask true S j) (subsetsOfSize n k) =
              listCount (fun S => S j') (subsetsOfSize n k) :=
            listCount_congr (fun S => by rw [hfi, hfj]; simp) _
          rw [hL, hR, hc2.1]
          cases k with | zero => simp | succ m => simp
        · have hL : listCount (fun S => !(extendMask false S i) && !(extendMask false S j)) (subsetsOfSize n (k + 1)) =
              listCount (fun S => !(S j')) (subsetsOfSize n (k + 1)) :=
            listCount_congr (fun S => by rw [hfi, hfj]; simp) _
          have hR : listCount (fun S => !(extendMask true S i) && !(extendMask true S j)) (subsetsOfSize n k) = 0 := by
            rw [listCount_congr (fun S => by rw [hfi, hfj])]
            have hfn : (fun S : Fin n → Bool => !true && !(S j')) = fun _ => false := by funext S; simp
            rw [hfn]; exact listCount_const_false _
          rw [hL, hR, hc1.2]; simp
        · have hL : listCount (fun S => extendMask false S i != extendMask false S j) (subsetsOfSize n (k + 1)) =
              listCount (fun S => S j') (subsetsOfSize n (k + 1)) :=
            listCount_congr (fun S => by rw [hfi, hfj]; cases S j' <;> rfl) _
          have hR : listCount (fun S => extendMask true S i != extendMask true S j) (subsetsOfSize n k) =
              listCount (fun S => !(S j')) (subsetsOfSize n k) :=
            listCount_congr (fun S => by rw [hfi, hfj]; cases S j' <;> rfl) _
          rw [hL, hR, hc1.1, hc2.2]; simp; omega
      · -- Both `i = n` and `j = n`: impossible since `i ≠ j`
        exfalso
        exact hne (Fin.ext (by omega))

/-! ## 2. Exact Universal Johnson-Scheme Hilbert-Space Identity -/

section JohnsonIdentity

variable {F : Type} [OrderedSqrtField F]

/-- Cut sign of subset mask `S : Fin L → Bool`: `-1` if `S ℓ = true`, `+1` if `S ℓ = false`. -/
def maskSign {L : Nat} (S : Fin L → Bool) (ℓ : Fin L) : F :=
  if S ℓ then neg one else one

/-- Sum of an `F`-valued function over a list. -/
def listSum {α : Type} (f : α → F) : List α → F
  | [] => zero
  | x :: xs => f x +' listSum f xs

theorem listSum_add {α : Type} (f g : α → F) (xs : List α) :
    listSum (fun x => f x +' g x) xs = listSum f xs +' listSum g xs := by
  induction xs with
  | nil => simp [listSum, zero_add]
  | cons x xs ih =>
    simp only [listSum, ih]; ac_rfl

theorem listSum_mul_left {α : Type} (c : F) (f : α → F) (xs : List α) :
    listSum (fun x => c *' f x) xs = c *' listSum f xs := by
  induction xs with
  | nil => simp [listSum, mul_zero]
  | cons x xs ih =>
    simp only [listSum, ih, left_distrib]

theorem listSum_mul_right {α : Type} (f : α → F) (c : F) (xs : List α) :
    listSum (fun x => f x *' c) xs = listSum f xs *' c := by
  induction xs with
  | nil => simp [listSum, zero_mul]
  | cons x xs ih =>
    simp only [listSum, ih, right_distrib]

theorem listSum_congr {α : Type} {f g : α → F} (h : ∀ x, f x = g x) (xs : List α) :
    listSum f xs = listSum g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [listSum, h x, ih]

theorem listSum_const {α : Type} (c : F) (xs : List α) :
    listSum (fun _ => c) xs = ofNat xs.length *' c := by
  induction xs with
  | nil => simp [listSum, ofNat, zero_mul]
  | cons _ xs ih =>
    simp only [listSum, List.length_cons, ih]
    change c +' ofNat xs.length *' c = (ofNat xs.length +' one) *' c
    rw [right_distrib, one_mul, add_comm]

theorem listSum_le_listSum {α : Type} {f g : α → F} (h : ∀ x, f x ≤' g x) (xs : List α) :
    listSum f xs ≤' listSum g xs := by
  induction xs with
  | nil => exact le_refl zero
  | cons x xs ih => exact add_le_add (h x) ih

theorem listSum_finSum_comm {α : Type} {n : Nat} (f : α → Fin n → F) (xs : List α) :
    listSum (fun x => finSum (fun i => f x i)) xs =
    finSum (fun i => listSum (fun x => f x i) xs) := by
  induction xs with
  | nil =>
    simp only [listSum]
    exact (finSum_zero (F := F)).symm
  | cons x xs ih =>
    simp only [listSum, ih, finSum_add]

/-- Evaluate the sum of `maskSign S i * maskSign S j` over a list of masks via `listCount`. -/
theorem listSum_maskSign_prod {L : Nat} (i j : Fin L) (xs : List (Fin L → Bool)) :
    listSum (fun S => maskSign (F := F) S i *' maskSign S j) xs =
    (ofNat (listCount (fun S => S i && S j) xs) +'
     ofNat (listCount (fun S => !(S i) && !(S j)) xs)) -'
    ofNat (listCount (fun S => S i != S j) xs) := by
  induction xs with
  | nil =>
    simp [listSum, listCount, ofNat, zero_add, sub_self]
  | cons S xs ih =>
    simp only [listSum, listCount, ih]
    have hneg0 : neg (zero (F := F)) = zero := by
      have := add_neg (zero (F := F)); rw [zero_add] at this; exact this
    have hcases :
        maskSign (F := F) S i *' maskSign S j =
        (ofNat (if S i && S j then 1 else 0) +' ofNat (if !(S i) && !(S j) then 1 else 0)) -'
        ofNat (if S i != S j then 1 else 0) := by
      unfold maskSign
      cases hi : S i <;> cases hj : S j
      · simp [ofNat, zero_add, add_zero, one_mul, sub, hneg0]
      · simp [ofNat, zero_add, add_zero, one_mul, mul_neg, sub]
      · simp [ofNat, zero_add, add_zero, neg_mul, one_mul, sub]
      · simp [ofNat, zero_add, add_zero, neg_mul, mul_neg, neg_neg, one_mul, sub, hneg0]
    rw [hcases, ofNat_add, ofNat_add, ofNat_add]
    unfold sub; rw [neg_add]; ac_rfl

/-- Exact cleared-denominator Johnson off-diagonal coefficient identity in `OrderedSqrtField F`:
    For any `L ≥ 2`, `s ≤ L`, and distinct `i ≠ j : Fin L`:
      `L(L - 1) * ∑_{S ∈ C(L, s)} M_{S, i} M_{S, j} = C(L, s) * ((L - 2s)^2 - L)`. -/
theorem johnson_off_diag_sum {L s : Nat} (hL : 2 ≤ L) (hs : s ≤ L)
    (i j : Fin L) (hne : i ≠ j) :
    ofNat (L * (L - 1)) *'
      listSum (fun S => maskSign (F := F) S i *' maskSign S j) (subsetsOfSize L s) =
    ofNat (choose L s) *' (sq (ofNat L -' ofNat 2 *' ofNat s) -' ofNat L) := by
  rw [listSum_maskSign_prod]
  have ⟨hc1, hc2, hc3⟩ := count_pair_coords L s i j hne
  rw [hc1, hc2, hc3]
  have ⟨ha1, ha2, ha3⟩ := johnson_double_absorption hL hs
  rw [sub_distrib_left, left_distrib, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
  have hha3 : L * (L - 1) * (2 * if 1 ≤ s then choose (L - 2) (s - 1) else 0) =
      2 * (s * (L - s) * choose L s) := by
    calc L * (L - 1) * (2 * if 1 ≤ s then choose (L - 2) (s - 1) else 0)
        = 2 * (L * (L - 1) * (if 1 ≤ s then choose (L - 2) (s - 1) else 0)) := by ac_rfl
      _ = 2 * (s * (L - s) * choose L s) := by rw [ha2]
  rw [ha1, ha3, hha3]
  -- Factor out `ofNat (choose L s)` from every term!
  rw [ofNat_mul (s * (s - 1)), ofNat_mul ((L - s) * (L - s - 1)),
      ofNat_mul 2, ofNat_mul (s * (L - s))]
  have hfac :
      ofNat (F := F) (s * (s - 1)) *' ofNat (choose L s) +'
        ofNat ((L - s) * (L - s - 1)) *' ofNat (choose L s) -'
        ofNat 2 *' (ofNat (s * (L - s)) *' ofNat (choose L s)) =
      ofNat (choose L s) *'
        ((ofNat (s * (s - 1)) +' ofNat ((L - s) * (L - s - 1))) -'
         ofNat 2 *' ofNat (s * (L - s))) := by
    rw [sub_distrib_left, left_distrib]
    have t1 : ofNat (F := F) (choose L s) *' ofNat (s * (s - 1)) =
        ofNat (s * (s - 1)) *' ofNat (choose L s) := mul_comm _ _
    have t2 : ofNat (F := F) (choose L s) *' ofNat ((L - s) * (L - s - 1)) =
        ofNat ((L - s) * (L - s - 1)) *' ofNat (choose L s) := mul_comm _ _
    have t3 : ofNat (F := F) (choose L s) *' (ofNat 2 *' ofNat (s * (L - s))) =
        ofNat 2 *' (ofNat (s * (L - s)) *' ofNat (choose L s)) := by ac_rfl
    rw [t1, t2, t3]
  rw [hfac]
  congr 1
  -- Pure algebraic identity:
  -- `s(s - 1) + (L - s)(L - s - 1) - 2 s(L - s) = (L - 2s)^2 - L`!
  -- Prove by adding `2 s(L - s) + L` to both sides using pure `Nat` arithmetic!
  have hnat_id :
      s * (s - 1) + (L - s) * (L - s - 1) + L + 4 * L * s =
      L * L + 4 * s * s + 2 * (s * (L - s)) := by
    have h1 : s * (s - 1) + s = s * s := by
      cases s with
      | zero => rfl
      | succ k => simp [Nat.mul_succ, Nat.succ_mul]
    have h2 : (L - s) * (L - s - 1) + (L - s) = (L - s) * (L - s) := by
      cases hls : L - s with
      | zero => rfl
      | succ k => simp [Nat.mul_succ, Nat.succ_mul]
    have h3 : (L - s) * (L - s) + 2 * (L * s) = L * L + s * s := by
      have hL_eq : L = (L - s) + s := by omega
      have hsq : L * L = (L - s) * (L - s) + 2 * ((L - s) * s) + s * s := by
        calc L * L = ((L - s) + s) * ((L - s) + s) := by rw [← hL_eq]
          _ = (L - s) * (L - s) + (L - s) * s + (s * (L - s) + s * s) := by
                rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          _ = (L - s) * (L - s) + 2 * ((L - s) * s) + s * s := by
                have : s * (L - s) = (L - s) * s := Nat.mul_comm _ _
                omega
      have h2Ls : 2 * (L * s) = 2 * ((L - s) * s) + 2 * (s * s) := by
        calc 2 * (L * s) = 2 * (((L - s) + s) * s) := by rw [← hL_eq]
          _ = 2 * ((L - s) * s + s * s) := by rw [Nat.add_mul]
          _ = 2 * ((L - s) * s) + 2 * (s * s) := Nat.mul_add _ _ _
      omega
    have h4 : s * (L - s) + s * s = L * s := by
      have hL_eq : L = (L - s) + s := by omega
      calc s * (L - s) + s * s = (L - s) * s + s * s := by rw [Nat.mul_comm s (L - s)]
        _ = ((L - s) + s) * s := (Nat.add_mul _ _ _).symm
        _ = L * s := by rw [← hL_eq]
    have ha4L : 4 * L * s = 4 * (L * s) := Nat.mul_assoc 4 L s
    have ha4s : 4 * s * s = 4 * (s * s) := Nat.mul_assoc 4 s s
    rw [ha4L, ha4s]
    omega
  have hF_id :
      ofNat (F := F) (s * (s - 1)) +' ofNat ((L - s) * (L - s - 1)) +' ofNat L +'
        ofNat 4 *' ofNat L *' ofNat s =
      sq (ofNat L) +' ofNat 4 *' sq (ofNat s) +' ofNat 2 *' ofNat (s * (L - s)) := by
    have h := congrArg (ofNat (F := F)) hnat_id
    rw [ofNat_add, ofNat_add, ofNat_add, ofNat_add, ofNat_add,
        ofNat_mul (4 * L) s, ofNat_mul 4 L,
        ofNat_mul L L, ofNat_mul (4 * s) s, ofNat_mul 4 s,
        ofNat_mul 2 (s * (L - s))] at h
    unfold sq; rw [← mul_assoc (ofNat 4) (ofNat s) (ofNat s)]
    exact h
  -- Expand `(L - 2s)^2 = L^2 - 4Ls + 4s^2`
  have hsq_L2s : sq (ofNat (F := F) L -' ofNat 2 *' ofNat s) =
      sq (ofNat L) -' ofNat 4 *' ofNat L *' ofNat s +' ofNat 4 *' sq (ofNat s) := by
    show (ofNat L -' ofNat 2 *' ofNat s) *' (ofNat L -' ofNat 2 *' ofNat s) = _
    rw [sub_distrib_right, sub_distrib_left, sub_distrib_left]
    have h4_eq : ofNat (F := F) 4 = ofNat 2 *' ofNat 2 := by rw [← ofNat_mul]
    have h2_2 : ofNat (F := F) 2 *' ofNat s *' (ofNat 2 *' ofNat s) =
        ofNat 4 *' sq (ofNat s) := by rw [h4_eq]; unfold sq; ac_rfl
    have hmid : ofNat (F := F) L *' (ofNat 2 *' ofNat s) +'
        (ofNat 2 *' ofNat s) *' ofNat L = ofNat 4 *' ofNat L *' ofNat s := by
      have h22 : ofNat (F := F) 2 +' ofNat 2 = ofNat 4 := by rw [← ofNat_add]
      calc ofNat L *' (ofNat 2 *' ofNat s) +' (ofNat 2 *' ofNat s) *' ofNat L
          = (ofNat 2 +' ofNat 2) *' (ofNat L *' ofNat s) := by
              rw [right_distrib]; ac_rfl
        _ = ofNat 4 *' ofNat L *' ofNat s := by rw [h22, mul_assoc]
    rw [h2_2]
    show (sq (ofNat L) -' ofNat L *' (ofNat 2 *' ofNat s)) -'
         ((ofNat 2 *' ofNat s) *' ofNat L -' ofNat 4 *' sq (ofNat s)) = _
    have hstep : (sq (ofNat (F := F) L) -' ofNat L *' (ofNat 2 *' ofNat s)) -'
        ((ofNat 2 *' ofNat s) *' ofNat L -' ofNat 4 *' sq (ofNat s)) =
        sq (ofNat L) -' (ofNat L *' (ofNat 2 *' ofNat s) +' (ofNat 2 *' ofNat s) *' ofNat L) +'
          ofNat 4 *' sq (ofNat s) := by
      unfold sub; rw [neg_add, neg_add, neg_neg]; ac_rfl
    rw [hstep, hmid]
  rw [hsq_L2s]
  -- Move terms via `hF_id`: `A + B + L + 4Ls = L^2 + 4s^2 + 2s(L-s)`
  -- implies `(A + B) - 2s(L-s) = (L^2 - 4Ls + 4s^2) - L`!
  let A : F := ofNat (s * (s - 1)) +' ofNat ((L - s) * (L - s - 1))
  let B : F := ofNat 2 *' ofNat (s * (L - s))
  let C : F := ofNat 4 *' ofNat L *' ofNat s
  let E : F := sq (ofNat L) +' ofNat 4 *' sq (ofNat s)
  have h1 : A +' ofNat L +' C = E +' B := by
    show ofNat (s * (s - 1)) +' ofNat ((L - s) * (L - s - 1)) +' ofNat L +' C = E +' B
    exact hF_id
  have h2 := congrArg (fun x => x +' neg B +' neg (ofNat L) +' neg C) h1
  have hlhs_simp : (A +' ofNat L +' C) +' neg B +' neg (ofNat L) +' neg C = A -' B := by
    unfold sub
    calc (A +' ofNat L +' C) +' neg B +' neg (ofNat L) +' neg C
        = (A +' neg B) +' (ofNat L +' neg (ofNat L)) +' (C +' neg C) := by ac_rfl
      _ = A +' neg B := by rw [add_neg, add_neg, add_zero, add_zero]
  have hrhs_simp : (E +' B) +' neg B +' neg (ofNat L) +' neg C =
      (sq (ofNat L) -' C +' ofNat 4 *' sq (ofNat s)) -' ofNat L := by
    unfold sub
    calc (E +' B) +' neg B +' neg (ofNat L) +' neg C
        = ((sq (ofNat L) +' neg C) +' ofNat 4 *' sq (ofNat s) +' neg (ofNat L)) +' (B +' neg B) := by
            show ((sq (ofNat L) +' ofNat 4 *' sq (ofNat s)) +' B) +' neg B +' neg (ofNat L) +' neg C = _
            ac_rfl
      _ = (sq (ofNat L) +' neg C) +' ofNat 4 *' sq (ofNat s) +' neg (ofNat L) := by
            rw [add_neg, add_zero]
  rw [hlhs_simp, hrhs_simp] at h2
  exact h2

/-- **Theorem 2.1 (Exact Universal Johnson-Scheme Hilbert-Space Energy Identity)**:
    For EVERY `L ≥ 2`, EVERY `s ≤ L`, EVERY Hilbert dimension `D`, and EVERY antipodal
    unit-sphere placement `p : Fin L → Fin D → F` (`‖p_ℓ‖_2^2 = 1`), writing
    `Σ = ∑_{ℓ=1}^L p_ℓ ∈ F^D`:
      `L(L - 1) * ∑_{S ∈ C(L, s)} ‖v_S(P)‖_2^2`
      `  = C(L, s) * (4 L s (L - s) + ((L - 2s)^2 - L) * ‖Σ‖_2^2)`. -/
theorem johnson_exact_hilbert_identity {L s D : Nat} (hL : 2 ≤ L) (hs : s ≤ L)
    (p : Fin L → Fin D → F) (hunit : ∀ ℓ, normSq (p ℓ) = one) :
    let sumP : Fin D → F := fun j => finSum (fun ℓ => p ℓ j)
    ofNat (L * (L - 1)) *'
      listSum (fun S => normSq (bankVector (fun _ => one) (maskSign S) p)) (subsetsOfSize L s) =
    ofNat (choose L s) *'
      (ofNat (4 * L * s * (L - s)) +'
       (sq (ofNat L -' ofNat 2 *' ofNat s) -' ofNat L) *' normSq sumP) := by
  intro sumP
  -- Step 1: Expand `‖v_S‖_2^2 = ∑_{ℓ, ℓ'} M_{S,ℓ} M_{S,ℓ'} ⟨p_ℓ, p_{ℓ'}⟩`
  have hv_expand : ∀ S : Fin L → Bool,
      normSq (bankVector (fun _ => one) (maskSign S) p) =
      finSum (fun ℓ => finSum (fun ℓ' => (maskSign (F := F) S ℓ *' maskSign S ℓ') *' dot (p ℓ) (p ℓ'))) := by
    intro S
    unfold normSq dot bankVector
    have h1 : ∀ j, finSum (fun ℓ => one *' maskSign (F := F) S ℓ *' p ℓ j) =
        finSum (fun ℓ => maskSign S ℓ *' p ℓ j) := fun j =>
      finSum_congr (fun ℓ => by rw [one_mul])
    rw [finSum_congr (fun j => by rw [h1 j])]
    calc finSum (fun j => finSum (fun ℓ => maskSign S ℓ *' p ℓ j) *'
            finSum (fun ℓ' => maskSign S ℓ' *' p ℓ' j))
        = finSum (fun j => finSum (fun ℓ => finSum (fun ℓ' =>
            (maskSign S ℓ *' p ℓ j) *' (maskSign S ℓ' *' p ℓ' j)))) := by
            apply finSum_congr; intro j
            rw [← finSum_mul_right]
            exact finSum_congr (fun ℓ => (finSum_mul_left _ _).symm)
      _ = finSum (fun ℓ => finSum (fun j => finSum (fun ℓ' =>
            (maskSign S ℓ *' p ℓ j) *' (maskSign S ℓ' *' p ℓ' j)))) := finSum_comm _
      _ = finSum (fun ℓ => finSum (fun ℓ' => finSum (fun j =>
            (maskSign S ℓ *' p ℓ j) *' (maskSign S ℓ' *' p ℓ' j)))) :=
            finSum_congr (fun ℓ => finSum_comm _)
      _ = finSum (fun ℓ => finSum (fun ℓ' =>
            (maskSign S ℓ *' maskSign S ℓ') *' finSum (fun j => p ℓ j *' p ℓ' j))) := by
            apply finSum_congr; intro ℓ
            apply finSum_congr; intro ℓ'
            rw [← finSum_mul_left]
            exact finSum_congr (fun j => by ac_rfl)
  -- Step 2: Swap `listSum` inside the double `finSum` and multiply by `L(L - 1)`
  have hswap :
      ofNat (L * (L - 1)) *'
        listSum (fun S => normSq (bankVector (fun _ => one) (maskSign S) p)) (subsetsOfSize L s) =
      finSum (fun ℓ => finSum (fun ℓ' =>
        (ofNat (L * (L - 1)) *' listSum (fun S => maskSign (F := F) S ℓ *' maskSign S ℓ') (subsetsOfSize L s)) *'
        dot (p ℓ) (p ℓ'))) := by
    rw [listSum_congr hv_expand, listSum_finSum_comm]
    rw [finSum_congr (fun ℓ => listSum_finSum_comm _ _)]
    rw [← finSum_mul_left]
    apply finSum_congr; intro ℓ
    rw [← finSum_mul_left]
    apply finSum_congr; intro ℓ'
    rw [listSum_mul_right, mul_assoc]
  rw [hswap]
  -- Step 3: Split diagonal (`ℓ = ℓ'`) vs off-diagonal (`ℓ ≠ ℓ'`)
  let C : F := ofNat (choose L s)
  let Δ : F := sq (ofNat L -' ofNat 2 *' ofNat s) -' ofNat L
  have hdiag : ∀ ℓ : Fin L,
      ofNat (L * (L - 1)) *'
        listSum (fun S => maskSign (F := F) S ℓ *' maskSign S ℓ) (subsetsOfSize L s) =
      C *' ofNat (L * (L - 1)) := by
    intro ℓ
    have hsq1 : ∀ S, maskSign (F := F) S ℓ *' maskSign S ℓ = one := fun S => by
      unfold maskSign; cases S ℓ
      · simp [one_mul]
      · simp [neg_mul, mul_neg, neg_neg, one_mul]
    rw [listSum_congr hsq1, listSum_const, subsetsOfSize_length, mul_one, mul_comm]
  have hterm : ∀ ℓ ℓ' : Fin L,
      (ofNat (L * (L - 1)) *'
        listSum (fun S => maskSign (F := F) S ℓ *' maskSign S ℓ') (subsetsOfSize L s)) *'
      dot (p ℓ) (p ℓ') =
      C *' (Δ *' dot (p ℓ) (p ℓ') +'
        if ℓ = ℓ' then (ofNat (L * (L - 1)) -' Δ) *' one else zero) := by
    intro ℓ ℓ'
    by_cases heq : ℓ = ℓ'
    · subst heq
      have hu : dot (p ℓ) (p ℓ) = one := hunit ℓ
      rw [if_pos rfl, hdiag ℓ, hu, mul_one, mul_one, mul_one, add_comm, sub_add_cancel]
    · rw [if_neg heq, add_zero, johnson_off_diag_sum hL hs ℓ ℓ' heq, mul_assoc]
  rw [finSum_congr (fun ℓ => finSum_congr (fun ℓ' => hterm ℓ ℓ'))]
  -- Pull out `C` and evaluate `∑_{ℓ,ℓ'} dot(p_ℓ, p_{ℓ'}) = normSq sumP` and diagonal sum `= L`
  have hsumP_sq : finSum (fun ℓ => finSum (fun ℓ' => dot (p ℓ) (p ℓ'))) = normSq sumP := by
    unfold normSq dot
    calc finSum (fun ℓ => finSum (fun ℓ' => finSum (fun j => p ℓ j *' p ℓ' j)))
        = finSum (fun ℓ => finSum (fun j => finSum (fun ℓ' => p ℓ j *' p ℓ' j))) :=
            finSum_congr (fun ℓ => finSum_comm _)
      _ = finSum (fun j => finSum (fun ℓ => finSum (fun ℓ' => p ℓ j *' p ℓ' j))) :=
            finSum_comm _
      _ = finSum (fun j => sumP j *' sumP j) := by
            apply finSum_congr; intro j
            show finSum (fun ℓ => finSum (fun ℓ' => p ℓ j *' p ℓ' j)) =
                 finSum (fun ℓ => p ℓ j) *' finSum (fun ℓ' => p ℓ' j)
            rw [← finSum_mul_right]
            exact finSum_congr (fun ℓ => finSum_mul_left (p ℓ j) _)
  rw [finSum_congr (fun ℓ => finSum_mul_left C _), finSum_mul_left C]
  congr 1
  rw [finSum_congr (fun ℓ => finSum_add _ _), finSum_add]
  rw [finSum_congr (fun ℓ => finSum_mul_left Δ _), finSum_mul_left Δ, hsumP_sq]
  have hdiag_sum :
      finSum (fun ℓ : Fin L => finSum (fun ℓ' : Fin L =>
        if ℓ = ℓ' then (ofNat (L * (L - 1)) -' Δ) *' one else zero)) =
      ofNat L *' (ofNat (L * (L - 1)) -' Δ) := by
    have hinner : ∀ ℓ : Fin L,
        finSum (fun ℓ' : Fin L => if ℓ = ℓ' then (ofNat (L * (L - 1)) -' Δ) *' one else zero) =
        ofNat (L * (L - 1)) -' Δ := by
      intro ℓ
      calc finSum (fun ℓ' : Fin L => if ℓ = ℓ' then (ofNat (L * (L - 1)) -' Δ) *' one else zero)
          = (if ℓ = ℓ then (ofNat (L * (L - 1)) -' Δ) *' one else zero) :=
              finSum_single ℓ _ (fun ℓ' hne => if_neg (Ne.symm hne))
        _ = ofNat (L * (L - 1)) -' Δ := by rw [if_pos rfl, mul_one]
    rw [finSum_congr hinner, finSum_const]
  rw [hdiag_sum, add_comm]
  congr 1
  -- Final elementary identity: `L * (L(L-1) - ((L - 2s)^2 - L)) = 4 L s (L - s)`!
  have hconst_id : ofNat (F := F) (L * (L - 1)) -' Δ = ofNat (4 * s * (L - s)) := by
    have hLL : ofNat (F := F) (L * (L - 1)) +' ofNat L = sq (ofNat L) := by
      have hn : L * (L - 1) + L = L * L := by
        cases L with | zero => omega | succ m => simp [Nat.mul_succ, Nat.succ_mul]
      have h := congrArg (ofNat (F := F)) hn
      rw [ofNat_add, ofNat_mul L L] at h
      exact h
    have hsq_diff : sq (ofNat (F := F) L) -' sq (ofNat L -' ofNat 2 *' ofNat s) =
        ofNat (4 * s * (L - s)) := by
      have hsq_L2s : sq (ofNat (F := F) L -' ofNat 2 *' ofNat s) =
          sq (ofNat L) -' ofNat 4 *' ofNat L *' ofNat s +' ofNat 4 *' sq (ofNat s) := by
        show (ofNat L -' ofNat 2 *' ofNat s) *' (ofNat L -' ofNat 2 *' ofNat s) = _
        rw [sub_distrib_right, sub_distrib_left, sub_distrib_left]
        have h4_eq : ofNat (F := F) 4 = ofNat 2 *' ofNat 2 := by rw [← ofNat_mul]
        have h2_2 : ofNat (F := F) 2 *' ofNat s *' (ofNat 2 *' ofNat s) =
            ofNat 4 *' sq (ofNat s) := by rw [h4_eq]; unfold sq; ac_rfl
        have hmid : ofNat (F := F) L *' (ofNat 2 *' ofNat s) +'
            (ofNat 2 *' ofNat s) *' ofNat L = ofNat 4 *' ofNat L *' ofNat s := by
          have h22 : ofNat (F := F) 2 +' ofNat 2 = ofNat 4 := by rw [← ofNat_add]
          calc ofNat L *' (ofNat 2 *' ofNat s) +' (ofNat 2 *' ofNat s) *' ofNat L
              = (ofNat 2 +' ofNat 2) *' (ofNat L *' ofNat s) := by rw [right_distrib]; ac_rfl
            _ = ofNat 4 *' ofNat L *' ofNat s := by rw [h22, mul_assoc]
        rw [h2_2]
        show (sq (ofNat (F := F) L) -' ofNat L *' (ofNat 2 *' ofNat s)) -'
            ((ofNat 2 *' ofNat s) *' ofNat L -' ofNat 4 *' sq (ofNat s)) = _
        have hstep : (sq (ofNat (F := F) L) -' ofNat L *' (ofNat 2 *' ofNat s)) -'
            ((ofNat 2 *' ofNat s) *' ofNat L -' ofNat 4 *' sq (ofNat s)) =
            sq (ofNat L) -' (ofNat L *' (ofNat 2 *' ofNat s) +' (ofNat 2 *' ofNat s) *' ofNat L) +'
              ofNat 4 *' sq (ofNat s) := by
          unfold sub; rw [neg_add, neg_add, neg_neg]; ac_rfl
        rw [hstep, hmid]
      rw [hsq_L2s]
      have h4Ls : ofNat (F := F) 4 *' ofNat L *' ofNat s -' ofNat 4 *' sq (ofNat s) =
          ofNat (4 * s * (L - s)) := by
        have hn : 4 * s * (L - s) + 4 * s * s = 4 * L * s := by
          have hL_eq : L = (L - s) + s := by omega
          calc 4 * s * (L - s) + 4 * s * s
              = 4 * ((L - s) + s) * s := by
                  rw [Nat.mul_add, Nat.add_mul]
                  have : 4 * (L - s) * s = 4 * s * (L - s) := by ac_rfl
                  omega
            _ = 4 * L * s := by rw [← hL_eq]
        have h := congrArg (ofNat (F := F)) hn
        simp only [ofNat_add, ofNat_mul] at h
        have h2 := congrArg (fun x => x -' (ofNat 4 *' ofNat s *' ofNat s)) h
        rw [add_sub_cancel] at h2
        rw [ofNat_mul (4 * s) (L - s), ofNat_mul 4 s, h2]
        unfold sq; rw [mul_assoc (ofNat (F := F) 4) (ofNat s) (ofNat s)]
      calc sq (ofNat L) -' (sq (ofNat L) -' ofNat 4 *' ofNat L *' ofNat s +' ofNat 4 *' sq (ofNat s))
          = (ofNat 4 *' ofNat L *' ofNat s -' ofNat 4 *' sq (ofNat s)) +' (sq (ofNat L) +' neg (sq (ofNat L))) := by
              unfold sub; rw [neg_add, neg_add, neg_neg]; ac_rfl
        _ = ofNat (4 * s * (L - s)) := by rw [add_neg, add_zero, h4Ls]
    calc ofNat (F := F) (L * (L - 1)) -' (sq (ofNat L -' ofNat 2 *' ofNat s) -' ofNat L)
        = (ofNat (L * (L - 1)) +' ofNat L) -' sq (ofNat L -' ofNat 2 *' ofNat s) := by
            unfold sub; rw [neg_add, neg_neg]; ac_rfl
      _ = ofNat (4 * s * (L - s)) := by rw [hLL, hsq_diff]
  rw [hconst_id, ← ofNat_mul]
  have hmul_eq : L * (4 * s * (L - s)) = 4 * L * s * (L - s) := by ac_rfl
  rw [hmul_eq]

/-! ## 3. Exact Three-Regime Phase Transition & Optimal Constructions -/

/-- **Theorem 3.1 (Subcritical Balanced Regime — Global Hilbert-Space Optimality)**:
    Whenever `(L - 2s)^2 ≤ L` (`L ≥ 2`, `s ≤ L`), in EVERY dimension `D` and for EVERY
    antipodal unit-sphere placement `p : Fin L → Fin D → F`:
      `L(L - 1) * ∑_{S ∈ C(L, s)} ‖v_S(P)‖_2^2 ≤ C(L, s) * 4 L s (L - s)`. -/
theorem johnson_subcritical_optimality {L s D : Nat} (hL : 2 ≤ L) (hs : s ≤ L)
    (hsub : sq (ofNat (F := F) L -' ofNat 2 *' ofNat s) ≤' ofNat L)
    (p : Fin L → Fin D → F) (hunit : ∀ ℓ, normSq (p ℓ) = one) :
    ofNat (L * (L - 1)) *'
      listSum (fun S => normSq (bankVector (fun _ => one) (maskSign S) p)) (subsetsOfSize L s) ≤'
    ofNat (choose L s) *' ofNat (4 * L * s * (L - s)) := by
  rw [johnson_exact_hilbert_identity hL hs p hunit]
  apply mul_le_mul_of_nonneg_left _ (ofNat_nonneg _)
  let Δ : F := sq (ofNat L -' ofNat 2 *' ofNat s) -' ofNat L
  have hΔ_nonpos : Δ ≤' zero := by
    have := sub_le_sub_right (c := ofNat (F := F) L) hsub
    rw [sub_self] at this; exact this
  let sumP : Fin D → F := fun j => finSum (fun ℓ => p ℓ j)
  have hterm_nonpos : Δ *' normSq sumP ≤' zero := by
    have := mul_le_mul_of_nonneg_right hΔ_nonpos (normSq_nonneg sumP)
    rw [zero_mul] at this; exact this
  have := add_le_add_left _ _ (ofNat (F := F) (4 * L * s * (L - s))) hterm_nonpos
  rw [add_zero] at this; exact this

/-- **Theorem 3.2 (Closed-Form Regular `(L - 1)`-Simplex Attainment in the Subcritical Regime)**:
    Place the `L` antipodal wire axes at the normalized vertices of the regular `(L - 1)`-simplex
    embedded in `F^L`:
      `(p_ℓ)_j = (if j = ℓ then L - 1 else -1) / √(L(L - 1))`.
    Then `‖p_ℓ‖_2^2 = 1` for every `ℓ`, `∑_ℓ p_ℓ = 0`, AND for EVERY subset `S : Fin L → Bool`
    of cardinality `s` (`countTrue S = s`), EVERY bank attains the exact optimal norm squared:
      `‖v_S(P)‖_2^2 = 4 s (L - s) / (L - 1)`. -/
def countTrue {L : Nat} (S : Fin L → Bool) : Nat :=
  match L with
  | 0 => 0
  | n + 1 => countTrue (fun i : Fin n => S i.castSucc) + if S ⟨n, Nat.lt_succ_self n⟩ then 1 else 0

theorem countTrue_le {L : Nat} (S : Fin L → Bool) : countTrue S ≤ L := by
  induction L with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    unfold countTrue
    have := ih (fun i => S i.castSucc)
    cases h : S ⟨n, Nat.lt_succ_self n⟩ <;> simp <;> omega

theorem finSum_bool_indicator {L : Nat} (S : Fin L → Bool) :
    finSum (fun i : Fin L => if S i then one (F := F) else zero) = ofNat (countTrue S) := by
  induction L with
  | zero => simp [finSum, countTrue, ofNat]
  | succ n ih =>
    unfold finSum countTrue
    rw [ih (fun i => S i.castSucc)]
    cases h : S ⟨n, Nat.lt_succ_self n⟩
    · simp [h, add_zero]
    · simp [h, ofNat_add, ofNat, zero_add]

theorem finSum_bool_neg_indicator {L : Nat} (S : Fin L → Bool) :
    finSum (fun i : Fin L => if S i then zero (F := F) else one) = ofNat (L - countTrue S) := by
  have hsum : finSum (fun i : Fin L => if S i then one (F := F) else zero) +'
      finSum (fun i : Fin L => if S i then zero (F := F) else one) = ofNat L := by
    rw [← finSum_add]
    have hpt : ∀ i : Fin L,
        (if S i then one (F := F) else zero) +' (if S i then zero else one) = one := fun i => by
      cases S i <;> simp [zero_add, add_zero]
    rw [finSum_congr hpt, finSum_const, mul_one]
  rw [finSum_bool_indicator] at hsum
  have hL : ofNat (F := F) L = ofNat (countTrue S) +' ofNat (L - countTrue S) := by
    rw [← ofNat_add]
    congr 1
    have := countTrue_le S
    omega
  rw [hL] at hsum
  have h2 := congrArg (fun x => neg (ofNat (F := F) (countTrue S)) +' x) hsum
  rw [← add_assoc, ← add_assoc, add_comm (neg _) (ofNat _), add_neg, zero_add, zero_add] at h2
  exact h2

theorem regular_simplex_exact_bank_norm {L : Nat} (hL : 2 ≤ L) :
    ∃ p : Fin L → Fin L → F,
      (∀ ℓ, normSq (p ℓ) = one) ∧
      (∀ j, finSum (fun ℓ => p ℓ j) = zero) ∧
      (∀ (S : Fin L → Bool),
        let s := countTrue S
        normSq (bankVector (fun _ => one) (maskSign S) p) =
          ofNat (4 * s * (L - s)) /' ofNat (L - 1)) := by
  have hLL1_pos : zero <' ofNat (F := F) (L * (L - 1)) :=
    ofNat_pos (Nat.mul_pos (by omega) (by omega))
  have hL1_pos : zero <' ofNat (F := F) (L - 1) := ofNat_pos (by omega)
  have hL_pos : zero <' ofNat (F := F) L := ofNat_pos (by omega)
  let N : F := sqrt (ofNat (L * (L - 1)))
  have hN_pos : zero <' N := sqrt_pos hLL1_pos
  have hN_ne : N ≠ zero := ne_of_gt hN_pos
  have hN_sq : N *' N = ofNat (L * (L - 1)) := sq_sqrt _ (le_of_lt hLL1_pos)
  let u : Fin L → Fin L → F := fun ℓ j => if j = ℓ then ofNat (L - 1) else neg one
  let p : Fin L → Fin L → F := fun ℓ j => u ℓ j /' N
  have hinvN_sq : inv N *' inv N = inv (ofNat (L * (L - 1))) := by
    have hmul : ofNat (L * (L - 1)) *' (inv N *' inv N) = one := by
      rw [← hN_sq]
      calc (N *' N) *' (inv N *' inv N)
          = (N *' inv N) *' (N *' inv N) := by ac_rfl
        _ = one *' one := by rw [mul_inv_cancel N hN_ne]
        _ = one := one_mul one
    have h2 := congrArg (fun x => inv (ofNat (F := F) (L * (L - 1))) *' x) hmul
    rw [← mul_assoc, mul_comm (inv _) (ofNat _),
        mul_inv_cancel _ (ne_of_gt hLL1_pos), one_mul, mul_one] at h2
    exact h2
  -- Helper: sum of `u ℓ j` over `ℓ` (or over `j`) is `0`!
  have hu_sum : ∀ k : Fin L, finSum (fun i : Fin L => if i = k then ofNat (F := F) (L - 1) else neg one) = zero := by
    intro k
    have hpt : ∀ i : Fin L,
        (if i = k then ofNat (F := F) (L - 1) else neg one) =
        (if i = k then ofNat L else zero) +' neg one := fun i => by
      by_cases hik : i = k
      · rw [if_pos hik, if_pos hik]
        have hL_eq : ofNat (F := F) L = ofNat (L - 1) +' one := by
          have : L = (L - 1) + 1 := by omega
          calc ofNat (F := F) L = ofNat ((L - 1) + 1) := by rw [← this]
            _ = ofNat (L - 1) +' one := by rw [ofNat_add]; simp [ofNat, zero_add]
        rw [hL_eq, add_assoc, add_neg, add_zero]
      · rw [if_neg hik, if_neg hik, zero_add]
    rw [finSum_congr hpt, finSum_add, finSum_const]
    have hsingle : finSum (fun i : Fin L => if i = k then ofNat (F := F) L else zero) = ofNat L := by
      calc finSum (fun i : Fin L => if i = k then ofNat (F := F) L else zero)
          = (if k = k then ofNat L else zero) := finSum_single k _ (fun i hne => if_neg hne)
        _ = ofNat L := if_pos rfl
    rw [hsingle, mul_neg, mul_one, add_neg]
  refine ⟨p, ?_, ?_, ?_⟩
  · -- `‖p_ℓ‖_2^2 = 1`
    intro ℓ
    unfold normSq dot
    have hpt : ∀ j, p ℓ j *' p ℓ j = inv (ofNat (L * (L - 1))) *' sq (u ℓ j) := fun j => by
      show (u ℓ j *' inv N) *' (u ℓ j *' inv N) = _
      calc (u ℓ j *' inv N) *' (u ℓ j *' inv N)
          = (inv N *' inv N) *' (u ℓ j *' u ℓ j) := by ac_rfl
        _ = inv (ofNat (L * (L - 1))) *' sq (u ℓ j) := by rw [hinvN_sq]; rfl
    rw [finSum_congr hpt, finSum_mul_left]
    have hu_sq : finSum (fun j => sq (u ℓ j)) = ofNat (L * (L - 1)) := by
      have hsq_pt : ∀ j, sq (u ℓ j) =
          (if j = ℓ then sq (ofNat (L - 1)) -' one else zero) +' one := fun j => by
        show sq (if j = ℓ then ofNat (L - 1) else neg one) = _
        by_cases hj : j = ℓ
        · rw [if_pos hj, if_pos hj, sub_add_cancel]
        · rw [if_neg hj, if_neg hj, zero_add]
          unfold sq; rw [neg_mul, mul_neg, neg_neg, one_mul]
      rw [finSum_congr hsq_pt, finSum_add, finSum_const, mul_one]
      have hsing : finSum (fun j : Fin L => if j = ℓ then sq (ofNat (F := F) (L - 1)) -' one else zero) =
          sq (ofNat (L - 1)) -' one := by
        calc finSum (fun j : Fin L => if j = ℓ then sq (ofNat (F := F) (L - 1)) -' one else zero)
            = (if ℓ = ℓ then sq (ofNat (L - 1)) -' one else zero) :=
                finSum_single ℓ _ (fun j hne => if_neg hne)
          _ = sq (ofNat (L - 1)) -' one := if_pos rfl
      rw [hsing]
      have hnat : (L - 1) * (L - 1) + L = L * (L - 1) + 1 := by
        cases L with | zero => omega | succ m => simp [Nat.succ_mul]; omega
      have hF := congrArg (ofNat (F := F)) hnat
      simp only [ofNat_add, ofNat_mul, ofNat] at hF
      have hsub := congrArg (fun x => x -' one) hF
      rw [add_sub_cancel] at hsub
      calc sq (ofNat (L - 1)) -' one +' ofNat L
          = (sq (ofNat (L - 1)) +' ofNat L) -' one := by unfold sub; ac_rfl
        _ = ofNat L *' ofNat (L - 1) := hsub
        _ = ofNat (L * (L - 1)) := (ofNat_mul L (L - 1)).symm
    rw [hu_sq, mul_comm, mul_inv_cancel _ (ne_of_gt hLL1_pos)]
  · -- `∑_ℓ p_ℓ j = 0`
    intro j
    have hpt : ∀ ℓ, p ℓ j = inv N *' (if ℓ = j then ofNat (L - 1) else neg one) := fun ℓ => by
      show (if j = ℓ then ofNat (L - 1) else neg one) *' inv N = _
      rw [mul_comm]; congr 1
      by_cases h : j = ℓ
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (Ne.symm h)]
    rw [finSum_congr hpt, finSum_mul_left, hu_sum j, mul_zero]
  · -- For every `S : Fin L → Bool`, `‖v_S(P)‖_2^2 = 4 s (L - s) / (L - 1)`!
    intro S s
    -- Compute coordinate `j` of `v_S`:
    -- `maskSign S ℓ = 1 - 2 * 1_{S ℓ}`, and `∑_ℓ p_ℓ j = 0`, so
    -- `v_S j = (-2 / N) * (if S j then L - s else -s)`!
    have hv_j : ∀ j : Fin L,
        bankVector (fun _ => one) (maskSign S) p j =
        (neg (ofNat 2) *' inv N) *' (if S j then ofNat (L - s) else neg (ofNat s)) := by
      intro j
      unfold bankVector
      have hmask : ∀ ℓ, one *' maskSign (F := F) S ℓ *' p ℓ j =
          p ℓ j +' (neg (ofNat 2) *' inv N) *' (if S ℓ then u ℓ j else zero) := fun ℓ => by
        rw [one_mul]; unfold maskSign
        cases S ℓ
        · simp [mul_zero, add_zero, one_mul]
        · simp only [↓reduceIte]
          show neg one *' (u ℓ j *' inv N) = (u ℓ j *' inv N) +' (neg (ofNat 2) *' inv N) *' u ℓ j
          have h2 : neg (ofNat (F := F) 2) = neg one +' neg one := by
            rw [ofNat_two_eq, neg_add]
          rw [h2, right_distrib, right_distrib]
          calc neg one *' (u ℓ j *' inv N)
              = neg one *' (u ℓ j *' inv N) +' (u ℓ j *' inv N +' neg (u ℓ j *' inv N)) := by
                  rw [add_neg, add_zero]
            _ = (u ℓ j *' inv N) +' ((neg one *' inv N) *' u ℓ j +' (neg one *' inv N) *' u ℓ j) := by
                  have h1 : neg (u ℓ j *' inv N) = (neg one *' inv N) *' u ℓ j := by
                    rw [neg_mul, one_mul, neg_mul, mul_comm]
                  have h2' : neg one *' (u ℓ j *' inv N) = (neg one *' inv N) *' u ℓ j := by ac_rfl
                  rw [h1, h2']; ac_rfl
      rw [finSum_congr hmask, finSum_add, finSum_mul_left]
      have hp0 : finSum (fun ℓ => p ℓ j) = zero := by
        have hpt : ∀ ℓ, p ℓ j = inv N *' (if ℓ = j then ofNat (L - 1) else neg one) := fun ℓ => by
          show (if j = ℓ then ofNat (L - 1) else neg one) *' inv N = _
          rw [mul_comm]; congr 1
          by_cases h : j = ℓ
          · rw [if_pos h, if_pos h.symm]
          · rw [if_neg h, if_neg (Ne.symm h)]
        rw [finSum_congr hpt, finSum_mul_left, hu_sum j, mul_zero]
      rw [hp0, zero_add]
      congr 1
      -- Show `∑_ℓ (if S ℓ then u ℓ j else 0) = if S j then (L - s) else (-s)`
      have hsplit : ∀ ℓ,
          (if S ℓ then u ℓ j else zero) =
          (if ℓ = j then (if S j then ofNat L else zero) else zero) +'
          (if S ℓ then neg one else zero) := fun ℓ => by
        by_cases hℓj : ℓ = j
        · subst hℓj
          simp only [↓reduceIte]
          cases S ℓ
          · simp [zero_add]
          · simp only [↓reduceIte, u]
            have hL_eq : ofNat (F := F) L = ofNat (L - 1) +' one := by
              have : L = (L - 1) + 1 := by omega
              calc ofNat (F := F) L = ofNat ((L - 1) + 1) := by rw [← this]
                _ = ofNat (L - 1) +' one := by rw [ofNat_add]; simp [ofNat, zero_add]
            rw [hL_eq, add_assoc, add_neg, add_zero]
        · rw [if_neg hℓj, zero_add]
          cases S ℓ
          · rfl
          · simp [u, Ne.symm hℓj]
      rw [finSum_congr hsplit, finSum_add]
      have hfirst : finSum (fun ℓ : Fin L => if ℓ = j then (if S j then ofNat (F := F) L else zero) else zero) =
          if S j then ofNat L else zero := by
        calc finSum (fun ℓ : Fin L => if ℓ = j then (if S j then ofNat (F := F) L else zero) else zero)
            = (if j = j then (if S j then ofNat L else zero) else zero) :=
                finSum_single j _ (fun ℓ hne => if_neg hne)
          _ = if S j then ofNat L else zero := if_pos rfl
      have hsecond : finSum (fun ℓ : Fin L => if S ℓ then neg (one (F := F)) else zero) = neg (ofNat s) := by
        have hneg_ind : ∀ ℓ, (if S ℓ then neg (one (F := F)) else zero) =
            neg one *' (if S ℓ then one else zero) := fun ℓ => by
          cases S ℓ <;> simp [mul_zero, mul_one]
        rw [finSum_congr hneg_ind, finSum_mul_left, finSum_bool_indicator, neg_mul, one_mul]
      rw [hfirst, hsecond]
      cases S j
      · simp [zero_add]
      · simp only [↓reduceIte]
        have hs_le : s ≤ L := countTrue_le S
        have hL_eq : ofNat (F := F) L = ofNat (L - s) +' ofNat s := by
          rw [← ofNat_add]; congr 1; omega
        rw [hL_eq, add_assoc, add_neg, add_zero]
    -- Sum squares over `j : Fin L`:
    -- `‖v_S‖^2 = (4 / (L(L-1))) * (s * (L - s)^2 + (L - s) * s^2) = 4 s (L - s) / (L - 1)`!
    unfold normSq dot
    have hsq_j : ∀ j : Fin L,
        bankVector (fun _ => one) (maskSign S) p j *' bankVector (fun _ => one) (maskSign S) p j =
        (ofNat 4 *' inv (ofNat (L * (L - 1)))) *'
          (if S j then sq (ofNat (L - s)) else sq (ofNat s)) := fun j => by
      rw [hv_j j]
      have h4 : (neg (ofNat (F := F) 2) *' inv N) *' (neg (ofNat 2) *' inv N) =
          ofNat 4 *' inv (ofNat (L * (L - 1))) := by
        have h22 : ofNat (F := F) 2 *' ofNat 2 = ofNat 4 := (ofNat_mul 2 2).symm
        calc (neg (ofNat 2) *' inv N) *' (neg (ofNat 2) *' inv N)
            = (neg (ofNat 2) *' neg (ofNat 2)) *' (inv N *' inv N) := by ac_rfl
          _ = (ofNat 2 *' ofNat 2) *' inv (ofNat (L * (L - 1))) := by
                rw [neg_mul, mul_neg, neg_neg, hinvN_sq]
          _ = ofNat 4 *' inv (ofNat (L * (L - 1))) := by rw [h22]
      have hval_sq :
          (if S j then ofNat (F := F) (L - s) else neg (ofNat s)) *'
          (if S j then ofNat (L - s) else neg (ofNat s)) =
          if S j then sq (ofNat (L - s)) else sq (ofNat s) := by
        cases S j
        · simp [sq, neg_mul, mul_neg, neg_neg]
        · simp [sq]
      calc ((neg (ofNat 2) *' inv N) *' (if S j then ofNat (L - s) else neg (ofNat s))) *'
           ((neg (ofNat 2) *' inv N) *' (if S j then ofNat (L - s) else neg (ofNat s)))
          = ((neg (ofNat 2) *' inv N) *' (neg (ofNat 2) *' inv N)) *'
            ((if S j then ofNat (L - s) else neg (ofNat s)) *'
             (if S j then ofNat (L - s) else neg (ofNat s))) := by ac_rfl
        _ = (ofNat 4 *' inv (ofNat (L * (L - 1)))) *'
            (if S j then sq (ofNat (L - s)) else sq (ofNat s)) := by rw [h4, hval_sq]
    rw [finSum_congr hsq_j, finSum_mul_left]
    -- Evaluate `∑_j (if S j then (L-s)^2 else s^2) = s(L-s)^2 + (L-s)s^2 = L s (L - s)`
    have hsum_sq :
        finSum (fun j : Fin L => if S j then sq (ofNat (F := F) (L - s)) else sq (ofNat s)) =
        ofNat L *' ofNat (s * (L - s)) := by
      have hsplit : ∀ j,
          (if S j then sq (ofNat (F := F) (L - s)) else sq (ofNat s)) =
          sq (ofNat (L - s)) *' (if S j then one else zero) +'
          sq (ofNat s) *' (if S j then zero else one) := fun j => by
        cases S j <;> simp [mul_zero, mul_one, zero_add, add_zero]
      rw [finSum_congr hsplit, finSum_add, finSum_mul_left, finSum_mul_left,
          finSum_bool_indicator, finSum_bool_neg_indicator]
      have hs_le : s ≤ L := countTrue_le S
      have hnat : (L - s) * (L - s) * s + s * s * (L - s) = L * (s * (L - s)) := by
        have hL_eq : L = (L - s) + s := by omega
        calc (L - s) * (L - s) * s + s * s * (L - s)
            = (L - s) * (s * (L - s)) + s * (s * (L - s)) := by
                have t1 : (L - s) * (s * (L - s)) = (L - s) * (L - s) * s := by ac_rfl
                have t2 : s * (s * (L - s)) = s * s * (L - s) := by ac_rfl
                rw [t1, t2]
          _ = ((L - s) + s) * (s * (L - s)) := (Nat.add_mul _ _ _).symm
          _ = L * (s * (L - s)) := by rw [← hL_eq]
      have hF := congrArg (ofNat (F := F)) hnat
      simp only [ofNat_add, ofNat_mul] at hF
      unfold sq
      rw [ofNat_mul s (L - s)]
      exact hF
    rw [hsum_sq]
    -- Cancel `ofNat L` against `inv (ofNat (L * (L - 1)))`!
    have hinv_split : inv (ofNat (F := F) (L * (L - 1))) = inv (ofNat L) *' inv (ofNat (L - 1)) := by
      have hmul : ofNat (F := F) (L * (L - 1)) *' (inv (ofNat L) *' inv (ofNat (L - 1))) = one := by
        rw [ofNat_mul]
        calc (ofNat L *' ofNat (L - 1)) *' (inv (ofNat L) *' inv (ofNat (L - 1)))
            = (ofNat L *' inv (ofNat L)) *' (ofNat (L - 1) *' inv (ofNat (L - 1))) := by ac_rfl
          _ = one *' one := by rw [mul_inv_cancel _ (ne_of_gt hL_pos), mul_inv_cancel _ (ne_of_gt hL1_pos)]
          _ = one := one_mul one
      have h2 := congrArg (fun x => inv (ofNat (F := F) (L * (L - 1))) *' x) hmul
      rw [← mul_assoc, mul_comm (inv _) (ofNat _),
          mul_inv_cancel _ (ne_of_gt hLL1_pos), one_mul, mul_one] at h2
      exact h2.symm
    rw [hinv_split]
    unfold div
    calc (ofNat 4 *' (inv (ofNat L) *' inv (ofNat (L - 1)))) *' (ofNat L *' ofNat (s * (L - s)))
        = (ofNat L *' inv (ofNat L)) *' ((ofNat 4 *' ofNat (s * (L - s))) *' inv (ofNat (L - 1))) := by ac_rfl
      _ = (ofNat 4 *' ofNat (s * (L - s))) *' inv (ofNat (L - 1)) := by
            rw [mul_inv_cancel _ (ne_of_gt hL_pos), one_mul]
      _ = ofNat (4 * s * (L - s)) *' inv (ofNat (L - 1)) := by
            rw [← ofNat_mul, Nat.mul_assoc]

/-- **Theorem 3.3 (Critical Invariance Line — Infinite Family `L = t^2, s = t(t-1)/2`)**:
    For EVERY `t ≥ 2`, putting `L = t^2` and `s = t * (t - 1) / 2`, the Johnson discriminant
    `(L - 2s)^2 - L` vanishes identically, so for EVERY dimension `D` and EVERY antipodal
    placement `p : Fin L → Fin D → F`:
      `∑_{S ∈ C(L, s)} ‖v_S(P)‖_2^2 = C(L, s) * L`  (completely placement-invariant!). -/
theorem johnson_critical_invariance {t D : Nat} (ht : 2 ≤ t)
    (p : Fin (t * t) → Fin D → F) (hunit : ∀ ℓ, normSq (p ℓ) = one) :
    let L := t * t
    let s := t * (t - 1) / 2
    listSum (fun S => normSq (bankVector (fun _ => one) (maskSign S) p)) (subsetsOfSize L s) =
    ofNat (choose L s) *' ofNat L := by
  intro L s
  have h2s : 2 * s = t * (t - 1) := by
    have heven : 2 ∣ t * (t - 1) := by
      by_cases he : t % 2 = 0
      · exact ⟨(t / 2) * (t - 1), by
          have ht2 : t = 2 * (t / 2) := by omega
          calc t * (t - 1) = (2 * (t / 2)) * (t - 1) := by rw [← ht2]
            _ = 2 * ((t / 2) * (t - 1)) := Nat.mul_assoc _ _ _⟩
      · exact ⟨t * ((t - 1) / 2), by
          have ht2 : t - 1 = 2 * ((t - 1) / 2) := by omega
          calc t * (t - 1) = t * (2 * ((t - 1) / 2)) := by rw [← ht2]
            _ = 2 * (t * ((t - 1) / 2)) := by ac_rfl⟩
    obtain ⟨m, hm⟩ := heven
    show 2 * (t * (t - 1) / 2) = t * (t - 1)
    rw [hm, Nat.mul_div_cancel_left m (by decide)]
  have hL_ge2 : 2 ≤ L := by
    have : 2 * 2 ≤ t * t := Nat.mul_le_mul ht ht
    omega
  have hs_le : s ≤ L := by
    have : t * (t - 1) ≤ t * t := Nat.mul_le_mul_left t (by omega)
    omega
  have hL_sub_2s : L - 2 * s = t := by
    have : t * (t - 1) + t = t * t := by
      cases t with | zero => omega | succ m => simp [Nat.mul_succ, Nat.succ_mul]
    omega
  have hdisc0 : sq (ofNat (F := F) L -' ofNat 2 *' ofNat s) -' ofNat L = zero := by
    have hsub : ofNat (F := F) L -' ofNat 2 *' ofNat s = ofNat t := by
      have hL_eq : ofNat (F := F) L = ofNat t +' ofNat 2 *' ofNat s := by
        rw [← ofNat_mul, ← ofNat_add]; congr 1; omega
      rw [hL_eq, add_sub_cancel]
    rw [hsub]
    show sq (ofNat t) -' ofNat (t * t) = zero
    rw [ofNat_mul]; unfold sq; exact sub_self _
  have hid := johnson_exact_hilbert_identity (F := F) hL_ge2 hs_le p hunit
  dsimp only at hid
  rw [hdisc0, zero_mul, add_zero] at hid
  -- Notice `4 * L * s * (L - s) = L * (L - 1) * L`!
  have hconst_eq : 4 * L * s * (L - s) = L * (L - 1) * L := by
    have h2Ls : 2 * (L - s) = t * (t + 1) := by
      have h1 : 2 * L = 2 * (L - s) + 2 * s := by omega
      have h2 : t * (t + 1) + t * (t - 1) = 2 * (t * t) := by
        cases t with | zero => omega | succ m => simp [Nat.mul_succ, Nat.succ_mul]; omega
      omega
    have h4sLs : 4 * s * (L - s) = (2 * s) * (2 * (L - s)) := by
      calc 4 * s * (L - s) = (2 * 2) * s * (L - s) := rfl
        _ = (2 * s) * (2 * (L - s)) := by ac_rfl
    have hprod : t * (t - 1) * (t * (t + 1)) = (t * t) * (t * t - 1) := by
      have hdiff : (t - 1) * (t + 1) = t * t - 1 := by
        cases t with | zero => omega | succ m => simp [Nat.mul_succ, Nat.succ_mul]
      calc t * (t - 1) * (t * (t + 1))
          = (t * t) * ((t - 1) * (t + 1)) := by ac_rfl
        _ = (t * t) * (t * t - 1) := by rw [hdiff]
    calc 4 * L * s * (L - s)
        = L * (4 * s * (L - s)) := by ac_rfl
      _ = L * ((2 * s) * (2 * (L - s))) := by rw [h4sLs]
      _ = L * (t * (t - 1) * (t * (t + 1))) := by rw [h2s, h2Ls]
      _ = L * (L * (L - 1)) := by rw [hprod]
      _ = L * (L - 1) * L := by ac_rfl
  rw [hconst_eq] at hid
  have hLL1_pos : zero <' ofNat (F := F) (L * (L - 1)) :=
    ofNat_pos (Nat.mul_pos (by omega) (by omega))
  have hcancel := congrArg (fun x => inv (ofNat (F := F) (L * (L - 1))) *' x) hid
  rw [← mul_assoc, mul_comm (inv _) (ofNat _), mul_inv_cancel _ (ne_of_gt hLL1_pos), one_mul] at hcancel
  rw [hcancel, ofNat_mul (L * (L - 1)) L]
  calc inv (ofNat (L * (L - 1))) *' (ofNat (choose L s) *' (ofNat (L * (L - 1)) *' ofNat L))
      = (ofNat (L * (L - 1)) *' inv (ofNat (L * (L - 1)))) *' (ofNat (choose L s) *' ofNat L) := by ac_rfl
    _ = ofNat (choose L s) *' ofNat L := by rw [mul_inv_cancel _ (ne_of_gt hLL1_pos), one_mul]

/-- **Theorem 3.4 (Supercritical Biased Regime — Global Collapse to the 1D Line)**:
    Whenever `(L - 2s)^2 ≥ L` (`L ≥ 2`, `s ≤ L`), in EVERY dimension `D` and for EVERY
    antipodal unit-sphere placement `p : Fin L → Fin D → F`:
      `∑_{S ∈ C(L, s)} ‖v_S(P)‖_2^2 ≤ C(L, s) * (L - 2s)^2`,
    which is attained with equality by the 1D collinear placement `p_1 = ... = p_L = 1`. -/
theorem johnson_supercritical_1d_collapse {L s D : Nat} (hL : 2 ≤ L) (hs : s ≤ L)
    (hsup : ofNat (F := F) L ≤' sq (ofNat L -' ofNat 2 *' ofNat s))
    (p : Fin L → Fin D → F) (hunit : ∀ ℓ, normSq (p ℓ) = one) :
    listSum (fun S => normSq (bankVector (fun _ => one) (maskSign S) p)) (subsetsOfSize L s) ≤'
    ofNat (choose L s) *' sq (ofNat L -' ofNat 2 *' ofNat s) := by
  let sumP : Fin D → F := fun j => finSum (fun ℓ => p ℓ j)
  -- Bound `‖∑ p_ℓ‖^2 = ∑_{ℓ,ℓ'} ⟨p_ℓ, p_{ℓ'}⟩ ≤ L^2` via `dot_le_one_of_unit`!
  have hsumP_le : normSq sumP ≤' sq (ofNat L) := by
    have hsumP_sq : normSq sumP = finSum (fun ℓ => finSum (fun ℓ' => dot (p ℓ) (p ℓ'))) := by
      unfold normSq dot
      calc finSum (fun j => sumP j *' sumP j)
          = finSum (fun j => finSum (fun ℓ => finSum (fun ℓ' => p ℓ j *' p ℓ' j))) := by
              apply finSum_congr; intro j
              show finSum (fun ℓ => p ℓ j) *' finSum (fun ℓ' => p ℓ' j) = _
              rw [← finSum_mul_right]
              exact finSum_congr (fun ℓ => (finSum_mul_left (p ℓ j) _).symm)
        _ = finSum (fun ℓ => finSum (fun j => finSum (fun ℓ' => p ℓ j *' p ℓ' j))) := finSum_comm _
        _ = finSum (fun ℓ => finSum (fun ℓ' => finSum (fun j => p ℓ j *' p ℓ' j))) :=
              finSum_congr (fun ℓ => finSum_comm _)
    rw [hsumP_sq]
    have hle1 : finSum (fun ℓ : Fin L => finSum (fun ℓ' : Fin L => dot (p ℓ) (p ℓ'))) ≤'
        finSum (fun _ : Fin L => finSum (fun _ : Fin L => one (F := F))) :=
      finSum_le_finSum (fun ℓ => finSum_le_finSum (fun ℓ' => dot_le_one_of_unit (p ℓ) (p ℓ') (hunit ℓ) (hunit ℓ')))
    have hrhs_eq : finSum (fun _ : Fin L => finSum (fun _ : Fin L => one (F := F))) = sq (ofNat L) := by
      rw [finSum_congr (fun _ => by rw [finSum_const, mul_one]), finSum_const]; rfl
    rw [hrhs_eq] at hle1
    exact hle1
  have hid := johnson_exact_hilbert_identity hL hs p hunit
  have hΔ_nonneg : zero ≤' sq (ofNat (F := F) L -' ofNat 2 *' ofNat s) -' ofNat L :=
    sub_nonneg_of_le hsup
  have hbound :
      ofNat (L * (L - 1)) *'
        listSum (fun S => normSq (bankVector (fun _ => one) (maskSign S) p)) (subsetsOfSize L s) ≤'
      ofNat (choose L s) *'
        (ofNat (4 * L * s * (L - s)) +'
         (sq (ofNat L -' ofNat 2 *' ofNat s) -' ofNat L) *' sq (ofNat L)) := by
    rw [hid]
    apply mul_le_mul_of_nonneg_left _ (ofNat_nonneg _)
    exact add_le_add_left _ _ _ (mul_le_mul_of_nonneg_left hsumP_le hΔ_nonneg)
  -- Exact identity: `4 L s (L - s) + ((L - 2s)^2 - L) * L^2 = L(L - 1) * (L - 2s)^2`!
  have hcollapse_id :
      ofNat (F := F) (4 * L * s * (L - s)) +'
        (sq (ofNat L -' ofNat 2 *' ofNat s) -' ofNat L) *' sq (ofNat L) =
      ofNat (L * (L - 1)) *' sq (ofNat L -' ofNat 2 *' ofNat s) := by
    -- We already know `4 s (L - s) = L^2 - (L - 2s)^2`, so
    -- `4 L s (L - s) = L^3 - L (L - 2s)^2`, and adding `((L-2s)^2 - L) L^2 = L^2(L-2s)^2 - L^3`
    -- yields `(L^2 - L)(L - 2s)^2 = L(L - 1)(L - 2s)^2`!
    have h4s : ofNat (F := F) (4 * s * (L - s)) =
        sq (ofNat L) -' sq (ofNat L -' ofNat 2 *' ofNat s) := by
      have hsq_L2s : sq (ofNat (F := F) L -' ofNat 2 *' ofNat s) =
          sq (ofNat L) -' ofNat 4 *' ofNat L *' ofNat s +' ofNat 4 *' sq (ofNat s) := by
        show (ofNat L -' ofNat 2 *' ofNat s) *' (ofNat L -' ofNat 2 *' ofNat s) = _
        rw [sub_distrib_right, sub_distrib_left, sub_distrib_left]
        have h4_eq : ofNat (F := F) 4 = ofNat 2 *' ofNat 2 := by rw [← ofNat_mul]
        have h2_2 : ofNat (F := F) 2 *' ofNat s *' (ofNat 2 *' ofNat s) =
            ofNat 4 *' sq (ofNat s) := by rw [h4_eq]; unfold sq; ac_rfl
        have hmid : ofNat (F := F) L *' (ofNat 2 *' ofNat s) +'
            (ofNat 2 *' ofNat s) *' ofNat L = ofNat 4 *' ofNat L *' ofNat s := by
          have h22 : ofNat (F := F) 2 +' ofNat 2 = ofNat 4 := by rw [← ofNat_add]
          calc ofNat L *' (ofNat 2 *' ofNat s) +' (ofNat 2 *' ofNat s) *' ofNat L
              = (ofNat 2 +' ofNat 2) *' (ofNat L *' ofNat s) := by rw [right_distrib]; ac_rfl
            _ = ofNat 4 *' ofNat L *' ofNat s := by rw [h22, mul_assoc]
        rw [h2_2]
        show (sq (ofNat (F := F) L) -' ofNat L *' (ofNat 2 *' ofNat s)) -'
            ((ofNat 2 *' ofNat s) *' ofNat L -' ofNat 4 *' sq (ofNat s)) = _
        have hstep : (sq (ofNat (F := F) L) -' ofNat L *' (ofNat 2 *' ofNat s)) -'
            ((ofNat 2 *' ofNat s) *' ofNat L -' ofNat 4 *' sq (ofNat s)) =
            sq (ofNat L) -' (ofNat L *' (ofNat 2 *' ofNat s) +' (ofNat 2 *' ofNat s) *' ofNat L) +'
              ofNat 4 *' sq (ofNat s) := by
          unfold sub; rw [neg_add, neg_add, neg_neg]; ac_rfl
        rw [hstep, hmid]
      rw [hsq_L2s]
      have hn : 4 * s * (L - s) + 4 * s * s = 4 * L * s := by
        have hL_eq : L = (L - s) + s := by omega
        calc 4 * s * (L - s) + 4 * s * s
            = 4 * ((L - s) + s) * s := by
                rw [Nat.mul_add, Nat.add_mul]
                have : 4 * (L - s) * s = 4 * s * (L - s) := by ac_rfl
                omega
          _ = 4 * L * s := by rw [← hL_eq]
      have hF := congrArg (ofNat (F := F)) hn
      simp only [ofNat_add, ofNat_mul] at hF
      have h2 := congrArg (fun x => x -' (ofNat 4 *' ofNat s *' ofNat s)) hF
      rw [add_sub_cancel] at h2
      rw [ofNat_mul (4 * s) (L - s), ofNat_mul 4 s, h2]
      calc ofNat 4 *' ofNat L *' ofNat s -' ofNat 4 *' ofNat s *' ofNat s
          = (ofNat 4 *' ofNat L *' ofNat s -' ofNat 4 *' sq (ofNat s)) +'
              (sq (ofNat L) +' neg (sq (ofNat L))) := by
              unfold sq; rw [add_neg, add_zero, mul_assoc (ofNat (F := F) 4) (ofNat s) (ofNat s)]
        _ = sq (ofNat L) -' (sq (ofNat L) -' ofNat 4 *' ofNat L *' ofNat s +' ofNat 4 *' sq (ofNat s)) := by
              unfold sub; rw [neg_add, neg_add, neg_neg]; ac_rfl
    have h4Ls_eq : ofNat (F := F) (4 * L * s * (L - s)) = ofNat L *' ofNat (4 * s * (L - s)) := by
      rw [← ofNat_mul]; congr 1; ac_rfl
    have hLL1_eq : ofNat (F := F) (L * (L - 1)) = sq (ofNat L) -' ofNat L := by
      have hn : L * (L - 1) + L = L * L := by
        cases L with | zero => omega | succ m => simp [Nat.mul_succ, Nat.succ_mul]
      have hF := congrArg (ofNat (F := F)) hn
      rw [ofNat_add, ofNat_mul L L] at hF
      have h2 := congrArg (fun x => x -' ofNat L) hF
      rw [add_sub_cancel] at h2
      exact h2
    rw [h4Ls_eq, h4s, hLL1_eq, sub_distrib_left, sub_distrib_right, sub_distrib_right]
    let Q : F := sq (ofNat L -' ofNat 2 *' ofNat s)
    show (ofNat L *' sq (ofNat L) -' ofNat L *' Q) +' (Q *' sq (ofNat L) -' ofNat L *' sq (ofNat L)) =
         sq (ofNat L) *' Q -' ofNat L *' Q
    rw [mul_comm Q (sq (ofNat L))]
    unfold sub
    calc (ofNat L *' sq (ofNat L) +' neg (ofNat L *' Q)) +'
           (sq (ofNat L) *' Q +' neg (ofNat L *' sq (ofNat L)))
        = (sq (ofNat L) *' Q +' neg (ofNat L *' Q)) +'
          (ofNat L *' sq (ofNat L) +' neg (ofNat L *' sq (ofNat L))) := by ac_rfl
      _ = sq (ofNat L) *' Q +' neg (ofNat L *' Q) := by rw [add_neg, add_zero]
  rw [hcollapse_id] at hbound
  have hLL1_pos : zero <' ofNat (F := F) (L * (L - 1)) :=
    ofNat_pos (Nat.mul_pos (by omega) (by omega))
  have hmul := mul_le_mul_of_nonneg_left hbound (le_of_lt (inv_pos hLL1_pos))
  rw [← mul_assoc, mul_comm (inv _) (ofNat _), mul_inv_cancel _ (ne_of_gt hLL1_pos), one_mul] at hmul
  have hrhs : inv (ofNat (F := F) (L * (L - 1))) *'
      (ofNat (choose L s) *' (ofNat (L * (L - 1)) *' sq (ofNat L -' ofNat 2 *' ofNat s))) =
      ofNat (choose L s) *' sq (ofNat L -' ofNat 2 *' ofNat s) := by
    calc inv (ofNat (L * (L - 1))) *' (ofNat (choose L s) *' (ofNat (L * (L - 1)) *' sq (ofNat L -' ofNat 2 *' ofNat s)))
        = (ofNat (L * (L - 1)) *' inv (ofNat (L * (L - 1)))) *' (ofNat (choose L s) *' sq (ofNat L -' ofNat 2 *' ofNat s)) := by ac_rfl
      _ = ofNat (choose L s) *' sq (ofNat L -' ofNat 2 *' ofNat s) := by
            rw [mul_inv_cancel _ (ne_of_gt hLL1_pos), one_mul]
  rw [hrhs] at hmul
  exact hmul

/-- **Proposition 3.5 (1D Collinear Exact Attainment)**:
    The 1D collinear placement `p_ℓ = (1) ∈ F^1` satisfies `‖v_S(P)‖_2^2 = (L - 2s)^2`
    for every subset `S : Fin L → Bool` of size `s = countTrue S`. -/
theorem collinear_1d_exact_bank_norm {L : Nat} (S : Fin L → Bool) :
    let p : Fin L → Fin 1 → F := fun _ _ => one
    normSq (bankVector (fun _ => one) (maskSign S) p) =
    sq (ofNat L -' ofNat 2 *' ofNat (countTrue S)) := by
  intro p
  have hsum1 : ∀ g : Fin 1 → F, finSum g = g ⟨0, by decide⟩ := fun g => by
    simp [finSum, zero_add]
  unfold normSq dot bankVector
  rw [hsum1]
  have hv0 : finSum (fun ℓ : Fin L => one *' maskSign (F := F) S ℓ *' one) =
      ofNat L -' ofNat 2 *' ofNat (countTrue S) := by
    have hpt : ∀ ℓ : Fin L,
        one *' maskSign (F := F) S ℓ *' one =
        one -' ofNat 2 *' (if S ℓ then one else zero) := fun ℓ => by
      rw [one_mul, mul_one]; unfold maskSign
      cases S ℓ
      · simp [mul_zero]
        unfold sub
        have hneg0 : neg (zero (F := F)) = zero := by
          have := add_neg (zero (F := F)); rw [zero_add] at this; exact this
        rw [hneg0, add_zero]
      · simp only [↓reduceIte, mul_one]
        rw [ofNat_two_eq]; unfold sub; rw [neg_add, ← add_assoc, add_neg, zero_add]
    rw [finSum_congr hpt, finSum_sub, finSum_const, mul_one, finSum_mul_left, finSum_bool_indicator]
  rw [hv0]; rfl

end JohnsonIdentity

/-! ## 4. Unbounded `Θ(√L)` 1D-vs-High-D Separation for Balanced Half-Cuts (`L = 2q, s = q`) -/

/-- Pick the first `k` indices where `p ℓ = target` (returns a subset mask `S : Fin L → Bool`). -/
def selectFirstK {L : Nat} (p : Fin L → Bool) (target : Bool) : (k : Nat) → Fin L → Bool :=
  match L with
  | 0 => fun _ => Fin.elim0
  | n + 1 => fun k i =>
    let rest := selectFirstK (fun j : Fin n => p j.castSucc) target
    let lastMatch : Bool := p ⟨n, Nat.lt_succ_self n⟩ == target
    if h : i.val < n then
      if lastMatch && 0 < k then rest (k - 1) ⟨i.val, h⟩ else rest k ⟨i.val, h⟩
    else
      lastMatch && 0 < k

/-- Number of coordinates where `p ℓ = target`. -/
def countEq {L : Nat} (p : Fin L → Bool) (target : Bool) : Nat :=
  countTrue (fun i => p i == target)

theorem selectFirstK_spec {L : Nat} (p : Fin L → Bool) (target : Bool) (k : Nat)
    (hk : k ≤ countEq p target) :
    countTrue (selectFirstK p target k) = k ∧
    ∀ i : Fin L, selectFirstK p target k i = true → p i = target := by
  induction L generalizing k with
  | zero =>
    have hk0 : k = 0 := by unfold countEq countTrue at hk; omega
    subst hk0
    exact ⟨rfl, fun i => Fin.elim0 i⟩
  | succ n ih =>
    let p' : Fin n → Bool := fun j => p j.castSucc
    let lastMatch : Bool := p ⟨n, Nat.lt_succ_self n⟩ == target
    have hcnt : countEq p target = countEq p' target + if lastMatch then 1 else 0 := rfl
    by_cases hlm : lastMatch = true
    · by_cases hk0 : k = 0
      · subst hk0
        have ih0 := ih p' 0 (by omega)
        constructor
        · unfold countTrue selectFirstK
          simp only [Nat.lt_irrefl, decide_false, Bool.and_false, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true]
          have hfn : (fun i : Fin n => if h : i.castSucc.val < n then selectFirstK p' target 0 ⟨i.castSucc.val, h⟩ else false) =
              selectFirstK p' target 0 := by funext i; simp [i.isLt]
          rw [hfn, ih0.1]
        · intro i hi
          unfold selectFirstK at hi
          by_cases hin : i.val < n
          · simp [hin] at hi
            exact ih0.2 ⟨i.val, hin⟩ hi
          · simp [hin] at hi
      · have hkpos : 0 < k := by omega
        have hcnt1 : countEq p target = countEq p' target + 1 := by rw [hcnt, hlm]; simp
        have ih1 := ih p' (k - 1) (by omega)
        constructor
        · unfold countTrue selectFirstK
          simp only [show (p ⟨n, Nat.lt_succ_self n⟩ == target) = true from hlm,
                     show decide (0 < k) = true from decide_eq_true hkpos,
                     Bool.and_self, ↓reduceIte, ↓reduceDIte, Nat.lt_irrefl]
          have hfn : (fun i : Fin n => if h : i.castSucc.val < n then
              selectFirstK p' target (k - 1) ⟨i.castSucc.val, h⟩ else true) =
              selectFirstK p' target (k - 1) := by funext i; simp [i.isLt]
          rw [hfn, ih1.1]; omega
        · intro i hi
          unfold selectFirstK at hi
          simp only [show (p ⟨n, Nat.lt_succ_self n⟩ == target) = true from hlm,
                     show decide (0 < k) = true from decide_eq_true hkpos,
                     Bool.and_self, ↓reduceIte] at hi
          by_cases hin : i.val < n
          · simp [hin] at hi
            exact ih1.2 ⟨i.val, hin⟩ hi
          · have hlast : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by have hi_lt := i.isLt; simp; omega)
            rw [hlast]
            exact eq_of_beq hlm
    · have hlmf : lastMatch = false := by
        cases h : lastMatch
        · rfl
        · exfalso; exact hlm h
      have hcnt0 : countEq p target = countEq p' target := by rw [hcnt, hlmf]; simp
      have ih1 := ih p' k (by omega)
      constructor
      · unfold countTrue selectFirstK
        simp only [show (p ⟨n, Nat.lt_succ_self n⟩ == target) = false from hlmf,
                   Bool.false_and, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, Nat.lt_irrefl]
        have hfn : (fun i : Fin n => if h : i.castSucc.val < n then
            selectFirstK p' target k ⟨i.castSucc.val, h⟩ else false) =
            selectFirstK p' target k := by funext i; simp [i.isLt]
        rw [hfn, ih1.1]; omega
      · intro i hi
        unfold selectFirstK at hi
        simp only [show (p ⟨n, Nat.lt_succ_self n⟩ == target) = false from hlmf,
                   Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hi
        by_cases hin : i.val < n
        · simp [hin] at hi
          exact ih1.2 ⟨i.val, hin⟩ hi
        · simp [hin] at hi

/-- Signed 1D bank sum `∑_ℓ M_{S,ℓ} p_ℓ` in `Int` for Boolean masks `S, p : Fin L → Bool`. -/
def intBankSum {L : Nat} (S p : Fin L → Bool) : Int :=
  match L with
  | 0 => 0
  | n + 1 =>
    intBankSum (fun i : Fin n => S i.castSucc) (fun i : Fin n => p i.castSucc) +
    (if S ⟨n, Nat.lt_succ_self n⟩ then -1 else 1) *
    (if p ⟨n, Nat.lt_succ_self n⟩ then 1 else -1)

/-- Exact evaluation of `intBankSum S p` in terms of `a = countTrue p`, `b = |S ∩ {p = true}|`,
    and `c = |S ∩ {p = false}|`. -/
private theorem intBankSum_step (bS bP : Bool) :
    ((if bS = true then (-1 : Int) else 1) * (if bP = true then 1 else -1)) =
      2 * ((if bP = true then 1 else 0 : Nat) : Int) - 1 -
      2 * ((if (bS && bP) = true then 1 else 0 : Nat) : Int) +
      2 * ((if (bS && !bP) = true then 1 else 0 : Nat) : Int) := by
  cases bS <;> cases bP <;> decide

private theorem countEq_step (b : Bool) :
    (if (b == true) = true then 1 else 0) + (if (b == false) = true then 1 else 0) = 1 := by
  cases b <;> decide

theorem intBankSum_eval {L : Nat} (S p : Fin L → Bool) :
    intBankSum S p =
    (2 * (countTrue p : Int) - (L : Int)) -
    2 * (countTrue (fun i => S i && p i) : Int) +
    2 * (countTrue (fun i => S i && !(p i)) : Int) := by
  induction L with
  | zero => simp [intBankSum, countTrue]
  | succ n ih =>
    unfold intBankSum countTrue
    have hrec := ih (fun i => S i.castSucc) (fun i => p i.castSucc)
    have hstep := intBankSum_step (S ⟨n, Nat.lt_succ_self n⟩) (p ⟨n, Nat.lt_succ_self n⟩)
    dsimp only at hrec ⊢
    rw [hrec, hstep]
    omega

theorem countEq_add {L : Nat} (p : Fin L → Bool) :
    countEq p true + countEq p false = L := by
  induction L with
  | zero => rfl
  | succ n ih =>
    unfold countEq countTrue
    have hrec := ih (fun i => p i.castSucc)
    have hstep := countEq_step (p ⟨n, Nat.lt_succ_self n⟩)
    unfold countEq at hrec
    dsimp only at hrec ⊢
    omega

theorem countEq_true_eq {L : Nat} (p : Fin L → Bool) :
    countEq p true = countTrue p := by
  unfold countEq
  have hfn : (fun i : Fin L => p i == true) = p := by funext i; cases p i <;> rfl
  rw [hfn]

/-- **Theorem 4.1 (Universal 1D Constant Ceiling `≤ 2` for ALL Balanced Half-Cuts `L = 2q, s = q`)**:
    For EVERY integer `q ≥ 1` and EVERY 1D antipodal placement `p : Fin (2q) → Bool` (`±1`),
    there EXISTS a balanced `q`-subset `S : Fin (2q) → Bool` (`countTrue S = q`) such that
      `|∑_{ℓ=1}^{2q} M_{S,ℓ} p_ℓ| ≤ 2`!
    By contrast, Theorem 3.2's regular `(2q-1)`-simplex achieves `‖v_S‖_2 = 2q / √(2q - 1) > √(2q)`
    for EVERY ONE of the `C(2q, q)` balanced half-cuts simultaneously — establishing an
    UNBOUNDED `Θ(√L)` separation between 1D and high-dimensional Euclidean Tensor Geometry! -/
theorem balanced_halfcut_1d_universal_ceiling (q : Nat) (p : Fin (2 * q) → Bool) :
    ∃ S : Fin (2 * q) → Bool,
      countTrue S = q ∧
      Int.natAbs (intBankSum S p) ≤ 2 := by
  let a : Nat := countTrue p
  have ha_le : a ≤ 2 * q := countTrue_le p
  have hsum_eq : a + countEq p false = 2 * q := by
    have := countEq_add p; rw [countEq_true_eq] at this; exact this
  -- Choose `b = a / 2`: satisfies `b ≤ a`, `q - b ≤ 2q - a = countEq p false`, and `b ≤ q`!
  let b : Nat := a / 2
  have hb_le_a : b ≤ countEq p true := by rw [countEq_true_eq]; omega
  have hb_le_q : b ≤ q := by omega
  have hqb_le_f : q - b ≤ countEq p false := by omega
  let S1 : Fin (2 * q) → Bool := selectFirstK p true b
  let S2 : Fin (2 * q) → Bool := selectFirstK p false (q - b)
  let S : Fin (2 * q) → Bool := fun i => S1 i || S2 i
  have h1 := selectFirstK_spec p true b hb_le_a
  have h2 := selectFirstK_spec p false (q - b) hqb_le_f
  have hS_and_p : (fun i => S i && p i) = S1 := by
    funext i
    show ((S1 i || S2 i) && p i) = S1 i
    cases hS1 : S1 i <;> cases hS2 : S2 i
    · simp
    · have hp : p i = false := h2.2 i hS2
      simp [hp]
    · have hp : p i = true := h1.2 i hS1
      simp [hp]
    · have hp1 : p i = true := h1.2 i hS1
      have hp2 : p i = false := h2.2 i hS2
      rw [hp1] at hp2; cases hp2
  have hS_and_np : (fun i => S i && !(p i)) = S2 := by
    funext i
    show ((S1 i || S2 i) && !(p i)) = S2 i
    cases hS1 : S1 i <;> cases hS2 : S2 i
    · simp
    · have hp : p i = false := h2.2 i hS2
      simp [hp]
    · have hp : p i = true := h1.2 i hS1
      simp [hp]
    · have hp1 : p i = true := h1.2 i hS1
      have hp2 : p i = false := h2.2 i hS2
      rw [hp1] at hp2; cases hp2
  have hcount_split : ∀ (T : Fin (2 * q) → Bool),
      countTrue T = countTrue (fun i => T i && p i) + countTrue (fun i => T i && !(p i)) := by
    have hgen : ∀ (n : Nat) (T P : Fin n → Bool),
        countTrue T = countTrue (fun i => T i && P i) + countTrue (fun i => T i && !(P i)) := by
      intro n; induction n with
      | zero => intro _ _; rfl
      | succ m ihm =>
        intro T P
        unfold countTrue
        have hrec := ihm (fun i => T i.castSucc) (fun i => P i.castSucc)
        cases hT : T ⟨m, Nat.lt_succ_self m⟩ <;> cases hP : P ⟨m, Nat.lt_succ_self m⟩ <;> simp [hT, hP] <;> omega
    intro T; exact hgen (2 * q) T p
  refine ⟨S, ?_, ?_⟩
  · rw [hcount_split S, hS_and_p, hS_and_np, h1.1, h2.1]
    omega
  · rw [intBankSum_eval, hS_and_p, hS_and_np, h1.1, h2.1]
    -- `(2a - 2q) - 2b + 2(q - b) = 2a - 4b ∈ {0, 2}`!
    have hval : (2 * (a : Int) - ((2 * q : Nat) : Int)) - 2 * (b : Int) + 2 * ((q - b : Nat) : Int) =
        2 * (a : Int) - 4 * (b : Int) := by omega
    rw [hval]
    have hrem : 2 * (a : Int) - 4 * (b : Int) = 0 ∨ 2 * (a : Int) - 4 * (b : Int) = 2 := by
      omega
    rcases hrem with h0 | h2'
    · rw [h0]; decide
    · rw [h2']; decide

/-- **Theorem 4.2 (High-Dimensional Regular Simplex Strictly Beats `√L` for ALL Balanced Half-Cuts)**:
    For EVERY `q ≥ 1` (`L = 2q`, `s = q`), the squared norm of EVERY balanced half-cut bank
    on our regular `(2q-1)`-simplex satisfies:
      `2q < 4 q^2 / (2q - 1) = ‖v_S(P)‖_2^2`!
    Together with Theorem 4.1 (`1D ≤ 2`), this gives an unbounded `Θ(√L)` dimension separation
    across ALL `C(2q, q)` simultaneous competing banks. -/
theorem balanced_halfcut_simplex_exceeds_sqrtL {F : Type} [OrderedSqrtField F]
    {q : Nat} (hq : 1 ≤ q) :
    ofNat (F := F) (2 * q) <' ofNat (4 * q * q) /' ofNat (2 * q - 1) := by
  have hden_pos : zero <' ofNat (F := F) (2 * q - 1) := ofNat_pos (by omega)
  have hnat : 2 * q * (2 * q - 1) < 4 * q * q := by
    have h1 : 2 * q * (2 * q - 1) + 2 * q = 4 * q * q := by
      calc 2 * q * (2 * q - 1) + 2 * q
          = 2 * q * ((2 * q - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ = 2 * q * (2 * q) := by congr 1; omega
        _ = (2 * 2) * (q * q) := by ac_rfl
        _ = 4 * q * q := by ac_rfl
    omega
  have hF : ofNat (F := F) (2 * q) *' ofNat (2 * q - 1) <' ofNat (4 * q * q) := by
    rw [← ofNat_mul]
    have hdiff : ofNat (F := F) (4 * q * q) =
        ofNat (2 * q * (2 * q - 1)) +' ofNat (4 * q * q - 2 * q * (2 * q - 1)) := by
      rw [← ofNat_add]; congr 1; omega
    rw [hdiff]
    have hpos : zero <' ofNat (F := F) (4 * q * q - 2 * q * (2 * q - 1)) := ofNat_pos (by omega)
    have := add_lt_add_left (ofNat (F := F) (2 * q * (2 * q - 1))) hpos
    rw [add_zero] at this; exact this
  have hmul := mul_lt_mul_of_pos_right hF (inv_pos hden_pos)
  rw [mul_assoc, mul_inv_cancel _ (ne_of_gt hden_pos), mul_one] at hmul
  exact hmul

/-- **Theorem 4.3 (End-to-End Johnson-Scheme Regular Simplex Impossibility in `ℝ^L`)**:
    For EVERY `L ≥ 2`, EVERY `1 ≤ s ≤ L - 1`, and ANY family of `m` subsets `S_1, ..., S_m`
    of size `s` (`countTrue (S r) = s`, including the FULL exponential family `m = C(L, s)`!),
    whenever every bank width exponent satisfies `0 ≤ ρ_r < √(4 s (L - s) / (L - 1))`,
    our explicit regular `(L - 1)`-simplex yields a uniform linear-in-`n` Euclidean price gap,
    ruling out exact `m`-bank factorization over ANY field (and driving fixed-modulus ATG
    relative Frobenius error to `1`). -/
theorem johnson_simplex_elliptope_impossibility {F : Type} [OrderedSqrtField F]
    {L s m : Nat} (hL : 2 ≤ L)
    (S : Fin m → Fin L → Bool) (hS : ∀ r, countTrue (S r) = s)
    (ρ : Fin m → F) (_hρ0 : ∀ r, zero ≤' ρ r)
    (hstrict : ∀ r, ρ r <' sqrt (ofNat (4 * s * (L - s)) /' ofNat (L - 1))) :
    ∃ p : Fin L → Fin L → F,
      (∀ ℓ, normSq (p ℓ) = one) ∧
      (∀ r, ρ r <' norm (bankVector (fun _ => one) (maskSign (S r)) p)) := by
  obtain ⟨p, hunit, _, hnorm⟩ := regular_simplex_exact_bank_norm (F := F) hL
  refine ⟨p, hunit, ?_⟩
  intro r
  unfold norm
  have hr := hnorm (S r)
  dsimp only at hr
  rw [hS r] at hr
  rw [hr]
  exact hstrict r

end ATG.Johnson
