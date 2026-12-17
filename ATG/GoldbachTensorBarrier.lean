/-
  ATG/GoldbachTensorBarrier.lean

  Paper V: Binary Goldbach Through the Lens of Euclidean and Arithmetic Tensor Geometry:
  Exact Spectral Thresholds, Covering Equivalences, and Three Formalized Structural Barriers

  Author: liyunyi
  Zero external dependencies (pure Lean 4 v4.33.1), zero `sorry`, zero custom axioms.

  16 Exported Core Theorems (namespace `ATG.Goldbach`):
    Section 1 — Antipodal Reflection & Goldbach Pairing Rank:
      1. `goldbach_antipodal_energy_identity`
      2. `goldbach_iff_even_energy_dominates`
      3. `goldbach_pairing_matrix_frobenius_eq`
    Section 2 — Exact Goldbach–Eratosthenes Covering Equivalence & Certified Computation:
      4. `goldbach_iff_not_covered_by_small_primes`
      5. `goldbach_verified_up_to_1000`
    Section 3 — Exact Binary Circle-Method 50% Energy Barrier vs. Ternary Sufficiency & Exceptional Sets:
      6. `goldbach_spectral_representation`
      7. `binary_circle_method_exact_barrier`
      8. `ternary_spectral_gap_sufficiency`
      9. `goldbach_sumset_coverage_cauchy_schwarz`
     10. `goldbach_exceptional_set_variance_bound`
    Section 4 — Structural Barrier I: Exact Selberg–ATG Parity-Mirror Indistinguishability:
     11. `selberg_parity_mirror_zero_binary_goldbach`
     12. `selberg_parity_mirror_congruence_indistinguishable`
     13. `selberg_parity_mirror_ternary_positive`
    Section 5 — Structural Barriers II & III: Elliptope Covering & Zero-abc-Defect:
     14. `atg_elliptope_indicator_ceiling`
     15. `atg_subadditive_covering_barrier`
     16. `goldbach_semiprime_zero_abc_defect`
-/

import ATG.Arithmetic
import ATG.DimensionCollapseAndDesigns

namespace ATG.Goldbach

open ATG
open ATG.Hypercube
open ATG.Elliptope
open ATG.Universal
open OrderedSqrtField

local infixl:65 " +' " => OrderedSqrtField.add
local infixl:65 " -' " => OrderedSqrtField.sub
local infixl:70 " *' " => OrderedSqrtField.mul
local infixl:70 " /' " => OrderedSqrtField.div
local infix:50 " ≤' " => OrderedSqrtField.le
local infix:50 " <' " => OrderedSqrtField.lt

-- ============================================================================
-- Section 0: Algebraic & Bijection Helpers
-- ============================================================================

section Helpers

variable {F : Type} [OrderedSqrtField F]

private theorem le_tr {a b c : F} (h1 : a ≤' b) (h2 : b ≤' c) : a ≤' c :=
  OrderedSqrtField.le_trans a b c h1 h2

private theorem le_anti {a b : F} (h1 : a ≤' b) (h2 : b ≤' a) : a = b :=
  OrderedSqrtField.le_antisymm a b h1 h2

private theorem add_le_l {a b : F} (c : F) (h : a ≤' b) : c +' a ≤' c +' b :=
  OrderedSqrtField.add_le_add_left a b c h

private theorem add_le_r {a b : F} (c : F) (h : a ≤' b) : a +' c ≤' b +' c := by
  rw [add_comm a c, add_comm b c]; exact add_le_l c h

private theorem neg_add_self (a : F) : neg a +' a = zero := by
  rw [add_comm]; exact add_neg a

private theorem neg_zero_eq : neg (zero : F) = zero := by
  have h := add_neg (zero : F); rwa [zero_add] at h

private theorem inv_mul_cancel' (a : F) (ha : a ≠ zero) : inv a *' a = one := by
  rw [mul_comm]; exact mul_inv_cancel a ha

private theorem mul_nn {a b : F} (ha : zero ≤' a) (hb : zero ≤' b) :
    zero ≤' a *' b :=
  OrderedSqrtField.mul_nonneg a b ha hb

private theorem mul_p {a b : F} (ha : zero <' a) (hb : zero <' b) :
    zero <' a *' b :=
  OrderedSqrtField.mul_pos a b ha hb

private theorem mul_le_l {a b c : F} (hc : zero ≤' c) (h : a ≤' b) :
    c *' a ≤' c *' b := by
  have hba : zero ≤' b -' a := sub_nonneg_of_le h
  have hprod : zero ≤' c *' (b -' a) := mul_nn hc hba
  rw [sub_distrib_left] at hprod
  exact le_of_sub_nonneg hprod

private theorem mul_le_r {a b c : F} (hc : zero ≤' c) (h : a ≤' b) :
    a *' c ≤' b *' c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_le_l hc h

private theorem lt_of_not_le' {a b : F} (h : ¬ b ≤' a) : a <' b := by
  rcases le_total a b with hab | hba
  · exact (lt_iff_le_not_le a b).mpr ⟨hab, h⟩
  · exact absurd hba h

private theorem not_le_of_lt' {a b : F} (h : a <' b) : ¬ b ≤' a :=
  ((lt_iff_le_not_le a b).mp h).2

private theorem lt_add_pos_right (a : F) {b : F} (hb : zero <' b) : a <' a +' b := by
  have h1 : a +' zero ≤' a +' b := add_le_l a (le_of_lt hb)
  rw [add_zero] at h1
  refine (lt_iff_le_not_le a (a +' b)).mpr ⟨h1, fun hle => ?_⟩
  have hle' := add_le_l (neg a) hle
  rw [← add_assoc, neg_add_self, zero_add] at hle'
  exact not_le_of_lt' hb hle'

private theorem ofNat_one_eq : ofNat (F := F) 1 = one := by
  change zero +' one = one; exact zero_add one

private theorem ofNat_two_eq : ofNat (F := F) 2 = one +' one := by
  change (zero +' one) +' one = one +' one; rw [zero_add]

private theorem zero_lt_two : (zero : F) <' ofNat 2 := by
  rw [ofNat_two_eq]
  exact lt_of_le_of_lt (le_of_lt zero_lt_one) (lt_add_pos_right one zero_lt_one)

private theorem two_ne_zero : ofNat (F := F) 2 ≠ zero :=
  ne_of_gt zero_lt_two

private theorem two_mul_eq (x : F) : ofNat (F := F) 2 *' x = x +' x := by
  rw [ofNat_two_eq, right_distrib, one_mul]

private theorem two_mul_div_two (x : F) : ofNat (F := F) 2 *' div x (ofNat 2) = x := by
  unfold div
  rw [mul_comm, mul_assoc, inv_mul_cancel' _ two_ne_zero, mul_one]

private theorem four_mul_sq_div_two (x : F) :
    ofNat (F := F) 4 *' sq (div x (ofNat 2)) = sq x := by
  have h4 : ofNat (F := F) 4 = ofNat 2 *' ofNat 2 := by rw [← ofNat_mul]
  rw [h4]
  unfold sq
  calc (ofNat 2 *' ofNat 2) *' (div x (ofNat 2) *' div x (ofNat 2))
      = (ofNat 2 *' div x (ofNat 2)) *' (ofNat 2 *' div x (ofNat 2)) := by ac_rfl
    _ = x *' x := by rw [two_mul_div_two]

private theorem sq_add_eq (a b : F) :
    sq (a +' b) = sq a +' ofNat 2 *' (a *' b) +' sq b := by
  unfold sq
  rw [left_distrib, right_distrib, right_distrib, two_mul_eq]
  have hba : b *' a = a *' b := mul_comm b a
  rw [hba]
  ac_rfl

private theorem sq_sub_eq (a b : F) :
    sq (a -' b) = sq a -' ofNat 2 *' (a *' b) +' sq b := by
  unfold sq sub
  rw [left_distrib, right_distrib, right_distrib, mul_neg, neg_mul, neg_mul, mul_neg, neg_neg, two_mul_eq]
  have hba : b *' a = a *' b := mul_comm b a
  rw [hba, neg_add]
  ac_rfl

private theorem sq_add_plus_sq_sub (a b : F) :
    sq (a +' b) +' sq (a -' b) = ofNat 2 *' (sq a +' sq b) := by
  rw [sq_add_eq, sq_sub_eq]
  unfold sub
  calc sq a +' ofNat 2 *' (a *' b) +' sq b +' (sq a +' neg (ofNat 2 *' (a *' b)) +' sq b)
      = (sq a +' sq b) +' (sq a +' sq b) +' (ofNat 2 *' (a *' b) +' neg (ofNat 2 *' (a *' b))) := by ac_rfl
    _ = (sq a +' sq b) +' (sq a +' sq b) := by rw [add_neg, add_zero]
    _ = ofNat 2 *' (sq a +' sq b) := (two_mul_eq _).symm

private theorem sq_add_minus_sq_sub (a b : F) :
    sq (a +' b) -' sq (a -' b) = ofNat 4 *' (a *' b) := by
  have h4 : ofNat (F := F) 4 *' (a *' b) = ofNat 2 *' (a *' b) +' ofNat 2 *' (a *' b) := by
    rw [← right_distrib, ← ofNat_add]
  rw [sq_add_eq, sq_sub_eq, h4]
  unfold sub
  rw [neg_add, neg_add, neg_neg]
  calc sq a +' ofNat 2 *' (a *' b) +' sq b +' (neg (sq a) +' ofNat 2 *' (a *' b) +' neg (sq b))
      = (sq a +' neg (sq a)) +' (sq b +' neg (sq b)) +' (ofNat 2 *' (a *' b) +' ofNat 2 *' (a *' b)) := by ac_rfl
    _ = ofNat 2 *' (a *' b) +' ofNat 2 *' (a *' b) := by rw [add_neg, add_neg, zero_add, zero_add]

private theorem eq_cancel_mul_pos {c a b : F} (hc : c ≠ zero) (h : c *' a = c *' b) : a = b := by
  have h1 := congrArg (fun x => inv c *' x) h
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel' c hc, one_mul, one_mul] at h1
  exact h1

private theorem finSum_ite_eq {k : Nat} (r : Fin k) (f : Fin k → F) :
    finSum (fun i : Fin k => if i = r then f i else zero) = f r := by
  have h := finSum_single r (fun i : Fin k => if i = r then f i else zero)
    (fun i hi => by rw [if_neg hi])
  rw [if_pos rfl] at h
  exact h

/-- Universal finite-sum reindexing along any bijection on `Fin n`. -/
theorem finSum_bij {n : Nat} (φ ψ : Fin n → Fin n)
    (h1 : ∀ i, ψ (φ i) = i) (h2 : ∀ j, φ (ψ j) = j) (f : Fin n → F) :
    finSum (fun i : Fin n => f (φ i)) = finSum f := by
  have lhs_eq : finSum (fun i : Fin n => f (φ i)) =
      finSum (fun i : Fin n => finSum (fun j : Fin n => if j = φ i then f j else zero)) := by
    apply finSum_congr; intro i
    exact (finSum_ite_eq (φ i) f).symm
  rw [lhs_eq, finSum_comm]
  apply finSum_congr; intro j
  have inner_eq : finSum (fun i : Fin n => if j = φ i then f j else zero) =
      finSum (fun i : Fin n => if i = ψ j then f j else zero) := by
    apply finSum_congr; intro i
    have hiff : (j = φ i) ↔ (i = ψ j) :=
      ⟨fun h => by rw [h, h1], fun h => by rw [h, h2]⟩
    by_cases hij : i = ψ j
    · have hj : j = φ i := hiff.mpr hij
      rw [if_pos hj, if_pos hij]
    · have hj : j ≠ φ i := fun h => hij (hiff.mp h)
      rw [if_neg hj, if_neg hij]
  rw [inner_eq]
  exact finSum_ite_eq (ψ j) (fun _ => f j)

/-- Universal finite-sum reindexing along any product bijection `Fin a × Fin b ≃ Fin n`. -/
theorem finSum_prod_bij {a b n : Nat}
    (φ : Fin a → Fin b → Fin n) (ψ1 : Fin n → Fin a) (ψ2 : Fin n → Fin b)
    (h1 : ∀ i j, ψ1 (φ i j) = i ∧ ψ2 (φ i j) = j)
    (h2 : ∀ k, φ (ψ1 k) (ψ2 k) = k)
    (f : Fin n → F) :
    finSum f = finSum (fun i : Fin a => finSum (fun j : Fin b => f (φ i j))) := by
  have rhs_eq : finSum (fun i : Fin a => finSum (fun j : Fin b => f (φ i j))) =
      finSum (fun i : Fin a => finSum (fun j : Fin b =>
        finSum (fun k : Fin n => if k = φ i j then f k else zero))) := by
    apply finSum_congr; intro i
    apply finSum_congr; intro j
    exact (finSum_ite_eq (φ i j) f).symm
  rw [rhs_eq]
  have swap1 : finSum (fun i : Fin a => finSum (fun j : Fin b =>
        finSum (fun k : Fin n => if k = φ i j then f k else zero))) =
      finSum (fun i : Fin a => finSum (fun k : Fin n =>
        finSum (fun j : Fin b => if k = φ i j then f k else zero))) := by
    apply finSum_congr; intro i
    exact finSum_comm _
  rw [swap1, finSum_comm]
  symm
  apply finSum_congr; intro k
  have step_i : finSum (fun i : Fin a => finSum (fun j : Fin b => if k = φ i j then f k else zero)) =
      finSum (fun i : Fin a => if i = ψ1 k then f k else zero) := by
    apply finSum_congr; intro i
    by_cases hi : i = ψ1 k
    · subst hi
      rw [if_pos rfl]
      have inner : finSum (fun j : Fin b => if k = φ (ψ1 k) j then f k else zero) =
          finSum (fun j : Fin b => if j = ψ2 k then f k else zero) := by
        apply finSum_congr; intro j
        have hiff : (k = φ (ψ1 k) j) ↔ (j = ψ2 k) :=
          ⟨fun h => by rw [h]; exact (h1 (ψ1 k) j).2.symm, fun h => by rw [h, h2]⟩
        by_cases hj : j = ψ2 k
        · have hk : k = φ (ψ1 k) j := hiff.mpr hj
          rw [if_pos hk, if_pos hj]
        · have hk : k ≠ φ (ψ1 k) j := fun h => hj (hiff.mp h)
          rw [if_neg hk, if_neg hj]
      rw [inner]
      exact finSum_ite_eq (ψ2 k) (fun _ => f k)
    · rw [if_neg hi]
      have allz : finSum (fun j : Fin b => if k = φ i j then f k else zero) =
          finSum (fun _ : Fin b => (zero : F)) := by
        apply finSum_congr; intro j
        have hne : k ≠ φ i j := fun hk => hi (by rw [hk]; exact (h1 i j).1.symm)
        rw [if_neg hne]
      rw [allz, finSum_zero]
  rw [step_i]
  exact finSum_ite_eq (ψ1 k) (fun _ => f k)

/-- Cauchy–Schwarz inequality on `Fin n`: `(∑ a_i b_i)^2 ≤ (∑ a_i^2)(∑ b_i^2)`. -/
theorem cauchy_schwarz_fin {n : Nat} (a b : Fin n → F) :
    sq (finSum (fun i => a i *' b i)) ≤'
      finSum (fun i => sq (a i)) *' finSum (fun i => sq (b i)) := by
  -- Lagrange double-sum identity: ∑_i ∑_j (a_i b_j - a_j b_i)^2 = 2((∑ a^2)(∑ b^2) - (∑ ab)^2) ≥ 0
  have hlag : zero ≤' finSum (fun i : Fin n => finSum (fun j : Fin n =>
      sq (a i *' b j -' a j *' b i))) := by
    apply finSum_nonneg; intro i
    apply finSum_nonneg; intro j
    exact sq_nonneg _
  have hexpand : finSum (fun i : Fin n => finSum (fun j : Fin n =>
      sq (a i *' b j -' a j *' b i))) =
      ofNat 2 *' (finSum (fun i => sq (a i)) *' finSum (fun i => sq (b i)) -'
                  sq (finSum (fun i => a i *' b i))) := by
    have hinner : ∀ i : Fin n, finSum (fun j : Fin n => sq (a i *' b j -' a j *' b i)) =
        sq (a i) *' finSum (fun j => sq (b j)) -'
        ofNat 2 *' (a i *' b i) *' finSum (fun j => a j *' b j) +'
        sq (b i) *' finSum (fun j => sq (a j)) := by
      intro i
      have hterm : finSum (fun j : Fin n => sq (a i *' b j -' a j *' b i)) =
          finSum (fun j : Fin n => (sq (a i) *' sq (b j) -' ofNat 2 *' (a i *' b i) *' (a j *' b j)) +'
                                   sq (b i) *' sq (a j)) := by
        apply finSum_congr; intro j
        rw [sq_sub_eq]
        unfold sq
        have h1 : (a i *' b j) *' (a i *' b j) = (a i *' a i) *' (b j *' b j) := by ac_rfl
        have h2 : ofNat 2 *' ((a i *' b j) *' (a j *' b i)) = ofNat 2 *' (a i *' b i) *' (a j *' b j) := by ac_rfl
        have h3 : (a j *' b i) *' (a j *' b i) = (b i *' b i) *' (a j *' a j) := by ac_rfl
        rw [h1, h2, h3]
      rw [hterm, finSum_add, finSum_sub, finSum_mul_left, finSum_mul_left, finSum_mul_left]
    rw [finSum_congr hinner, finSum_add, finSum_sub]
    rw [finSum_mul_right, finSum_mul_right, finSum_mul_right]
    rw [sub_distrib_left, two_mul_eq]
    have h2ab : finSum (fun i : Fin n => ofNat 2 *' (a i *' b i)) =
        ofNat 2 *' finSum (fun i : Fin n => a i *' b i) := by
      rw [finSum_mul_left]
    rw [h2ab]
    unfold sq sub
    have hcomm : finSum (fun i => b i *' b i) *' finSum (fun i => a i *' a i) =
        finSum (fun i => a i *' a i) *' finSum (fun i => b i *' b i) := mul_comm _ _
    have h2mul : ofNat 2 *' (finSum (fun i => a i *' b i) *' finSum (fun i => a i *' b i)) =
        ofNat 2 *' finSum (fun i => a i *' b i) *' finSum (fun i => a i *' b i) := (mul_assoc _ _ _).symm
    rw [hcomm, h2mul]
    ac_rfl
  rw [hexpand] at hlag
  exact Classical.byContradiction fun hlt => by
    have hgt : finSum (fun i => sq (a i)) *' finSum (fun i => sq (b i)) <'
        sq (finSum (fun i => a i *' b i)) := lt_of_not_le' hlt
    have hsp := sub_pos_of_lt hgt
    have hp := mul_p (zero_lt_two (F := F)) hsp
    have hneg_eq : ofNat (F := F) 2 *' (sq (finSum (fun i => a i *' b i)) -'
        finSum (fun i => sq (a i)) *' finSum (fun i => sq (b i))) =
        neg (ofNat 2 *' (finSum (fun i => sq (a i)) *' finSum (fun i => sq (b i)) -'
          sq (finSum (fun i => a i *' b i)))) := by
      rw [← mul_neg]; apply congrArg (fun z => ofNat 2 *' z)
      unfold sub; rw [neg_add, neg_neg, add_comm]
    rw [hneg_eq] at hp
    have hle0 : neg (ofNat 2 *' (finSum (fun i => sq (a i)) *' finSum (fun i => sq (b i)) -'
        sq (finSum (fun i => a i *' b i)))) ≤' zero := by
      have := add_le_l (neg (ofNat 2 *' (finSum (fun i => sq (a i)) *' finSum (fun i => sq (b i)) -'
        sq (finSum (fun i => a i *' b i))))) hlag
      rw [add_zero, neg_add_self] at this
      exact this
    exact not_le_of_lt' hp hle0

end Helpers

-- ============================================================================
-- Section 1: Antipodal Reflection & Goldbach Pairing Rank
-- ============================================================================

section AntipodalReflection

variable {F : Type} [OrderedSqrtField F]

/-- The antipodal reflection `x ↦ (M - x) mod M` on `Fin M` (`M ≥ 1`). -/
def negMod {M : Nat} (hM : 1 ≤ M) (x : Fin M) : Fin M :=
  ⟨(M - x.val) % M, Nat.mod_lt _ (by omega)⟩

theorem negMod_involutive {M : Nat} (hM : 1 ≤ M) (x : Fin M) :
    negMod hM (negMod hM x) = x := by
  apply Fin.ext
  simp only [negMod]
  have hx := x.isLt
  by_cases h0 : x.val = 0
  · rw [h0]; simp
  · have hlt : M - x.val < M := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hsub : M - (M - x.val) = x.val := by omega
    rw [hsub, Nat.mod_eq_of_lt hx]

/-- The shifted subtraction `(t + M - x) mod M` on `Fin M`, giving `x + y ≡ t (mod M)`. -/
def subMod {M : Nat} (hM : 1 ≤ M) (t x : Fin M) : Fin M :=
  ⟨(t.val + M - x.val) % M, Nat.mod_lt _ (by omega)⟩

theorem subMod_involutive {M : Nat} (hM : 1 ≤ M) (t x : Fin M) :
    subMod hM t (subMod hM t x) = x := by
  apply Fin.ext
  simp only [subMod]
  have ht := t.isLt
  have hx := x.isLt
  by_cases hle : x.val ≤ t.val
  · have h1 : (t.val + M - x.val) % M = t.val - x.val := by
      have : t.val + M - x.val = (t.val - x.val) + M := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : t.val + M - (t.val - x.val) = x.val + M := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  · have h1 : (t.val + M - x.val) % M = t.val + M - x.val := by
      rw [Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : t.val + M - (t.val + M - x.val) = x.val := by omega
    rw [h2, Nat.mod_eq_of_lt hx]

/-- The Goldbach representation count `R_f(M) = ∑_{x} f(x) f(-x mod M)`. -/
def goldbachCount {M : Nat} (hM : 1 ≤ M) (f : Fin M → F) : F :=
  finSum (fun x : Fin M => f x *' f (negMod hM x))

/-- The `σ`-even projection `f_+(x) = (f(x) + f(-x))/2`. -/
def evenPart {M : Nat} (hM : 1 ≤ M) (f : Fin M → F) : Fin M → F :=
  fun x => div (f x +' f (negMod hM x)) (ofNat 2)

/-- The `σ`-odd projection `f_-(x) = (f(x) - f(-x))/2`. -/
def oddPart {M : Nat} (hM : 1 ≤ M) (f : Fin M → F) : Fin M → F :=
  fun x => div (f x -' f (negMod hM x)) (ofNat 2)

/-- The `M × M` Goldbach Pairing Matrix (2-tensor) `(B_f)_{x,y} = f(x) f(y) 1_{x + y ≡ 0 (mod M)}`. -/
def goldbachMatrix {M : Nat} (hM : 1 ≤ M) (f : Fin M → F) (x y : Fin M) : F :=
  if y = negMod hM x then f x *' f y else zero

/-- **Theorem 1.1 (Exact Goldbach Antipodal Energy Identity)**:
    For every `M ≥ 1` and every real weight `f : Fin M → F`, splitting `f = f_+ + f_-`
    under the Goldbach reflection `σ(x) = (M - x) mod M` yields:
      1. `‖f‖_2^2 = ‖f_+‖_2^2 + ‖f_-‖_2^2`,
      2. `R_f(M) = ‖f_+‖_2^2 - ‖f_-‖_2^2`,
      3. `2 ‖f_+‖_2^2 = ‖f‖_2^2 + R_f(M)`,
      4. `2 ‖f_-‖_2^2 = ‖f‖_2^2 - R_f(M)`. -/
theorem goldbach_antipodal_energy_identity {M : Nat} (hM : 1 ≤ M) (f : Fin M → F) :
    normSq f = normSq (evenPart hM f) +' normSq (oddPart hM f) ∧
    goldbachCount hM f = normSq (evenPart hM f) -' normSq (oddPart hM f) ∧
    ofNat 2 *' normSq (evenPart hM f) = normSq f +' goldbachCount hM f ∧
    ofNat 2 *' normSq (oddPart hM f) = normSq f -' goldbachCount hM f := by
  have hnorm_ref : finSum (fun x : Fin M => sq (f (negMod hM x))) = normSq f := by
    unfold normSq
    have hbij := finSum_bij (negMod hM) (negMod hM) (negMod_involutive hM) (negMod_involutive hM)
      (fun x => sq (f x))
    rw [hbij]
    apply finSum_congr; intro x; rfl
  have h4even : ofNat (F := F) 4 *' normSq (evenPart hM f) =
      finSum (fun x : Fin M => sq (f x +' f (negMod hM x))) := by
    unfold normSq dot evenPart
    rw [← finSum_mul_left]
    apply finSum_congr; intro x
    exact four_mul_sq_div_two _
  have h4odd : ofNat (F := F) 4 *' normSq (oddPart hM f) =
      finSum (fun x : Fin M => sq (f x -' f (negMod hM x))) := by
    unfold normSq dot oddPart
    rw [← finSum_mul_left]
    apply finSum_congr; intro x
    exact four_mul_sq_div_two _
  have h4sum : ofNat (F := F) 4 *' (normSq (evenPart hM f) +' normSq (oddPart hM f)) =
      ofNat 4 *' normSq f := by
    rw [left_distrib, h4even, h4odd, ← finSum_add]
    have hpt : finSum (fun x : Fin M => sq (f x +' f (negMod hM x)) +' sq (f x -' f (negMod hM x))) =
        ofNat 2 *' (normSq f +' finSum (fun x : Fin M => sq (f (negMod hM x)))) := by
      have h1 : finSum (fun x : Fin M => sq (f x +' f (negMod hM x)) +' sq (f x -' f (negMod hM x))) =
          finSum (fun x : Fin M => ofNat 2 *' (sq (f x) +' sq (f (negMod hM x)))) := by
        apply finSum_congr; intro x; exact sq_add_plus_sq_sub _ _
      rw [h1, finSum_mul_left, finSum_add]
      rfl
    rw [hpt, hnorm_ref, ← two_mul_eq, ← mul_assoc]
    have h22 : ofNat (F := F) 2 *' ofNat 2 = ofNat 4 := by rw [← ofNat_mul]
    rw [h22]
  have h4diff : ofNat (F := F) 4 *' (normSq (evenPart hM f) -' normSq (oddPart hM f)) =
      ofNat 4 *' goldbachCount hM f := by
    rw [sub_distrib_left, h4even, h4odd, ← finSum_sub]
    have h1 : finSum (fun x : Fin M => sq (f x +' f (negMod hM x)) -' sq (f x -' f (negMod hM x))) =
        finSum (fun x : Fin M => ofNat 4 *' (f x *' f (negMod hM x))) := by
      apply finSum_congr; intro x; exact sq_add_minus_sq_sub _ _
    rw [h1, finSum_mul_left]
    rfl
  have h4ne : ofNat (F := F) 4 ≠ zero := by
    have h4 : ofNat (F := F) 4 = ofNat 2 *' ofNat 2 := by rw [← ofNat_mul]
    rw [h4]; exact ne_of_gt (mul_p zero_lt_two zero_lt_two)
  have h1 : normSq f = normSq (evenPart hM f) +' normSq (oddPart hM f) :=
    (eq_cancel_mul_pos h4ne h4sum).symm
  have h2 : goldbachCount hM f = normSq (evenPart hM f) -' normSq (oddPart hM f) :=
    (eq_cancel_mul_pos h4ne h4diff).symm
  have h3 : ofNat 2 *' normSq (evenPart hM f) = normSq f +' goldbachCount hM f := by
    rw [h1, h2, two_mul_eq]; unfold sub
    calc normSq (evenPart hM f) +' normSq (evenPart hM f)
        = normSq (evenPart hM f) +' normSq (evenPart hM f) +' (normSq (oddPart hM f) +' neg (normSq (oddPart hM f))) := by
          rw [add_neg, add_zero]
      _ = normSq (evenPart hM f) +' normSq (oddPart hM f) +' (normSq (evenPart hM f) +' neg (normSq (oddPart hM f))) := by
          ac_rfl
  have h4 : ofNat 2 *' normSq (oddPart hM f) = normSq f -' goldbachCount hM f := by
    rw [h1, h2, two_mul_eq]; unfold sub
    rw [neg_add, neg_neg]
    calc normSq (oddPart hM f) +' normSq (oddPart hM f)
        = (normSq (evenPart hM f) +' neg (normSq (evenPart hM f))) +' (normSq (oddPart hM f) +' normSq (oddPart hM f)) := by
          rw [add_neg, zero_add]
      _ = normSq (evenPart hM f) +' normSq (oddPart hM f) +' (neg (normSq (evenPart hM f)) +' normSq (oddPart hM f)) := by
          ac_rfl
  exact ⟨h1, h2, h3, h4⟩

/-- **Theorem 1.2 (Exact Euclidean Even-Energy Dominance Criterion for Binary Goldbach)**:
    For every `M ≥ 1` and `f : Fin M → F`, `R_f(M) > 0` holds if and only if
    `‖f_+‖_2^2 > ‖f_-‖_2^2`, equivalently `‖f_+‖_2^2 > (1/2) ‖f‖_2^2`.
    In particular, a putative Binary Goldbach counterexample (`R_f(2N) = 0`) is
    characterized by exact energy equipartition `‖f_+‖_2^2 = ‖f_-‖_2^2 = (1/2) ‖f‖_2^2`. -/
theorem goldbach_iff_even_energy_dominates {M : Nat} (hM : 1 ≤ M) (f : Fin M → F) :
    (zero <' goldbachCount hM f ↔ normSq (oddPart hM f) <' normSq (evenPart hM f)) ∧
    (zero <' goldbachCount hM f ↔ normSq f <' ofNat 2 *' normSq (evenPart hM f)) ∧
    (goldbachCount hM f = zero ↔ normSq (evenPart hM f) = normSq (oddPart hM f)) := by
  obtain ⟨_, h2, h3, _⟩ := goldbach_antipodal_energy_identity hM f
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hpos; rw [h2] at hpos; exact lt_of_sub_pos hpos
    · intro hlt; rw [h2]; exact sub_pos_of_lt hlt
  · constructor
    · intro hpos
      rw [h3]
      exact lt_add_pos_right (normSq f) hpos
    · intro hlt
      rw [h3] at hlt
      have hsp := sub_pos_of_lt hlt
      have heq : (normSq f +' goldbachCount hM f) -' normSq f = goldbachCount hM f := by
        unfold sub
        calc normSq f +' goldbachCount hM f +' neg (normSq f)
            = goldbachCount hM f +' (normSq f +' neg (normSq f)) := by ac_rfl
          _ = goldbachCount hM f := by rw [add_neg, add_zero]
      rwa [heq] at hsp
  · constructor
    · intro hz
      rw [h2] at hz
      have hadd := congrArg (fun x => x +' normSq (oddPart hM f)) hz
      unfold sub at hadd
      rw [add_assoc, neg_add_self, add_zero, zero_add] at hadd
      exact hadd
    · intro heq
      rw [h2, heq]; unfold sub; exact add_neg _

/-- **Theorem 1.3 (Goldbach Pairing 2-Tensor Symmetry & Exact Frobenius-Norm Identity)**:
    The Goldbach pairing matrix `(B_f)_{x,y} = f(x) f(y) 1_{x + y ≡ 0 (mod M)}` is symmetric,
    and for any `{0, 1}`-indicator `f` (such as `f = 1_P` for primes `< 2N`), its squared
    Frobenius norm equals the exact Goldbach representation count `R_f(M)`. -/
theorem goldbach_pairing_matrix_frobenius_eq {M : Nat} (hM : 1 ≤ M) (f : Fin M → F) :
    (∀ x y : Fin M, goldbachMatrix hM f x y = goldbachMatrix hM f y x) ∧
    (finSum (fun x : Fin M => finSum (fun y : Fin M => sq (goldbachMatrix hM f x y))) =
      finSum (fun x : Fin M => sq (f x) *' sq (f (negMod hM x)))) ∧
    ((∀ x : Fin M, f x = zero ∨ f x = one) →
      finSum (fun x : Fin M => finSum (fun y : Fin M => sq (goldbachMatrix hM f x y))) =
      goldbachCount hM f) := by
  have hsymm : ∀ x y : Fin M, goldbachMatrix hM f x y = goldbachMatrix hM f y x := by
    intro x y
    unfold goldbachMatrix
    have hiff : (y = negMod hM x) ↔ (x = negMod hM y) :=
      ⟨fun h => by rw [h, negMod_involutive], fun h => by rw [h, negMod_involutive]⟩
    by_cases hxy : y = negMod hM x
    · have hyx : x = negMod hM y := hiff.mp hxy
      rw [if_pos hxy, if_pos hyx]; exact mul_comm _ _
    · have hyx : x ≠ negMod hM y := fun h => hxy (hiff.mpr h)
      rw [if_neg hxy, if_neg hyx]
  have hfrob : finSum (fun x : Fin M => finSum (fun y : Fin M => sq (goldbachMatrix hM f x y))) =
      finSum (fun x : Fin M => sq (f x) *' sq (f (negMod hM x))) := by
    apply finSum_congr; intro x
    have hinner : finSum (fun y : Fin M => sq (goldbachMatrix hM f x y)) =
        finSum (fun y : Fin M => if y = negMod hM x then sq (f x) *' sq (f y) else zero) := by
      apply finSum_congr; intro y
      unfold goldbachMatrix sq
      by_cases hy : y = negMod hM x
      · rw [if_pos hy, if_pos hy]; ac_rfl
      · rw [if_neg hy, if_neg hy, mul_zero]
    rw [hinner]
    exact finSum_ite_eq (negMod hM x) (fun y => sq (f x) *' sq (f y))
  refine ⟨hsymm, hfrob, ?_⟩
  intro h01
  rw [hfrob]
  unfold goldbachCount
  apply finSum_congr; intro x
  have hsq : ∀ z : Fin M, sq (f z) = f z := by
    intro z
    rcases h01 z with h | h
    · rw [h]; unfold sq; exact mul_zero _
    · rw [h]; unfold sq; exact one_mul _
  rw [hsq x, hsq (negMod hM x)]

end AntipodalReflection

-- ============================================================================
-- Section 2: Exact Goldbach–Eratosthenes Covering Equivalence & Verification
-- ============================================================================

section GoldbachCovering

/-- `n` has a binary Goldbach representation `p1 + p2 = n` with both `p1, p2` prime. -/
def HasGoldbachRep (n : Nat) : Prop :=
  ∃ p1 p2 : Nat, IsPrime p1 ∧ IsPrime p2 ∧ p1 + p2 = n

/-- Helper: every composite integer `m ≥ 2` has a prime divisor `q` with `q * q ≤ m`. -/
private theorem exists_prime_dvd_sq_le {m : Nat} (hm : 2 ≤ m) (hnp : ¬ IsPrime m) :
    ∃ q : Nat, IsPrime q ∧ q * q ≤ m ∧ q ∣ m := by
  have hex : ∃ d : Nat, 2 ≤ d ∧ d < m ∧ d ∣ m :=
    Classical.byContradiction fun hall => by
      apply hnp
      refine ⟨hm, fun d hd => ?_⟩
      by_cases h1 : d = 1
      · exact Or.inl h1
      · by_cases hdm : d = m
        · exact Or.inr hdm
        · exfalso
          have hd0 : d ≠ 0 := by
            intro hd0; subst hd0; rcases hd with ⟨k, hk⟩; simp at hk; omega
          have hdle : d ≤ m := Nat.le_of_dvd (by omega) hd
          exact hall ⟨d, by omega, by omega, hd⟩
  rcases hex with ⟨d, hd2, hdm, hddvd⟩
  rcases hddvd with ⟨k, hk⟩
  have hk2 : 2 ≤ k :=
    Classical.byContradiction fun hklt => by
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl <;> omega
  by_cases hdk : d ≤ k
  · rcases exists_prime_dvd d hd2 with ⟨q, hqp, hqd⟩
    have hqle : q ≤ d := Nat.le_of_dvd (by omega) hqd
    refine ⟨q, hqp, ?_, Nat.dvd_trans hqd ⟨k, hk⟩⟩
    calc q * q ≤ d * d := Nat.mul_le_mul hqle hqle
      _ ≤ d * k := Nat.mul_le_mul_left d hdk
      _ = m := hk.symm
  · rcases exists_prime_dvd k hk2 with ⟨q, hqp, hqk⟩
    have hqle : q ≤ k := Nat.le_of_dvd (by omega) hqk
    refine ⟨q, hqp, ?_, Nat.dvd_trans hqk ⟨d, by rw [Nat.mul_comm]; exact hk⟩⟩
    calc q * q ≤ k * k := Nat.mul_le_mul hqle hqle
      _ ≤ d * k := Nat.mul_le_mul_right k (by omega)
      _ = m := hk.symm

/-- **Theorem 2.1 (Exact Goldbach–Eratosthenes Covering Equivalence)**:
    For every integer `n ≥ 4`, `n` is a sum of two primes if and only if the prime
    divisibility banks `C_q = {p ≤ n - 2 prime : q ∣ (n - p), q^2 ≤ n - p}` fail
    to cover all primes `p ≤ n - 2`. -/
theorem goldbach_iff_not_covered_by_small_primes (n : Nat) (hn : 4 ≤ n) :
    HasGoldbachRep n ↔
      ¬ (∀ p : Nat, p ≤ n - 2 → IsPrime p →
          ∃ q : Nat, IsPrime q ∧ q * q ≤ n - p ∧ q ∣ (n - p)) := by
  constructor
  · rintro ⟨p1, p2, hp1, hp2, hsum⟩ hcov
    have hp1_le : p1 ≤ n - 2 := by have := hp2.1; omega
    have hsub : n - p1 = p2 := by omega
    rcases hcov p1 hp1_le hp1 with ⟨q, hqp, hqq, hqd⟩
    rw [hsub] at hqq hqd
    rcases hp2.2 q hqd with hq1 | hqp2
    · have := hqp.1; omega
    · rw [hqp2] at hqq
      have h2 := hp2.1
      have : p2 * 2 ≤ p2 * p2 := Nat.mul_le_mul_left p2 h2
      omega
  · intro hnotcov
    exact Classical.byContradiction fun hnorep => by
      apply hnotcov
      intro p hp_le hp
      have hnp2 : 2 ≤ n - p := by omega
      have hnotp : ¬ IsPrime (n - p) := fun hprime =>
        hnorep ⟨p, n - p, hp, hprime, by omega⟩
      exact exists_prime_dvd_sq_le hnp2 hnotp

/-- Fast boolean Goldbach witness search for a single `n`, checking primes up to `p`. -/
private def hasGoldbachBoolLoop (n p : Nat) : Bool :=
  match p with
  | 0 => false
  | p' + 1 =>
    if isPrimeBool (p' + 1) && isPrimeBool (n - (p' + 1)) && decide (p' + 1 ≤ n) then true
    else hasGoldbachBoolLoop n p'

private theorem hasGoldbachBoolLoop_sound (n : Nat) :
    ∀ p : Nat, hasGoldbachBoolLoop n p = true → HasGoldbachRep n := by
  intro p
  induction p with
  | zero => intro h; simp [hasGoldbachBoolLoop] at h
  | succ p' ih =>
    intro h
    unfold hasGoldbachBoolLoop at h
    by_cases hc : (isPrimeBool (p' + 1) && isPrimeBool (n - (p' + 1)) && decide (p' + 1 ≤ n)) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases hc with ⟨⟨hp1, hp2⟩, hle⟩
      exact ⟨p' + 1, n - (p' + 1),
        (isPrimeBool_eq_true_iff _).mp hp1,
        (isPrimeBool_eq_true_iff _).mp hp2,
        by omega⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      exact ih h

/-- Clean logarithmic-depth range checker whose `fuel = 0` base case returns `hi < lo`. -/
private def verifyGoldbachTree (fuel lo hi : Nat) : Bool :=
  match fuel with
  | 0 => decide (hi < lo)
  | fuel' + 1 =>
    if hi < lo then true
    else if lo == hi then hasGoldbachBoolLoop (2 * lo) lo
    else
      let mid := (lo + hi) / 2
      verifyGoldbachTree fuel' lo mid && verifyGoldbachTree fuel' (mid + 1) hi

private theorem verifyGoldbachTree_sound :
    ∀ fuel lo hi : Nat,
      verifyGoldbachTree fuel lo hi = true →
      ∀ k : Nat, lo ≤ k → k ≤ hi → HasGoldbachRep (2 * k) := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi h k hk1 hk2
    unfold verifyGoldbachTree at h
    simp only [decide_eq_true_eq] at h
    omega
  | succ fuel' ih =>
    intro lo hi h k hk1 hk2
    unfold verifyGoldbachTree at h
    by_cases hlt : hi < lo
    · omega
    · rw [if_neg hlt] at h
      by_cases heq : (lo == hi) = true
      · rw [if_pos heq] at h
        have hle : lo = hi := beq_iff_eq.mp heq
        have hkeq : k = lo := by omega
        subst hkeq
        exact hasGoldbachBoolLoop_sound _ _ h
      · rw [if_neg heq] at h
        simp only [Bool.and_eq_true] at h
        let mid := (lo + hi) / 2
        by_cases hkm : k ≤ mid
        · exact ih lo mid h.1 k hk1 hkm
        · exact ih (mid + 1) hi h.2 k (by omega) hk2

/-- **Theorem 2.2 (Certified Zero-Axiom Verification of Binary Goldbach up to `2N ≤ 1000`)**:
    Every even integer `4 ≤ 2k ≤ 1000` is a sum of two primes, verified purely by kernel
    reduction via logarithmic-depth tree checking with zero custom axioms and zero `sorry`. -/
theorem goldbach_verified_up_to_1000 :
    ∀ k : Nat, 2 ≤ k → k ≤ 500 → HasGoldbachRep (2 * k) :=
  verifyGoldbachTree_sound 10 2 500 (by decide)

end GoldbachCovering

-- ============================================================================
-- Section 3: Exact Binary Circle-Method 50% Energy Barrier vs. Ternary Sufficiency
--            and Exceptional-Set Additive-Energy Bounds
-- ============================================================================

section SpectralBarriers

variable {F : Type} [OrderedSqrtField F]

/-- **Theorem 3.1 (Exact Spectral Goldbach Representation in Any `σ`-Diagonalizing Orthogonal Basis)**:
    Let `U ∈ F^{M × M}` be any orthogonal matrix (`U^T U = I_M`, `U U^T = I_M`) whose rows
    diagonalize the antipodal reflection `negMod hM` with eigenvalues `ε_k ∈ {±1}`
    (e.g. the real Discrete Fourier Transform cosine/sine basis).
    Writing `fHat k = ⟨f, u_k⟩`, both Parseval's identity `‖f‖_2^2 = ∑ fHat_k^2` and
    the exact spectral Goldbach formula `R_f(M) = ∑ ε_k fHat_k^2` hold identically. -/
theorem goldbach_spectral_representation {M : Nat} (hM : 1 ≤ M)
    (u : Fin M → Fin M → F)
    (hcomplete : ∀ x y : Fin M, finSum (fun k : Fin M => u k x *' u k y) = if x = y then one else zero)
    (eps : Fin M → F)
    (heigen : ∀ k x : Fin M, u k (negMod hM x) = eps k *' u k x)
    (f : Fin M → F) :
    let fHat : Fin M → F := fun k => dot f (u k)
    normSq f = finSum (fun k : Fin M => sq (fHat k)) ∧
    goldbachCount hM f = finSum (fun k : Fin M => eps k *' sq (fHat k)) := by
  intro fHat
  have hbilin : ∀ c : Fin M → F,
      finSum (fun k : Fin M => c k *' sq (fHat k)) =
      finSum (fun x : Fin M => finSum (fun y : Fin M =>
        f x *' f y *' finSum (fun k : Fin M => c k *' (u k x *' u k y)))) := by
    intro c
    have h1 : finSum (fun k : Fin M => c k *' sq (fHat k)) =
        finSum (fun k : Fin M => finSum (fun x : Fin M => finSum (fun y : Fin M =>
          c k *' ((f x *' u k x) *' (f y *' u k y))))) := by
      apply finSum_congr; intro k
      unfold sq fHat dot
      have hx : finSum (fun x : Fin M => f x *' u k x) *' finSum (fun y : Fin M => f y *' u k y) =
          finSum (fun x : Fin M => finSum (fun y : Fin M => (f x *' u k x) *' (f y *' u k y))) := by
        rw [← finSum_mul_right]
        apply finSum_congr; intro x
        rw [← finSum_mul_left]
      rw [hx, ← finSum_mul_left]
      apply finSum_congr; intro x
      rw [← finSum_mul_left]
    rw [h1, finSum_comm]
    apply finSum_congr; intro x
    rw [finSum_comm]
    apply finSum_congr; intro y
    rw [← finSum_mul_left]
    apply finSum_congr; intro k
    ac_rfl
  constructor
  · have hp := hbilin (fun _ => one)
    have hones : finSum (fun k : Fin M => one *' sq (fHat k)) = finSum (fun k => sq (fHat k)) := by
      apply finSum_congr; intro k; exact one_mul _
    rw [hones] at hp
    rw [hp]
    unfold normSq
    symm
    apply finSum_congr; intro x
    have hy : finSum (fun y : Fin M => f x *' f y *' finSum (fun k : Fin M => one *' (u k x *' u k y))) =
        finSum (fun y : Fin M => if y = x then sq (f x) else zero) := by
      apply finSum_congr; intro y
      have h1 : finSum (fun k : Fin M => one *' (u k x *' u k y)) =
          finSum (fun k : Fin M => u k x *' u k y) := by
        apply finSum_congr; intro k; exact one_mul _
      rw [h1, hcomplete x y]
      by_cases hyx : y = x
      · subst hyx; rw [if_pos rfl, if_pos rfl, mul_one]; rfl
      · have hxy : x ≠ y := fun h => hyx h.symm
        rw [if_neg hxy, if_neg hyx, mul_zero]
    rw [hy]
    exact finSum_ite_eq x (fun _ => sq (f x))
  · have hg := hbilin eps
    rw [hg]
    unfold goldbachCount
    symm
    apply finSum_congr; intro x
    have hy : finSum (fun y : Fin M => f x *' f y *' finSum (fun k : Fin M => eps k *' (u k x *' u k y))) =
        finSum (fun y : Fin M => if y = negMod hM x then f x *' f y else zero) := by
      apply finSum_congr; intro y
      have h1 : finSum (fun k : Fin M => eps k *' (u k x *' u k y)) =
          finSum (fun k : Fin M => u k (negMod hM x) *' u k y) := by
        apply finSum_congr; intro k
        rw [heigen k x]; ac_rfl
      rw [h1, hcomplete (negMod hM x) y]
      by_cases hyx : y = negMod hM x
      · rw [hyx, if_pos rfl, if_pos rfl, mul_one]
      · have hxy : negMod hM x ≠ y := fun h => hyx h.symm
        rw [if_neg hxy, if_neg hyx, mul_zero]
    rw [hy]
    exact finSum_ite_eq (negMod hM x) (fun y => f x *' f y)

/-- **Theorem 3.2 (Exact Binary Circle-Method 50% Energy Barrier)**:
    For ANY spectrum `fHat : Fin M → F`, ANY antipodal parity assignment `isEven : Fin M → Bool`
    (`ε_k = +1` if `isEven k` else `-1`), and ANY major/minor arc partition `isMajor : Fin M → Bool`:
    1. The triangle-inequality circle-method lower bound `M_2 - E_2` satisfies
       `M_2 - E_2 ≤ ∑_k ε_k fHat_k^2`.
    2. **Exact Algebraic Identity**:
       `M_2 - E_2 = 2 · E_{major, +} - ‖fHat‖_2^2`,
       where `E_{major, +}` is the `L^2` energy of `σ`-even major-arc modes.
    3. **Exact 50% Barrier**: `M_2 - E_2 > 0` holds **if and only if** `2 · E_{major, +} > ‖fHat‖_2^2`.
       Consequently, whenever the even major arcs carry at most 50% of total Parseval energy,
       the binary circle-method lower bound is ALWAYS `≤ 0` — regardless of any `ℓ^∞` minor-arc
       bound (even square-root cancellation or GRH)! -/
theorem binary_circle_method_exact_barrier {M : Nat}
    (fHat : Fin M → F) (isEven isMajor : Fin M → Bool) :
    let eps : Fin M → F := fun k => if isEven k then one else neg one
    let totalEnergy := finSum (fun k : Fin M => sq (fHat k))
    let majorMain := finSum (fun k : Fin M => if isMajor k then eps k *' sq (fHat k) else zero)
    let minorL2 := finSum (fun k : Fin M => if isMajor k then zero else sq (fHat k))
    let evenMajorEnergy := finSum (fun k : Fin M => if isMajor k && isEven k then sq (fHat k) else zero)
    (majorMain -' minorL2 ≤' finSum (fun k : Fin M => eps k *' sq (fHat k))) ∧
    (majorMain -' minorL2 = ofNat 2 *' evenMajorEnergy -' totalEnergy) ∧
    (zero <' majorMain -' minorL2 ↔ totalEnergy <' ofNat 2 *' evenMajorEnergy) := by
  intro eps totalEnergy majorMain minorL2 evenMajorEnergy
  have h1 : majorMain -' minorL2 ≤' finSum (fun k : Fin M => eps k *' sq (fHat k)) := by
    have hsplit : finSum (fun k : Fin M => eps k *' sq (fHat k)) =
        majorMain +' finSum (fun k : Fin M => if isMajor k then zero else eps k *' sq (fHat k)) := by
      rw [← finSum_add]
      apply finSum_congr; intro k
      cases isMajor k <;> simp only [zero_add, add_zero, ↓reduceIte, Bool.false_eq_true]
    rw [hsplit]
    unfold sub
    apply add_le_l
    have hneg_minor : neg minorL2 = finSum (fun k : Fin M => if isMajor k then zero else neg (sq (fHat k))) := by
      have hzero : minorL2 +' finSum (fun k : Fin M => if isMajor k then zero else neg (sq (fHat k))) = zero := by
        rw [← finSum_add]
        have hz : finSum (fun k : Fin M =>
            (if isMajor k then zero else sq (fHat k)) +'
            (if isMajor k then zero else neg (sq (fHat k)))) = finSum (fun _ : Fin M => (zero : F)) := by
          apply finSum_congr; intro k
          cases isMajor k <;> simp only [add_zero, add_neg, ↓reduceIte, Bool.false_eq_true]
        rw [hz, finSum_zero]
      have hadd := congrArg (fun x => neg minorL2 +' x) hzero
      rw [← add_assoc, neg_add_self, zero_add, add_zero] at hadd
      exact hadd.symm
    rw [hneg_minor]
    apply finSum_le_finSum; intro k
    cases hm : isMajor k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases he : isEven k
      · simp only [eps, he, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]; exact le_refl _
      · simp only [eps, he, ↓reduceIte, one_mul]
        have hnn := sq_nonneg (fHat k)
        have hneg_le : neg (sq (fHat k)) ≤' zero := by
          have := add_le_l (neg (sq (fHat k))) hnn
          rw [add_zero, neg_add_self] at this
          exact this
        exact le_tr hneg_le hnn
    · simp only [↓reduceIte]; exact le_refl _
  have h2 : majorMain -' minorL2 = ofNat 2 *' evenMajorEnergy -' totalEnergy := by
    have hsplit_tot : totalEnergy =
        finSum (fun k : Fin M => if isMajor k then sq (fHat k) else zero) +' minorL2 := by
      rw [← finSum_add]
      apply finSum_congr; intro k
      cases isMajor k <;> simp only [add_zero, zero_add, ↓reduceIte, Bool.false_eq_true]
    have hmajor_add : majorMain +' finSum (fun k : Fin M => if isMajor k then sq (fHat k) else zero) =
        ofNat 2 *' evenMajorEnergy := by
      rw [← finSum_add, ← finSum_mul_left]
      apply finSum_congr; intro k
      cases hm : isMajor k
      · simp only [Bool.false_eq_true, Bool.false_and, ↓reduceIte, add_zero, mul_zero]
      · cases he : isEven k
        · simp only [eps, he, Bool.true_and, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, mul_zero, neg_add_self]
        · simp only [eps, he, Bool.true_and, ↓reduceIte, one_mul, two_mul_eq]
    have hcancel : (majorMain -' minorL2) +' totalEnergy = ofNat 2 *' evenMajorEnergy := by
      rw [hsplit_tot]
      unfold sub
      calc majorMain +' neg minorL2 +' (finSum (fun k => if isMajor k then sq (fHat k) else zero) +' minorL2)
          = (majorMain +' finSum (fun k => if isMajor k then sq (fHat k) else zero)) +' (minorL2 +' neg minorL2) := by ac_rfl
        _ = ofNat 2 *' evenMajorEnergy := by rw [hmajor_add, add_neg, add_zero]
    have hsub := congrArg (fun x => x -' totalEnergy) hcancel
    unfold sub at hsub ⊢
    rw [add_assoc, add_neg, add_zero] at hsub
    exact hsub
  have h3 : zero <' majorMain -' minorL2 ↔ totalEnergy <' ofNat 2 *' evenMajorEnergy := by
    rw [h2]
    exact ⟨lt_of_sub_pos, sub_pos_of_lt⟩
  exact ⟨h1, h2, h3⟩

/-- **Theorem 3.3 (Ternary Spectral-Gap Sufficiency — Sharp Contrast to Binary Barrier)**:
    In stark contrast to Theorem 3.2, for a ternary sum `R_3 = ∑_k fHat_k^3`, any minor-arc
    `ℓ^∞` bound `|fHat_k| ≤ η` (`fHat_k^2 ≤ η^2` for all minor modes `k`) yields
      `R_3 ≥ M_3 - η · E_minor ≥ M_3 - η · ‖fHat‖_2^2`.
    Hence ANY nontrivial `ℓ^∞` saving `η · ‖fHat‖_2^2 < M_3` immediately forces `R_3 > 0`! -/
theorem ternary_spectral_gap_sufficiency {M : Nat}
    (fHat : Fin M → F) (isMajor : Fin M → Bool) (eta : F)
    (heta_nn : zero ≤' eta)
    (heta_bound : ∀ k : Fin M, isMajor k = false → sq (fHat k) ≤' sq eta) :
    let ternarySum := finSum (fun k : Fin M => fHat k *' fHat k *' fHat k)
    let majorTernary := finSum (fun k : Fin M => if isMajor k then fHat k *' fHat k *' fHat k else zero)
    let minorEnergy := finSum (fun k : Fin M => if isMajor k then zero else sq (fHat k))
    (majorTernary -' eta *' minorEnergy ≤' ternarySum) ∧
    (eta *' finSum (fun k : Fin M => sq (fHat k)) <' majorTernary → zero <' ternarySum) := by
  intro ternarySum majorTernary minorEnergy
  have hpt : ∀ k : Fin M, isMajor k = false → neg (eta *' sq (fHat k)) ≤' fHat k *' fHat k *' fHat k := by
    intro k hm
    have hsq := heta_bound k hm
    have hge : neg eta ≤' fHat k := by
      rcases le_total zero (fHat k) with hnn | hnp
      · have hne : neg eta ≤' zero := by
          have := add_le_l (neg eta) heta_nn
          rw [add_zero, neg_add_self] at this
          exact this
        exact le_tr hne hnn
      · have hneg_nn : zero ≤' neg (fHat k) := by
          have := add_le_l (neg (fHat k)) hnp
          rw [add_zero, neg_add_self] at this
          exact this
        have hsq_neg : sq (neg (fHat k)) ≤' sq eta := by
          unfold sq; rw [neg_mul, mul_neg, neg_neg]; exact hsq
        have hle_eta : neg (fHat k) ≤' eta :=
          OrderedSqrtField.le_of_sq_le_sq hneg_nn heta_nn hsq_neg
        have h1 := add_le_l (neg eta) hle_eta
        rw [neg_add_self] at h1
        have h2 := add_le_r (fHat k) h1
        rw [zero_add, add_assoc, neg_add_self, add_zero] at h2
        exact h2
    have hmul := mul_le_r (sq_nonneg (fHat k)) hge
    rw [neg_mul] at hmul
    have hcube : fHat k *' sq (fHat k) = fHat k *' fHat k *' fHat k := by unfold sq; ac_rfl
    rwa [hcube] at hmul
  have hbound : majorTernary -' eta *' minorEnergy ≤' ternarySum := by
    have hsplit : ternarySum =
        majorTernary +' finSum (fun k : Fin M => if isMajor k then zero else fHat k *' fHat k *' fHat k) := by
      rw [← finSum_add]
      apply finSum_congr; intro k
      cases isMajor k <;> simp only [add_zero, zero_add, ↓reduceIte, Bool.false_eq_true]
    rw [hsplit]
    unfold sub
    apply add_le_l
    have hneg_eq : neg (eta *' minorEnergy) =
        finSum (fun k : Fin M => if isMajor k then zero else neg (eta *' sq (fHat k))) := by
      have hz : eta *' minorEnergy +'
          finSum (fun k : Fin M => if isMajor k then zero else neg (eta *' sq (fHat k))) = zero := by
        rw [← finSum_mul_left, ← finSum_add]
        have h0 : finSum (fun k : Fin M =>
            eta *' (if isMajor k then zero else sq (fHat k)) +'
            (if isMajor k then zero else neg (eta *' sq (fHat k)))) =
            finSum (fun _ : Fin M => (zero : F)) := by
          apply finSum_congr; intro k
          cases isMajor k <;> simp only [mul_zero, add_zero, add_neg, ↓reduceIte, Bool.false_eq_true]
        rw [h0, finSum_zero]
      have hadd := congrArg (fun x => neg (eta *' minorEnergy) +' x) hz
      rw [← add_assoc, neg_add_self, zero_add, add_zero] at hadd
      exact hadd.symm
    rw [hneg_eq]
    apply finSum_le_finSum; intro k
    cases hm : isMajor k
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hpt k hm
    · simp only [↓reduceIte]; exact le_refl _
  refine ⟨hbound, ?_⟩
  intro hlt
  have hminor_le : minorEnergy ≤' finSum (fun k : Fin M => sq (fHat k)) := by
    apply finSum_le_finSum; intro k
    cases isMajor k
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact le_refl _
    · simp only [↓reduceIte]; exact sq_nonneg _
  have heta_le : eta *' minorEnergy ≤' eta *' finSum (fun k : Fin M => sq (fHat k)) :=
    mul_le_l heta_nn hminor_le
  have hlt2 : eta *' minorEnergy <' majorTernary := lt_of_le_of_lt heta_le hlt
  exact lt_of_lt_of_le (sub_pos_of_lt hlt2) hbound

/-- Shifted Goldbach representation count `R_f(t) = ∑_x f(x) f((t - x) mod M)`. -/
def repCount {M : Nat} (hM : 1 ≤ M) (f : Fin M → F) (t : Fin M) : F :=
  finSum (fun x : Fin M => f x *' f (subMod hM t x))

/-- **Theorem 3.4 (Exact Additive-Energy Sumset Coverage Lower Bound)**:
    For every `M ≥ 1`, every weight `f : Fin M → F`, and every support indicator `S : Fin M → Bool`
    covering all represented shifts (`S t = false → R_f(t) = 0`), we have:
      1. `∑_t R_f(t) = (∑_x f(x))^2`,
      2. `(∑_x f(x))^4 ≤ |S| · E(f)`, where `E(f) = ∑_t R_f(t)^2` is the additive energy of `f`. -/
theorem goldbach_sumset_coverage_cauchy_schwarz {M : Nat} (hM : 1 ≤ M)
    (f : Fin M → F) (S : Fin M → Bool)
    (hsupp : ∀ t : Fin M, S t = false → repCount hM f t = zero) :
    let mass := finSum f
    let cardS := finSum (fun t : Fin M => if S t then one else zero)
    let addEnergy := finSum (fun t : Fin M => sq (repCount hM f t))
    finSum (repCount hM f) = sq mass ∧
    sq (sq mass) ≤' cardS *' addEnergy := by
  intro mass cardS addEnergy
  have hfirst : finSum (repCount hM f) = sq mass := by
    unfold repCount sq mass
    rw [finSum_comm]
    rw [← finSum_mul_right]
    apply finSum_congr; intro x
    rw [finSum_mul_left]
    apply congrArg (fun z => f x *' z)
    let φ : Fin M → Fin M := fun t => subMod hM t x
    let ψ : Fin M → Fin M := fun y => ⟨(x.val + y.val) % M, Nat.mod_lt _ (by omega)⟩
    have h1 : ∀ t, ψ (φ t) = t := by
      intro t; apply Fin.ext; simp only [φ, ψ, subMod]
      have hx := x.isLt; have ht := t.isLt
      by_cases hle : x.val ≤ t.val
      · have hm : (t.val + M - x.val) % M = t.val - x.val := by
          have : t.val + M - x.val = (t.val - x.val) + M := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hm]
        have : x.val + (t.val - x.val) = t.val := by omega
        rw [this, Nat.mod_eq_of_lt ht]
      · have hm : (t.val + M - x.val) % M = t.val + M - x.val := by
          rw [Nat.mod_eq_of_lt (by omega)]
        rw [hm]
        have : x.val + (t.val + M - x.val) = t.val + M := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
    have h2 : ∀ y, φ (ψ y) = y := by
      intro y; apply Fin.ext; simp only [φ, ψ, subMod]
      have hx := x.isLt; have hy := y.isLt
      by_cases hlt : x.val + y.val < M
      · rw [Nat.mod_eq_of_lt hlt]
        have : x.val + y.val + M - x.val = y.val + M := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
      · have hm : (x.val + y.val) % M = x.val + y.val - M := by
          have hsub := Nat.mod_eq_sub_mod (show M ≤ x.val + y.val by omega)
          rw [hsub, Nat.mod_eq_of_lt (by omega)]
        rw [hm]
        have : x.val + y.val - M + M - x.val = y.val := by omega
        rw [this, Nat.mod_eq_of_lt hy]
    exact finSum_bij φ ψ h1 h2 f
  refine ⟨hfirst, ?_⟩
  let a : Fin M → F := fun t => if S t then one else zero
  let b : Fin M → F := repCount hM f
  have hcs := cauchy_schwarz_fin a b
  have hab : finSum (fun t : Fin M => a t *' b t) = sq mass := by
    rw [← hfirst]
    apply finSum_congr; intro t
    cases hs : S t
    · simp only [a, b, hs, Bool.false_eq_true, ↓reduceIte, zero_mul]
      exact (hsupp t hs).symm
    · simp only [a, b, hs, ↓reduceIte, one_mul]
  have ha2 : finSum (fun t : Fin M => sq (a t)) = cardS := by
    apply finSum_congr; intro t
    cases hs : S t
    · simp only [a, hs, Bool.false_eq_true, ↓reduceIte]; unfold sq; exact mul_zero _
    · simp only [a, hs, ↓reduceIte]; unfold sq; exact one_mul _
  rw [hab, ha2] at hcs
  exact hcs

/-- **Theorem 3.5 (Exact Goldbach Exceptional-Set Variance Bound)**:
    For any target set `E0 : Fin M → Bool` (e.g. even integers), any representation count `rep`,
    any mean target `mu`, and any exceptional subset `isExc` (`isExc t → E0 t ∧ rep t = 0`),
      `|isExc| · mu^2 ≤ ∑_{t ∈ E0} (rep(t) - mu)^2`. -/
theorem goldbach_exceptional_set_variance_bound {M : Nat}
    (E0 isExc : Fin M → Bool) (rep : Fin M → F) (mu : F)
    (hexc : ∀ t : Fin M, isExc t = true → E0 t = true ∧ rep t = zero) :
    finSum (fun t : Fin M => if isExc t then one else zero) *' sq mu ≤'
      finSum (fun t : Fin M => if E0 t then sq (rep t -' mu) else zero) := by
  rw [← finSum_mul_right]
  apply finSum_le_finSum; intro t
  cases hi : isExc t
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul]
    cases E0 t
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact le_refl _
    · simp only [↓reduceIte]; exact sq_nonneg _
  · obtain ⟨hE, hrep0⟩ := hexc t hi
    simp only [hE, ↓reduceIte, one_mul, hrep0]
    unfold sub sq
    rw [zero_add, neg_mul, mul_neg, neg_neg]
    exact le_refl _

end SpectralBarriers

-- ============================================================================
-- Section 4: Structural Barrier I — Selberg–ATG Parity-Mirror Indistinguishability
-- ============================================================================

section ParityMirrorBarrier

variable {F : Type} [OrderedSqrtField F]

/-- Pure Bezout existence via standard Euclidean induction on `a`. -/
private theorem exists_int_bezout :
    ∀ n a b : Nat, a ≤ n → ∃ x y : Int, x * (a : Int) + y * (b : Int) = (Nat.gcd a b : Int) := by
  intro n
  induction n with
  | zero =>
    intro a b ha
    have ha0 : a = 0 := by omega
    subst ha0
    exact ⟨0, 1, by simp⟩
  | succ n ih =>
    intro a b ha
    by_cases ha0 : a = 0
    · subst ha0; exact ⟨0, 1, by simp⟩
    · have hlt : b % a ≤ n := by
        have := Nat.mod_lt b (by omega : 0 < a)
        omega
      rcases ih (b % a) a hlt with ⟨x, y, hxy⟩
      have hgcd : Nat.gcd a b = Nat.gcd (b % a) a := Nat.gcd_rec a b
      rw [hgcd]
      have hdiv : ((b % a : Nat) : Int) = (b : Int) - ((b / a : Nat) : Int) * (a : Int) := by
        have hnat : a * (b / a) + b % a = b := Nat.div_add_mod b a
        have hint : ((a * (b / a) + b % a : Nat) : Int) = (b : Int) := congrArg Nat.cast hnat
        rw [Int.natCast_add, Int.natCast_mul] at hint
        have hcomm : (a : Int) * ((b / a : Nat) : Int) = ((b / a : Nat) : Int) * (a : Int) := Int.mul_comm _ _
        omega
      refine ⟨y - x * ((b / a : Nat) : Int), x, ?_⟩
      rw [hdiv] at hxy
      calc (y - x * ((b / a : Nat) : Int)) * (a : Int) + x * (b : Int)
          = x * ((b : Int) - ((b / a : Nat) : Int) * (a : Int)) + y * (a : Int) := by
            rw [Int.sub_mul, Int.mul_sub, Int.mul_assoc]
            omega
        _ = (Nat.gcd (b % a) a : Int) := hxy

/-- Modular reduction lemma in `Int`: `(a % (p * t)) % p = a % p`. -/
private theorem int_emod_mul_right (a p t : Int) : (a % (p * t)) % p = a % p :=
  Int.emod_emod_of_dvd a ⟨t, rfl⟩

/-- Explicit Chinese Remainder inverse map for coprime `p, Q ≥ 1`. -/
private theorem exists_crt_bij {p Q : Nat} (hp : 1 ≤ p) (hQ : 1 ≤ Q) (hcop : Nat.gcd p Q = 1) :
    ∃ (φ : Fin p → Fin Q → Fin (p * Q)),
      (∀ r s, (φ r s).val % p = r.val ∧ (φ r s).val % Q = s.val) ∧
      (∀ k : Fin (p * Q), φ ⟨k.val % p, Nat.mod_lt _ (by omega)⟩
                            ⟨k.val % Q, Nat.mod_lt _ (by omega)⟩ = k) := by
  rcases exists_int_bezout p p Q (Nat.le_refl _) with ⟨x, y, hxy⟩
  rw [hcop] at hxy
  let m : Int := ((p * Q : Nat) : Int)
  have hm_pos : (0 : Int) < m := by
    have : 0 < p * Q := Nat.mul_pos (by omega) (by omega)
    omega
  let φ : Fin p → Fin Q → Fin (p * Q) := fun r s =>
    let raw : Int := ((s.val : Int) * x * (p : Int) + (r.val : Int) * y * (Q : Int)) % m
    ⟨raw.toNat, by
      have hnn : 0 ≤ raw := Int.emod_nonneg _ (by omega)
      have hlt : raw < m := Int.emod_lt_of_pos _ hm_pos
      omega⟩
  have hmod : ∀ r s, (φ r s).val % p = r.val ∧ (φ r s).val % Q = s.val := by
    intro r s
    let raw : Int := ((s.val : Int) * x * (p : Int) + (r.val : Int) * y * (Q : Int)) % m
    have hnn : 0 ≤ raw := Int.emod_nonneg _ (by omega)
    have hraw_cast : ((φ r s).val : Int) = raw := Int.toNat_of_nonneg hnn
    have hraw_mod : raw = ((s.val : Int) * x * (p : Int) + (r.val : Int) * y * (Q : Int)) % m := rfl
    have hm_eq1 : m = (p : Int) * (Q : Int) := Int.natCast_mul p Q
    have hm_eq2 : m = (Q : Int) * (p : Int) := by rw [hm_eq1, Int.mul_comm]
    constructor
    · have hrem : raw % (p : Int) = (r.val : Int) := by
        rw [hraw_mod, hm_eq1, int_emod_mul_right]
        have hyQ : y * (Q : Int) = 1 - x * (p : Int) := by omega
        have hrew : (s.val : Int) * x * (p : Int) + (r.val : Int) * y * (Q : Int) =
            (r.val : Int) + ((s.val : Int) - (r.val : Int)) * x * (p : Int) := by
          have : (r.val : Int) * y * (Q : Int) = (r.val : Int) * (y * (Q : Int)) := Int.mul_assoc _ _ _
          rw [this, hyQ, Int.mul_sub, Int.mul_one, Int.sub_mul, Int.sub_mul]
          have ha1 : (r.val : Int) * (x * (p : Int)) = (r.val : Int) * x * (p : Int) := (Int.mul_assoc _ _ _).symm
          rw [ha1]
          omega
        rw [hrew, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by have := r.isLt; omega)]
      have hcast : (((φ r s).val % p : Nat) : Int) = ((φ r s).val : Int) % (p : Int) := Int.natCast_emod _ _
      rw [hraw_cast, hrem] at hcast
      omega
    · have hrem : raw % (Q : Int) = (s.val : Int) := by
        rw [hraw_mod, hm_eq2, int_emod_mul_right]
        have hxp : x * (p : Int) = 1 - y * (Q : Int) := by omega
        have hrew : (s.val : Int) * x * (p : Int) + (r.val : Int) * y * (Q : Int) =
            (s.val : Int) + ((r.val : Int) - (s.val : Int)) * y * (Q : Int) := by
          have : (s.val : Int) * x * (p : Int) = (s.val : Int) * (x * (p : Int)) := Int.mul_assoc _ _ _
          rw [this, hxp, Int.mul_sub, Int.mul_one, Int.sub_mul, Int.sub_mul]
          have ha1 : (s.val : Int) * (y * (Q : Int)) = (s.val : Int) * y * (Q : Int) := (Int.mul_assoc _ _ _).symm
          rw [ha1]
          omega
        rw [hrew, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by have := s.isLt; omega)]
      have hcast : (((φ r s).val % Q : Nat) : Int) = ((φ r s).val : Int) % (Q : Int) := Int.natCast_emod _ _
      rw [hraw_cast, hrem] at hcast
      omega
  refine ⟨φ, hmod, ?_⟩
  intro k
  apply Fin.ext
  let a := (φ ⟨k.val % p, Nat.mod_lt _ (by omega)⟩ ⟨k.val % Q, Nat.mod_lt _ (by omega)⟩).val
  have ha_lt : a < p * Q := (φ _ _).isLt
  have hk_lt : k.val < p * Q := k.isLt
  have hmp : a % p = k.val % p := (hmod _ _).1
  have hmQ : a % Q = k.val % Q := (hmod _ _).2
  have hdvd_diff : ∀ u v : Nat, u ≤ v → u % p = v % p → u % Q = v % Q → p * Q ∣ (v - u) := by
    intro u v huv hup huQ
    have hdp : p ∣ (v - u) := by
      have : (v - u) % p = 0 := by
        have hv : v = (v - u) + u := by omega
        have h1 : ((v - u) + u) % p = u % p := by rw [← hv]; exact hup.symm
        have h2 : ((v - u) % p + u % p) % p = u % p := by rw [← Nat.add_mod, h1]
        have hlt1 : (v - u) % p < p := Nat.mod_lt _ (by omega)
        have hlt2 : u % p < p := Nat.mod_lt _ (by omega)
        by_cases hsum : (v - u) % p + u % p < p
        · rw [Nat.mod_eq_of_lt hsum] at h2; omega
        · have hsub := Nat.mod_eq_sub_mod (show p ≤ (v - u) % p + u % p by omega)
          rw [hsub, Nat.mod_eq_of_lt (by omega)] at h2; omega
      exact Nat.dvd_of_mod_eq_zero this
    have hdQ : Q ∣ (v - u) := by
      have : (v - u) % Q = 0 := by
        have hv : v = (v - u) + u := by omega
        have h1 : ((v - u) + u) % Q = u % Q := by rw [← hv]; exact huQ.symm
        have h2 : ((v - u) % Q + u % Q) % Q = u % Q := by rw [← Nat.add_mod, h1]
        have hlt1 : (v - u) % Q < Q := Nat.mod_lt _ (by omega)
        have hlt2 : u % Q < Q := Nat.mod_lt _ (by omega)
        by_cases hsum : (v - u) % Q + u % Q < Q
        · rw [Nat.mod_eq_of_lt hsum] at h2; omega
        · have hsub := Nat.mod_eq_sub_mod (show Q ≤ (v - u) % Q + u % Q by omega)
          rw [hsub, Nat.mod_eq_of_lt (by omega)] at h2; omega
      exact Nat.dvd_of_mod_eq_zero this
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hdp hdQ
  by_cases hle : a ≤ k.val
  · have hd := hdvd_diff a k.val hle hmp hmQ
    rcases hd with ⟨t, ht⟩
    have ht0 : t = 0 := Classical.byContradiction fun ht0 => by
      have hmul : p * Q * 1 ≤ p * Q * t := Nat.mul_le_mul_left (p * Q) (by omega)
      rw [Nat.mul_one] at hmul
      omega
    rw [ht0, Nat.mul_zero] at ht
    omega
  · have hd := hdvd_diff k.val a (by omega) hmp.symm hmQ.symm
    rcases hd with ⟨t, ht⟩
    have ht0 : t = 0 := Classical.byContradiction fun ht0 => by
      have hmul : p * Q * 1 ≤ p * Q * t := Nat.mul_le_mul_left (p * Q) (by omega)
      rw [Nat.mul_one] at hmul
      omega
    rw [ht0, Nat.mul_zero] at ht
    omega

/-- Explicit antipodal parity-mirror sign `χ : ℤ/pℤ → {0, ±1}` for any odd `p ≥ 7`,
    with `χ(0) = 0`, `χ(-r) = -χ(r)`, `χ(r) ∈ {±1}` for `r ≠ 0`, and
    `χ(1) = χ(2) = χ(p - 3) = +1` (witnessing ternary sum `1 + 2 + (p - 3) ≡ 0 (mod p)`). -/
def mirrorSign (p r : Nat) : F :=
  let r' := r % p
  if r' = 0 then zero
  else if r' = 1 ∨ r' = 2 ∨ r' = p - 3 then one
  else if r' = p - 1 ∨ r' = p - 2 ∨ r' = 3 then neg one
  else if 2 * r' < p then one else neg one

private theorem mirrorSign_mod (p r : Nat) :
    mirrorSign (F := F) p (r % p) = mirrorSign p r := by
  unfold mirrorSign; rw [Nat.mod_mod]

private theorem mirrorSign_neg {p r : Nat} (hp7 : 7 ≤ p) (hpodd : p % 2 = 1) (hr0 : r % p ≠ 0) :
    mirrorSign (F := F) p (p - r % p) = neg (mirrorSign p r) := by
  have hlt : r % p < p := Nat.mod_lt _ (by omega)
  have hneg_lt : p - r % p < p := by omega
  unfold mirrorSign
  rw [Nat.mod_eq_of_lt hneg_lt]
  have hnr0 : p - r % p ≠ 0 := by omega
  rw [if_neg hr0, if_neg hnr0]
  by_cases h1 : r % p = 1 ∨ r % p = 2 ∨ r % p = p - 3
  · have h2 : ¬ (p - r % p = 1 ∨ p - r % p = 2 ∨ p - r % p = p - 3) := by omega
    have h3 : p - r % p = p - 1 ∨ p - r % p = p - 2 ∨ p - r % p = 3 := by omega
    rw [if_pos h1, if_neg h2, if_pos h3]
  · by_cases h2 : r % p = p - 1 ∨ r % p = p - 2 ∨ r % p = 3
    · have h3 : p - r % p = 1 ∨ p - r % p = 2 ∨ p - r % p = p - 3 := by omega
      rw [if_neg h1, if_pos h2, if_pos h3, neg_neg]
    · have h3 : ¬ (p - r % p = 1 ∨ p - r % p = 2 ∨ p - r % p = p - 3) := by omega
      have h4 : ¬ (p - r % p = p - 1 ∨ p - r % p = p - 2 ∨ p - r % p = 3) := by omega
      rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
      by_cases hhalf : 2 * (r % p) < p
      · have hnhalf : ¬ (2 * (p - r % p) < p) := by omega
        rw [if_pos hhalf, if_neg hnhalf]
      · have hnhalf : 2 * (p - r % p) < p := by omega
        rw [if_neg hhalf, if_pos hnhalf, neg_neg]

private theorem mirrorSign_pm1 {p r : Nat} (hr0 : r % p ≠ 0) :
    mirrorSign (F := F) p r = one ∨ mirrorSign (F := F) p r = neg one := by
  unfold mirrorSign
  rw [if_neg hr0]
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr rfl
    · split
      · exact Or.inl rfl
      · exact Or.inr rfl

private theorem mirrorSign_sum_zero {p : Nat} (hp7 : 7 ≤ p) (hpodd : p % 2 = 1) :
    finSum (fun r : Fin p => mirrorSign (F := F) p r.val) = zero := by
  have hp1 : 1 ≤ p := by omega
  have hbij := finSum_bij (negMod hp1) (negMod hp1) (negMod_involutive hp1) (negMod_involutive hp1)
    (fun r : Fin p => mirrorSign (F := F) p r.val)
  have hneg : finSum (fun r : Fin p => mirrorSign (F := F) p (negMod hp1 r).val) =
      finSum (fun r : Fin p => neg (mirrorSign (F := F) p r.val)) := by
    apply finSum_congr; intro r
    simp only [negMod]
    by_cases hr0 : r.val = 0
    · rw [hr0]; simp only [Nat.sub_zero, Nat.mod_self]; unfold mirrorSign
      rw [Nat.zero_mod, if_pos rfl, neg_zero_eq]
    · have hrlt : r.val < p := r.isLt
      have hrp : r.val % p = r.val := Nat.mod_eq_of_lt hrlt
      have hneg_lt : p - r.val < p := by omega
      rw [Nat.mod_eq_of_lt hneg_lt]
      have h := mirrorSign_neg (F := F) hp7 hpodd (by rw [hrp]; exact hr0)
      rw [hrp] at h
      exact h
  let S := finSum (fun r : Fin p => mirrorSign (F := F) p r.val)
  have h2S : ofNat (F := F) 2 *' S = zero := by
    rw [two_mul_eq]
    have hSneg : S +' finSum (fun r : Fin p => neg (mirrorSign (F := F) p r.val)) = zero := by
      rw [← finSum_add]
      have hz : finSum (fun r : Fin p => mirrorSign (F := F) p r.val +' neg (mirrorSign (F := F) p r.val)) =
          finSum (fun _ : Fin p => (zero : F)) := by
        apply finSum_congr; intro r; exact add_neg _
      rw [hz, finSum_zero]
    calc S +' S = S +' finSum (fun r : Fin p => mirrorSign (F := F) p (negMod hp1 r).val) := by rw [hbij]
      _ = S +' finSum (fun r : Fin p => neg (mirrorSign (F := F) p r.val)) := by rw [hneg]
      _ = zero := hSneg
  exact eq_cancel_mul_pos two_ne_zero (by rw [mul_zero]; exact h2S)

/-- The Selberg–ATG parity-mirrored mock-prime weight `w̃(x) = 1_{p ∤ x} · (1 + χ(x mod p)) · w(x)`. -/
def mockWeight (p : Nat) (w : Nat → F) (x : Nat) : F :=
  if x % p = 0 then zero else (one +' mirrorSign p (x % p)) *' w x

/-- **Theorem 4.1 (Structural Barrier I-a: Exact Zero Binary Goldbach for Parity-Mirrored Weights)**:
    For every `Q ≥ 1`, every odd `p ≥ 7`, every `k ≥ 1`, `M = 2 k p Q`, and every nonnegative
    weight `w : Nat → F`, the parity-mirrored weight `w̃ = mockWeight p w` is everywhere
    nonnegative yet has **identically ZERO** binary Goldbach representations `R_{w̃}(M) = 0`. -/
theorem selberg_parity_mirror_zero_binary_goldbach {Q p k : Nat}
    (hQ : 1 ≤ Q) (hp7 : 7 ≤ p) (hpodd : p % 2 = 1) (hk : 1 ≤ k)
    (w : Nat → F) (hw : ∀ x, zero ≤' w x) :
    let M := 2 * k * p * Q
    have hM : 1 ≤ M := by
      have h1 := Nat.mul_pos (show 0 < 2 * k by omega) (show 0 < p by omega)
      have h2 := Nat.mul_pos h1 (show 0 < Q by omega); omega
    (∀ x : Fin M, zero ≤' mockWeight p w x.val) ∧
    goldbachCount hM (fun x : Fin M => mockWeight p w x.val) = zero := by
  intro M hM
  constructor
  · intro x
    unfold mockWeight
    by_cases h0 : x.val % p = 0
    · rw [if_pos h0]; exact le_refl _
    · rw [if_neg h0]
      apply mul_nn _ (hw x.val)
      have hpm := mirrorSign_pm1 (F := F) (p := p) (r := x.val % p) (by rw [Nat.mod_mod]; exact h0)
      rcases hpm with h1 | h2
      · rw [h1, ← two_mul_eq, mul_one]; exact le_of_lt zero_lt_two
      · rw [h2, add_neg]; exact le_refl _
  · unfold goldbachCount
    have hz : finSum (fun x : Fin M => mockWeight p w x.val *' mockWeight p w (negMod hM x).val) =
        finSum (fun _ : Fin M => (zero : F)) := by
      apply finSum_congr; intro x
      unfold mockWeight
      by_cases h0 : x.val % p = 0
      · rw [if_pos h0, zero_mul]
      · rw [if_neg h0]
        have hxlt : x.val < M := x.isLt
        have hx0 : x.val ≠ 0 := fun hx0 => by rw [hx0] at h0; simp at h0
        have hneg_val : (negMod hM x).val = M - x.val := by
          simp only [negMod]; exact Nat.mod_eq_of_lt (by omega)
        rw [hneg_val]
        have hpM : p ∣ M := ⟨2 * k * Q, by simp only [M]; ac_rfl⟩
        have hmod_neg : (M - x.val) % p = p - x.val % p := by
          rcases hpM with ⟨t, ht⟩
          have hdiv : x.val = p * (x.val / p) + x.val % p := (Nat.div_add_mod x.val p).symm
          have htgt : x.val / p + 1 ≤ t := by
            have := Nat.mod_lt x.val (by omega : 0 < p)
            have : p * (x.val / p) < p * t := by omega
            have := Nat.lt_of_mul_lt_mul_left this
            omega
          have hsub : M - x.val = p * (t - x.val / p - 1) + (p - x.val % p) := by
            have h1 : p * (t - x.val / p - 1) + p * (x.val / p) + p = p * t := by
              rw [← Nat.mul_add, ← Nat.mul_add_one]
              congr 1; omega
            have := Nat.mod_lt x.val (by omega : 0 < p)
            omega
          rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by
            have := Nat.mod_lt x.val (by omega : 0 < p); omega)]
        have hneg0 : (M - x.val) % p ≠ 0 := by
          rw [hmod_neg]; have := Nat.mod_lt x.val (by omega : 0 < p); omega
        rw [if_neg hneg0, hmod_neg]
        have hflip := mirrorSign_neg (F := F) hp7 hpodd h0
        rw [mirrorSign_mod, hflip]
        have hprod0 : (one +' mirrorSign (F := F) p x.val) *' (one +' neg (mirrorSign p x.val)) = zero := by
          rcases mirrorSign_pm1 (F := F) h0 with hs | hs
          · rw [hs, add_neg, mul_zero]
          · rw [hs, add_neg, zero_mul]
        calc (one +' mirrorSign p x.val) *' w x.val *' ((one +' neg (mirrorSign p x.val)) *' w (M - x.val))
            = ((one +' mirrorSign p x.val) *' (one +' neg (mirrorSign p x.val))) *' (w x.val *' w (M - x.val)) := by ac_rfl
          _ = zero := by rw [hprod0, zero_mul]
    rw [hz, finSum_zero]

/-- **Theorem 4.2 (Structural Barrier I-b: Exact Congruence Indistinguishability for ALL Moduli `d ∣ Q`)**:
    For every `Q ≥ 1`, every odd `p ≥ 7` coprime to `Q`, every `k ≥ 1`, `M = 2 k p Q`,
    every `Q`-periodic weight `w`, every divisor `d ∣ Q` (`1 ≤ d`), and every residue `a`,
    the parity-mirrored mock weight `w̃` has the **EXACT SAME** congruence-class totals
    modulo `d` as `w` (up to the global `p`-sieve density factor `(p - 1)/p`):
      `p · ∑_{x ≡ a (mod d)} w̃(x) = (p - 1) · ∑_{x ≡ a (mod d)} w(x)`. -/
theorem selberg_parity_mirror_congruence_indistinguishable {Q p k : Nat}
    (hQ : 1 ≤ Q) (hp7 : 7 ≤ p) (hpodd : p % 2 = 1) (hcop : Nat.gcd p Q = 1) (_hk : 1 ≤ k)
    (w : Nat → F) (hw_per : ∀ x, w (x % Q) = w x)
    (d : Nat) (_hd1 : 1 ≤ d) (hdQ : d ∣ Q) (a : Nat) :
    let M := 2 * k * p * Q
    ofNat (F := F) p *' finSum (fun x : Fin M => if x.val % d = a % d then mockWeight p w x.val else zero) =
    ofNat (F := F) (p - 1) *' finSum (fun x : Fin M => if x.val % d = a % d then w x.val else zero) := by
  intro M
  have hp1 : 1 ≤ p := by omega
  have hpQ_pos : 1 ≤ p * Q := by
    have := Nat.mul_pos (show 0 < p by omega) (show 0 < Q by omega); omega
  rcases exists_crt_bij hp1 hQ hcop with ⟨φ_crt, hcrt_mod, hcrt_inv⟩
  have hM_eq : (2 * k) * (p * Q) = M := by simp only [M]; ac_rfl
  let φ_blk : Fin (2 * k) → Fin (p * Q) → Fin M := fun b y =>
    ⟨b.val * (p * Q) + y.val, by
      have hb := b.isLt; have hy := y.isLt
      have h1 : b.val * (p * Q) + (p * Q) ≤ (2 * k) * (p * Q) := by
        rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right (p * Q) (by omega)
      omega⟩
  let ψ_b : Fin M → Fin (2 * k) := fun x =>
    ⟨x.val / (p * Q), (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [hM_eq]; exact x.isLt)⟩
  let ψ_y : Fin M → Fin (p * Q) := fun x =>
    ⟨x.val % (p * Q), Nat.mod_lt _ (by omega)⟩
  have hblk1 : ∀ b y, ψ_b (φ_blk b y) = b ∧ ψ_y (φ_blk b y) = y := by
    intro b y
    have hy := y.isLt
    constructor
    · apply Fin.ext; simp only [ψ_b, φ_blk]
      have hcomm : b.val * (p * Q) = (p * Q) * b.val := Nat.mul_comm _ _
      rw [hcomm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hy, Nat.add_zero]
    · apply Fin.ext; simp only [ψ_y, φ_blk]
      rw [Nat.mul_comm b.val (p * Q), Nat.mul_add_mod, Nat.mod_eq_of_lt hy]
  have hblk2 : ∀ x : Fin M, φ_blk (ψ_b x) (ψ_y x) = x := by
    intro x; apply Fin.ext; simp only [φ_blk, ψ_b, ψ_y]
    rw [Nat.mul_comm, Nat.div_add_mod]
  have hmod_p_blk : ∀ b y, (φ_blk b y).val % p = y.val % p := by
    intro b y; simp only [φ_blk]
    have : b.val * (p * Q) + y.val = p * (b.val * Q) + y.val := by ac_rfl
    rw [this, Nat.mul_add_mod]
  have hmod_Q_blk : ∀ b y, (φ_blk b y).val % Q = y.val % Q := by
    intro b y; simp only [φ_blk]
    have : b.val * (p * Q) + y.val = Q * (b.val * p) + y.val := by ac_rfl
    rw [this, Nat.mul_add_mod]
  have hmod_d_Q : ∀ z, (z % Q) % d = z % d := by
    intro z; rcases hdQ with ⟨t, ht⟩; rw [ht, Nat.mod_mul_right_mod]
  have hmod_d_blk : ∀ b y, (φ_blk b y).val % d = y.val % d := by
    intro b y; rw [← hmod_d_Q, hmod_Q_blk, hmod_d_Q]
  have hw_blk : ∀ b y, w (φ_blk b y).val = w y.val := by
    intro b y; rw [← hw_per (φ_blk b y).val, hmod_Q_blk, hw_per]
  have hmw_blk : ∀ b y, mockWeight p w (φ_blk b y).val = mockWeight p w y.val := by
    intro b y; unfold mockWeight; rw [hmod_p_blk, hw_blk]
  let S_Q : F := finSum (fun s : Fin Q => if s.val % d = a % d then w s.val else zero)
  have hsum_chi_block : finSum (fun r : Fin p =>
      if r.val = 0 then zero else one +' mirrorSign (F := F) p r.val) = ofNat (p - 1) := by
    have hsplit : finSum (fun r : Fin p =>
        if r.val = 0 then zero else one +' mirrorSign (F := F) p r.val) =
        finSum (fun r : Fin p => if r.val = 0 then zero else (one : F)) +'
        finSum (fun r : Fin p => if r.val = 0 then zero else mirrorSign (F := F) p r.val) := by
      rw [← finSum_add]
      apply finSum_congr; intro r
      by_cases h0 : r.val = 0 <;> simp only [h0, ↓reduceIte, add_zero]
    have hones : finSum (fun r : Fin p => if r.val = 0 then zero else (one : F)) = ofNat (p - 1) := by
      have htot : finSum (fun r : Fin p => if r.val = 0 then (one : F) else zero) +'
          finSum (fun r : Fin p => if r.val = 0 then zero else (one : F)) = ofNat p := by
        rw [← finSum_add]
        have h1 : finSum (fun r : Fin p =>
            (if r.val = 0 then (one : F) else zero) +' (if r.val = 0 then zero else one)) =
            finSum (fun _ : Fin p => (one : F)) := by
          apply finSum_congr; intro r
          by_cases h0 : r.val = 0 <;> simp only [h0, ↓reduceIte, add_zero, zero_add]
        rw [h1, finSum_const, mul_one]
      have hsingle : finSum (fun r : Fin p => if r.val = 0 then (one : F) else zero) = one := by
        have heq : finSum (fun r : Fin p => if r.val = 0 then (one : F) else zero) =
            finSum (fun r : Fin p => if r = ⟨0, by omega⟩ then (one : F) else zero) := by
          apply finSum_congr; intro r
          have hiff : r.val = 0 ↔ r = ⟨0, by omega⟩ := ⟨fun h => Fin.ext h, fun h => by rw [h]⟩
          by_cases h0 : r.val = 0
          · have h0' := hiff.mp h0; rw [if_pos h0, if_pos h0']
          · have h0' : r ≠ ⟨0, by omega⟩ := fun h => h0 (hiff.mpr h)
            rw [if_neg h0, if_neg h0']
        rw [heq]; exact finSum_ite_eq ⟨0, by omega⟩ (fun _ => one)
      rw [hsingle] at htot
      have hp_eq : ofNat (F := F) p = one +' ofNat (p - 1) := by
        have hnat : p = 1 + (p - 1) := by omega
        calc ofNat (F := F) p = ofNat (1 + (p - 1)) := by rw [← hnat]
          _ = ofNat 1 +' ofNat (p - 1) := ofNat_add 1 (p - 1)
          _ = one +' ofNat (p - 1) := by rw [ofNat_one_eq]
      rw [hp_eq] at htot
      have hsub := congrArg (fun z => neg one +' z) htot
      rw [← add_assoc, ← add_assoc, neg_add_self, zero_add, zero_add] at hsub
      exact hsub
    have hmir : finSum (fun r : Fin p => if r.val = 0 then zero else mirrorSign (F := F) p r.val) = zero := by
      have heq : finSum (fun r : Fin p => if r.val = 0 then zero else mirrorSign (F := F) p r.val) =
          finSum (fun r : Fin p => mirrorSign (F := F) p r.val) := by
        apply finSum_congr; intro r
        by_cases h0 : r.val = 0
        · rw [if_pos h0, h0]; unfold mirrorSign; rw [Nat.zero_mod, if_pos rfl]
        · rw [if_neg h0]
      rw [heq]; exact mirrorSign_sum_zero hp7 hpodd
    rw [hsplit, hones, hmir, add_zero]
  have hblock_mock : finSum (fun y : Fin (p * Q) => if y.val % d = a % d then mockWeight p w y.val else zero) =
      ofNat (p - 1) *' S_Q := by
    rw [finSum_prod_bij φ_crt
      (fun y => ⟨y.val % p, Nat.mod_lt _ (by omega)⟩)
      (fun y => ⟨y.val % Q, Nat.mod_lt _ (by omega)⟩)
      (fun r s => ⟨Fin.ext (hcrt_mod r s).1, Fin.ext (hcrt_mod r s).2⟩)
      hcrt_inv]
    have hinner : ∀ r : Fin p,
        finSum (fun s : Fin Q => if (φ_crt r s).val % d = a % d then mockWeight p w (φ_crt r s).val else zero) =
        (if r.val = 0 then zero else one +' mirrorSign (F := F) p r.val) *' S_Q := by
      intro r
      rw [← finSum_mul_left]
      apply finSum_congr; intro s
      have hdp : (φ_crt r s).val % p = r.val := (hcrt_mod r s).1
      have hdQ' : (φ_crt r s).val % Q = s.val := (hcrt_mod r s).2
      have hdd : (φ_crt r s).val % d = s.val % d := by
        rw [← hmod_d_Q (φ_crt r s).val, hdQ', ← hmod_d_Q s.val, Nat.mod_eq_of_lt s.isLt]
      have hws : w (φ_crt r s).val = w s.val := by
        rw [← hw_per (φ_crt r s).val, hdQ', ← hw_per s.val, Nat.mod_eq_of_lt s.isLt]
      rw [hdd]
      unfold mockWeight
      rw [hdp, hws]
      by_cases hda : s.val % d = a % d
      · rw [if_pos hda, if_pos hda]
        by_cases hr0 : r.val = 0
        · rw [if_pos hr0, if_pos hr0, zero_mul]
        · rw [if_neg hr0, if_neg hr0]
      · rw [if_neg hda, if_neg hda, mul_zero]
    rw [finSum_congr hinner, finSum_mul_right, hsum_chi_block]
  have hblock_orig : finSum (fun y : Fin (p * Q) => if y.val % d = a % d then w y.val else zero) =
      ofNat p *' S_Q := by
    rw [finSum_prod_bij φ_crt
      (fun y => ⟨y.val % p, Nat.mod_lt _ (by omega)⟩)
      (fun y => ⟨y.val % Q, Nat.mod_lt _ (by omega)⟩)
      (fun r s => ⟨Fin.ext (hcrt_mod r s).1, Fin.ext (hcrt_mod r s).2⟩)
      hcrt_inv]
    have hinner : ∀ r : Fin p,
        finSum (fun s : Fin Q => if (φ_crt r s).val % d = a % d then w (φ_crt r s).val else zero) = S_Q := by
      intro r
      apply finSum_congr; intro s
      have hdQ' : (φ_crt r s).val % Q = s.val := (hcrt_mod r s).2
      have hdd : (φ_crt r s).val % d = s.val % d := by
        rw [← hmod_d_Q (φ_crt r s).val, hdQ', ← hmod_d_Q s.val, Nat.mod_eq_of_lt s.isLt]
      have hws : w (φ_crt r s).val = w s.val := by
        rw [← hw_per (φ_crt r s).val, hdQ', ← hw_per s.val, Nat.mod_eq_of_lt s.isLt]
      rw [hdd, hws]
    rw [finSum_congr hinner, finSum_const]
  have hfull_mock : finSum (fun x : Fin M => if x.val % d = a % d then mockWeight p w x.val else zero) =
      ofNat (2 * k) *' (ofNat (p - 1) *' S_Q) := by
    rw [finSum_prod_bij φ_blk ψ_b ψ_y hblk1 hblk2]
    have hconst : ∀ b : Fin (2 * k),
        finSum (fun y : Fin (p * Q) => if (φ_blk b y).val % d = a % d then mockWeight p w (φ_blk b y).val else zero) =
        ofNat (p - 1) *' S_Q := by
      intro b
      rw [← hblock_mock]
      apply finSum_congr; intro y
      rw [hmod_d_blk, hmw_blk]
    rw [finSum_congr hconst, finSum_const]
  have hfull_orig : finSum (fun x : Fin M => if x.val % d = a % d then w x.val else zero) =
      ofNat (2 * k) *' (ofNat p *' S_Q) := by
    rw [finSum_prod_bij φ_blk ψ_b ψ_y hblk1 hblk2]
    have hconst : ∀ b : Fin (2 * k),
        finSum (fun y : Fin (p * Q) => if (φ_blk b y).val % d = a % d then w (φ_blk b y).val else zero) =
        ofNat p *' S_Q := by
      intro b
      rw [← hblock_orig]
      apply finSum_congr; intro y
      rw [hmod_d_blk, hw_blk]
    rw [finSum_congr hconst, finSum_const]
  rw [hfull_mock, hfull_orig]
  ac_rfl

/-- The exact Eratosthenes `Q`-sifted indicator weight `1_{gcd(x, Q) = 1}`. -/
def siftedWeight (Q x : Nat) : F :=
  if Nat.gcd x Q = 1 then one else zero

/-- **Theorem 4.3 (Structural Barrier I-c: Strict Ternary Goldbach Positivity for the Exact Same Mock Weight)**:
    For every odd `Q ≥ 1` (e.g. any odd primorial `3·5·7···q_max`), every odd `p ≥ 7` coprime to `Q`,
    and every `k ≥ 1`, let `M = 2 k p Q` and `w̃ = mockWeight p (siftedWeight Q)`.
    While Theorem 4.1 proves `R_{w̃}^{(2)}(M) = 0` identically and Theorem 4.2 proves exact congruence
    indistinguishability modulo every `d ∣ Q`, the ternary Goldbach sum `R_{w̃}^{(3)}(M)` is
    **strictly positive** (`∃ x, y, z < M` with `x + y + z = M` and `w̃(x) w̃(y) w̃(z) > 0`,
    and total ternary sum `≥ 8 > 0`). -/
theorem selberg_parity_mirror_ternary_positive {Q p k : Nat}
    (hQ : 1 ≤ Q) (hQodd : Q % 2 = 1) (hp7 : 7 ≤ p) (hpodd : p % 2 = 1)
    (hcop : Nat.gcd p Q = 1) (hk : 1 ≤ k) :
    let M := 2 * k * p * Q
    have hM : 1 ≤ M := by
      have h1 := Nat.mul_pos (show 0 < 2 * k by omega) (show 0 < p by omega)
      have h2 := Nat.mul_pos h1 (show 0 < Q by omega); omega
    let wt : Fin M → F := fun x => mockWeight p (siftedWeight Q) x.val
    (∃ x y z : Fin M, x.val + y.val + z.val = M ∧ zero <' wt x *' wt y *' wt z) ∧
    (zero <' finSum (fun x : Fin M => finSum (fun y : Fin M =>
      wt x *' wt y *' wt (subMod hM (negMod hM x) y)))) := by
  intro M hM wt
  have hp1 : 1 ≤ p := by omega
  rcases exists_crt_bij hp1 hQ hcop with ⟨φ_crt, hcrt_mod, _⟩
  have hpQ_le : 2 * (p * Q) ≤ M := by
    have : 2 * k * p * Q = (2 * (p * Q)) * k := by ac_rfl
    calc 2 * (p * Q) = (2 * (p * Q)) * 1 := (Nat.mul_one _).symm
      _ ≤ (2 * (p * Q)) * k := Nat.mul_le_mul_left _ hk
      _ = M := this.symm
  let r1 : Fin p := ⟨1, by omega⟩
  let r2 : Fin p := ⟨2, by omega⟩
  let s1 : Fin Q := ⟨1 % Q, Nat.mod_lt _ (by omega)⟩
  let x0 : Fin (p * Q) := φ_crt r1 s1
  let y0 : Fin (p * Q) := φ_crt r2 s1
  have hx0_lt : x0.val < p * Q := x0.isLt
  have hy0_lt : y0.val < p * Q := y0.isLt
  have hx0_mod : x0.val % p = 1 := (hcrt_mod r1 s1).1
  have hy0_mod : y0.val % p = 2 := (hcrt_mod r2 s1).1
  have hx0_pos : 1 ≤ x0.val := by
    have : x0.val ≠ 0 := fun h => by rw [h] at hx0_mod; simp at hx0_mod
    omega
  have hy0_pos : 1 ≤ y0.val := by
    have : y0.val ≠ 0 := fun h => by rw [h] at hy0_mod; simp at hy0_mod
    omega
  let x : Fin M := ⟨x0.val, by omega⟩
  let y : Fin M := ⟨y0.val, by omega⟩
  let z : Fin M := ⟨M - x0.val - y0.val, by omega⟩
  have hsum : x.val + y.val + z.val = M := by simp only [x, y, z]; omega
  have hgcd_mod : ∀ n : Nat, Nat.gcd n Q = Nat.gcd (n % Q) Q := by
    intro n; rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
  have hsift_x : siftedWeight (F := F) Q x.val = one := by
    unfold siftedWeight
    have h1 : Nat.gcd x.val Q = 1 := by
      rw [hgcd_mod]; simp only [x, x0]; rw [(hcrt_mod r1 s1).2]
      simp only [s1]; rw [← hgcd_mod]; exact Nat.gcd_one_left Q
    rw [if_pos h1]
  have hsift_y : siftedWeight (F := F) Q y.val = one := by
    unfold siftedWeight
    have h1 : Nat.gcd y.val Q = 1 := by
      rw [hgcd_mod]; simp only [y, y0]; rw [(hcrt_mod r2 s1).2]
      simp only [s1]; rw [← hgcd_mod]; exact Nat.gcd_one_left Q
    rw [if_pos h1]
  have hzx_mod_Q : z.val % Q = (Q - 2 % Q) % Q := by
    have hQM : Q ∣ M := ⟨2 * k * p, by simp only [M]; ac_rfl⟩
    have hxQ : x.val % Q = 1 % Q := (hcrt_mod r1 s1).2
    have hyQ : y.val % Q = 1 % Q := (hcrt_mod r2 s1).2
    by_cases hQ1 : Q = 1
    · subst hQ1; simp [Nat.mod_one]
    · have hQ3 : 3 ≤ Q := by omega
      have hxQ1 : x.val % Q = 1 := by rw [hxQ, Nat.mod_eq_of_lt (by omega)]
      have hyQ1 : y.val % Q = 1 := by rw [hyQ, Nat.mod_eq_of_lt (by omega)]
      have h2Q : (Q - 2 % Q) % Q = Q - 2 := by
        rw [Nat.mod_eq_of_lt (by omega : 2 < Q), Nat.mod_eq_of_lt (by omega : Q - 2 < Q)]
      rw [h2Q]
      have hMmod : M % Q = 0 := Nat.mod_eq_zero_of_dvd hQM
      have hxyz : (x.val + y.val + z.val) % Q = 0 := by rw [hsum, hMmod]
      have hmod_step : ((x.val % Q + y.val % Q) % Q + z.val % Q) % Q = 0 := by
        rw [← Nat.add_mod x.val y.val Q, ← Nat.add_mod (x.val + y.val) z.val Q]; exact hxyz
      rw [hxQ1, hyQ1, Nat.mod_eq_of_lt (by omega : 1 + 1 < Q)] at hmod_step
      have hzlt : z.val % Q < Q := Nat.mod_lt _ (by omega)
      by_cases hsum2 : 2 + z.val % Q < Q
      · rw [Nat.mod_eq_of_lt hsum2] at hmod_step; omega
      · have hsub := Nat.mod_eq_sub_mod (show Q ≤ 2 + z.val % Q by omega)
        rw [hsub, Nat.mod_eq_of_lt (by omega)] at hmod_step; omega
  have hsift_z : siftedWeight (F := F) Q z.val = one := by
    unfold siftedWeight
    have h1 : Nat.gcd z.val Q = 1 := by
      by_cases hQ1 : Q = 1
      · subst hQ1; simp
      · have hQ3 : 3 ≤ Q := by omega
        rw [hgcd_mod, hzx_mod_Q]
        have h2Q : (Q - 2 % Q) % Q = Q - 2 := by
          rw [Nat.mod_eq_of_lt (by omega : 2 < Q), Nat.mod_eq_of_lt (by omega : Q - 2 < Q)]
        rw [h2Q]
        have hsub : Nat.gcd (Q - 2) Q = Nat.gcd (Q - 2) 2 := by
          have hQeq : Q = (Q - 2) + 2 := by omega
          calc Nat.gcd (Q - 2) Q = Nat.gcd (Q - 2) ((Q - 2) + 2) := by rw [← hQeq]
            _ = Nat.gcd (Q - 2) (2 + (Q - 2)) := by rw [Nat.add_comm]
            _ = Nat.gcd (Q - 2) 2 := Nat.gcd_add_self_right (Q - 2) 2
        rw [hsub, Nat.gcd_comm, Nat.gcd_rec]
        have hmod2 : (Q - 2) % 2 = 1 := by omega
        rw [hmod2]; exact Nat.gcd_one_left 2
    rw [if_pos h1]
  have hwt_x : wt x = ofNat 2 := by
    simp only [wt]; unfold mockWeight
    rw [hx0_mod, hsift_x, if_neg (by omega), mul_one]
    unfold mirrorSign
    rw [Nat.mod_eq_of_lt (by omega : 1 < p), if_neg (by omega), if_pos (Or.inl rfl)]
    rw [← two_mul_eq, mul_one]
  have hwt_y : wt y = ofNat 2 := by
    simp only [wt]; unfold mockWeight
    rw [hy0_mod, hsift_y, if_neg (by omega), mul_one]
    unfold mirrorSign
    rw [Nat.mod_eq_of_lt (by omega : 2 < p), if_neg (by omega), if_pos (Or.inr (Or.inl rfl))]
    rw [← two_mul_eq, mul_one]
  have hzp : z.val % p = p - 3 := by
    have hpM : p ∣ M := ⟨2 * k * Q, by simp only [M]; ac_rfl⟩
    have hMmod : M % p = 0 := Nat.mod_eq_zero_of_dvd hpM
    have hxyz : (x.val + y.val + z.val) % p = 0 := by rw [hsum, hMmod]
    have hmod_step : ((x.val % p + y.val % p) % p + z.val % p) % p = 0 := by
      rw [← Nat.add_mod x.val y.val p, ← Nat.add_mod (x.val + y.val) z.val p]; exact hxyz
    rw [hx0_mod, hy0_mod, Nat.mod_eq_of_lt (by omega : 1 + 2 < p)] at hmod_step
    have hzlt : z.val % p < p := Nat.mod_lt _ (by omega)
    by_cases hsum3 : 3 + z.val % p < p
    · rw [Nat.mod_eq_of_lt hsum3] at hmod_step; omega
    · have hsub := Nat.mod_eq_sub_mod (show p ≤ 3 + z.val % p by omega)
      rw [hsub, Nat.mod_eq_of_lt (by omega)] at hmod_step; omega
  have hwt_z : wt z = ofNat 2 := by
    simp only [wt]; unfold mockWeight
    rw [hzp, hsift_z, if_neg (by omega), mul_one]
    unfold mirrorSign
    rw [Nat.mod_eq_of_lt (by omega : p - 3 < p), if_neg (by omega), if_pos (Or.inr (Or.inr rfl))]
    rw [← two_mul_eq, mul_one]
  have hpos_xyz : zero <' wt x *' wt y *' wt z := by
    rw [hwt_x, hwt_y, hwt_z]
    exact mul_p (mul_p zero_lt_two zero_lt_two) zero_lt_two
  refine ⟨⟨x, y, z, hsum, hpos_xyz⟩, ?_⟩
  have hwt_nn : ∀ u : Fin M, zero ≤' wt u := by
    intro u
    have hs_nn : ∀ n, zero ≤' siftedWeight (F := F) Q n := by
      intro n; unfold siftedWeight
      by_cases h : Nat.gcd n Q = 1
      · rw [if_pos h]; exact le_of_lt zero_lt_one
      · rw [if_neg h]; exact le_refl _
    exact (selberg_parity_mirror_zero_binary_goldbach hQ hp7 hpodd hk (siftedWeight Q) hs_nn).1 u
  have hz_eq : subMod hM (negMod hM x) y = z := by
    apply Fin.ext
    simp only [subMod, negMod, x, y, z]
    rw [Nat.mod_eq_of_lt (by omega : M - x0.val < M)]
    have h1 : M - x0.val + M - y0.val = (M - x0.val - y0.val) + M := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hge_term : wt x *' wt y *' wt z ≤'
      finSum (fun a : Fin M => finSum (fun b : Fin M =>
        wt a *' wt b *' wt (subMod hM (negMod hM a) b))) := by
    have hrow : wt x *' wt y *' wt z ≤'
        finSum (fun b : Fin M => wt x *' wt b *' wt (subMod hM (negMod hM x) b)) := by
      rw [← hz_eq]
      have hsingle := finSum_ite_eq y (fun b : Fin M => wt x *' wt b *' wt (subMod hM (negMod hM x) b))
      rw [← hsingle]
      apply finSum_le_finSum; intro b
      by_cases hb : b = y
      · rw [if_pos hb]; exact le_refl _
      · rw [if_neg hb]
        exact mul_nn (mul_nn (hwt_nn x) (hwt_nn b)) (hwt_nn _)
    have hfull : finSum (fun b : Fin M => wt x *' wt b *' wt (subMod hM (negMod hM x) b)) ≤'
        finSum (fun a : Fin M => finSum (fun b : Fin M =>
          wt a *' wt b *' wt (subMod hM (negMod hM a) b))) := by
      have hsingle := finSum_ite_eq x (fun a : Fin M =>
        finSum (fun b : Fin M => wt a *' wt b *' wt (subMod hM (negMod hM a) b)))
      rw [← hsingle]
      apply finSum_le_finSum; intro a
      by_cases ha : a = x
      · rw [if_pos ha]; exact le_refl _
      · rw [if_neg ha]
        apply finSum_nonneg; intro b
        exact mul_nn (mul_nn (hwt_nn a) (hwt_nn b)) (hwt_nn _)
    exact le_tr hrow hfull
  exact lt_of_lt_of_le hpos_xyz hge_term

end ParityMirrorBarrier

-- ============================================================================
-- Section 5: Structural Barriers II & III — Elliptope Covering & Zero-abc-Defect
-- ============================================================================

section ElliptopeAndAbcBarriers

variable {F : Type} [OrderedSqrtField F]

/-- **Theorem 5.1 (Structural Barrier II-a: Euclidean Elliptope Indicator Ceiling)**:
    For ANY `L, m, D : Nat`, ANY family of covering banks `C : Fin m → Fin L → Bool`
    (e.g. Goldbach–Eratosthenes residue banks `C_q = {p : q ∣ (2N - p)}`), and ANY
    Hilbert-space unit-sphere placement `p : Fin L → Fin D → F`, the indicator bank
    vector `v_r(p) = ∑_{ℓ ∈ C_r} p_ℓ` satisfies
      `‖v_r(p)‖_2 ≤ |C_r|`
    for every bank `r`. Hence no Euclidean placement in ANY dimension `D` can ever exceed
    a bank whose width capacity is `|C_r|`. -/
theorem atg_elliptope_indicator_ceiling {L m D : Nat}
    (C : Fin m → Fin L → Bool)
    (p : Fin L → Fin D → F) (hunit : ∀ ℓ, normSq (p ℓ) = one) :
    let M : Fin m → Fin L → F := fun r ℓ => if C r ℓ then one else zero
    let bankSize : Fin m → F := fun r => finSum (fun ℓ : Fin L => M r ℓ)
    (∀ r : Fin m, norm (bankVector (fun _ => one) (M r) p) ≤' bankSize r) ∧
    (∀ r : Fin m, ¬ (bankSize r <' norm (bankVector (fun _ => one) (M r) p))) := by
  intro M bankSize
  have hle : ∀ r : Fin m, norm (bankVector (fun _ => one) (M r) p) ≤' bankSize r := by
    intro r
    exact ATG.Universal.bankVector_norm_le_weight (fun _ => one) (fun _ => le_of_lt zero_lt_one)
      (C r) (M r)
      (fun ℓ h => by simp only [M, h, Bool.false_eq_true, ↓reduceIte])
      (fun ℓ h => by simp only [M, h, ↓reduceIte]; unfold sq; exact one_mul _)
      p hunit
  refine ⟨hle, ?_⟩
  intro r hgt
  exact not_le_of_lt' hgt (hle r)

/-- Helper: first covering bank index for wire `ℓ` (returns `Option (Fin m)`). -/
private def findFirstBank {m : Nat} (f : Fin m → Bool) : (n : Nat) → n ≤ m → Option (Fin m)
  | 0, _ => none
  | k + 1, hkm =>
    match findFirstBank f k (by omega) with
    | some r => some r
    | none => if f ⟨k, by omega⟩ then some ⟨k, by omega⟩ else none

private theorem findFirstBank_spec {m : Nat} (f : Fin m → Bool) :
    ∀ (n : Nat) (hnm : n ≤ m),
      (∀ r : Fin m, findFirstBank f n hnm = some r → f r = true) ∧
      (∀ j : Fin m, j.val < n → f j = true → ∃ r : Fin m, findFirstBank f n hnm = some r) := by
  intro n
  induction n with
  | zero =>
    intro hnm
    exact ⟨fun r h => by simp [findFirstBank] at h, fun j hj _ => by omega⟩
  | succ k ih =>
    intro hkm
    obtain ⟨hih1, hih2⟩ := ih (by omega)
    constructor
    · intro r hr
      unfold findFirstBank at hr
      cases hprev : findFirstBank f k (by omega) with
      | some r0 =>
        rw [hprev] at hr
        have hreq : r0 = r := Option.some.inj hr
        subst hreq
        exact hih1 r0 hprev
      | none =>
        rw [hprev] at hr
        by_cases hfk : f ⟨k, by omega⟩ = true
        · rw [if_pos hfk] at hr
          have hreq : ⟨k, by omega⟩ = r := Option.some.inj hr
          rw [← hreq]; exact hfk
        · rw [if_neg hfk] at hr
          cases hr
    · intro j hj hfj
      unfold findFirstBank
      cases hprev : findFirstBank f k (by omega) with
      | some r0 => exact ⟨r0, rfl⟩
      | none =>
        by_cases hjk : j.val < k
        · rcases hih2 j hjk hfj with ⟨r0, hr0⟩
          rw [hprev] at hr0; cases hr0
        · have hjeq : j = ⟨k, by omega⟩ := Fin.ext (by simp; omega)
          have hfk : f ⟨k, by omega⟩ = true := by rw [← hjeq]; exact hfj
          rw [if_pos hfk]; exact ⟨⟨k, by omega⟩, rfl⟩

/-- **Theorem 5.2 (Structural Barrier II-b: Subadditive Direct-Sum Tensor-Price Covering Barrier)**:
    Whenever `m` banks `C_1, ..., C_m ⊆ Fin L` cover all `L` wires (which is equivalent by
    Theorem 2.1 to a binary Goldbach counterexample), there exists an explicit disjoint wire
    partition `D_r ⊆ C_r` assigning every wire `ℓ` to a unique bank `r(ℓ)`, whose sizes satisfy
      `∑_r |D_r| = L ≤ ∑_r |C_r|`.
    Hence NO subadditive wire-tensor price (including every OpenAI Euclidean tensor price `H_S`
    and every Strassen asymptotic spectrum functional) on the direct-sum matching tensor `Y_U`
    can contradict the covering once `∑_r |C_r| ≥ L`. -/
theorem atg_subadditive_covering_barrier {L m : Nat}
    (C : Fin m → Fin L → Bool)
    (hcov : ∀ ℓ : Fin L, ∃ r : Fin m, C r ℓ = true) :
    ∃ D : Fin m → Fin L → Bool,
      (∀ r ℓ, D r ℓ = true → C r ℓ = true) ∧
      (∀ ℓ : Fin L, ∃ r : Fin m, D r ℓ = true ∧ ∀ r' : Fin m, D r' ℓ = true → r' = r) ∧
      (finSum (fun r : Fin m => finSum (fun ℓ : Fin L => if D r ℓ then one else zero)) =
        ofNat (F := F) L) ∧
      (ofNat (F := F) L ≤'
        finSum (fun r : Fin m => finSum (fun ℓ : Fin L => if C r ℓ then one else zero))) := by
  have hex_assign : ∀ ℓ : Fin L, ∃ r : Fin m, findFirstBank (fun r => C r ℓ) m (Nat.le_refl m) = some r := by
    intro ℓ
    rcases hcov ℓ with ⟨r, hr⟩
    exact (findFirstBank_spec (fun r => C r ℓ) m (Nat.le_refl m)).2 r r.isLt hr
  let assign : Fin L → Fin m := fun ℓ => Classical.choose (hex_assign ℓ)
  have hassign_eq : ∀ ℓ : Fin L, findFirstBank (fun r => C r ℓ) m (Nat.le_refl m) = some (assign ℓ) :=
    fun ℓ => Classical.choose_spec (hex_assign ℓ)
  let D : Fin m → Fin L → Bool := fun r ℓ => decide (r = assign ℓ)
  have hsub : ∀ r ℓ, D r ℓ = true → C r ℓ = true := by
    intro r ℓ hD
    simp only [D, decide_eq_true_eq] at hD
    rw [hD]
    exact (findFirstBank_spec (fun r => C r ℓ) m (Nat.le_refl m)).1 (assign ℓ) (hassign_eq ℓ)
  have huniq : ∀ ℓ : Fin L, ∃ r : Fin m, D r ℓ = true ∧ ∀ r' : Fin m, D r' ℓ = true → r' = r := by
    intro ℓ
    refine ⟨assign ℓ, by simp [D], fun r' hr' => ?_⟩
    simp only [D, decide_eq_true_eq] at hr'
    exact hr'
  have hsumD : finSum (fun r : Fin m => finSum (fun ℓ : Fin L => if D r ℓ then one else zero)) =
      ofNat (F := F) L := by
    rw [finSum_comm]
    have hcol : ∀ ℓ : Fin L, finSum (fun r : Fin m => if D r ℓ then (one : F) else zero) = one := by
      intro ℓ
      have heq : finSum (fun r : Fin m => if D r ℓ then (one : F) else zero) =
          finSum (fun r : Fin m => if r = assign ℓ then (one : F) else zero) := by
        apply finSum_congr; intro r
        simp only [D, decide_eq_true_eq]
      rw [heq]
      exact finSum_ite_eq (assign ℓ) (fun _ => one)
    rw [finSum_congr hcol, finSum_const, mul_one]
  have hleC : ofNat (F := F) L ≤'
      finSum (fun r : Fin m => finSum (fun ℓ : Fin L => if C r ℓ then one else zero)) := by
    rw [← hsumD]
    apply finSum_le_finSum; intro r
    apply finSum_le_finSum; intro ℓ
    cases hDr : D r ℓ
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases C r ℓ
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact le_refl _
      · simp only [↓reduceIte]; exact le_of_lt zero_lt_one
    · have hCr := hsub r ℓ hDr
      simp only [hCr, ↓reduceIte]; exact le_refl _
  exact ⟨D, hsub, huniq, hsumD, hleC⟩

/-- **Theorem 5.3 (Structural Barrier III: Zero `abc`-Radical Defect of Squarefree Semiprime Goldbach Partners)**:
    For every even integer `2N ≥ 6`, every prime `2 ≤ p ≤ 2N - 2`, and every squarefree semiprime
    Goldbach partner `2N - p = q1 * q2` (the generic Chen `P_2` obstruction, where `q1, q2` are
    distinct primes both distinct from `p`):
      1. `p * (2N - p)` is squarefree,
      2. `rad(p * (2N - p)) = p * (2N - p)`,
      3. `2N < rad(p * (2N - p))`,
      4. `2N < rad(p * (2N - p) * (2N))`.
    Thus generic Chen-`P_2` Goldbach counterexample triples `(a, b, c) = (p, 2N - p, 2N)` have
    strictly sub-unit `abc` quality (`c < rad(abc)`), making them completely invisible to
    `EffectiveABC` and ATG's adelic radical-defect engine! -/
theorem goldbach_semiprime_zero_abc_defect {N p q1 q2 : Nat}
    (hN : 3 ≤ N) (hp : IsPrime p) (hp_le : p ≤ 2 * N - 2)
    (hq1 : IsPrime q1) (hq2 : IsPrime q2)
    (h12 : q1 ≠ q2) (hp1 : p ≠ q1) (hp2 : p ≠ q2)
    (hpart : 2 * N - p = q1 * q2) :
    IsSquarefree (p * (2 * N - p)) ∧
    rad (p * (2 * N - p)) = p * (2 * N - p) ∧
    2 * N < rad (p * (2 * N - p)) ∧
    2 * N < rad (p * (2 * N - p) * (2 * N)) := by
  have hp_pos : 0 < p := hp.pos
  have hq1_pos : 0 < q1 := hq1.pos
  have hq2_pos : 0 < q2 := hq2.pos
  have hpart_pos : 0 < 2 * N - p := by omega
  have hprod_pos : 0 < p * (2 * N - p) := Nat.mul_pos hp_pos hpart_pos
  have hsqf : IsSquarefree (p * (2 * N - p)) := by
    refine ⟨hprod_pos, ?_⟩
    intro r hr hr_dvd_prod hrr
    rw [hpart] at hr_dvd_prod hrr
    have hcases : r = p ∨ r = q1 ∨ r = q2 := by
      rcases hr.dvd_mul hr_dvd_prod with h | h
      · rcases hp.2 r h with hr1 | hrp
        · exact absurd hr1 hr.ne_one
        · exact Or.inl hrp
      · rcases hr.dvd_mul h with h1 | h2
        · rcases hq1.2 r h1 with hr1 | hrq1
          · exact absurd hr1 hr.ne_one
          · exact Or.inr (Or.inl hrq1)
        · rcases hq2.2 r h2 with hr1 | hrq2
          · exact absurd hr1 hr.ne_one
          · exact Or.inr (Or.inr hrq2)
    rcases hcases with hrp | hrq1 | hrq2
    · subst hrp
      have hdiv : r ∣ q1 * q2 := by
        rcases hrr with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        have : r * (q1 * q2) = r * (r * t) := by rw [ht]; ac_rfl
        exact Nat.eq_of_mul_eq_mul_left hp_pos this
      rcases hp.dvd_mul hdiv with h | h
      · rcases hq1.2 r h with h1 | h2
        · exact hp.ne_one h1
        · exact hp1 h2
      · rcases hq2.2 r h with h1 | h2
        · exact hp.ne_one h1
        · exact hp2 h2
    · subst hrq1
      have hdiv : r ∣ p * q2 := by
        rcases hrr with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        have : r * (p * q2) = r * (r * t) := by
          calc r * (p * q2) = p * (r * q2) := by ac_rfl
            _ = r * r * t := ht
            _ = r * (r * t) := by ac_rfl
        exact Nat.eq_of_mul_eq_mul_left hq1_pos this
      rcases hq1.dvd_mul hdiv with h | h
      · rcases hp.2 r h with h1 | h2
        · exact hq1.ne_one h1
        · exact hp1 h2.symm
      · rcases hq2.2 r h with h1 | h2
        · exact hq1.ne_one h1
        · exact h12 h2
    · subst hrq2
      have hdiv : r ∣ p * q1 := by
        rcases hrr with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        have : r * (p * q1) = r * (r * t) := by
          calc r * (p * q1) = p * (q1 * r) := by ac_rfl
            _ = r * r * t := ht
            _ = r * (r * t) := by ac_rfl
        exact Nat.eq_of_mul_eq_mul_left hq2_pos this
      rcases hq2.dvd_mul hdiv with h | h
      · rcases hp.2 r h with h1 | h2
        · exact hq2.ne_one h1
        · exact hp2 h2.symm
      · rcases hq1.2 r h with h1 | h2
        · exact hq2.ne_one h1
        · exact h12 h2.symm
  have hrad_eq : rad (p * (2 * N - p)) = p * (2 * N - p) :=
    rad_eq_self_of_squarefree hsqf
  have hgt : 2 * N < p * (2 * N - p) := by
    have hp2' : 2 ≤ p := hp.1
    have hq2' : 2 ≤ 2 * N - p := by omega
    have hmin : 2 * (2 * N - 2) ≤ p * (2 * N - p) := by
      have h1 : 0 ≤ (p - 2) * (2 * N - p - 2) := Nat.zero_le _
      have hexp : p * (2 * N - p) = 2 * (2 * N - 2) + (p - 2) * (2 * N - p - 2) := by
        have hpa : p = (p - 2) + 2 := by omega
        have hqb : 2 * N - p = (2 * N - p - 2) + 2 := by omega
        calc p * (2 * N - p)
            = ((p - 2) + 2) * ((2 * N - p - 2) + 2) := by rw [← hpa, ← hqb]
          _ = (p - 2) * (2 * N - p - 2) + (p - 2) * 2 + 2 * (2 * N - p - 2) + 4 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
          _ = 2 * (2 * N - 2) + (p - 2) * (2 * N - p - 2) := by omega
      omega
    omega
  have hrad_le : rad (p * (2 * N - p)) ≤ rad (p * (2 * N - p) * (2 * N)) :=
    rad_le_of_dvd hprod_pos (Nat.mul_pos hprod_pos (by omega)) ⟨2 * N, rfl⟩
  refine ⟨hsqf, hrad_eq, by rw [hrad_eq]; exact hgt, by omega⟩

end ElliptopeAndAbcBarriers

end ATG.Goldbach
