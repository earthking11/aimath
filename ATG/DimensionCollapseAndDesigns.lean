/-
  ATG/DimensionCollapseAndDesigns.lean

  Original Research IV (Unconditional Euclidean & Arithmetic Tensor Geometry):
  **Universal Dimension Collapse, Complete 2-Bank Classification,
    Delorme–Poljak Semidefinite Duality, Symmetric 2-Design Phase Transitions,
    Uniqueness of the Fano Plane, and Bent-Function Compression**

  Main Theorems (Zero External Dependencies, Zero `sorry`, Zero Custom Axioms):
    1. **Universal Exact Dimension Collapse (`D ≤ min(m, L)`)**:
       - `gram_schmidt_triangular`: Constructive Gram–Schmidt orthonormalization
         over any `OrderedSqrtField F` with lower-triangular positive-diagonal
         coordinates in the full-rank case.
       - `universal_dimension_collapse_to_m`: For EVERY weighted cut system
         `(L, m, w, M)` and EVERY Hilbert-space placement `p : Fin L → Fin D → F`,
         there exists a unit-sphere placement `p' : Fin L → Fin m → F` in `ℝ^m`
         satisfying `‖v_r(p)‖_2 ≤ ‖v_r(p')‖_2` SIMULTANEOUSLY for all `r : Fin m`.
       - `universal_dimension_collapse_to_L`: Every placement in `ℝ^D` embeds
         isometrically into `ℝ^L` preserving all inner products and bank norms.
       - `universal_dimension_collapse_min_m_L`: Lossless compression into
         dimension `min m L` for every `(L, m, w, M)` and every Hilbert space.
    2. **Complete Exact Classification of ALL Weighted 2-Bank Cut Systems on `L` Wires**:
       - `two_bank_hilbert_necessity`: In EVERY Hilbert space `ℝ^D`,
         `‖v_1‖ ≤ W_{++} + W_{+-} + W_{10}`, `‖v_2‖ ≤ W_{++} + W_{+-} + W_{01}`, and
         `max(‖v_1‖ - W_{10}, 0)^2 + max(‖v_2‖ - W_{01}, 0)^2 ≤ 2(W_{++}^2 + W_{+-}^2)`.
       - `two_bank_planar_sufficiency`: Conversely, EVERY `(ρ_1, ρ_2)` strictly
         satisfying those inequalities admits an explicit 2D planar placement
         `p : Fin L → Fin 2 → F` with `ρ_1 < ‖v_1(p)‖_2` and `ρ_2 < ‖v_2(p)‖_2`.
    3. **Delorme–Poljak / Lovász SDP Duality, Symmetric `(L, s, λ)`-BIBD Phase
       Transition, and Uniqueness of the Fano Plane `PG(2, 2)`**:
       - `delorme_poljak_sdp_duality`: Universal diagonal SDP dual certificate.
       - `symmetric_bibd_exact_hilbert_identity`: Any symmetric `(L, s, λ)`-BIBD
         using ONLY `m = L` cuts obeys the exact universal Johnson-type identity
           `(L - 1) ∑ ‖v_r‖^2 = 4 L s (L - s) + ((L - 2s)^2 - L) ‖Σ‖^2`.
       - `fano_plane_unique_subcritical_projective_plane`: Among ALL projective
         planes `PG(2, q)` (`L = q^2 + q + 1`, `s = q + 1`, `q ≥ 2`), the Fano
         plane `q = 2` is the UNIQUE subcritical plane (`Δ < 0`); all `q ≥ 3`
         collapse to 1D (`Δ > 0`).
       - `fano_plane_1d_ceiling_vs_simplex`: Explicit `7 × 7` Fano plane `PG(2, 2)`:
         every 1D placement satisfies `min_r |v_r| = 1` (zero-axiom kernel `decide`),
         while the regular 6-simplex attains `‖v_r‖_2 = √8 = 2√2` on all 7 lines.
    4. **Infinite Sylvester–Hadamard 2-Design Compression & Exact Bent-Function
       1D Threshold (`max_p min_r |v_r(p)| = 2^m - 1`)**:
       - `sylvester_design_exact_hilbert_identity`: Deleting row 0 and column 0
         of `walsh k` yields an `m = L = 2^k - 1` symmetric 2-design satisfying
         `∑ ‖v_r(P)‖^2 + ‖Σ‖^2 = 2^k (2^k - 1)`, with uniform simplex norm `2^(k/2)`.
       - `sylvester_design_1d_upper_bound`: For ALL even `k = 2m ≥ 2` and ALL 1D
         placements `p ∈ {±1}^{4^m - 1}`, `min_r |v_r(p)| ≤ 2^m - 1`.
       - `maiorana_mcfarland_bent_eigenvector`: The Kronecker-power Maiorana–McFarland
         bent vector `(1, 1, 1, -1)^{⊗ m}` is an exact eigenvector of `H_{4^m}` with
         eigenvalue `2^m` (flat Walsh–Hadamard spectrum).
       - `sylvester_design_bent_1d_attainment`: Deleting coordinate 0 of the bent
         eigenvector attains `2^m - 1 ≤ |v_r| ≤ 2^m + 1` on ALL `4^m - 1` cuts,
         proving the exact additive gap of `1` (`2^m - 1` vs `2^m`) on linear 2-designs,
         in sharp contrast to the unbounded `Θ(√L)` multiplicative gap on full
         exponential Johnson schemes!
-/

import ATG.JohnsonPhaseTransition

namespace ATG.Universal

open ATG.Hypercube
open ATG.Hypercube.OrderedSqrtField
open ATG.Elliptope
open ATG.Johnson

local infixl:65 " +' " => OrderedSqrtField.add
local infixl:65 " -' " => OrderedSqrtField.sub
local infixl:70 " *' " => OrderedSqrtField.mul
local infixl:70 " /' " => OrderedSqrtField.div
local infix:50 " ≤' " => OrderedSqrtField.le
local infix:50 " <' " => OrderedSqrtField.lt

/-! ## 0. Implicit-Argument Wrappers for `OrderedSqrtField` -/

section FieldHelpers

variable {F : Type} [OrderedSqrtField F]

private theorem le_trans {a b c : F} (h1 : a ≤' b) (h2 : b ≤' c) : a ≤' c :=
  OrderedSqrtField.le_trans a b c h1 h2

private theorem le_antisymm {a b : F} (h1 : a ≤' b) (h2 : b ≤' a) : a = b :=
  OrderedSqrtField.le_antisymm a b h1 h2

private theorem add_le_add_left {a b : F} (c : F) (h : a ≤' b) : c +' a ≤' c +' b :=
  OrderedSqrtField.add_le_add_left a b c h

private theorem mul_nonneg {a b : F} (ha : zero ≤' a) (hb : zero ≤' b) : zero ≤' a *' b :=
  OrderedSqrtField.mul_nonneg a b ha hb

private theorem mul_pos {a b : F} (ha : zero <' a) (hb : zero <' b) : zero <' a *' b :=
  OrderedSqrtField.mul_pos a b ha hb

private theorem le_of_eq {a b : F} (h : a = b) : a ≤' b :=
  h ▸ le_refl a

private theorem lt_irrefl (a : F) (h : a <' a) : False :=
  ((lt_iff_le_not_le a a).mp h).2 (le_refl a)

private theorem lt_of_le_of_ne {a b : F} (h1 : a ≤' b) (h2 : a ≠ b) : a <' b :=
  (lt_iff_le_not_le a b).mpr ⟨h1, fun hba => h2 (le_antisymm h1 hba)⟩

private theorem lt_trichotomy (a b : F) : a <' b ∨ a = b ∨ b <' a := by
  rcases le_total a b with hab | hba
  · by_cases heq : a = b
    · exact Or.inr (Or.inl heq)
    · exact Or.inl (lt_of_le_of_ne hab heq)
  · by_cases heq : a = b
    · exact Or.inr (Or.inl heq)
    · exact Or.inr (Or.inr (lt_of_le_of_ne hba (Ne.symm heq)))

private theorem neg_zero : neg (zero (F := F)) = zero := by
  have h := add_neg (zero (F := F))
  rwa [zero_add] at h

private theorem sub_zero (a : F) : a -' zero = a := by
  unfold sub; rw [neg_zero, add_zero]

private theorem inv_mul_cancel (a : F) (ha : a ≠ zero) : inv a *' a = one := by
  rw [mul_comm, mul_inv_cancel a ha]

private theorem two_mul (a : F) : ofNat (F := F) 2 *' a = a +' a := by
  rw [ofNat_two_eq, right_distrib, one_mul]

private theorem sq_sqrt {x : F} (hx : zero ≤' x) : sq (sqrt x) = x :=
  OrderedSqrtField.sq_sqrt x hx

private theorem sqrt_nonneg {x : F} (hx : zero ≤' x) : zero ≤' sqrt x :=
  OrderedSqrtField.sqrt_nonneg x hx

private theorem le_of_sq_le_sq {a b : F} (h : sq a ≤' sq b) (ha : zero ≤' a) (hb : zero ≤' b) : a ≤' b :=
  OrderedSqrtField.le_of_sq_le_sq ha hb h

private theorem sqrt_zero : sqrt (zero (F := F)) = zero := by
  have hnonneg : zero ≤' sqrt (zero (F := F)) := sqrt_nonneg (le_refl zero)
  have hsq : sq (sqrt (zero (F := F))) = zero := sq_sqrt (le_refl zero)
  by_cases h0 : sqrt (zero (F := F)) = zero
  · exact h0
  · exfalso
    have hpos : zero <' sq (sqrt (zero (F := F))) := sq_pos_of_ne_zero h0
    rw [hsq] at hpos; exact lt_irrefl zero hpos

private theorem sqrt_one : sqrt (one (F := F)) = one := by
  have h1 : zero ≤' (one (F := F)) := le_of_lt zero_lt_one
  have hsq : sq (sqrt (one (F := F))) = sq one := by
    rw [sq_sqrt h1]; unfold sq; rw [one_mul]
  exact le_antisymm
    (le_of_sq_le_sq (le_of_eq hsq) (sqrt_nonneg h1) h1)
    (le_of_sq_le_sq (le_of_eq hsq.symm) h1 (sqrt_nonneg h1))

private theorem sqrt_sq {a : F} (ha : zero ≤' a) : sqrt (sq a) = a := by
  have hsq : sq (sqrt (sq a)) = sq a := sq_sqrt (sq_nonneg a)
  exact le_antisymm
    (le_of_sq_le_sq (le_of_eq hsq) (sqrt_nonneg (sq_nonneg a)) ha)
    (le_of_sq_le_sq (le_of_eq hsq.symm) ha (sqrt_nonneg (sq_nonneg a)))

private theorem sq_le_sq_of_le {a b : F} (ha : zero ≤' a) (hab : a ≤' b) : sq a ≤' sq b := by
  have hb : zero ≤' b := le_trans ha hab
  unfold sq
  exact le_trans (mul_le_mul_of_nonneg_left hab ha) (mul_le_mul_of_nonneg_right hab hb)

private theorem sq_lt_sq_of_lt {a b : F} (ha : zero ≤' a) (hab : a <' b) : sq a <' sq b := by
  have hb : zero <' b := lt_of_le_of_lt ha hab
  unfold sq
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_of_lt hab) ha) (mul_lt_mul_of_pos_right hab hb)

private theorem finSum_one (f : Fin 1 → F) :
    finSum f = f ⟨0, Nat.zero_lt_one⟩ := by
  change zero +' f ⟨0, Nat.zero_lt_one⟩ = f ⟨0, Nat.zero_lt_one⟩
  exact zero_add _

private theorem finSum_two (f : Fin 2 → F) :
    finSum f = f ⟨0, by decide⟩ +' f ⟨1, by decide⟩ := by
  change (zero +' f ⟨0, by decide⟩) +' f ⟨1, by decide⟩ = f ⟨0, by decide⟩ +' f ⟨1, by decide⟩
  rw [zero_add]

private theorem ofNat_one_eq : ofNat (F := F) 1 = one := zero_add one

end FieldHelpers

/-! ## 1. Vector Space Algebra, Gram–Schmidt Orthonormalization & Universal Dimension Collapse -/

section DimensionCollapse

variable {F : Type} [OrderedSqrtField F]

/-- Linear combination `∑_a c_a e_a` in `F^D`. -/
def linComb {r D : Nat} (c : Fin r → F) (e : Fin r → Fin D → F) : Fin D → F :=
  fun j => finSum (fun a => c a *' e a j)

theorem dot_linComb_left {r D : Nat} (c : Fin r → F) (e : Fin r → Fin D → F) (w : Fin D → F) :
    dot (linComb c e) w = finSum (fun a => c a *' dot (e a) w) := by
  unfold dot linComb
  calc finSum (fun j => finSum (fun a => c a *' e a j) *' w j)
      = finSum (fun j => finSum (fun a => c a *' e a j *' w j)) := by
          apply finSum_congr; intro j; rw [← finSum_mul_right]
    _ = finSum (fun a => finSum (fun j => c a *' e a j *' w j)) := finSum_comm _
    _ = finSum (fun a => c a *' finSum (fun j => e a j *' w j)) := by
          apply finSum_congr; intro a
          rw [← finSum_mul_left]
          apply finSum_congr; intro j; rw [mul_assoc]

theorem dot_linComb_right {r D : Nat} (w : Fin D → F) (c : Fin r → F) (e : Fin r → Fin D → F) :
    dot w (linComb c e) = finSum (fun a => c a *' dot w (e a)) := by
  rw [dot_comm, dot_linComb_left]
  apply finSum_congr; intro a; rw [dot_comm]

/-- A vector with `normSq u = 0` is identically zero. -/
theorem eq_zero_of_normSq_eq_zero {D : Nat} {u : Fin D → F} (h : normSq u = zero) :
    ∀ j : Fin D, u j = zero := by
  intro j
  have hle : sq (u j) ≤' normSq u := by
    unfold normSq dot
    have hsplit : finSum (fun i : Fin D => u i *' u i) =
        finSum (fun i : Fin D => if i = j then sq (u j) else zero) +'
        finSum (fun i : Fin D => if i = j then zero else sq (u i)) := by
      rw [← finSum_add]
      apply finSum_congr; intro i
      by_cases hij : i = j
      · subst hij; simp [sq, add_zero]
      · simp [hij, sq, zero_add]
    rw [hsplit]
    have h1 : finSum (fun i : Fin D => if i = j then sq (u j) else zero) = sq (u j) := by
      rw [finSum_single j _ (fun i hne => by simp [hne])]; simp
    have h2 : zero ≤' finSum (fun i : Fin D => if i = j then zero else sq (u i)) := by
      apply finSum_nonneg; intro i
      by_cases hij : i = j
      · simp [hij]; exact le_refl zero
      · simp [hij]; exact sq_nonneg (u i)
    rw [h1]
    have := add_le_add_left (sq (u j)) h2
    rwa [add_zero] at this
  rw [h] at hle
  have hsq0 : sq (u j) = zero := le_antisymm hle (sq_nonneg (u j))
  by_cases hne : u j = zero
  · exact hne
  · exfalso
    rcases lt_trichotomy (u j) zero with hlt | heq | hgt
    · have hpos : zero <' neg (u j) := by
        have := add_lt_add_right (neg (u j)) hlt
        rw [add_neg, zero_add] at this; exact this
      have hsq_pos : zero <' sq (u j) := by
        have : sq (u j) = sq (neg (u j)) := by unfold sq; rw [neg_mul, mul_neg, neg_neg]
        rw [this]; exact mul_pos hpos hpos
      rw [hsq0] at hsq_pos; exact lt_irrefl zero hsq_pos
    · exact hne heq
    · have hsq_pos : zero <' sq (u j) := mul_pos hgt hgt
      rw [hsq0] at hsq_pos; exact lt_irrefl zero hsq_pos

/-- Cauchy–Schwarz in `F^D`: `dot u v ≤ norm u * norm v`. -/
theorem dot_le_norm_mul_norm {D : Nat} (u v : Fin D → F) :
    dot u v ≤' norm u *' norm v := by
  by_cases hu : normSq u = zero
  · have hu0 := eq_zero_of_normSq_eq_zero hu
    have hd0 : dot u v = zero := by
      unfold dot
      calc finSum (fun j => u j *' v j)
          = finSum (fun _ : Fin D => zero (F := F)) := finSum_congr (fun j => by rw [hu0 j, zero_mul])
        _ = zero := finSum_zero
    rw [hd0]
    exact mul_nonneg (norm_nonneg u) (norm_nonneg v)
  · by_cases hv : normSq v = zero
    · have hv0 := eq_zero_of_normSq_eq_zero hv
      have hd0 : dot u v = zero := by
        unfold dot
        calc finSum (fun j => u j *' v j)
            = finSum (fun _ : Fin D => zero (F := F)) := finSum_congr (fun j => by rw [hv0 j, mul_zero])
          _ = zero := finSum_zero
      rw [hd0]
      exact mul_nonneg (norm_nonneg u) (norm_nonneg v)
    · have hu_pos : zero <' normSq u := lt_of_le_of_ne (normSq_nonneg u) (Ne.symm hu)
      have hv_pos : zero <' normSq v := lt_of_le_of_ne (normSq_nonneg v) (Ne.symm hv)
      have hnu_pos : zero <' norm u := sqrt_pos hu_pos
      have hnv_pos : zero <' norm v := sqrt_pos hv_pos
      let u' : Fin D → F := fun j => u j /' norm u
      let v' : Fin D → F := fun j => v j /' norm v
      have hu'_unit : normSq u' = one := by
        unfold normSq dot u'
        calc finSum (fun j => (u j /' norm u) *' (u j /' norm u))
            = finSum (fun j => (u j *' u j) *' (inv (norm u) *' inv (norm u))) := by
                apply finSum_congr; intro j; unfold div; ac_rfl
          _ = normSq u *' (inv (norm u) *' inv (norm u)) := by rw [finSum_mul_right]; rfl
          _ = (norm u *' norm u) *' (inv (norm u) *' inv (norm u)) := by rw [← sq_norm u]; rfl
          _ = (norm u *' inv (norm u)) *' (norm u *' inv (norm u)) := by ac_rfl
          _ = one := by rw [mul_inv_cancel _ (ne_of_gt hnu_pos), one_mul]
      have hv'_unit : normSq v' = one := by
        unfold normSq dot v'
        calc finSum (fun j => (v j /' norm v) *' (v j /' norm v))
            = finSum (fun j => (v j *' v j) *' (inv (norm v) *' inv (norm v))) := by
                apply finSum_congr; intro j; unfold div; ac_rfl
          _ = normSq v *' (inv (norm v) *' inv (norm v)) := by rw [finSum_mul_right]; rfl
          _ = (norm v *' norm v) *' (inv (norm v) *' inv (norm v)) := by rw [← sq_norm v]; rfl
          _ = (norm v *' inv (norm v)) *' (norm v *' inv (norm v)) := by ac_rfl
          _ = one := by rw [mul_inv_cancel _ (ne_of_gt hnv_pos), one_mul]
      have hdot_le : dot u' v' ≤' one := dot_le_one_of_unit u' v' hu'_unit hv'_unit
      have hdot_eq : dot u' v' = dot u v *' (inv (norm u) *' inv (norm v)) := by
        unfold dot u' v'
        calc finSum (fun j => (u j /' norm u) *' (v j /' norm v))
            = finSum (fun j => (u j *' v j) *' (inv (norm u) *' inv (norm v))) := by
                apply finSum_congr; intro j; unfold div; ac_rfl
          _ = finSum (fun j => u j *' v j) *' (inv (norm u) *' inv (norm v)) := finSum_mul_right _ _
      rw [hdot_eq] at hdot_le
      have hprod_pos : zero <' norm u *' norm v := mul_pos hnu_pos hnv_pos
      have hmul := mul_le_mul_of_nonneg_right hdot_le (le_of_lt hprod_pos)
      rw [one_mul] at hmul
      have hcancel : dot u v *' (inv (norm u) *' inv (norm v)) *' (norm u *' norm v) = dot u v := by
        calc dot u v *' (inv (norm u) *' inv (norm v)) *' (norm u *' norm v)
            = dot u v *' ((norm u *' inv (norm u)) *' (norm v *' inv (norm v))) := by ac_rfl
          _ = dot u v := by rw [mul_inv_cancel _ (ne_of_gt hnu_pos), mul_inv_cancel _ (ne_of_gt hnv_pos), one_mul, mul_one]
      rwa [hcancel] at hmul

/-- Triangle inequality in `F^D`: `norm (u + v) ≤ norm u + norm v`. -/
theorem norm_add_le {D : Nat} (u v : Fin D → F) :
    norm (fun j => u j +' v j) ≤' norm u +' norm v := by
  have hsq : sq (norm (fun j => u j +' v j)) ≤' sq (norm u +' norm v) := by
    rw [sq_norm, normSq_add]
    have hrhs : sq (norm u +' norm v) = normSq u +' ofNat 2 *' (norm u *' norm v) +' normSq v := by
      unfold sq
      rw [left_distrib, right_distrib, right_distrib]
      have hnu : norm u *' norm u = normSq u := sq_norm u
      have hnv : norm v *' norm v = normSq v := sq_norm v
      have hmid : norm u *' norm v +' norm v *' norm u = ofNat 2 *' (norm u *' norm v) := by
        rw [mul_comm (norm v) (norm u), ← two_mul]
      rw [hnu, hnv]
      calc (normSq u +' norm v *' norm u) +' (norm u *' norm v +' normSq v)
          = normSq u +' (norm u *' norm v +' norm v *' norm u) +' normSq v := by ac_rfl
        _ = normSq u +' ofNat 2 *' (norm u *' norm v) +' normSq v := by rw [hmid]
    rw [hrhs]
    have hcs := mul_le_mul_of_nonneg_left (dot_le_norm_mul_norm u v) (ofNat_nonneg (F := F) 2)
    have h1 := add_le_add_left (normSq u) hcs
    have h2 := add_le_add_right (normSq v) h1
    exact h2
  have hnonneg : zero ≤' norm u +' norm v := add_nonneg (norm_nonneg u) (norm_nonneg v)
  exact le_of_sq_le_sq hsq (norm_nonneg _) hnonneg

/-- General Bessel inequality for any orthonormal family `e : Fin r → Fin D → F`. -/
theorem bessel_orthonormal {r D : Nat} (e : Fin r → Fin D → F)
    (horth : ∀ a b : Fin r, dot (e a) (e b) = if a = b then one else zero)
    (x : Fin D → F) :
    finSum (fun a : Fin r => sq (dot x (e a))) ≤' normSq x := by
  let proj : Fin D → F := linComb (fun a => dot x (e a)) e
  let res : Fin D → F := fun j => x j -' proj j
  have hproj_dot_x : dot x proj = finSum (fun a => sq (dot x (e a))) := by
    unfold proj
    rw [dot_linComb_right]
    apply finSum_congr; intro a; rfl
  have hproj_normSq : normSq proj = finSum (fun a => sq (dot x (e a))) := by
    unfold normSq proj
    rw [dot_linComb_left]
    apply finSum_congr; intro a
    rw [dot_linComb_right]
    have hinner : finSum (fun b => dot x (e b) *' dot (e a) (e b)) = dot x (e a) := by
      rw [finSum_single a _ (fun b hne => by rw [horth a b, if_neg (Ne.symm hne), mul_zero])]
      rw [horth a a, if_pos rfl, mul_one]
    rw [hinner]; rfl
  have hres_nonneg : zero ≤' normSq res := normSq_nonneg res
  have hpyth : normSq res = normSq x -' finSum (fun a => sq (dot x (e a))) := by
    unfold res
    rw [normSq_sub, hproj_dot_x, hproj_normSq]
    have htwo : ofNat (F := F) 2 *' finSum (fun a => sq (dot x (e a))) =
        finSum (fun a => sq (dot x (e a))) +' finSum (fun a => sq (dot x (e a))) := two_mul _
    rw [htwo]
    unfold sub
    rw [neg_add]
    calc normSq x +' (neg (finSum (fun a => sq (dot x (e a)))) +' neg (finSum (fun a => sq (dot x (e a))))) +'
            finSum (fun a => sq (dot x (e a)))
        = normSq x +' neg (finSum (fun a => sq (dot x (e a)))) +'
            (finSum (fun a => sq (dot x (e a))) +' neg (finSum (fun a => sq (dot x (e a))))) := by ac_rfl
      _ = normSq x +' neg (finSum (fun a => sq (dot x (e a)))) := by rw [add_neg, add_zero]
  rw [hpyth] at hres_nonneg
  have := add_le_add_right (finSum (fun a => sq (dot x (e a)))) hres_nonneg
  rwa [zero_add, sub_add_cancel] at this

/-- Parseval identity for linear combinations of an orthonormal family `e`. -/
theorem dot_linComb_orthonormal {r D : Nat} (e : Fin r → Fin D → F)
    (horth : ∀ a b : Fin r, dot (e a) (e b) = if a = b then one else zero)
    (c d : Fin r → F) :
    dot (linComb c e) (linComb d e) = dot c d := by
  rw [dot_linComb_left]
  show finSum (fun a => c a *' dot (e a) (linComb d e)) = finSum (fun a => c a *' d a)
  apply finSum_congr; intro a
  rw [dot_linComb_right]
  have hinner : finSum (fun b => d b *' dot (e a) (e b)) = d a := by
    rw [finSum_single a _ (fun b hne => by rw [horth a b, if_neg (Ne.symm hne), mul_zero])]
    rw [horth a a, if_pos rfl, mul_one]
  rw [hinner]

/-- **Lemma 1.1 (Constructive Gram–Schmidt with Lower-Triangular Positive Diagonal)**:
    Given ANY `m` vectors `v : Fin m → Fin D → F` over an `OrderedSqrtField F`,
    there exist `r ≤ m`, an orthonormal family `e : Fin r → Fin D → F`, and
    coordinate vectors `c : Fin m → Fin r → F` such that:
    1. Every `v i = ∑_a c i a • e a`;
    2. When `r = m` (full rank), `c` is lower-triangular (`c i a = 0` for `i < a`)
       with strictly positive diagonal (`0 < c i ⟨i.val, _⟩`). -/
theorem gram_schmidt_triangular {m D : Nat} (v : Fin m → Fin D → F) :
    ∃ (r : Nat) (hr : r ≤ m) (e : Fin r → Fin D → F) (c : Fin m → Fin r → F),
      (∀ a b : Fin r, dot (e a) (e b) = if a = b then one else zero) ∧
      (∀ (i : Fin m) (j : Fin D), v i j = linComb (c i) e j) ∧
      (∀ (hfull : r = m),
        (∀ (i : Fin m) (a : Fin r), i.val < a.val → c i a = zero) ∧
        (∀ (i : Fin m), zero <' c i ⟨i.val, by omega⟩)) := by
  induction m with
  | zero =>
    refine ⟨0, Nat.le_refl 0, Fin.elim0, Fin.elim0, ?_, ?_, ?_⟩
    · intro a; exact Fin.elim0 a
    · intro i; exact Fin.elim0 i
    · intro _; exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨r, hr, e, c, horth, hspan, htri⟩ := ih (fun i : Fin k => v i.castSucc)
    let vk : Fin D → F := v ⟨k, Nat.lt_succ_self k⟩
    let coef : Fin r → F := fun a => dot vk (e a)
    let u : Fin D → F := fun j => vk j -' linComb coef e j
    have hu_orth : ∀ a : Fin r, dot u (e a) = zero := by
      intro a
      unfold u
      rw [dot_sub_left, dot_linComb_left]
      have hinner : finSum (fun b => coef b *' dot (e b) (e a)) = coef a := by
        rw [finSum_single a _ (fun b hne => by rw [horth b a, if_neg hne, mul_zero])]
        rw [horth a a, if_pos rfl, mul_one]
      rw [hinner]
      exact sub_self (dot vk (e a))
    by_cases hu0 : normSq u = zero
    · -- Dependent case: `vk` already lies in `span(e)`, keep `r ≤ k < k + 1`!
      have hu_eq0 := eq_zero_of_normSq_eq_zero hu0
      let c' : Fin (k + 1) → Fin r → F := fun i a =>
        if h : i.val < k then c ⟨i.val, h⟩ a else coef a
      refine ⟨r, by omega, e, c', horth, ?_, ?_⟩
      · intro i j
        by_cases hik : i.val < k
        · have hc' : c' i = c ⟨i.val, hik⟩ := by funext a; simp [c', hik]
          rw [hc']
          have hvi : v i = v (⟨i.val, hik⟩ : Fin k).castSucc := by congr 1
          rw [hvi]
          exact hspan ⟨i.val, hik⟩ j
        · have hik_eq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := i.isLt; simp; omega)
          have hc' : c' i = coef := by funext a; simp [c', hik]
          rw [hc', hik_eq]
          have hj0 : vk j -' linComb coef e j = zero := hu_eq0 j
          have := congrArg (fun z => z +' linComb coef e j) hj0
          rw [sub_add_cancel, zero_add] at this
          exact this
      · intro hfull; omega
    · -- Independent case: normalize `u` and append as `e_new` (`r + 1 ≤ k + 1`)!
      have hu_pos : zero <' normSq u := lt_of_le_of_ne (normSq_nonneg u) (Ne.symm hu0)
      have hnu_pos : zero <' norm u := sqrt_pos hu_pos
      let enew : Fin D → F := fun j => u j /' norm u
      have henew_unit : normSq enew = one := by
        unfold normSq dot enew
        calc finSum (fun j => (u j /' norm u) *' (u j /' norm u))
            = finSum (fun j => (u j *' u j) *' (inv (norm u) *' inv (norm u))) := by
                apply finSum_congr; intro j; unfold div; ac_rfl
          _ = normSq u *' (inv (norm u) *' inv (norm u)) := by rw [finSum_mul_right]; rfl
          _ = (norm u *' norm u) *' (inv (norm u) *' inv (norm u)) := by rw [← sq_norm u]; rfl
          _ = (norm u *' inv (norm u)) *' (norm u *' inv (norm u)) := by ac_rfl
          _ = one := by rw [mul_inv_cancel _ (ne_of_gt hnu_pos), one_mul]
      have henew_orth : ∀ a : Fin r, dot enew (e a) = zero := by
        intro a
        unfold dot enew
        calc finSum (fun j => (u j /' norm u) *' e a j)
            = finSum (fun j => (u j *' e a j) *' inv (norm u)) := by
                apply finSum_congr; intro j; unfold div; ac_rfl
          _ = dot u (e a) *' inv (norm u) := finSum_mul_right _ _
          _ = zero := by rw [hu_orth a, zero_mul]
      let e' : Fin (r + 1) → Fin D → F := fun a =>
        if h : a.val < r then e ⟨a.val, h⟩ else enew
      let c' : Fin (k + 1) → Fin (r + 1) → F := fun i a =>
        if hi : i.val < k then
          if ha : a.val < r then c ⟨i.val, hi⟩ ⟨a.val, ha⟩ else zero
        else
          if ha : a.val < r then coef ⟨a.val, ha⟩ else norm u
      refine ⟨r + 1, by omega, e', c', ?_, ?_, ?_⟩
      · intro a b
        by_cases ha : a.val < r <;> by_cases hb : b.val < r
        · simp only [e', ha, hb, ↓reduceDIte]
          rw [horth ⟨a.val, ha⟩ ⟨b.val, hb⟩]
          by_cases hab : a = b
          · subst hab; simp
          · have hne : (⟨a.val, ha⟩ : Fin r) ≠ ⟨b.val, hb⟩ := fun h =>
              hab (Fin.ext (by simpa using congrArg Fin.val h))
            rw [if_neg hne, if_neg hab]
        · have hne : a ≠ b := fun h => hb (h ▸ ha)
          simp only [e', ha, hb, ↓reduceDIte, if_neg hne]
          rw [dot_comm]; exact henew_orth ⟨a.val, ha⟩
        · have hne : a ≠ b := fun h => ha (h.symm ▸ hb)
          simp only [e', ha, hb, ↓reduceDIte, if_neg hne]
          exact henew_orth ⟨b.val, hb⟩
        · have hab : a = b := Fin.ext (by have := a.isLt; have := b.isLt; omega)
          simp only [e', ha, hb, ↓reduceDIte, if_pos hab]
          exact henew_unit
      · intro i j
        unfold linComb finSum
        dsimp only
        by_cases hik : i.val < k
        · have hlast : c' i ⟨r, Nat.lt_succ_self r⟩ *' e' ⟨r, Nat.lt_succ_self r⟩ j = zero := by
            simp [c', hik, zero_mul]
          rw [hlast, add_zero]
          have hprev : finSum (fun a : Fin r => c' i a.castSucc *' e' a.castSucc j) =
              linComb (c ⟨i.val, hik⟩) e j := by
            unfold linComb
            apply finSum_congr; intro a
            simp [c', e', hik, a.isLt]
          rw [hprev]
          have hvi : v i = v (⟨i.val, hik⟩ : Fin k).castSucc := by congr 1
          rw [hvi]
          exact hspan ⟨i.val, hik⟩ j
        · have hik_eq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := i.isLt; simp; omega)
          have hlast : c' i ⟨r, Nat.lt_succ_self r⟩ *' e' ⟨r, Nat.lt_succ_self r⟩ j = u j := by
            simp only [c', e', hik, Nat.lt_irrefl, ↓reduceDIte]
            show norm u *' (u j /' norm u) = u j
            unfold div
            calc norm u *' (u j *' inv (norm u))
                = u j *' (norm u *' inv (norm u)) := by ac_rfl
              _ = u j := by rw [mul_inv_cancel _ (ne_of_gt hnu_pos), mul_one]
          have hprev : finSum (fun a : Fin r => c' i a.castSucc *' e' a.castSucc j) =
              linComb coef e j := by
            unfold linComb
            apply finSum_congr; intro a
            simp [c', e', hik, a.isLt]
          rw [hlast, hprev, hik_eq]
          show vk j = linComb coef e j +' (vk j -' linComb coef e j)
          rw [add_comm, sub_add_cancel]
      · intro hfull
        have hrk : r = k := by omega
        obtain ⟨hupper, hdiag⟩ := htri hrk
        constructor
        · intro i a hia
          by_cases hik : i.val < k
          · by_cases har : a.val < r
            · simp only [c', hik, har, ↓reduceDIte]
              exact hupper ⟨i.val, hik⟩ ⟨a.val, har⟩ hia
            · simp only [c', hik, har, ↓reduceDIte]
          · have := a.isLt; omega
        · intro i
          by_cases hik : i.val < k
          · have hir : i.val < r := by omega
            simp only [c', hik, hir, ↓reduceDIte]
            exact hdiag ⟨i.val, hik⟩
          · have hir : ¬ (i.val < r) := by omega
            simp only [c', hik, hir, ↓reduceDIte]
            exact hnu_pos

/-- **Lemma 1.2 (Forward Substitution for Lower-Triangular Positive-Diagonal Systems)**:
    Given `R : Fin m → Fin m → F` with `R i j = 0` for `i < j` and `0 < R i i`,
    and any `b : Fin m → F`, there exists `z : Fin m → F` with `dot z (R r) = b r` for all `r`. -/
theorem triangular_forward_solve {m : Nat} (R : Fin m → Fin m → F)
    (hlower : ∀ i j : Fin m, i.val < j.val → R i j = zero)
    (hdiag : ∀ i : Fin m, zero <' R i i)
    (b : Fin m → F) :
    ∃ z : Fin m → F, ∀ r : Fin m, dot z (R r) = b r := by
  induction m with
  | zero => exact ⟨Fin.elim0, fun r => Fin.elim0 r⟩
  | succ k ih =>
    let R' : Fin k → Fin k → F := fun i j => R i.castSucc j.castSucc
    have hlower' : ∀ i j : Fin k, i.val < j.val → R' i j = zero :=
      fun i j hij => hlower i.castSucc j.castSucc hij
    have hdiag' : ∀ i : Fin k, zero <' R' i i :=
      fun i => hdiag i.castSucc
    obtain ⟨z', hz'⟩ := ih R' hlower' hdiag' (fun i => b i.castSucc)
    let klast : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
    let prevSum : F := finSum (fun a : Fin k => z' a *' R klast a.castSucc)
    let zk : F := (b klast -' prevSum) /' R klast klast
    let z : Fin (k + 1) → F := fun a => if h : a.val < k then z' ⟨a.val, h⟩ else zk
    refine ⟨z, ?_⟩
    intro r
    unfold dot finSum
    dsimp only
    have hprev : finSum (fun a : Fin k => z a.castSucc *' R r a.castSucc) =
        finSum (fun a : Fin k => z' a *' R r a.castSucc) := by
      apply finSum_congr; intro a; simp [z, a.isLt]
    rw [hprev]
    by_cases hrk : r.val < k
    · have hzero : R r klast = zero := hlower r klast hrk
      rw [hzero, mul_zero, add_zero]
      have hrr : R r = R (⟨r.val, hrk⟩ : Fin k).castSucc := by congr 1
      have hbr : b r = b (⟨r.val, hrk⟩ : Fin k).castSucc := by congr 1
      rw [hrr, hbr]
      exact hz' ⟨r.val, hrk⟩
    · have hr : r = klast := Fin.ext (by have := r.isLt; simp [klast]; omega)
      subst hr
      have hzk : z klast = zk := by simp [z, klast]
      rw [hzk]
      have hRpos := hdiag klast
      have hmul : zk *' R klast klast = b klast -' prevSum := by
        unfold zk div
        rw [mul_assoc, inv_mul_cancel _ (ne_of_gt hRpos), mul_one]
      rw [hmul]
      show prevSum +' (b klast -' prevSum) = b klast
      rw [add_comm, sub_add_cancel]

/-- **Lemma 1.3 (Exact Positive Quadratic Ray Lift to the Unit Sphere `S^(m-1)`)**:
    Given `q z : Fin m → F` with `normSq q ≤ 1` and `0 < normSq z`, there exists `t ≥ 0`
    such that `normSq (q + t • z) = 1`. -/
theorem sphere_ray_lift {m : Nat} (q z : Fin m → F)
    (hq : normSq q ≤' one) (hz : zero <' normSq z) :
    ∃ t : F, zero ≤' t ∧ normSq (fun j => q j +' t *' z j) = one := by
  let b : F := dot q z
  let a : F := normSq z
  let slack : F := one -' normSq q
  have hslack : zero ≤' slack := by
    have := add_le_add_right (neg (normSq q)) hq
    rwa [add_neg] at this
  let disc : F := sq b +' a *' slack
  have hdisc_ge : sq b ≤' disc := by
    have hprod : zero ≤' a *' slack := mul_nonneg (le_of_lt hz) hslack
    have := add_le_add_left (sq b) hprod
    rwa [add_zero] at this
  have hdisc_nonneg : zero ≤' disc := le_trans (sq_nonneg b) hdisc_ge
  let s : F := sqrt disc
  have hs_nonneg : zero ≤' s := sqrt_nonneg hdisc_nonneg
  have hs_sq : sq s = disc := sq_sqrt hdisc_nonneg
  let t : F := (s -' b) /' a
  have ht_nonneg : zero ≤' t := by
    have hb_le_s : b ≤' s := by
      rcases lt_trichotomy b zero with hlt | heq | hgt
      · exact le_trans (le_of_lt hlt) hs_nonneg
      · rw [heq]; exact hs_nonneg
      · exact le_of_sq_le_sq (by rw [hs_sq]; exact hdisc_ge) (le_of_lt hgt) hs_nonneg
    have hnum : zero ≤' s -' b := by
      have := add_le_add_right (neg b) hb_le_s
      rwa [add_neg] at this
    exact mul_nonneg hnum (le_of_lt (inv_pos hz))
  refine ⟨t, ht_nonneg, ?_⟩
  rw [normSq_add]
  have hdot_tz : dot q (fun j => t *' z j) = t *' b := dot_smul_right t q z
  have hnorm_tz : normSq (fun j => t *' z j) = sq t *' a := by
    unfold normSq dot
    calc finSum (fun j => (t *' z j) *' (t *' z j))
        = finSum (fun j => (t *' t) *' (z j *' z j)) := by
            apply finSum_congr; intro j; ac_rfl
      _ = sq t *' a := finSum_mul_left _ _
  rw [hdot_tz, hnorm_tz]
  have hta : t *' a = s -' b := by
    unfold t div
    rw [mul_assoc, inv_mul_cancel _ (ne_of_gt hz), mul_one]
  -- `normSq q + 2 (t b) + t^2 a = normSq q + t (2 b + t a) = normSq q + ((s - b)/a) (s + b) = normSq q + (s^2 - b^2)/a = 1`!
  have hquad : ofNat (F := F) 2 *' (t *' b) +' sq t *' a = t *' (ofNat 2 *' b +' t *' a) := by
    unfold sq; rw [left_distrib]; ac_rfl
  have hsum : ofNat (F := F) 2 *' b +' (s -' b) = s +' b := by
    rw [two_mul]
    unfold sub
    calc (b +' b) +' (s +' neg b) = (s +' b) +' (b +' neg b) := by ac_rfl
      _ = s +' b := by rw [add_neg, add_zero]
  have hdiff_sq : (s -' b) *' (s +' b) = sq s -' sq b := by
    unfold sq sub
    rw [left_distrib, right_distrib, right_distrib, neg_mul, neg_mul]
    calc (s *' s +' neg (b *' s)) +' (s *' b +' neg (b *' b))
        = (s *' s +' neg (b *' b)) +' (s *' b +' neg (s *' b)) := by rw [mul_comm b s]; ac_rfl
      _ = s *' s +' neg (b *' b) := by rw [add_neg, add_zero]
  have hs_sub : sq s -' sq b = a *' slack := by
    rw [hs_sq]; unfold disc
    rw [add_comm, add_sub_cancel]
  calc normSq q +' ofNat 2 *' (t *' b) +' sq t *' a
      = normSq q +' (ofNat 2 *' (t *' b) +' sq t *' a) := by ac_rfl
    _ = normSq q +' t *' (ofNat 2 *' b +' t *' a) := by rw [hquad]
    _ = normSq q +' ((s -' b) /' a) *' (s +' b) := by rw [hta, hsum]
    _ = normSq q +' ((s -' b) *' (s +' b)) *' inv a := by unfold div; ac_rfl
    _ = normSq q +' (a *' slack) *' inv a := by rw [hdiff_sq, hs_sub]
    _ = normSq q +' slack := by
        have : (a *' slack) *' inv a = slack := by
          calc (a *' slack) *' inv a = slack *' (a *' inv a) := by ac_rfl
            _ = slack := by rw [mul_inv_cancel _ (ne_of_gt hz), mul_one]
        rw [this]
    _ = one := by unfold slack; rw [add_comm, sub_add_cancel]

/-- **Theorem 1.1 (Universal Exact Dimension Collapse `D ≤ m`)**:
    For EVERY weighted wire matching `(L, w)` (`w_ℓ ≥ 0`), EVERY `m ≥ 1` competing
    cut family `M : Fin m → Fin L → F` (arbitrary real entries!), EVERY ambient
    Hilbert-space dimension `D`, and EVERY unit-sphere placement `p : Fin L → Fin D → F`,
    there exists an explicit unit-sphere placement `p' : Fin L → Fin m → F` in `ℝ^m`
    such that
      `‖v_r(p)‖_2 ≤ ‖v_r(p')‖_2`
    holds SIMULTANEOUSLY for EVERY competing bank `r : Fin m`! -/
theorem universal_dimension_collapse_to_m {L m D : Nat} (hm : 1 ≤ m)
    (w : Fin L → F) (hw : ∀ ℓ, zero ≤' w ℓ)
    (M : Fin m → Fin L → F)
    (p : Fin L → Fin D → F) (hunit : ∀ ℓ, normSq (p ℓ) = one) :
    ∃ p' : Fin L → Fin m → F,
      (∀ ℓ, normSq (p' ℓ) = one) ∧
      (∀ r : Fin m, norm (bankVector w (M r) p) ≤' norm (bankVector w (M r) p')) := by
  let v : Fin m → Fin D → F := fun r => bankVector w (M r) p
  obtain ⟨k, hk, e, c, horth, hspan, htri⟩ := gram_schmidt_triangular v
  -- Projected vectors `q ℓ : Fin k → F` with `normSq (q ℓ) ≤ 1` and `v_r(q) = c r`!
  let q : Fin L → Fin k → F := fun ℓ a => dot (p ℓ) (e a)
  have hq_ball : ∀ ℓ : Fin L, normSq (q ℓ) ≤' one := by
    intro ℓ
    have hb := bessel_orthonormal e horth (p ℓ)
    rw [hunit ℓ] at hb
    exact hb
  have hv_proj : ∀ (r : Fin m) (a : Fin k), bankVector w (M r) q a = c r a := by
    intro r a
    unfold bankVector q
    calc finSum (fun ℓ => w ℓ *' M r ℓ *' dot (p ℓ) (e a))
        = finSum (fun ℓ => finSum (fun j => w ℓ *' M r ℓ *' (p ℓ j *' e a j))) := by
            apply finSum_congr; intro ℓ; unfold dot; rw [← finSum_mul_left]
      _ = finSum (fun j => finSum (fun ℓ => w ℓ *' M r ℓ *' (p ℓ j *' e a j))) := finSum_comm _
      _ = dot (v r) (e a) := by
            unfold dot v bankVector
            apply finSum_congr; intro j
            rw [← finSum_mul_right]
            apply finSum_congr; intro ℓ; ac_rfl
      _ = dot (linComb (c r) e) (e a) := by
            unfold dot; apply finSum_congr; intro j; rw [hspan r j]
      _ = c r a := by
            rw [dot_linComb_left]
            rw [finSum_single a _ (fun b hne => by rw [horth b a, if_neg hne, mul_zero])]
            rw [horth a a, if_pos rfl, mul_one]
  have hv_normSq : ∀ r : Fin m, normSq (v r) = normSq (c r) := by
    intro r
    have heq : v r = linComb (c r) e := funext (hspan r)
    rw [heq]
    exact dot_linComb_orthonormal e horth (c r) (c r)
  by_cases hlt : k < m
  · -- Case A (`k < m`): append radial slack `√(1 - ‖q_ℓ‖^2)` in orthogonal coordinate `k`!
    let p' : Fin L → Fin m → F := fun ℓ a =>
      if h : a.val < k then q ℓ ⟨a.val, h⟩
      else if a.val = k then sqrt (one -' normSq (q ℓ))
      else zero
    refine ⟨p', ?_, ?_⟩
    · intro ℓ
      unfold normSq dot
      have hsplit : finSum (fun a : Fin m => p' ℓ a *' p' ℓ a) =
          finSum (fun a : Fin m => if a.val < k then p' ℓ a *' p' ℓ a else zero) +'
          finSum (fun a : Fin m => if a.val = k then p' ℓ a *' p' ℓ a else zero) := by
        rw [← finSum_add]
        apply finSum_congr; intro a
        by_cases ha : a.val < k
        · have hne : a.val ≠ k := by omega
          simp [ha, hne, add_zero]
        · by_cases hae : a.val = k
          · simp [hae, zero_add]
          · simp [ha, hae, p', zero_mul, add_zero]
      rw [hsplit]
      have hpart1 : finSum (fun a : Fin m => if a.val < k then p' ℓ a *' p' ℓ a else zero) = normSq (q ℓ) := by
        have hgen : ∀ (n : Nat) (hn : k ≤ n) (g : Fin k → F),
            finSum (fun a : Fin n => if h : a.val < k then g ⟨a.val, h⟩ else zero) = finSum g := by
          intro n; induction n with
          | zero => intro hn g; have hk0 : k = 0 := by omega
                    subst hk0; rfl
          | succ n' ihn =>
            intro hn g
            show finSum (fun a : Fin n' => if h : a.val < k then g ⟨a.val, h⟩ else zero) +'
                 (if h : n' < k then g ⟨n', h⟩ else zero) = finSum g
            by_cases hkn : k ≤ n'
            · have hlast : ¬ (n' < k) := by omega
              simp only [hlast, ↓reduceDIte, add_zero]
              exact ihn hkn g
            · have hkeq : k = n' + 1 := by omega
              subst hkeq
              have hlast : n' < n' + 1 := Nat.lt_succ_self n'
              simp only [hlast, ↓reduceDIte]
              show finSum (fun a : Fin n' => if h : a.val < n' + 1 then g ⟨a.val, h⟩ else zero) +' g ⟨n', hlast⟩ =
                   finSum (fun a : Fin n' => g a.castSucc) +' g ⟨n', hlast⟩
              congr 1
              apply finSum_congr; intro a
              have ha : a.val < n' + 1 := Nat.lt_succ_of_lt a.isLt
              simp only [ha, ↓reduceDIte]; rfl
        have hrew : (fun a : Fin m => if a.val < k then p' ℓ a *' p' ℓ a else zero) =
            (fun a : Fin m => if h : a.val < k then q ℓ ⟨a.val, h⟩ *' q ℓ ⟨a.val, h⟩ else zero) := by
          funext a; by_cases ha : a.val < k <;> simp [ha, p']
        rw [hrew]
        exact hgen m (by omega) (fun a => q ℓ a *' q ℓ a)
      have hpart2 : finSum (fun a : Fin m => if a.val = k then p' ℓ a *' p' ℓ a else zero) = one -' normSq (q ℓ) := by
        let ak : Fin m := ⟨k, hlt⟩
        rw [finSum_single ak _ (fun a hne => by
          have : a.val ≠ k := fun h => hne (Fin.ext h)
          simp [this])]
        have hnotlt : ¬ (k < k) := Nat.lt_irrefl k
        simp only [ak, p', hnotlt, ↓reduceDIte, ↓reduceIte]
        have hslack : zero ≤' one -' normSq (q ℓ) := by
          have := add_le_add_right (neg (normSq (q ℓ))) (hq_ball ℓ)
          rwa [add_neg] at this
        exact sq_sqrt hslack
      rw [hpart1, hpart2, add_comm, sub_add_cancel]
    · intro r
      apply le_of_sq_le_sq _ (norm_nonneg _) (norm_nonneg _)
      rw [sq_norm, sq_norm, hv_normSq r]
      -- `normSq (c r)` equals the first `k` coordinates of `normSq (bankVector w (M r) p')`!
      have hgen_ge : ∀ (n : Nat) (hn : k ≤ n) (f : Fin n → F),
          finSum (fun a : Fin k => sq (f ⟨a.val, by omega⟩)) ≤' normSq f := by
        intro n; induction n with
        | zero => intro hn f; have hk0 : k = 0 := by omega
                  subst hk0; exact le_refl zero
        | succ n' ihn =>
          intro hn f
          show finSum (fun a : Fin k => sq (f ⟨a.val, by omega⟩)) ≤'
               normSq (fun a : Fin n' => f a.castSucc) +' sq (f ⟨n', Nat.lt_succ_self n'⟩)
          by_cases hkn : k ≤ n'
          · have hrec := ihn hkn (fun a : Fin n' => f a.castSucc)
            have hlast : zero ≤' sq (f ⟨n', Nat.lt_succ_self n'⟩) := sq_nonneg _
            have := add_le_add hrec hlast
            rwa [add_zero] at this
          · have hkeq : k = n' + 1 := by omega
            subst hkeq
            exact le_refl _
      have hfirst : finSum (fun a : Fin k => sq (bankVector w (M r) p' ⟨a.val, by omega⟩)) = normSq (c r) := by
        unfold normSq dot
        apply finSum_congr; intro a
        have hcoord : bankVector w (M r) p' ⟨a.val, by omega⟩ = c r a := by
          rw [← hv_proj r a]
          unfold bankVector
          apply finSum_congr; intro ℓ
          simp [p', a.isLt]
        rw [hcoord]; rfl
      rw [← hfirst]
      exact hgen_ge m (by omega) (bankVector w (M r) p')
  · -- Case B (`k = m`): `c` is lower-triangular with strictly positive diagonal!
    have hkm : k = m := by omega
    subst k
    obtain ⟨hupper, hdiag⟩ := htri rfl
    -- Normalize each row `c r` to unit bank direction `d r = c r / norm (c r)`
    have hcr_pos : ∀ r : Fin m, zero <' norm (c r) := by
      intro r
      have hdiag_pos := hdiag r
      have hsq_pos : zero <' sq (c r r) := mul_pos hdiag_pos hdiag_pos
      have hle : sq (c r r) ≤' normSq (c r) := by
        unfold normSq dot
        have hsplit : finSum (fun a : Fin m => c r a *' c r a) =
            finSum (fun a : Fin m => if a = r then sq (c r r) else zero) +'
            finSum (fun a : Fin m => if a = r then zero else sq (c r a)) := by
          rw [← finSum_add]
          apply finSum_congr; intro a
          by_cases har : a = r <;> simp [har, sq, add_zero, zero_add]
        rw [hsplit]
        rw [finSum_single r _ (fun a hne => by simp [hne])]
        simp only [↓reduceIte]
        have hrest : zero ≤' finSum (fun a : Fin m => if a = r then zero else sq (c r a)) := by
          apply finSum_nonneg; intro a
          by_cases har : a = r
          · simp [har]; exact le_refl zero
          · simp [har]; exact sq_nonneg (c r a)
        have := add_le_add_left (sq (c r r)) hrest
        rwa [add_zero] at this
      exact sqrt_pos (lt_of_lt_of_le hsq_pos hle)
    let d : Fin m → Fin m → F := fun r a => c r a /' norm (c r)
    have hd_unit : ∀ r : Fin m, normSq (d r) = one := by
      intro r
      unfold normSq dot d
      have hnr := hcr_pos r
      calc finSum (fun a => (c r a /' norm (c r)) *' (c r a /' norm (c r)))
          = finSum (fun a => (c r a *' c r a) *' (inv (norm (c r)) *' inv (norm (c r)))) := by
              apply finSum_congr; intro a; unfold div; ac_rfl
        _ = normSq (c r) *' (inv (norm (c r)) *' inv (norm (c r))) := by rw [finSum_mul_right]; rfl
        _ = (norm (c r) *' norm (c r)) *' (inv (norm (c r)) *' inv (norm (c r))) := by rw [← sq_norm (c r)]; rfl
        _ = (norm (c r) *' inv (norm (c r))) *' (norm (c r) *' inv (norm (c r))) := by ac_rfl
        _ = one := by rw [mul_inv_cancel _ (ne_of_gt hnr), one_mul]
    have hd_lower : ∀ i j : Fin m, i.val < j.val → d i j = zero := by
      intro i j hij
      unfold d div
      rw [hupper i j hij, zero_mul]
    have hd_diag : ∀ i : Fin m, zero <' d i i := by
      intro i
      unfold d div
      exact mul_pos (hdiag i) (inv_pos (hcr_pos i))
    -- For each wire `ℓ`, lift `q ℓ` along `z_ℓ` satisfying `dot z_ℓ (d r) = M r ℓ`!
    have hlift : ∀ ℓ : Fin L, ∃ pℓ : Fin m → F,
        normSq pℓ = one ∧
        ∀ r : Fin m, M r ℓ *' dot (q ℓ) (d r) ≤' M r ℓ *' dot pℓ (d r) := by
      intro ℓ
      obtain ⟨zℓ, hzℓ⟩ := triangular_forward_solve d hd_lower hd_diag (fun r => M r ℓ)
      by_cases hz0 : normSq zℓ = zero
      · -- Then `zℓ = 0`, so `M r ℓ = dot zℓ (d r) = 0` for EVERY `r`! Pick standard `e_0`!
        have hz_eq0 := eq_zero_of_normSq_eq_zero hz0
        have hM0 : ∀ r : Fin m, M r ℓ = zero := by
          intro r
          rw [← hzℓ r]
          unfold dot
          calc finSum (fun a => zℓ a *' d r a)
              = finSum (fun _ : Fin m => zero (F := F)) := finSum_congr (fun a => by rw [hz_eq0 a, zero_mul])
            _ = zero := finSum_zero
        let e0 : Fin m → F := fun a => if a.val = 0 then one else zero
        refine ⟨e0, ?_, ?_⟩
        · unfold normSq dot e0
          let a0 : Fin m := ⟨0, hm⟩
          rw [finSum_single a0 _ (fun a hne => by
            have : a.val ≠ 0 := fun h => hne (Fin.ext h)
            simp [this, zero_mul])]
          simp [a0, one_mul]
        · intro r; rw [hM0 r, zero_mul, zero_mul]; exact le_refl zero
      · have hz_pos : zero <' normSq zℓ := lt_of_le_of_ne (normSq_nonneg zℓ) (Ne.symm hz0)
        obtain ⟨t, ht_nonneg, ht_unit⟩ := sphere_ray_lift (q ℓ) zℓ (hq_ball ℓ) hz_pos
        refine ⟨fun a => q ℓ a +' t *' zℓ a, ht_unit, ?_⟩
        intro r
        rw [dot_add_left, dot_smul_left, hzℓ r, left_distrib]
        have hterm : zero ≤' M r ℓ *' (t *' M r ℓ) := by
          have : M r ℓ *' (t *' M r ℓ) = t *' sq (M r ℓ) := by unfold sq; ac_rfl
          rw [this]
          exact mul_nonneg ht_nonneg (sq_nonneg (M r ℓ))
        have := add_le_add_left (M r ℓ *' dot (q ℓ) (d r)) hterm
        rwa [add_zero] at this
    -- Assemble `p' : Fin L → Fin m → F` via `Classical.choose`
    let p' : Fin L → Fin m → F := fun ℓ => Classical.choose (hlift ℓ)
    have hp'_unit : ∀ ℓ, normSq (p' ℓ) = one := fun ℓ => (Classical.choose_spec (hlift ℓ)).1
    have hp'_mono : ∀ ℓ r, M r ℓ *' dot (q ℓ) (d r) ≤' M r ℓ *' dot (p' ℓ) (d r) :=
      fun ℓ => (Classical.choose_spec (hlift ℓ)).2
    refine ⟨p', hp'_unit, ?_⟩
    intro r
    -- `norm (v r) = norm (c r) = dot (c r) (d r) = dot (bankVector q) (d r) ≤ dot (bankVector p') (d r) ≤ norm (bankVector p')`!
    have hnorm_eq : norm (v r) = norm (c r) := by unfold norm; rw [hv_normSq r]
    rw [hnorm_eq]
    have hdot_cr : dot (c r) (d r) = norm (c r) := by
      unfold dot d div
      calc finSum (fun a => c r a *' (c r a *' inv (norm (c r))))
          = finSum (fun a => (c r a *' c r a) *' inv (norm (c r))) := by
              apply finSum_congr; intro a; ac_rfl
        _ = normSq (c r) *' inv (norm (c r)) := by rw [finSum_mul_right]; rfl
        _ = (norm (c r) *' norm (c r)) *' inv (norm (c r)) := by rw [← sq_norm (c r)]; rfl
        _ = norm (c r) := by rw [mul_assoc, mul_inv_cancel _ (ne_of_gt (hcr_pos r)), mul_one]
    have hdot_bank : ∀ (P : Fin L → Fin m → F),
        dot (bankVector w (M r) P) (d r) = finSum (fun ℓ => w ℓ *' (M r ℓ *' dot (P ℓ) (d r))) := by
      intro P
      unfold dot bankVector
      calc finSum (fun a => finSum (fun ℓ => w ℓ *' M r ℓ *' P ℓ a) *' d r a)
          = finSum (fun a => finSum (fun ℓ => w ℓ *' M r ℓ *' P ℓ a *' d r a)) := by
              apply finSum_congr; intro a; rw [← finSum_mul_right]
        _ = finSum (fun ℓ => finSum (fun a => w ℓ *' M r ℓ *' P ℓ a *' d r a)) := finSum_comm _
        _ = finSum (fun ℓ => w ℓ *' (M r ℓ *' finSum (fun a => P ℓ a *' d r a))) := by
              apply finSum_congr; intro ℓ
              rw [← finSum_mul_left, ← finSum_mul_left]
              apply finSum_congr; intro a; ac_rfl
    have hstep1 : norm (c r) ≤' dot (bankVector w (M r) p') (d r) := by
      rw [← hdot_cr]
      have hcr_eq : c r = bankVector w (M r) q := funext (fun a => (hv_proj r a).symm)
      rw [hcr_eq, hdot_bank q, hdot_bank p']
      apply finSum_le_finSum; intro ℓ
      exact mul_le_mul_of_nonneg_left (hp'_mono ℓ r) (hw ℓ)
    have hstep2 : dot (bankVector w (M r) p') (d r) ≤' norm (bankVector w (M r) p') := by
      have hcs := dot_le_norm_mul_norm (bankVector w (M r) p') (d r)
      have hnd : norm (d r) = one := by unfold norm; rw [hd_unit r, sqrt_one]
      rwa [hnd, mul_one] at hcs
    exact le_trans hstep1 hstep2

/-- **Theorem 1.1b (Isometric Embedding into `ℝ^L`)**:
    Every antipodal unit-sphere placement `p : Fin L → Fin D → F` in ANY dimension `D`
    embeds isometrically into `ℝ^L` preserving EVERY pairwise inner product and EVERY
    bank squared norm identically! -/
theorem universal_dimension_collapse_to_L {L m D : Nat}
    (w : Fin L → F) (M : Fin m → Fin L → F)
    (p : Fin L → Fin D → F) (hunit : ∀ ℓ, normSq (p ℓ) = one) :
    ∃ p' : Fin L → Fin L → F,
      (∀ ℓ, normSq (p' ℓ) = one) ∧
      (∀ ℓ ℓ', dot (p' ℓ) (p' ℓ') = dot (p ℓ) (p ℓ')) ∧
      (∀ r : Fin m, normSq (bankVector w (M r) p') = normSq (bankVector w (M r) p)) := by
  obtain ⟨k, hk, e, c, horth, hspan, _⟩ := gram_schmidt_triangular p
  let p' : Fin L → Fin L → F := fun ℓ a =>
    if h : a.val < k then c ℓ ⟨a.val, h⟩ else zero
  have hdot : ∀ ℓ ℓ', dot (p' ℓ) (p' ℓ') = dot (p ℓ) (p ℓ') := by
    intro ℓ ℓ'
    have hgen : ∀ (n : Nat) (hn : k ≤ n) (g : Fin k → F),
        finSum (fun a : Fin n => if h : a.val < k then g ⟨a.val, h⟩ else zero) = finSum g := by
      intro n; induction n with
      | zero => intro hn g; have hk0 : k = 0 := by omega
                subst hk0; rfl
      | succ n' ihn =>
        intro hn g
        show finSum (fun a : Fin n' => if h : a.val < k then g ⟨a.val, h⟩ else zero) +'
             (if h : n' < k then g ⟨n', h⟩ else zero) = finSum g
        by_cases hkn : k ≤ n'
        · have hlast : ¬ (n' < k) := by omega
          simp only [hlast, ↓reduceDIte, add_zero]
          exact ihn hkn g
        · have hkeq : k = n' + 1 := by omega
          subst hkeq
          have hlast : n' < n' + 1 := Nat.lt_succ_self n'
          simp only [hlast, ↓reduceDIte]
          show finSum (fun a : Fin n' => if h : a.val < n' + 1 then g ⟨a.val, h⟩ else zero) +' g ⟨n', hlast⟩ =
               finSum (fun a : Fin n' => g a.castSucc) +' g ⟨n', hlast⟩
          congr 1; apply finSum_congr; intro a
          have ha : a.val < n' + 1 := Nat.lt_succ_of_lt a.isLt
          simp only [ha, ↓reduceDIte]; rfl
    have h1 : dot (p' ℓ) (p' ℓ') = dot (c ℓ) (c ℓ') := by
      unfold dot
      have hrew : (fun a : Fin L => p' ℓ a *' p' ℓ' a) =
          (fun a : Fin L => if h : a.val < k then c ℓ ⟨a.val, h⟩ *' c ℓ' ⟨a.val, h⟩ else zero) := by
        funext a; by_cases ha : a.val < k <;> simp [ha, p', zero_mul]
      rw [hrew]; exact hgen L hk (fun a => c ℓ a *' c ℓ' a)
    have h2 : dot (p ℓ) (p ℓ') = dot (c ℓ) (c ℓ') := by
      have hp1 : p ℓ = linComb (c ℓ) e := funext (hspan ℓ)
      have hp2 : p ℓ' = linComb (c ℓ') e := funext (hspan ℓ')
      rw [hp1, hp2]
      exact dot_linComb_orthonormal e horth (c ℓ) (c ℓ')
    rw [h1, h2]
  refine ⟨p', fun ℓ => by unfold normSq; rw [hdot ℓ ℓ]; exact hunit ℓ, hdot, ?_⟩
  intro r
  have hexpand : ∀ {D' : Nat} (P : Fin L → Fin D' → F),
      normSq (bankVector w (M r) P) =
        finSum (fun ℓ => finSum (fun ℓ' => w ℓ *' M r ℓ *' (w ℓ' *' M r ℓ') *' dot (P ℓ) (P ℓ'))) := by
    intro D' P
    unfold normSq dot bankVector
    calc finSum (fun j => finSum (fun ℓ => w ℓ *' M r ℓ *' P ℓ j) *' finSum (fun ℓ' => w ℓ' *' M r ℓ' *' P ℓ' j))
        = finSum (fun j => finSum (fun ℓ => finSum (fun ℓ' =>
            w ℓ *' M r ℓ *' (w ℓ' *' M r ℓ') *' (P ℓ j *' P ℓ' j)))) := by
            apply finSum_congr; intro j
            rw [← finSum_mul_right]
            apply finSum_congr; intro ℓ
            rw [← finSum_mul_left]
            apply finSum_congr; intro ℓ'; ac_rfl
      _ = finSum (fun ℓ => finSum (fun j => finSum (fun ℓ' =>
            w ℓ *' M r ℓ *' (w ℓ' *' M r ℓ') *' (P ℓ j *' P ℓ' j)))) := finSum_comm _
      _ = finSum (fun ℓ => finSum (fun ℓ' => finSum (fun j =>
            w ℓ *' M r ℓ *' (w ℓ' *' M r ℓ') *' (P ℓ j *' P ℓ' j)))) :=
            finSum_congr (fun _ => finSum_comm _)
      _ = finSum (fun ℓ => finSum (fun ℓ' =>
            w ℓ *' M r ℓ *' (w ℓ' *' M r ℓ') *' finSum (fun j => P ℓ j *' P ℓ' j))) :=
            finSum_congr (fun _ => finSum_congr (fun _ => finSum_mul_left _ _))
  rw [hexpand p', hexpand p]
  apply finSum_congr; intro ℓ
  apply finSum_congr; intro ℓ'
  rw [hdot ℓ ℓ']

/-- **Corollary 1.1c (Exact Universal Compression into Dimension `min m L`)**:
    For EVERY `L ≥ 1`, `m ≥ 1`, `w ≥ 0`, `M`, and EVERY Hilbert-space placement in `ℝ^D`,
    there exists a unit-sphere placement in `ℝ^(min m L)` that is simultaneously at least
    as strong on every single competing bank `r : Fin m`. -/
theorem universal_dimension_collapse_min_m_L {L m D : Nat} (hm : 1 ≤ m)
    (w : Fin L → F) (hw : ∀ ℓ, zero ≤' w ℓ)
    (M : Fin m → Fin L → F)
    (p : Fin L → Fin D → F) (hunit : ∀ ℓ, normSq (p ℓ) = one) :
    ∃ p' : Fin L → Fin (min m L) → F,
      (∀ ℓ, normSq (p' ℓ) = one) ∧
      (∀ r : Fin m, norm (bankVector w (M r) p) ≤' norm (bankVector w (M r) p')) := by
  by_cases hle : m ≤ L
  · have hmin : min m L = m := Nat.min_eq_left hle
    rw [hmin]
    exact universal_dimension_collapse_to_m hm w hw M p hunit
  · have hmin : min m L = L := Nat.min_eq_right (by omega)
    rw [hmin]
    obtain ⟨p', hunit', _, hnormSq⟩ := universal_dimension_collapse_to_L w M p hunit
    refine ⟨p', hunit', fun r => by unfold norm; rw [hnormSq r]; exact le_refl _⟩

end DimensionCollapse

/-! ## 2. Complete Exact Characterization of ALL Weighted 2-Bank Cut Systems on `L` Wires -/

section TwoBankClassification

variable {F : Type} [OrderedSqrtField F]

/-- Discrete 5-class partition of a wire under two cuts `(M1, M2) ∈ {-1, 0, +1}^2`. -/
inductive TwoCutClass where
  | same   -- `M1 = M2 ≠ 0` (`(+,+)` or `(-,-)`)
  | opp    -- `M1 = -M2 ≠ 0` (`(+,-)` or `(-,+)`)
  | only1  -- `M1 ≠ 0, M2 = 0`
  | only2  -- `M1 = 0, M2 ≠ 0`
  | none   -- `M1 = 0, M2 = 0`
  deriving DecidableEq

/-- Signed pair for each wire class (`(s1, s2)` with `s1, s2 ∈ {-1, 0, +1}`). -/
def wireClassOf (s1 s2 : Bool × Bool) : TwoCutClass :=
  -- `(active, sign)`: `(true, true) = +1`, `(true, false) = -1`, `(false, _) = 0`
  match s1.1, s2.1 with
  | true, true   => if s1.2 == s2.2 then .same else .opp
  | true, false  => .only1
  | false, true  => .only2
  | false, false => .none

/-- Value in `F` of a signed cut entry encoded as `(active, isPos) : Bool × Bool`. -/
def cutVal (s : Bool × Bool) : F :=
  if s.1 then (if s.2 then one else neg one) else zero

/-- Positive part `max(x, 0)` in `OrderedSqrtField F` (using classical `le` decidability). -/
noncomputable def posPart (x : F) : F :=
  by classical exact if zero ≤' x then x else zero

theorem posPart_nonneg (x : F) : zero ≤' posPart x := by
  classical
  unfold posPart
  split
  · assumption
  · exact le_refl zero

theorem le_posPart (x : F) : x ≤' posPart x := by
  classical
  unfold posPart
  split
  · exact le_refl x
  · rename_i h
    rcases lt_trichotomy x zero with hlt | heq | hgt
    · exact le_of_lt hlt
    · rw [heq]; exact le_refl zero
    · exact False.elim (h (le_of_lt hgt))

theorem posPart_le_of_le {x y : F} (hy : zero ≤' y) (hxy : x ≤' y) : posPart x ≤' y := by
  classical
  unfold posPart
  split
  · exact hxy
  · exact hy

theorem bankVector_norm_le_weight {L D : Nat} (w : Fin L → F) (hw : ∀ ℓ, zero ≤' w ℓ)
    (act : Fin L → Bool) (s : Fin L → F)
    (hact0 : ∀ ℓ, act ℓ = false → s ℓ = zero)
    (hact1 : ∀ ℓ, act ℓ = true → sq (s ℓ) = one)
    (p : Fin L → Fin D → F) (hunit : ∀ ℓ, normSq (p ℓ) = one) :
    norm (bankVector w s p) ≤' finSum (fun ℓ => if act ℓ then w ℓ else zero) := by
  induction L with
  | zero =>
    have h0 : normSq (bankVector (F := F) w s p) = zero := by
      unfold normSq dot bankVector
      calc finSum (fun _ : Fin D => zero *' zero (F := F))
          = finSum (fun _ : Fin D => zero (F := F)) := finSum_congr (fun _ => mul_zero zero)
        _ = zero := finSum_zero
    unfold norm; rw [h0, sqrt_zero]; exact le_refl zero
  | succ n ih =>
    let w' : Fin n → F := fun i => w i.castSucc
    let act' : Fin n → Bool := fun i => act i.castSucc
    let s' : Fin n → F := fun i => s i.castSucc
    let p' : Fin n → Fin D → F := fun i => p i.castSucc
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    have hsplit : bankVector w s p = fun j =>
        bankVector w' s' p' j +' (w last *' s last *' p last j) := by
      funext j; unfold bankVector; rfl
    rw [hsplit]
    have htri := norm_add_le (bankVector w' s' p') (fun j => w last *' s last *' p last j)
    have hrec := ih w' (fun i => hw i.castSucc) act' s'
      (fun i => hact0 i.castSucc) (fun i => hact1 i.castSucc) p' (fun i => hunit i.castSucc)
    have hlast : norm (fun j => w last *' s last *' p last j) ≤'
        (if act last then w last else zero) := by
      cases h : act last
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hfn : (fun j => w last *' s last *' p last j) = fun _ => zero := by
          funext j; rw [hact0 last h, mul_zero, zero_mul]
        rw [hfn]
        have h0 : normSq (fun _ : Fin D => zero (F := F)) = zero := by
          unfold normSq dot
          calc finSum (fun _ : Fin D => zero *' zero (F := F))
              = finSum (fun _ : Fin D => zero (F := F)) := finSum_congr (fun _ => mul_zero zero)
            _ = zero := finSum_zero
        unfold norm; rw [h0, sqrt_zero]; exact le_refl zero
      · simp only [↓reduceIte]
        have hsq1 := hact1 last h
        have hnsq : normSq (fun j => w last *' s last *' p last j) = sq (w last) := by
          unfold normSq dot
          calc finSum (fun j => (w last *' s last *' p last j) *' (w last *' s last *' p last j))
              = finSum (fun j => (sq (w last) *' sq (s last)) *' (p last j *' p last j)) := by
                  apply finSum_congr; intro j; unfold sq; ac_rfl
            _ = sq (w last) *' sq (s last) *' normSq (p last) := by rw [finSum_mul_left]; rfl
            _ = sq (w last) := by rw [hsq1, hunit last, mul_one, mul_one]
        unfold norm; rw [hnsq, sqrt_sq (hw last)]; exact le_refl _
    show norm (fun j => bankVector w' s' p' j +' w last *' s last *' p last j) ≤'
      finSum (fun i : Fin n => if act' i then w' i else zero) +' (if act last then w last else zero)
    exact le_trans htri (add_le_add hrec hlast)

/-- Parallelogram law in `F^D`: `‖a + b‖^2 + ‖a - b‖^2 = 2 ‖a‖^2 + 2 ‖b‖^2`. -/
theorem parallelogram_law {D : Nat} (a b : Fin D → F) :
    normSq (fun j => a j +' b j) +' normSq (fun j => a j -' b j) =
      ofNat 2 *' normSq a +' ofNat 2 *' normSq b := by
  rw [normSq_add, normSq_sub]
  unfold sub
  rw [two_mul (normSq a), two_mul (normSq b)]
  calc (normSq a +' ofNat 2 *' dot a b +' normSq b) +'
        (normSq a +' neg (ofNat 2 *' dot a b) +' normSq b)
      = (normSq a +' normSq a) +' (normSq b +' normSq b) +'
        (ofNat 2 *' dot a b +' neg (ofNat 2 *' dot a b)) := by ac_rfl
    _ = (normSq a +' normSq a) +' (normSq b +' normSq b) := by rw [add_neg, add_zero]

/-- **Theorem 2.1 (Universal Hilbert-Space Necessity for ALL Weighted 2-Bank Cut Systems)**:
    For EVERY `L ≥ 1`, positive weights `w`, ANY two cuts `(s1, s2)` on `L` wires,
    EVERY dimension `D`, and EVERY unit-sphere placement `p : Fin L → Fin D → F`, writing
    `Wpp, Wpm, W10, W01` for the total weights of the four active cut classes:
    1. `‖v_1(p)‖_2 ≤ Wpp + Wpm + W10` and `‖v_2(p)‖_2 ≤ Wpp + Wpm + W01`;
    2. `posPart(‖v_1(p)‖_2 - W10)^2 + posPart(‖v_2(p)‖_2 - W01)^2 ≤ 2 (Wpp^2 + Wpm^2)`. -/
theorem two_bank_hilbert_necessity {L D : Nat}
    (w : Fin L → F) (hw : ∀ ℓ, zero ≤' w ℓ)
    (s1 s2 : Fin L → Bool × Bool)
    (p : Fin L → Fin D → F) (hunit : ∀ ℓ, normSq (p ℓ) = one) :
    let Wpp := finSum (fun ℓ => if wireClassOf (s1 ℓ) (s2 ℓ) = .same then w ℓ else zero)
    let Wpm := finSum (fun ℓ => if wireClassOf (s1 ℓ) (s2 ℓ) = .opp then w ℓ else zero)
    let W10 := finSum (fun ℓ => if wireClassOf (s1 ℓ) (s2 ℓ) = .only1 then w ℓ else zero)
    let W01 := finSum (fun ℓ => if wireClassOf (s1 ℓ) (s2 ℓ) = .only2 then w ℓ else zero)
    let v1 := bankVector w (fun ℓ => cutVal (F := F) (s1 ℓ)) p
    let v2 := bankVector w (fun ℓ => cutVal (F := F) (s2 ℓ)) p
    norm v1 ≤' Wpp +' Wpm +' W10 ∧
    norm v2 ≤' Wpp +' Wpm +' W01 ∧
    sq (posPart (norm v1 -' W10)) +' sq (posPart (norm v2 -' W01)) ≤'
      ofNat 2 *' (sq Wpp +' sq Wpm) := by
  intro Wpp Wpm W10 W01 v1 v2
  -- Decompose `v1 = a + b + c` and `v2 = a - b + d`!
  let a : Fin D → F := bankVector w (fun ℓ => if wireClassOf (s1 ℓ) (s2 ℓ) = .same then cutVal (s1 ℓ) else zero) p
  let b : Fin D → F := bankVector w (fun ℓ => if wireClassOf (s1 ℓ) (s2 ℓ) = .opp then cutVal (s1 ℓ) else zero) p
  let c : Fin D → F := bankVector w (fun ℓ => if wireClassOf (s1 ℓ) (s2 ℓ) = .only1 then cutVal (s1 ℓ) else zero) p
  let d : Fin D → F := bankVector w (fun ℓ => if wireClassOf (s1 ℓ) (s2 ℓ) = .only2 then cutVal (s2 ℓ) else zero) p
  have hcutVal_sq1 : ∀ x : Bool × Bool, x.1 = true → sq (cutVal (F := F) x) = one := by
    intro ⟨act, sgn⟩ hact
    subst hact
    cases sgn with
    | true => unfold cutVal sq; simp [one_mul]
    | false => unfold cutVal sq; simp [neg_mul, mul_neg, neg_neg, one_mul]
  have hna : norm a ≤' Wpp := by
    have h := bankVector_norm_le_weight w hw
      (fun ℓ => decide (wireClassOf (s1 ℓ) (s2 ℓ) = .same))
      (fun ℓ => if wireClassOf (s1 ℓ) (s2 ℓ) = .same then cutVal (s1 ℓ) else zero)
      (fun ℓ hf => by
        have hne : wireClassOf (s1 ℓ) (s2 ℓ) ≠ .same := by simpa using hf
        simp [hne])
      (fun ℓ ht => by
        have heq : wireClassOf (s1 ℓ) (s2 ℓ) = .same := by simpa using ht
        simp only [heq, ↓reduceIte]
        apply hcutVal_sq1
        unfold wireClassOf at heq
        cases h1 : (s1 ℓ).1 <;> cases h2 : (s2 ℓ).1 <;> simp [h1, h2] at heq; rfl)
      p hunit
    refine le_trans h (le_of_eq (finSum_congr fun ℓ => by
      by_cases hc : wireClassOf (s1 ℓ) (s2 ℓ) = .same <;> simp [hc]))
  have hnb : norm b ≤' Wpm := by
    have h := bankVector_norm_le_weight w hw
      (fun ℓ => decide (wireClassOf (s1 ℓ) (s2 ℓ) = .opp))
      (fun ℓ => if wireClassOf (s1 ℓ) (s2 ℓ) = .opp then cutVal (s1 ℓ) else zero)
      (fun ℓ hf => by
        have hne : wireClassOf (s1 ℓ) (s2 ℓ) ≠ .opp := by simpa using hf
        simp [hne])
      (fun ℓ ht => by
        have heq : wireClassOf (s1 ℓ) (s2 ℓ) = .opp := by simpa using ht
        simp only [heq, ↓reduceIte]
        apply hcutVal_sq1
        unfold wireClassOf at heq
        cases h1 : (s1 ℓ).1 <;> cases h2 : (s2 ℓ).1 <;> simp [h1, h2] at heq; rfl)
      p hunit
    refine le_trans h (le_of_eq (finSum_congr fun ℓ => by
      by_cases hc : wireClassOf (s1 ℓ) (s2 ℓ) = .opp <;> simp [hc]))
  have hnc : norm c ≤' W10 := by
    have h := bankVector_norm_le_weight w hw
      (fun ℓ => decide (wireClassOf (s1 ℓ) (s2 ℓ) = .only1))
      (fun ℓ => if wireClassOf (s1 ℓ) (s2 ℓ) = .only1 then cutVal (s1 ℓ) else zero)
      (fun ℓ hf => by
        have hne : wireClassOf (s1 ℓ) (s2 ℓ) ≠ .only1 := by simpa using hf
        simp [hne])
      (fun ℓ ht => by
        have heq : wireClassOf (s1 ℓ) (s2 ℓ) = .only1 := by simpa using ht
        simp only [heq, ↓reduceIte]
        apply hcutVal_sq1
        unfold wireClassOf at heq
        cases h1 : (s1 ℓ).1 <;> cases h2 : (s2 ℓ).1 <;> simp [h1, h2] at heq
        all_goals first | rfl | (split at heq <;> cases heq))
      p hunit
    refine le_trans h (le_of_eq (finSum_congr fun ℓ => by
      by_cases hc : wireClassOf (s1 ℓ) (s2 ℓ) = .only1 <;> simp [hc]))
  have hnd : norm d ≤' W01 := by
    have h := bankVector_norm_le_weight w hw
      (fun ℓ => decide (wireClassOf (s1 ℓ) (s2 ℓ) = .only2))
      (fun ℓ => if wireClassOf (s1 ℓ) (s2 ℓ) = .only2 then cutVal (s2 ℓ) else zero)
      (fun ℓ hf => by
        have hne : wireClassOf (s1 ℓ) (s2 ℓ) ≠ .only2 := by simpa using hf
        simp [hne])
      (fun ℓ ht => by
        have heq : wireClassOf (s1 ℓ) (s2 ℓ) = .only2 := by simpa using ht
        simp only [heq, ↓reduceIte]
        apply hcutVal_sq1
        unfold wireClassOf at heq
        cases h1 : (s1 ℓ).1 <;> cases h2 : (s2 ℓ).1 <;> simp [h1, h2] at heq
        all_goals first | rfl | (split at heq <;> cases heq))
      p hunit
    refine le_trans h (le_of_eq (finSum_congr fun ℓ => by
      by_cases hc : wireClassOf (s1 ℓ) (s2 ℓ) = .only2 <;> simp [hc]))
  have hv1_eq : v1 = fun j => (a j +' b j) +' c j := by
    funext j
    unfold v1 a b c bankVector
    rw [← finSum_add, ← finSum_add]
    apply finSum_congr; intro ℓ
    dsimp only
    rcases h1 : s1 ℓ with ⟨a1, b1⟩
    rcases h2 : s2 ℓ with ⟨a2, b2⟩
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
      simp [wireClassOf, cutVal, mul_zero, zero_mul, add_zero, zero_add]
  have hv2_eq : v2 = fun j => (a j -' b j) +' d j := by
    funext j
    unfold v2 a b d bankVector
    rw [← finSum_sub, ← finSum_add]
    apply finSum_congr; intro ℓ
    dsimp only
    rcases h1 : s1 ℓ with ⟨a1, b1⟩
    rcases h2 : s2 ℓ with ⟨a2, b2⟩
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
      simp [wireClassOf, cutVal, sub, mul_zero, zero_mul, add_zero, zero_add, neg_zero, mul_neg, neg_mul, neg_neg]
  have h1_tri : norm v1 ≤' norm (fun j => a j +' b j) +' norm c := by
    rw [hv1_eq]; exact norm_add_le _ _
  have h2_tri : norm v2 ≤' norm (fun j => a j -' b j) +' norm d := by
    rw [hv2_eq]; exact norm_add_le _ _
  have hab_le : norm (fun j => a j +' b j) ≤' Wpp +' Wpm :=
    le_trans (norm_add_le a b) (add_le_add hna hnb)
  have hnegb_norm : norm (fun j => neg (b j)) = norm b := by
    unfold norm normSq dot
    congr 1; apply finSum_congr; intro j; rw [neg_mul, mul_neg, neg_neg]
  have hamb_le : norm (fun j => a j -' b j) ≤' Wpp +' Wpm := by
    have heq : (fun j => a j -' b j) = (fun j => a j +' neg (b j)) := rfl
    rw [heq]
    refine le_trans (norm_add_le a (fun j => neg (b j))) ?_
    rw [hnegb_norm]; exact add_le_add hna hnb
  refine ⟨le_trans h1_tri (add_le_add hab_le hnc),
          le_trans h2_tri (add_le_add hamb_le hnd), ?_⟩
  -- `posPart(‖v1‖ - W10) ≤ ‖a + b‖` and `posPart(‖v2‖ - W01) ≤ ‖a - b‖`!
  have hr1 : posPart (norm v1 -' W10) ≤' norm (fun j => a j +' b j) := by
    apply posPart_le_of_le (norm_nonneg _)
    have h := le_trans h1_tri (add_le_add_left (norm (fun j => a j +' b j)) hnc)
    have := add_le_add_right (neg W10) h
    rwa [add_assoc, add_neg, add_zero] at this
  have hr2 : posPart (norm v2 -' W01) ≤' norm (fun j => a j -' b j) := by
    apply posPart_le_of_le (norm_nonneg _)
    have h := le_trans h2_tri (add_le_add_left (norm (fun j => a j -' b j)) hnd)
    have := add_le_add_right (neg W01) h
    rwa [add_assoc, add_neg, add_zero] at this
  have hsq1 : sq (posPart (norm v1 -' W10)) ≤' normSq (fun j => a j +' b j) := by
    rw [← sq_norm]; exact sq_le_sq_of_le (posPart_nonneg _) hr1
  have hsq2 : sq (posPart (norm v2 -' W01)) ≤' normSq (fun j => a j -' b j) := by
    rw [← sq_norm]; exact sq_le_sq_of_le (posPart_nonneg _) hr2
  have hsum_le := add_le_add hsq1 hsq2
  rw [parallelogram_law a b] at hsum_le
  have ha_sq : normSq a ≤' sq Wpp := by
    rw [← sq_norm]; exact sq_le_sq_of_le (norm_nonneg a) hna
  have hb_sq : normSq b ≤' sq Wpm := by
    rw [← sq_norm]; exact sq_le_sq_of_le (norm_nonneg b) hnb
  have hrhs_le : ofNat 2 *' normSq a +' ofNat 2 *' normSq b ≤' ofNat 2 *' (sq Wpp +' sq Wpm) := by
    rw [left_distrib]
    exact add_le_add (mul_le_mul_of_nonneg_left ha_sq (ofNat_nonneg 2))
                     (mul_le_mul_of_nonneg_left hb_sq (ofNat_nonneg 2))
  exact le_trans hsum_le hrhs_le

/-- **Theorem 2.2 (Exact 2D Planar Sufficiency for ALL Weighted 2-Bank Cut Systems)**:
    Conversely, for EVERY `L ≥ 1`, positive weights `w`, ANY two cuts `(s1, s2)` on `L` wires,
    and ANY `(ρ_1, ρ_2) ≥ 0` strictly satisfying the exact necessity conditions of Theorem 2.1,
    there exists an explicit **2-dimensional planar** unit-sphere placement `p : Fin L → Fin 2 → F`
    achieving `ρ_1 < ‖v_1(p)‖_2` AND `ρ_2 < ‖v_2(p)‖_2` simultaneously! -/
theorem two_bank_planar_sufficiency {L : Nat}
    (w : Fin L → F) (hw : ∀ ℓ, zero ≤' w ℓ)
    (s1 s2 : Fin L → Bool × Bool)
    (ρ1 ρ2 : F) (_hρ1_0 : zero ≤' ρ1) (_hρ2_0 : zero ≤' ρ2)
    (h1_lt : ρ1 <' finSum (fun ℓ => if wireClassOf (s1 ℓ) (s2 ℓ) = .same then w ℓ else zero) +'
                   finSum (fun ℓ => if wireClassOf (s1 ℓ) (s2 ℓ) = .opp then w ℓ else zero) +'
                   finSum (fun ℓ => if wireClassOf (s1 ℓ) (s2 ℓ) = .only1 then w ℓ else zero))
    (h2_lt : ρ2 <' finSum (fun ℓ => if wireClassOf (s1 ℓ) (s2 ℓ) = .same then w ℓ else zero) +'
                   finSum (fun ℓ => if wireClassOf (s1 ℓ) (s2 ℓ) = .opp then w ℓ else zero) +'
                   finSum (fun ℓ => if wireClassOf (s1 ℓ) (s2 ℓ) = .only2 then w ℓ else zero))
    (hball : sq (posPart (ρ1 -' finSum (fun ℓ => if wireClassOf (s1 ℓ) (s2 ℓ) = .only1 then w ℓ else zero))) +'
             sq (posPart (ρ2 -' finSum (fun ℓ => if wireClassOf (s1 ℓ) (s2 ℓ) = .only2 then w ℓ else zero))) <'
             ofNat 2 *' (sq (finSum (fun ℓ => if wireClassOf (s1 ℓ) (s2 ℓ) = .same then w ℓ else zero)) +'
                         sq (finSum (fun ℓ => if wireClassOf (s1 ℓ) (s2 ℓ) = .opp then w ℓ else zero)))) :
    ∃ p : Fin L → Fin 2 → F,
      (∀ ℓ, normSq (p ℓ) = one) ∧
      ρ1 <' norm (bankVector w (fun ℓ => cutVal (F := F) (s1 ℓ)) p) ∧
      ρ2 <' norm (bankVector w (fun ℓ => cutVal (F := F) (s2 ℓ)) p) := by
  let Wpp := finSum (fun ℓ => if wireClassOf (s1 ℓ) (s2 ℓ) = .same then w ℓ else zero)
  let Wpm := finSum (fun ℓ => if wireClassOf (s1 ℓ) (s2 ℓ) = .opp then w ℓ else zero)
  let W10 := finSum (fun ℓ => if wireClassOf (s1 ℓ) (s2 ℓ) = .only1 then w ℓ else zero)
  let W01 := finSum (fun ℓ => if wireClassOf (s1 ℓ) (s2 ℓ) = .only2 then w ℓ else zero)
  let r1 := posPart (ρ1 -' W10)
  let r2 := posPart (ρ2 -' W01)
  have hWpp0 : zero ≤' Wpp := by
    rw [← finSum_zero (F := F) (k := L)]
    apply finSum_le_finSum; intro ℓ; by_cases h : wireClassOf (s1 ℓ) (s2 ℓ) = .same <;> simp [h, hw ℓ, le_refl]
  have hWpm0 : zero ≤' Wpm := by
    rw [← finSum_zero (F := F) (k := L)]
    apply finSum_le_finSum; intro ℓ; by_cases h : wireClassOf (s1 ℓ) (s2 ℓ) = .opp <;> simp [h, hw ℓ, le_refl]
  have hW10_0 : zero ≤' W10 := by
    rw [← finSum_zero (F := F) (k := L)]
    apply finSum_le_finSum; intro ℓ; by_cases h : wireClassOf (s1 ℓ) (s2 ℓ) = .only1 <;> simp [h, hw ℓ, le_refl]
  have hW01_0 : zero ≤' W01 := by
    rw [← finSum_zero (F := F) (k := L)]
    apply finSum_le_finSum; intro ℓ; by_cases h : wireClassOf (s1 ℓ) (s2 ℓ) = .only2 <;> simp [h, hw ℓ, le_refl]
  have hsum_pos : zero <' Wpp +' Wpm := by
    rcases lt_trichotomy (Wpp +' Wpm) zero with hlt | heq | hgt
    · exact False.elim (lt_irrefl zero (lt_of_le_of_lt (add_nonneg hWpp0 hWpm0) hlt))
    · exfalso
      have hpp0 : Wpp = zero := le_antisymm (by
        have := add_le_add_left Wpp hWpm0; rw [add_zero, heq] at this; exact this) hWpp0
      have hpm0 : Wpm = zero := by rw [hpp0, zero_add] at heq; exact heq
      have hrhs0 : ofNat (F := F) 2 *' (sq Wpp +' sq Wpm) = zero := by
        rw [hpp0, hpm0]; unfold sq; simp [add_zero, mul_zero]
      have hlhs0 : zero ≤' sq r1 +' sq r2 := add_nonneg (sq_nonneg r1) (sq_nonneg r2)
      have hlt0 : zero <' zero := lt_of_le_of_lt hlhs0 (hrhs0 ▸ hball)
      exact lt_irrefl zero hlt0
    · exact hgt
  -- Pick `c ∈ [-1, 1]` such that `Wpp^2 + Wpm^2 + 2 Wpp Wpm c > r1^2` and `Wpp^2 + Wpm^2 - 2 Wpp Wpm c > r2^2`
  -- AND `Wpp^2 + Wpm^2 ± 2 Wpp Wpm c > 0`!
  have hex_c : ∃ c : F, neg one ≤' c ∧ c ≤' one ∧
      sq r1 <' sq Wpp +' sq Wpm +' ofNat 2 *' (Wpp *' Wpm) *' c ∧
      sq r2 <' sq Wpp +' sq Wpm -' ofNat 2 *' (Wpp *' Wpm) *' c := by
    by_cases hprod : Wpp *' Wpm = zero
    · refine ⟨zero, ?_, le_of_lt zero_lt_one, ?_, ?_⟩
      · have := add_le_add_right (neg (one (F := F))) (le_of_lt zero_lt_one)
        rwa [zero_add, add_neg] at this
      · rw [hprod, mul_zero, add_zero]
        have h1 : r1 <' Wpp +' Wpm := by
          classical
          unfold r1 posPart
          split
          · have := add_lt_add_right (neg W10) h1_lt
            rwa [add_assoc, add_neg, add_zero] at this
          · exact hsum_pos
        have hsq_eq : sq (Wpp +' Wpm) = sq Wpp +' sq Wpm := by
          unfold sq; rw [left_distrib, right_distrib, right_distrib]
          rw [hprod, mul_comm Wpm Wpp, hprod, add_zero, zero_add]
        rw [← hsq_eq]
        exact sq_lt_sq_of_lt (posPart_nonneg _) h1
      · rw [hprod, mul_zero, sub_zero]
        have h2 : r2 <' Wpp +' Wpm := by
          classical
          unfold r2 posPart
          split
          · have := add_lt_add_right (neg W01) h2_lt
            rwa [add_assoc, add_neg, add_zero] at this
          · exact hsum_pos
        have hsq_eq : sq (Wpp +' Wpm) = sq Wpp +' sq Wpm := by
          unfold sq; rw [left_distrib, right_distrib, right_distrib]
          rw [hprod, mul_comm Wpm Wpp, hprod, add_zero, zero_add]
        rw [← hsq_eq]
        exact sq_lt_sq_of_lt (posPart_nonneg _) h2
    · have hprod_pos : zero <' Wpp *' Wpm := lt_of_le_of_ne (mul_nonneg hWpp0 hWpm0) (Ne.symm hprod)
      let den : F := ofNat 2 *' (Wpp *' Wpm)
      have hden_pos : zero <' den := mul_pos (ofNat_pos (by omega)) hprod_pos
      let lo : F := (sq r1 -' (sq Wpp +' sq Wpm)) /' den
      let hi : F := ((sq Wpp +' sq Wpm) -' sq r2) /' den
      -- Check `lo < hi`, `lo < 1`, `-1 < hi`!
      have hlo_lt_hi : lo <' hi := by
        unfold lo hi div
        apply mul_lt_mul_of_pos_right _ (inv_pos hden_pos)
        have h := add_lt_add_right (neg (sq r2) +' neg (sq Wpp +' sq Wpm)) hball
        -- `r1^2 - (Wpp^2 + Wpm^2) < (Wpp^2 + Wpm^2) - r2^2` iff `r1^2 + r2^2 < 2(Wpp^2 + Wpm^2)`!
        have hL : sq r1 -' (sq Wpp +' sq Wpm) =
            (sq r1 +' sq r2) +' (neg (sq r2) +' neg (sq Wpp +' sq Wpm)) := by
          unfold sub
          calc sq r1 +' neg (sq Wpp +' sq Wpm)
              = sq r1 +' (sq r2 +' neg (sq r2)) +' neg (sq Wpp +' sq Wpm) := by rw [add_neg, add_zero]
            _ = (sq r1 +' sq r2) +' (neg (sq r2) +' neg (sq Wpp +' sq Wpm)) := by ac_rfl
        have hR : (sq Wpp +' sq Wpm) -' sq r2 =
            ofNat 2 *' (sq Wpp +' sq Wpm) +' (neg (sq r2) +' neg (sq Wpp +' sq Wpm)) := by
          rw [two_mul]; unfold sub
          calc (sq Wpp +' sq Wpm) +' neg (sq r2)
              = (sq Wpp +' sq Wpm) +' ((sq Wpp +' sq Wpm) +' neg (sq Wpp +' sq Wpm)) +' neg (sq r2) := by
                  rw [add_neg, add_zero]
            _ = ((sq Wpp +' sq Wpm) +' (sq Wpp +' sq Wpm)) +' (neg (sq r2) +' neg (sq Wpp +' sq Wpm)) := by ac_rfl
        rw [hL, hR]; exact h
      have hr1_lt : r1 <' Wpp +' Wpm := by
        classical
        unfold r1 posPart
        split
        · have := add_lt_add_right (neg W10) h1_lt; rwa [add_assoc, add_neg, add_zero] at this
        · exact hsum_pos
      have hr2_lt : r2 <' Wpp +' Wpm := by
        classical
        unfold r2 posPart
        split
        · have := add_lt_add_right (neg W01) h2_lt; rwa [add_assoc, add_neg, add_zero] at this
        · exact hsum_pos
      have hsq_sum : sq (Wpp +' Wpm) = (sq Wpp +' sq Wpm) +' den := by
        unfold sq den; rw [left_distrib, right_distrib, right_distrib, two_mul]
        rw [mul_comm Wpm Wpp]; ac_rfl
      have hlo_lt_1 : lo <' one := by
        have hsq := sq_lt_sq_of_lt (posPart_nonneg _) hr1_lt
        rw [hsq_sum] at hsq
        have hsub := add_lt_add_right (neg (sq Wpp +' sq Wpm)) hsq
        rw [add_comm (sq Wpp +' sq Wpm) den, add_assoc, add_neg, add_zero] at hsub
        have hmul := mul_lt_mul_of_pos_right hsub (inv_pos hden_pos)
        rwa [mul_inv_cancel _ (ne_of_gt hden_pos)] at hmul
      have hneg1_lt_hi : neg one <' hi := by
        have hsq := sq_lt_sq_of_lt (posPart_nonneg _) hr2_lt
        rw [hsq_sum] at hsq
        have hsub : neg den <' (sq Wpp +' sq Wpm) -' sq r2 := by
          have h := add_lt_add_right (neg den +' neg (sq r2)) hsq
          have hL : sq r2 +' (neg den +' neg (sq r2)) = neg den := by
            calc sq r2 +' (neg den +' neg (sq r2)) = neg den +' (sq r2 +' neg (sq r2)) := by ac_rfl
              _ = neg den := by rw [add_neg, add_zero]
          have hR : ((sq Wpp +' sq Wpm) +' den) +' (neg den +' neg (sq r2)) = (sq Wpp +' sq Wpm) -' sq r2 := by
            unfold sub
            calc ((sq Wpp +' sq Wpm) +' den) +' (neg den +' neg (sq r2))
                = (sq Wpp +' sq Wpm) +' neg (sq r2) +' (den +' neg den) := by ac_rfl
              _ = (sq Wpp +' sq Wpm) +' neg (sq r2) := by rw [add_neg, add_zero]
          rwa [hL, hR] at h
        have hmul := mul_lt_mul_of_pos_right hsub (inv_pos hden_pos)
        rwa [neg_mul, mul_inv_cancel _ (ne_of_gt hden_pos)] at hmul
      -- Take `c = (max lo (-1) + min hi 1) / 2`!
      classical
      let a_lo : F := if neg one ≤' lo then lo else neg one
      let b_hi : F := if hi ≤' one then hi else one
      have hab : a_lo <' b_hi := by
        unfold a_lo b_hi
        split <;> split
        · exact hlo_lt_hi
        · exact hlo_lt_1
        · exact hneg1_lt_hi
        · have hneg : neg (one (F := F)) <' zero := by
            have := add_lt_add_right (neg (one (F := F))) zero_lt_one
            rwa [zero_add, add_neg] at this
          exact lt_trans hneg zero_lt_one
      let c : F := (a_lo +' b_hi) /' ofNat 2
      have h2pos : zero <' ofNat (F := F) 2 := ofNat_pos (by omega)
      have ha_lt_c : a_lo <' c := by
        have h := add_lt_add_left a_lo hab
        rw [← two_mul] at h
        have hm := mul_lt_mul_of_pos_right h (inv_pos h2pos)
        have hL : ofNat (F := F) 2 *' a_lo *' inv (ofNat 2) = a_lo := by
          calc ofNat 2 *' a_lo *' inv (ofNat 2) = a_lo *' (ofNat 2 *' inv (ofNat 2)) := by ac_rfl
            _ = a_lo := by rw [mul_inv_cancel _ (ne_of_gt h2pos), mul_one]
        rwa [hL] at hm
      have hc_lt_b : c <' b_hi := by
        have h := add_lt_add_right b_hi hab
        rw [← two_mul] at h
        have hm := mul_lt_mul_of_pos_right h (inv_pos h2pos)
        have hR : ofNat (F := F) 2 *' b_hi *' inv (ofNat 2) = b_hi := by
          calc ofNat 2 *' b_hi *' inv (ofNat 2) = b_hi *' (ofNat 2 *' inv (ofNat 2)) := by ac_rfl
            _ = b_hi := by rw [mul_inv_cancel _ (ne_of_gt h2pos), mul_one]
        rwa [hR] at hm
      have hlo_le_a : lo ≤' a_lo := by
        unfold a_lo; split
        · exact le_refl _
        · rename_i h; rcases lt_trichotomy lo (neg one) with hlt | heq | hgt
          · exact le_of_lt hlt
          · rw [heq]; exact le_refl _
          · exact False.elim (h (le_of_lt hgt))
      have hneg1_le_a : neg one ≤' a_lo := by
        unfold a_lo; split
        · assumption
        · exact le_refl _
      have hb_le_hi : b_hi ≤' hi := by
        unfold b_hi; split
        · exact le_refl _
        · rename_i h; rcases lt_trichotomy one hi with hlt | heq | hgt
          · exact le_of_lt hlt
          · rw [heq]; exact le_refl _
          · exact False.elim (h (le_of_lt hgt))
      have hb_le_1 : b_hi ≤' one := by
        unfold b_hi; split
        · assumption
        · exact le_refl _
      have hlo_lt_c : lo <' c := lt_of_le_of_lt hlo_le_a ha_lt_c
      have hc_lt_hi : c <' hi := lt_of_lt_of_le hc_lt_b hb_le_hi
      refine ⟨c, le_of_lt (lt_of_le_of_lt hneg1_le_a ha_lt_c),
                 le_of_lt (lt_of_lt_of_le hc_lt_b hb_le_1), ?_, ?_⟩
      · have hm := mul_lt_mul_of_pos_right hlo_lt_c hden_pos
        unfold lo div at hm
        rw [mul_assoc, inv_mul_cancel _ (ne_of_gt hden_pos), mul_one] at hm
        have := add_lt_add_left (sq Wpp +' sq Wpm) hm
        rw [add_comm (sq Wpp +' sq Wpm) (sq r1 -' (sq Wpp +' sq Wpm)), sub_add_cancel, mul_comm c den] at this
        exact this
      · have hm := mul_lt_mul_of_pos_right hc_lt_hi hden_pos
        unfold hi div at hm
        rw [mul_assoc, inv_mul_cancel _ (ne_of_gt hden_pos), mul_one] at hm
        have h := add_lt_add_right (sq r2 -' c *' den) hm
        have hL : c *' den +' (sq r2 -' c *' den) = sq r2 := by
          rw [add_comm, sub_add_cancel]
        have hR : ((sq Wpp +' sq Wpm) -' sq r2) +' (sq r2 -' c *' den) =
            (sq Wpp +' sq Wpm) -' den *' c := by
          rw [mul_comm den c]; unfold sub
          calc ((sq Wpp +' sq Wpm) +' neg (sq r2)) +' (sq r2 +' neg (c *' den))
              = (sq Wpp +' sq Wpm) +' neg (c *' den) +' (sq r2 +' neg (sq r2)) := by ac_rfl
            _ = (sq Wpp +' sq Wpm) +' neg (c *' den) := by rw [add_neg, add_zero]
        rwa [hL, hR] at h
  obtain ⟨c, hclo, hchi, hcond1, hcond2⟩ := hex_c
  have h1c2 : zero ≤' one -' sq c := by
    have hsq := sq_le_one_of_bounds hclo hchi
    have := add_le_add_right (neg (sq c)) hsq
    rwa [add_neg] at this
  let s : F := sqrt (one -' sq c)
  have hs_sq : sq s = one -' sq c := sq_sqrt h1c2
  -- Unit vectors `u = (1, 0)` and `v = (c, s)` in `ℝ^2`
  let u : Fin 2 → F := fun j => if j.val = 0 then one else zero
  let v : Fin 2 → F := fun j => if j.val = 0 then c else s
  have hu_unit : normSq u = one := by
    unfold normSq dot
    rw [finSum_two]
    simp [u, one_mul, zero_mul, add_zero]
  have hv_unit : normSq v = one := by
    unfold normSq dot
    rw [finSum_two]
    simp only [v, ↓reduceIte, Nat.one_ne_zero]
    show sq c +' sq s = one
    rw [hs_sq, add_comm, sub_add_cancel]
  have huv_dot : dot u v = c := by
    unfold dot
    rw [finSum_two]
    simp [u, v, one_mul, zero_mul, add_zero]
  let ab_plus : Fin 2 → F := fun j => Wpp *' u j +' Wpm *' v j
  let ab_minus : Fin 2 → F := fun j => Wpp *' u j -' Wpm *' v j
  have hab_plus_sq : normSq ab_plus = sq Wpp +' sq Wpm +' ofNat 2 *' (Wpp *' Wpm) *' c := by
    unfold ab_plus
    rw [normSq_add]
    have h1 : normSq (fun j => Wpp *' u j) = sq Wpp := by
      unfold normSq dot
      calc finSum (fun j => (Wpp *' u j) *' (Wpp *' u j))
          = finSum (fun j => sq Wpp *' (u j *' u j)) := finSum_congr (fun j => by unfold sq; ac_rfl)
        _ = sq Wpp *' normSq u := finSum_mul_left _ _
        _ = sq Wpp := by rw [hu_unit, mul_one]
    have h2 : normSq (fun j => Wpm *' v j) = sq Wpm := by
      unfold normSq dot
      calc finSum (fun j => (Wpm *' v j) *' (Wpm *' v j))
          = finSum (fun j => sq Wpm *' (v j *' v j)) := finSum_congr (fun j => by unfold sq; ac_rfl)
        _ = sq Wpm *' normSq v := finSum_mul_left _ _
        _ = sq Wpm := by rw [hv_unit, mul_one]
    have h3 : dot (fun j => Wpp *' u j) (fun j => Wpm *' v j) = Wpp *' Wpm *' c := by
      rw [dot_smul_left, dot_smul_right, huv_dot, mul_assoc]
    rw [h1, h2, h3]; ac_rfl
  have hab_minus_sq : normSq ab_minus = sq Wpp +' sq Wpm -' ofNat 2 *' (Wpp *' Wpm) *' c := by
    unfold ab_minus
    rw [normSq_sub]
    have h1 : normSq (fun j => Wpp *' u j) = sq Wpp := by
      unfold normSq dot
      calc finSum (fun j => (Wpp *' u j) *' (Wpp *' u j))
          = finSum (fun j => sq Wpp *' (u j *' u j)) := finSum_congr (fun j => by unfold sq; ac_rfl)
        _ = sq Wpp *' normSq u := finSum_mul_left _ _
        _ = sq Wpp := by rw [hu_unit, mul_one]
    have h2 : normSq (fun j => Wpm *' v j) = sq Wpm := by
      unfold normSq dot
      calc finSum (fun j => (Wpm *' v j) *' (Wpm *' v j))
          = finSum (fun j => sq Wpm *' (v j *' v j)) := finSum_congr (fun j => by unfold sq; ac_rfl)
        _ = sq Wpm *' normSq v := finSum_mul_left _ _
        _ = sq Wpm := by rw [hv_unit, mul_one]
    have h3 : dot (fun j => Wpp *' u j) (fun j => Wpm *' v j) = Wpp *' Wpm *' c := by
      rw [dot_smul_left, dot_smul_right, huv_dot, mul_assoc]
    rw [h1, h2, h3]; unfold sub; rw [mul_assoc]; ac_rfl
  have hab_plus_pos : zero <' norm ab_plus :=
    sqrt_pos (lt_of_le_of_lt (sq_nonneg r1) (hab_plus_sq ▸ hcond1))
  have hab_minus_pos : zero <' norm ab_minus :=
    sqrt_pos (lt_of_le_of_lt (sq_nonneg r2) (hab_minus_sq ▸ hcond2))
  let d1 : Fin 2 → F := fun j => ab_plus j /' norm ab_plus
  let d2 : Fin 2 → F := fun j => ab_minus j /' norm ab_minus
  have hd1_unit : normSq d1 = one := by
    unfold normSq dot d1
    calc finSum (fun j => (ab_plus j /' norm ab_plus) *' (ab_plus j /' norm ab_plus))
        = finSum (fun j => (ab_plus j *' ab_plus j) *' (inv (norm ab_plus) *' inv (norm ab_plus))) := by
            apply finSum_congr; intro j; unfold div; ac_rfl
      _ = normSq ab_plus *' (inv (norm ab_plus) *' inv (norm ab_plus)) := by rw [finSum_mul_right]; rfl
      _ = (norm ab_plus *' inv (norm ab_plus)) *' (norm ab_plus *' inv (norm ab_plus)) := by
            rw [← sq_norm ab_plus]; unfold sq; ac_rfl
      _ = one := by rw [mul_inv_cancel _ (ne_of_gt hab_plus_pos), one_mul]
  have hd2_unit : normSq d2 = one := by
    unfold normSq dot d2
    calc finSum (fun j => (ab_minus j /' norm ab_minus) *' (ab_minus j /' norm ab_minus))
        = finSum (fun j => (ab_minus j *' ab_minus j) *' (inv (norm ab_minus) *' inv (norm ab_minus))) := by
            apply finSum_congr; intro j; unfold div; ac_rfl
      _ = normSq ab_minus *' (inv (norm ab_minus) *' inv (norm ab_minus)) := by rw [finSum_mul_right]; rfl
      _ = (norm ab_minus *' inv (norm ab_minus)) *' (norm ab_minus *' inv (norm ab_minus)) := by
            rw [← sq_norm ab_minus]; unfold sq; ac_rfl
      _ = one := by rw [mul_inv_cancel _ (ne_of_gt hab_minus_pos), one_mul]
  -- Explicit 2D placement: align each wire class along `±u`, `±v`, `±d1`, `±d2`!
  let p : Fin L → Fin 2 → F := fun ℓ j =>
    match wireClassOf (s1 ℓ) (s2 ℓ) with
    | .same  => cutVal (s1 ℓ) *' u j
    | .opp   => cutVal (s1 ℓ) *' v j
    | .only1 => cutVal (s1 ℓ) *' d1 j
    | .only2 => cutVal (s2 ℓ) *' d2 j
    | .none  => u j
  have hunit_p : ∀ ℓ : Fin L, normSq (p ℓ) = one := by
    intro ℓ
    have hscale : ∀ (α : F) (x : Fin 2 → F), sq α = one → normSq x = one →
        normSq (fun j => α *' x j) = one := by
      intro α x hα hx
      unfold normSq dot
      calc finSum (fun j => (α *' x j) *' (α *' x j))
          = finSum (fun j => sq α *' (x j *' x j)) := finSum_congr (fun j => by unfold sq; ac_rfl)
        _ = sq α *' normSq x := finSum_mul_left _ _
        _ = one := by rw [hα, hx, one_mul]
    rcases h1 : s1 ℓ with ⟨a1, b1⟩
    rcases h2 : s2 ℓ with ⟨a2, b2⟩
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
      simp only [p, wireClassOf, h1, h2, cutVal, ↓reduceIte, beq_self_eq_true, Bool.false_eq_true]
    all_goals
      first
      | exact hu_unit
      | exact hscale one u (by unfold sq; exact one_mul one) hu_unit
      | exact hscale (neg one) u (by unfold sq; rw [neg_mul, mul_neg, neg_neg, one_mul]) hu_unit
      | exact hscale one v (by unfold sq; exact one_mul one) hv_unit
      | exact hscale (neg one) v (by unfold sq; rw [neg_mul, mul_neg, neg_neg, one_mul]) hv_unit
      | exact hscale one d1 (by unfold sq; exact one_mul one) hd1_unit
      | exact hscale (neg one) d1 (by unfold sq; rw [neg_mul, mul_neg, neg_neg, one_mul]) hd1_unit
      | exact hscale one d2 (by unfold sq; exact one_mul one) hd2_unit
      | exact hscale (neg one) d2 (by unfold sq; rw [neg_mul, mul_neg, neg_neg, one_mul]) hd2_unit
  have hv1_eval : bankVector w (fun ℓ => cutVal (F := F) (s1 ℓ)) p =
      fun j => ab_plus j +' W10 *' d1 j := by
    funext j
    unfold bankVector ab_plus Wpp Wpm W10
    rw [← finSum_mul_right, ← finSum_mul_right, ← finSum_mul_right, ← finSum_add, ← finSum_add]
    apply finSum_congr; intro ℓ
    dsimp only
    rcases h1 : s1 ℓ with ⟨a1, b1⟩
    rcases h2 : s2 ℓ with ⟨a2, b2⟩
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
      simp [p, wireClassOf, h1, h2, cutVal, mul_zero, zero_mul, one_mul, mul_one,
            add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg]
  have hv2_eval : bankVector w (fun ℓ => cutVal (F := F) (s2 ℓ)) p =
      fun j => ab_minus j +' W01 *' d2 j := by
    funext j
    unfold bankVector ab_minus Wpp Wpm W01
    rw [← finSum_mul_right, ← finSum_mul_right, ← finSum_mul_right, ← finSum_sub, ← finSum_add]
    apply finSum_congr; intro ℓ
    dsimp only
    rcases h1 : s1 ℓ with ⟨a1, b1⟩
    rcases h2 : s2 ℓ with ⟨a2, b2⟩
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
      simp [p, wireClassOf, h1, h2, cutVal, sub, mul_zero, zero_mul, one_mul, mul_one,
            add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg]
  have hv1_norm : norm (fun j => ab_plus j +' W10 *' d1 j) = norm ab_plus +' W10 := by
    have hfactor : (fun j => ab_plus j +' W10 *' d1 j) = fun j => (norm ab_plus +' W10) *' d1 j := by
      funext j
      rw [right_distrib]
      congr 1
      show ab_plus j = norm ab_plus *' (ab_plus j *' inv (norm ab_plus))
      calc ab_plus j = ab_plus j *' (norm ab_plus *' inv (norm ab_plus)) := by
              rw [mul_inv_cancel _ (ne_of_gt hab_plus_pos), mul_one]
        _ = norm ab_plus *' (ab_plus j *' inv (norm ab_plus)) := by ac_rfl
    rw [hfactor]
    have hnsq : normSq (fun j => (norm ab_plus +' W10) *' d1 j) = sq (norm ab_plus +' W10) := by
      unfold normSq dot
      calc finSum (fun j => ((norm ab_plus +' W10) *' d1 j) *' ((norm ab_plus +' W10) *' d1 j))
          = finSum (fun j => sq (norm ab_plus +' W10) *' (d1 j *' d1 j)) :=
              finSum_congr (fun j => by unfold sq; ac_rfl)
        _ = sq (norm ab_plus +' W10) *' normSq d1 := finSum_mul_left _ _
        _ = sq (norm ab_plus +' W10) := by rw [hd1_unit, mul_one]
    change sqrt (normSq (fun j => (norm ab_plus +' W10) *' d1 j)) = norm ab_plus +' W10
    rw [hnsq, sqrt_sq (add_nonneg (le_of_lt hab_plus_pos) hW10_0)]
  have hv2_norm : norm (fun j => ab_minus j +' W01 *' d2 j) = norm ab_minus +' W01 := by
    have hfactor : (fun j => ab_minus j +' W01 *' d2 j) = fun j => (norm ab_minus +' W01) *' d2 j := by
      funext j
      rw [right_distrib]
      congr 1
      show ab_minus j = norm ab_minus *' (ab_minus j *' inv (norm ab_minus))
      calc ab_minus j = ab_minus j *' (norm ab_minus *' inv (norm ab_minus)) := by
              rw [mul_inv_cancel _ (ne_of_gt hab_minus_pos), mul_one]
        _ = norm ab_minus *' (ab_minus j *' inv (norm ab_minus)) := by ac_rfl
    rw [hfactor]
    have hnsq : normSq (fun j => (norm ab_minus +' W01) *' d2 j) = sq (norm ab_minus +' W01) := by
      unfold normSq dot
      calc finSum (fun j => ((norm ab_minus +' W01) *' d2 j) *' ((norm ab_minus +' W01) *' d2 j))
          = finSum (fun j => sq (norm ab_minus +' W01) *' (d2 j *' d2 j)) :=
              finSum_congr (fun j => by unfold sq; ac_rfl)
        _ = sq (norm ab_minus +' W01) *' normSq d2 := finSum_mul_left _ _
        _ = sq (norm ab_minus +' W01) := by rw [hd2_unit, mul_one]
    change sqrt (normSq (fun j => (norm ab_minus +' W01) *' d2 j)) = norm ab_minus +' W01
    rw [hnsq, sqrt_sq (add_nonneg (le_of_lt hab_minus_pos) hW01_0)]
  refine ⟨p, hunit_p, ?_, ?_⟩
  · rw [hv1_eval, hv1_norm]
    have hr1_lt_ab : r1 <' norm ab_plus := by
      have hsq : sq r1 <' sq (norm ab_plus) := by rw [sq_norm, hab_plus_sq]; exact hcond1
      rcases lt_trichotomy r1 (norm ab_plus) with hlt | heq | hgt
      · exact hlt
      · rw [heq] at hsq; exact False.elim (lt_irrefl _ hsq)
      · exact False.elim (lt_irrefl _ (lt_trans hsq (sq_lt_sq_of_lt (le_of_lt hab_plus_pos) hgt)))
    have hle := add_lt_add_right W10 (lt_of_le_of_lt (le_posPart (ρ1 -' W10)) hr1_lt_ab)
    rwa [sub_add_cancel] at hle
  · rw [hv2_eval, hv2_norm]
    have hr2_lt_ab : r2 <' norm ab_minus := by
      have hsq : sq r2 <' sq (norm ab_minus) := by rw [sq_norm, hab_minus_sq]; exact hcond2
      rcases lt_trichotomy r2 (norm ab_minus) with hlt | heq | hgt
      · exact hlt
      · rw [heq] at hsq; exact False.elim (lt_irrefl _ hsq)
      · exact False.elim (lt_irrefl _ (lt_trans hsq (sq_lt_sq_of_lt (le_of_lt hab_minus_pos) hgt)))
    have hle := add_lt_add_right W01 (lt_of_le_of_lt (le_posPart (ρ2 -' W01)) hr2_lt_ab)
    rwa [sub_add_cancel] at hle

end TwoBankClassification

/-! ## 3. Delorme–Poljak SDP Duality, Symmetric `(L, s, λ)`-BIBDs & Uniqueness of the Fano Plane -/

section SemidefiniteDualityAndDesigns

variable {F : Type} [OrderedSqrtField F]

/-- **Theorem 3.1 (Delorme–Poljak / Lovász Semidefinite Duality for Competing Tensor Banks)**:
    For ANY weighted cut matrix `(M, w)`, bank weights `lam : Fin m → F`, and ANY diagonal
    dual certificate `y : Fin L → F` satisfying the positive-semidefinite certificate
      `∀ x : Fin L → F, ∑_r lam_r (∑_ℓ w_ℓ M_{r,ℓ} x_ℓ)^2 ≤ ∑_ℓ y_ℓ x_ℓ^2`,
    EVERY antipodal unit-sphere placement `p : Fin L → Fin D → F` in EVERY Hilbert space `ℝ^D`
    satisfies the universal bound
      `∑_r lam_r ‖v_r(p)‖_2^2 ≤ ∑_ℓ y_ℓ`! -/
theorem delorme_poljak_sdp_duality {L m D : Nat}
    (w : Fin L → F) (M : Fin m → Fin L → F) (lam : Fin m → F) (y : Fin L → F)
    (hcert : ∀ x : Fin L → F,
      finSum (fun r : Fin m => lam r *' sq (finSum (fun ℓ : Fin L => w ℓ *' M r ℓ *' x ℓ))) ≤'
      finSum (fun ℓ : Fin L => y ℓ *' sq (x ℓ)))
    (p : Fin L → Fin D → F) (hunit : ∀ ℓ, normSq (p ℓ) = one) :
    finSum (fun r : Fin m => lam r *' normSq (bankVector w (M r) p)) ≤' finSum y := by
  have hlhs : finSum (fun r : Fin m => lam r *' normSq (bankVector w (M r) p)) =
      finSum (fun j : Fin D => finSum (fun r : Fin m =>
        lam r *' sq (finSum (fun ℓ : Fin L => w ℓ *' M r ℓ *' p ℓ j)))) := by
    calc finSum (fun r => lam r *' finSum (fun j => sq (bankVector w (M r) p j)))
        = finSum (fun r => finSum (fun j => lam r *' sq (bankVector w (M r) p j))) :=
            finSum_congr (fun r => (finSum_mul_left (lam r) _).symm)
      _ = finSum (fun j => finSum (fun r => lam r *' sq (bankVector w (M r) p j))) := finSum_comm _
  have hrhs : finSum y = finSum (fun j : Fin D => finSum (fun ℓ : Fin L => y ℓ *' sq (p ℓ j))) := by
    calc finSum y
        = finSum (fun ℓ => y ℓ *' normSq (p ℓ)) :=
            finSum_congr (fun ℓ => by rw [hunit ℓ, mul_one])
      _ = finSum (fun ℓ => finSum (fun j => y ℓ *' sq (p ℓ j))) :=
            finSum_congr (fun ℓ => (finSum_mul_left (y ℓ) _).symm)
      _ = finSum (fun j => finSum (fun ℓ => y ℓ *' sq (p ℓ j))) := finSum_comm _
  rw [hlhs, hrhs]
  apply finSum_le_finSum; intro j
  exact hcert (fun ℓ => p ℓ j)

/-- A symmetric `(L, s, λ)` balanced incomplete block design (symmetric 2-design):
    `L` blocks on `L` points where every point lies in `s` blocks and every pair of
    distinct points lies in `λ` common blocks (automatically satisfying `s(s - 1) = λ(L - 1)`). -/
structure SymmetricBIBD (L s lam : Nat) where
  inc : Fin L → Fin L → Bool
  colWeight : ∀ ℓ : Fin L, countTrue (fun r => inc r ℓ) = s
  pairCooccur : ∀ ℓ ℓ' : Fin L, ℓ ≠ ℓ' → countTrue (fun r => inc r ℓ && inc r ℓ') = lam
  paramEq : s * (s - 1) = lam * (L - 1)

/-- Convert a Boolean incidence entry to a cut sign (`true ↦ -1`, `false ↦ +1`). -/
def bibdSign {L s lam : Nat} (B : SymmetricBIBD L s lam) (r ℓ : Fin L) : F :=
  if B.inc r ℓ then neg one else one

/-- Counting lemma: `∑_r (if b r then -1 else +1) = L - 2 * countTrue b` over any `OrderedSqrtField`. -/
theorem finSum_bool_sign_eval {n : Nat} (b : Fin n → Bool) :
    finSum (fun r : Fin n => if b r then neg (one (F := F)) else one) =
      ofNat n -' ofNat 2 *' ofNat (countTrue b) := by
  induction n with
  | zero => simp [finSum, countTrue, ofNat, mul_zero, sub_self]
  | succ k ih =>
    unfold finSum countTrue
    rw [ih (fun r => b r.castSucc)]
    have hstep : (ofNat (F := F) (k + 1) -' ofNat 2 *' ofNat (countTrue (fun r => b r.castSucc) +
          if b ⟨k, Nat.lt_succ_self k⟩ = true then 1 else 0)) =
        (ofNat k -' ofNat 2 *' ofNat (countTrue (fun r => b r.castSucc))) +'
          (if b ⟨k, Nat.lt_succ_self k⟩ = true then neg one else one) := by
      rw [ofNat_add k 1, ofNat_add (countTrue _) _]
      cases hbk : b ⟨k, Nat.lt_succ_self k⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have h0 : ofNat (F := F) 0 = zero := rfl
        rw [h0, ofNat_one_eq, add_zero]
        unfold sub; ac_rfl
      · simp only [↓reduceIte, left_distrib]
        have h2 : ofNat (F := F) 2 *' one = one +' one := by rw [mul_one, ofNat_two_eq]
        rw [ofNat_one_eq, h2]
        unfold sub
        rw [neg_add, neg_add]
        calc (ofNat k +' one) +' (neg (ofNat 2 *' ofNat (countTrue (fun r => b r.castSucc))) +' (neg one +' neg one))
            = (ofNat k +' neg (ofNat 2 *' ofNat (countTrue (fun r => b r.castSucc)))) +' neg one +' (one +' neg one) := by ac_rfl
          _ = (ofNat k +' neg (ofNat 2 *' ofNat (countTrue (fun r => b r.castSucc)))) +' neg one := by rw [add_neg, add_zero]
    rw [hstep]

/-- Inclusion-exclusion for `countTrue (b1 != b2)` on `Fin n`. -/
theorem countTrue_xor {n : Nat} (b1 b2 : Fin n → Bool) :
    countTrue (fun r => b1 r != b2 r) + 2 * countTrue (fun r => b1 r && b2 r) =
      countTrue b1 + countTrue b2 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold countTrue
    have hrec := ih (fun r => b1 r.castSucc) (fun r => b2 r.castSucc)
    have hstep : ∀ x y : Bool,
        (if (x != y) = true then 1 else 0) + 2 * (if (x && y) = true then 1 else 0) =
        (if x = true then 1 else 0) + (if y = true then 1 else 0) := by
      intro x y; cases x <;> cases y <;> decide
    have hs := hstep (b1 ⟨k, Nat.lt_succ_self k⟩) (b2 ⟨k, Nat.lt_succ_self k⟩)
    dsimp only at hrec ⊢
    omega

/-- **Theorem 3.2 (Exact Universal Hilbert-Space Identity for ANY Symmetric `(L, s, λ)`-BIBD)**:
    Using ONLY `m = L` competing banks (linearly many instead of the Johnson scheme's `C(L, s)`!),
    EVERY symmetric `(L, s, λ)`-BIBD obeys the EXACT universal Hilbert-space identity:
      `(L - 1) ∑_{r=1}^L ‖v_r(P)‖_2^2 = 4 L s (L - s) + ((L - 2s)^2 - L) ‖Σ‖_2^2`
    for EVERY dimension `D` and EVERY unit-sphere placement `P : Fin L → Fin D → F`! -/
theorem symmetric_bibd_exact_hilbert_identity {L s lam D : Nat} (hL : 2 ≤ L) (hs : s ≤ L)
    (B : SymmetricBIBD L s lam)
    (p : Fin L → Fin D → F) (hunit : ∀ ℓ, normSq (p ℓ) = one) :
    let sumP : Fin D → F := fun j => finSum (fun ℓ => p ℓ j)
    ofNat (L - 1) *' finSum (fun r : Fin L => normSq (bankVector (fun _ => one) (bibdSign B r) p)) =
      ofNat (4 * L * s * (L - s)) +'
      (sq (ofNat L -' ofNat 2 *' ofNat s) -' ofNat L) *' normSq sumP := by
  intro sumP
  let Δ : F := sq (ofNat L -' ofNat 2 *' ofNat s) -' ofNat L
  -- Step 1: exact off-diagonal correlation `(L - 1) ∑_r M_{r,ℓ} M_{r,ℓ'} = Δ`!
  have hoff : ∀ ℓ ℓ' : Fin L, ℓ ≠ ℓ' →
      ofNat (F := F) (L - 1) *' finSum (fun r => bibdSign B r ℓ *' bibdSign B r ℓ') = Δ := by
    intro ℓ ℓ' hne
    have hprod : finSum (fun r => bibdSign (F := F) B r ℓ *' bibdSign B r ℓ') =
        ofNat L -' ofNat 2 *' ofNat (countTrue (fun r => B.inc r ℓ != B.inc r ℓ')) := by
      have hev := finSum_bool_sign_eval (F := F) (fun r => B.inc r ℓ != B.inc r ℓ')
      rw [← hev]
      apply finSum_congr; intro r
      unfold bibdSign
      cases B.inc r ℓ <;> cases B.inc r ℓ' <;>
        simp [one_mul, neg_mul, mul_neg, neg_neg]
    rw [hprod]
    have hxor := countTrue_xor (fun r => B.inc r ℓ) (fun r => B.inc r ℓ')
    rw [B.colWeight ℓ, B.colWeight ℓ', B.pairCooccur ℓ ℓ' hne] at hxor
    have hxor_eq : countTrue (fun r => B.inc r ℓ != B.inc r ℓ') + 2 * lam = 2 * s := by omega
    have hxor_F : ofNat (F := F) (countTrue (fun r => B.inc r ℓ != B.inc r ℓ')) =
        ofNat 2 *' ofNat s -' ofNat 2 *' ofNat lam := by
      have hc := congrArg (ofNat (F := F)) hxor_eq
      rw [ofNat_add, ofNat_mul, ofNat_mul] at hc
      have h2 := congrArg (fun z => z -' ofNat 2 *' ofNat lam) hc
      rwa [add_sub_cancel] at h2
    rw [hxor_F]
    -- `(L - 1)(L - 2(2s - 2λ)) = (L - 1)(L - 4s) + 4(L - 1)λ = (L - 1)(L - 4s) + 4 s (s - 1) = (L - 2s)^2 - L`!
    have hparam : ofNat (F := F) (L - 1) *' ofNat lam = ofNat (s * (s - 1)) := by
      rw [← ofNat_mul, Nat.mul_comm, ← B.paramEq]
    have hss : ofNat (F := F) (s * (s - 1)) +' ofNat s = sq (ofNat s) := by
      have hn : s * (s - 1) + s = s * s := by
        cases s with | zero => rfl | succ m => simp [Nat.mul_succ, Nat.succ_mul]
      have hc := congrArg (ofNat (F := F)) hn
      rw [ofNat_add, ofNat_mul s s] at hc
      exact hc
    have hL1 : ofNat (F := F) (L - 1) +' one = ofNat L := by
      have hn : (L - 1) + 1 = L := by omega
      have hc := congrArg (ofNat (F := F)) hn
      rw [ofNat_add, ofNat_one_eq] at hc
      exact hc
    have hL1_eq : ofNat (F := F) (L - 1) = ofNat L -' one := by
      have := congrArg (fun z => z -' one) hL1
      rwa [add_sub_cancel] at this
    have hss_eq : ofNat (F := F) (s * (s - 1)) = sq (ofNat s) -' ofNat s := by
      have := congrArg (fun z => z -' ofNat s) hss
      rwa [add_sub_cancel] at this
    have h22 : ofNat (F := F) 2 *' ofNat 2 = ofNat 4 := by rw [← ofNat_mul]
    have hstep1 : ofNat (F := F) (L - 1) *' (ofNat L -' ofNat 2 *' (ofNat 2 *' ofNat s -' ofNat 2 *' ofNat lam)) =
        ofNat (L - 1) *' ofNat L -' ofNat 4 *' ofNat (L - 1) *' ofNat s +' ofNat 4 *' (ofNat (L - 1) *' ofNat lam) := by
      rw [sub_distrib_left, sub_distrib_left, sub_distrib_left]
      have h4s : ofNat (F := F) (L - 1) *' (ofNat 2 *' (ofNat 2 *' ofNat s)) =
          ofNat 4 *' ofNat (L - 1) *' ofNat s := by
        calc ofNat (L - 1) *' (ofNat 2 *' (ofNat 2 *' ofNat s))
            = (ofNat 2 *' ofNat 2) *' ofNat (L - 1) *' ofNat s := by ac_rfl
          _ = ofNat 4 *' ofNat (L - 1) *' ofNat s := by rw [h22]
      have h4lam : ofNat (F := F) (L - 1) *' (ofNat 2 *' (ofNat 2 *' ofNat lam)) =
          ofNat 4 *' (ofNat (L - 1) *' ofNat lam) := by
        calc ofNat (L - 1) *' (ofNat 2 *' (ofNat 2 *' ofNat lam))
            = (ofNat 2 *' ofNat 2) *' (ofNat (L - 1) *' ofNat lam) := by ac_rfl
          _ = ofNat 4 *' (ofNat (L - 1) *' ofNat lam) := by rw [h22]
      rw [h4s, h4lam]
      unfold sub; rw [neg_add, neg_neg]; ac_rfl
    rw [hstep1, hparam, hL1_eq, hss_eq]
    -- Pure polynomial identity in `ofNat L` and `ofNat s`!
    unfold Δ sq
    have h4mul : ofNat (F := F) 4 *' (ofNat L -' one) *' ofNat s =
        ofNat 4 *' ofNat L *' ofNat s -' ofNat 4 *' ofNat s := by
      rw [sub_distrib_left, mul_one, sub_distrib_right]
    rw [h4mul]
    simp only [sub_distrib_left, sub_distrib_right, one_mul]
    have h2L : ofNat (F := F) L *' (ofNat 2 *' ofNat s) +' (ofNat 2 *' ofNat s) *' ofNat L =
        ofNat 4 *' ofNat L *' ofNat s := by
      calc ofNat L *' (ofNat 2 *' ofNat s) +' (ofNat 2 *' ofNat s) *' ofNat L
          = (ofNat 2 +' ofNat 2) *' (ofNat L *' ofNat s) := by rw [right_distrib]; ac_rfl
        _ = ofNat 4 *' ofNat L *' ofNat s := by rw [← ofNat_add]; exact (mul_assoc _ _ _).symm
    have h4ss : (ofNat (F := F) 2 *' ofNat s) *' (ofNat 2 *' ofNat s) =
        ofNat 4 *' (ofNat s *' ofNat s) := by
      calc (ofNat 2 *' ofNat s) *' (ofNat 2 *' ofNat s)
          = (ofNat 2 *' ofNat 2) *' (ofNat s *' ofNat s) := by ac_rfl
        _ = ofNat 4 *' (ofNat s *' ofNat s) := by rw [h22]
    rw [h4ss]
    unfold sub
    simp only [neg_add, neg_neg]
    have hlhs_simp :
        (ofNat (F := F) L *' ofNat L +' neg (ofNat L)) +'
          (neg (ofNat 4 *' ofNat L *' ofNat s) +' ofNat 4 *' ofNat s) +'
          (ofNat 4 *' (ofNat s *' ofNat s) +' neg (ofNat 4 *' ofNat s)) =
        ofNat L *' ofNat L +' neg (ofNat 4 *' ofNat L *' ofNat s) +'
          ofNat 4 *' (ofNat s *' ofNat s) +' neg (ofNat L) := by
      calc (ofNat L *' ofNat L +' neg (ofNat L)) +'
            (neg (ofNat 4 *' ofNat L *' ofNat s) +' ofNat 4 *' ofNat s) +'
            (ofNat 4 *' (ofNat s *' ofNat s) +' neg (ofNat 4 *' ofNat s))
          = ofNat L *' ofNat L +' neg (ofNat 4 *' ofNat L *' ofNat s) +'
            ofNat 4 *' (ofNat s *' ofNat s) +' neg (ofNat L) +'
            (ofNat 4 *' ofNat s +' neg (ofNat 4 *' ofNat s)) := by ac_rfl
        _ = ofNat L *' ofNat L +' neg (ofNat 4 *' ofNat L *' ofNat s) +'
            ofNat 4 *' (ofNat s *' ofNat s) +' neg (ofNat L) := by rw [add_neg, add_zero]
    have hrhs_simp :
        (ofNat (F := F) L *' ofNat L +' neg ((ofNat 2 *' ofNat s) *' ofNat L)) +'
          (neg (ofNat L *' (ofNat 2 *' ofNat s)) +' ofNat 4 *' (ofNat s *' ofNat s)) +' neg (ofNat L) =
        ofNat L *' ofNat L +' neg (ofNat 4 *' ofNat L *' ofNat s) +'
          ofNat 4 *' (ofNat s *' ofNat s) +' neg (ofNat L) := by
      have hneg2L : neg (ofNat (F := F) L *' (ofNat 2 *' ofNat s)) +'
          neg ((ofNat 2 *' ofNat s) *' ofNat L) = neg (ofNat 4 *' ofNat L *' ofNat s) := by
        rw [← neg_add, h2L]
      calc (ofNat L *' ofNat L +' neg ((ofNat 2 *' ofNat s) *' ofNat L)) +'
            (neg (ofNat L *' (ofNat 2 *' ofNat s)) +' ofNat 4 *' (ofNat s *' ofNat s)) +' neg (ofNat L)
          = ofNat L *' ofNat L +'
            (neg (ofNat L *' (ofNat 2 *' ofNat s)) +' neg ((ofNat 2 *' ofNat s) *' ofNat L)) +'
            ofNat 4 *' (ofNat s *' ofNat s) +' neg (ofNat L) := by ac_rfl
        _ = ofNat L *' ofNat L +' neg (ofNat 4 *' ofNat L *' ofNat s) +'
            ofNat 4 *' (ofNat s *' ofNat s) +' neg (ofNat L) := by rw [hneg2L]
    rw [hlhs_simp, hrhs_simp]
  -- Step 2: Expand `∑_r ‖v_r(p)‖^2` using `hoff` and `hunit`!
  have hdiag_sum : ∀ ℓ : Fin L,
      ofNat (F := F) (L - 1) *' finSum (fun r => bibdSign B r ℓ *' bibdSign B r ℓ) =
        ofNat (L * (L - 1)) := by
    intro ℓ
    have h1 : finSum (fun r => bibdSign (F := F) B r ℓ *' bibdSign B r ℓ) = ofNat L := by
      calc finSum (fun r => bibdSign B r ℓ *' bibdSign B r ℓ)
          = finSum (fun _ : Fin L => one (F := F)) := by
              apply finSum_congr; intro r; unfold bibdSign
              cases B.inc r ℓ <;> simp [one_mul, neg_mul, mul_neg, neg_neg]
        _ = ofNat L := by rw [finSum_const, mul_one]
    rw [h1, ← ofNat_mul, Nat.mul_comm]
  have hswap : ofNat (F := F) (L - 1) *'
      finSum (fun r : Fin L => normSq (bankVector (fun _ => one) (bibdSign B r) p)) =
      finSum (fun ℓ => finSum (fun ℓ' =>
        (ofNat (L - 1) *' finSum (fun r => bibdSign B r ℓ *' bibdSign B r ℓ')) *' dot (p ℓ) (p ℓ'))) := by
    have hv_exp : ∀ r : Fin L,
        normSq (bankVector (fun _ => one) (bibdSign B r) p) =
          finSum (fun ℓ => finSum (fun ℓ' => bibdSign B r ℓ *' bibdSign B r ℓ' *' dot (p ℓ) (p ℓ'))) := by
      intro r
      unfold normSq dot bankVector
      calc finSum (fun j => finSum (fun ℓ => one *' bibdSign B r ℓ *' p ℓ j) *'
              finSum (fun ℓ' => one *' bibdSign B r ℓ' *' p ℓ' j))
          = finSum (fun j => finSum (fun ℓ => finSum (fun ℓ' =>
              bibdSign B r ℓ *' bibdSign B r ℓ' *' (p ℓ j *' p ℓ' j)))) := by
              apply finSum_congr; intro j
              rw [← finSum_mul_right]
              apply finSum_congr; intro ℓ
              rw [← finSum_mul_left]
              apply finSum_congr; intro ℓ'; simp only [one_mul]; ac_rfl
        _ = finSum (fun ℓ => finSum (fun j => finSum (fun ℓ' =>
              bibdSign B r ℓ *' bibdSign B r ℓ' *' (p ℓ j *' p ℓ' j)))) := finSum_comm _
        _ = finSum (fun ℓ => finSum (fun ℓ' => finSum (fun j =>
              bibdSign B r ℓ *' bibdSign B r ℓ' *' (p ℓ j *' p ℓ' j)))) :=
              finSum_congr (fun _ => finSum_comm _)
        _ = finSum (fun ℓ => finSum (fun ℓ' =>
              bibdSign B r ℓ *' bibdSign B r ℓ' *' finSum (fun j => p ℓ j *' p ℓ' j))) :=
              finSum_congr (fun _ => finSum_congr (fun _ => finSum_mul_left _ _))
    rw [finSum_congr hv_exp, ← finSum_mul_left]
    rw [finSum_congr (fun r => (finSum_mul_left (ofNat (F := F) (L - 1)) _).symm), finSum_comm]
    apply finSum_congr; intro ℓ
    rw [finSum_congr (fun r => (finSum_mul_left (ofNat (F := F) (L - 1)) _).symm), finSum_comm]
    apply finSum_congr; intro ℓ'
    rw [← finSum_mul_left, ← finSum_mul_right]
    apply finSum_congr; intro r; ac_rfl
  rw [hswap]
  have hterm : ∀ ℓ ℓ' : Fin L,
      (ofNat (F := F) (L - 1) *' finSum (fun r => bibdSign B r ℓ *' bibdSign B r ℓ')) *' dot (p ℓ) (p ℓ') =
      Δ *' dot (p ℓ) (p ℓ') +' (if ℓ = ℓ' then ofNat (L * (L - 1)) -' Δ else zero) := by
    intro ℓ ℓ'
    by_cases h : ℓ = ℓ'
    · subst h
      have hu : dot (p ℓ) (p ℓ) = one := hunit ℓ
      rw [hdiag_sum ℓ, hu, mul_one, mul_one, if_pos rfl, add_comm, sub_add_cancel]
    · rw [hoff ℓ ℓ' h, if_neg h, add_zero]
  rw [finSum_congr (fun ℓ => finSum_congr (hterm ℓ))]
  rw [finSum_congr (fun _ => finSum_add _ _), finSum_add]
  have h1 : finSum (fun ℓ => finSum (fun ℓ' => Δ *' dot (p ℓ) (p ℓ'))) = Δ *' normSq sumP := by
    rw [finSum_congr (fun _ => finSum_mul_left Δ _), finSum_mul_left]
    congr 1
    unfold normSq dot sumP
    calc finSum (fun ℓ => finSum (fun ℓ' => finSum (fun j => p ℓ j *' p ℓ' j)))
        = finSum (fun ℓ => finSum (fun j => finSum (fun ℓ' => p ℓ j *' p ℓ' j))) :=
            finSum_congr (fun _ => finSum_comm _)
      _ = finSum (fun j => finSum (fun ℓ => finSum (fun ℓ' => p ℓ j *' p ℓ' j))) := finSum_comm _
      _ = finSum (fun j => finSum (fun ℓ => p ℓ j) *' finSum (fun ℓ' => p ℓ' j)) := by
            apply finSum_congr; intro j
            rw [← finSum_mul_right]
            apply finSum_congr; intro ℓ
            rw [← finSum_mul_left]
  have h2 : finSum (fun ℓ : Fin L => finSum (fun ℓ' : Fin L =>
      if ℓ = ℓ' then ofNat (L * (L - 1)) -' Δ else zero)) =
      ofNat L *' (ofNat (L * (L - 1)) -' Δ) := by
    calc finSum (fun ℓ : Fin L => finSum (fun ℓ' : Fin L =>
            if ℓ = ℓ' then ofNat (L * (L - 1)) -' Δ else zero))
        = finSum (fun _ : Fin L => ofNat (F := F) (L * (L - 1)) -' Δ) := by
            apply finSum_congr; intro ℓ
            rw [finSum_single ℓ _ (fun ℓ' hne => if_neg (Ne.symm hne)), if_pos rfl]
      _ = ofNat L *' (ofNat (L * (L - 1)) -' Δ) := finSum_const _
  have hconst : ofNat (F := F) L *' (ofNat (L * (L - 1)) -' Δ) = ofNat (4 * L * s * (L - s)) := by
    have hLL : ofNat (F := F) (L * (L - 1)) +' ofNat L = sq (ofNat L) := by
      have hn : L * (L - 1) + L = L * L := by
        cases L with | zero => omega | succ m => simp [Nat.mul_succ, Nat.succ_mul]
      have hc := congrArg (ofNat (F := F)) hn
      rw [ofNat_add, ofNat_mul L L] at hc
      exact hc
    have h4s : sq (ofNat (F := F) L) -' sq (ofNat L -' ofNat 2 *' ofNat s) = ofNat (4 * s * (L - s)) := by
      have hsq : sq (ofNat (F := F) L -' ofNat 2 *' ofNat s) =
          sq (ofNat L) -' ofNat 4 *' ofNat L *' ofNat s +' ofNat 4 *' sq (ofNat s) := by
        unfold sq
        rw [sub_distrib_left, sub_distrib_right, sub_distrib_right]
        have h22 : ofNat (F := F) 2 *' ofNat 2 = ofNat 4 := by rw [← ofNat_mul]
        have h2s : (ofNat (F := F) 2 *' ofNat s) *' (ofNat 2 *' ofNat s) =
            ofNat 4 *' (ofNat s *' ofNat s) := by
          calc (ofNat 2 *' ofNat s) *' (ofNat 2 *' ofNat s)
              = (ofNat 2 *' ofNat 2) *' (ofNat s *' ofNat s) := by ac_rfl
            _ = ofNat 4 *' (ofNat s *' ofNat s) := by rw [h22]
        have hmid : ofNat (F := F) L *' (ofNat 2 *' ofNat s) +' (ofNat 2 *' ofNat s) *' ofNat L =
            ofNat 4 *' ofNat L *' ofNat s := by
          calc ofNat L *' (ofNat 2 *' ofNat s) +' (ofNat 2 *' ofNat s) *' ofNat L
              = (ofNat 2 +' ofNat 2) *' (ofNat L *' ofNat s) := by rw [right_distrib]; ac_rfl
            _ = ofNat 4 *' ofNat L *' ofNat s := by rw [← ofNat_add]; exact (mul_assoc _ _ _).symm
        rw [h2s]; unfold sub; rw [neg_add, neg_neg]
        calc (ofNat L *' ofNat L +' neg (ofNat 2 *' ofNat s *' ofNat L)) +'
              (neg (ofNat L *' (ofNat 2 *' ofNat s)) +' ofNat 4 *' (ofNat s *' ofNat s))
            = ofNat L *' ofNat L +'
              neg (ofNat L *' (ofNat 2 *' ofNat s) +' (ofNat 2 *' ofNat s) *' ofNat L) +'
              ofNat 4 *' (ofNat s *' ofNat s) := by rw [neg_add]; ac_rfl
          _ = ofNat L *' ofNat L +' neg (ofNat 4 *' ofNat L *' ofNat s) +'
              ofNat 4 *' (ofNat s *' ofNat s) := by rw [hmid]
      have hn : 4 * s * (L - s) + 4 * s * s = 4 * L * s := by
        have hLs : (L - s) + s = L := by omega
        calc 4 * s * (L - s) + 4 * s * s
            = 4 * s * ((L - s) + s) := by rw [Nat.mul_add]
          _ = 4 * s * L := by rw [hLs]
          _ = 4 * L * s := by ac_rfl
      have hF := congrArg (ofNat (F := F)) hn
      simp only [ofNat_add, ofNat_mul] at hF
      have hF2 := congrArg (fun z => z -' ofNat 4 *' ofNat s *' ofNat s) hF
      rw [add_sub_cancel] at hF2
      rw [hsq, ofNat_mul (4 * s) (L - s), ofNat_mul 4 s, hF2]
      unfold sub sq
      rw [neg_add, neg_add, neg_neg, mul_assoc (ofNat (F := F) 4) (ofNat s) (ofNat s)]
      calc ofNat L *' ofNat L +' ((neg (ofNat L *' ofNat L) +' ofNat 4 *' ofNat L *' ofNat s) +'
              neg (ofNat 4 *' (ofNat s *' ofNat s)))
          = (ofNat 4 *' ofNat L *' ofNat s +' neg (ofNat 4 *' (ofNat s *' ofNat s))) +'
            (ofNat L *' ofNat L +' neg (ofNat L *' ofNat L)) := by ac_rfl
        _ = ofNat 4 *' ofNat L *' ofNat s +' neg (ofNat 4 *' (ofNat s *' ofNat s)) := by rw [add_neg, add_zero]
    have hdiff : ofNat (F := F) (L * (L - 1)) -' Δ = ofNat (4 * s * (L - s)) := by
      unfold Δ
      calc ofNat (L * (L - 1)) -' (sq (ofNat L -' ofNat 2 *' ofNat s) -' ofNat L)
          = (ofNat (L * (L - 1)) +' ofNat L) -' sq (ofNat L -' ofNat 2 *' ofNat s) := by
              unfold sub; rw [neg_add, neg_neg]; ac_rfl
        _ = ofNat (4 * s * (L - s)) := by rw [hLL, h4s]
    rw [hdiff, ← ofNat_mul]
    congr 1; ac_rfl
  rw [h1, h2, hconst, add_comm]

/-- **Theorem 3.4 (Uniqueness of the Fano Plane `PG(2, 2)` Among ALL Projective Planes `PG(2, q)`)**:
    For EVERY integer `q ≥ 2`, setting `L = q^2 + q + 1` and `s = q + 1` (the parameters of a
    projective plane of order `q`), the Johnson/BIBD phase discriminant
      `Δ(L, s) = (L - 2s)^2 - L`
    satisfies:
    1. `Δ(L, s) < 0` (subcritical: regular simplex beats 1D) **IF AND ONLY IF** `q = 2` (Fano plane!);
    2. For EVERY `q ≥ 3`, `Δ(L, s) > 0` (supercritical: 1D collinear placement is globally optimal!). -/
theorem fano_plane_unique_subcritical_projective_plane (q : Nat) (hq : 2 ≤ q) :
    let L : Int := (q : Int) * q + q + 1
    let s : Int := (q : Int) + 1
    (((L - 2 * s) * (L - 2 * s) < L) ↔ q = 2) ∧
    (3 ≤ q → L < (L - 2 * s) * (L - 2 * s)) := by
  intro L s
  have hfactor : (L - 2 * s) * (L - 2 * s) - L =
      (q : Int) * ((q : Int) + 1) * ((q : Int) * q - 3 * q + 1) := by
    let x : Int := (q : Int)
    have hL2s : L - 2 * s = x * x - x - 1 := by dsimp only [L, s, x]; omega
    rw [hL2s]
    have h1 : (x * x - x - 1) * (x * x - x - 1) - (x * x + x + 1) =
        x * x * x * x - 2 * (x * x * x) - 2 * (x * x) + x := by
      have ha : (x * x - x - 1) * (x * x - x - 1) =
          (x * x) * (x * x) - (x * x) * x - (x * x) - (x * (x * x) - x * x - x) - (x * x - x - 1) := by
        rw [Int.sub_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
        simp only [Int.one_mul, Int.mul_one]
      have h4 : (x * x) * (x * x) = x * x * x * x := by ac_rfl
      have h3 : x * (x * x) = x * x * x := by ac_rfl
      rw [ha, h4, h3]; omega
    have h2 : x * (x + 1) * (x * x - 3 * x + 1) =
        x * x * x * x - 2 * (x * x * x) - 2 * (x * x) + x := by
      have ha : x * (x + 1) * (x * x - 3 * x + 1) =
          (x * x + x) * (x * x) - (x * x + x) * (3 * x) + (x * x + x) := by
        rw [Int.mul_add, Int.mul_one, Int.mul_add, Int.mul_sub, Int.mul_one]
      have hb : (x * x + x) * (x * x) = (x * x) * (x * x) + x * (x * x) := Int.add_mul _ _ _
      have hc : (x * x + x) * (3 * x) = (x * x) * (3 * x) + x * (3 * x) := Int.add_mul _ _ _
      have h4 : (x * x) * (x * x) = x * x * x * x := by ac_rfl
      have h3 : x * (x * x) = x * x * x := by ac_rfl
      have h3' : (x * x) * (3 * x) = 3 * (x * x * x) := by ac_rfl
      have h2' : x * (3 * x) = 3 * (x * x) := by ac_rfl
      rw [ha, hb, hc, h4, h3, h3', h2']; omega
    show (x * x - x - 1) * (x * x - x - 1) - (x * x + x + 1) = x * (x + 1) * (x * x - 3 * x + 1)
    rw [h1, h2]
  have hge3 : 3 ≤ q → L < (L - 2 * s) * (L - 2 * s) := by
    intro hq3
    have hq_pos : (0 : Int) < q := by omega
    have hq1_pos : (0 : Int) < (q : Int) + 1 := by omega
    have hquad_pos : (0 : Int) < (q : Int) * q - 3 * q + 1 := by
      have hmul : 3 * (q : Int) ≤ (q : Int) * q :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    have hprod_pos : (0 : Int) < (q : Int) * ((q : Int) + 1) * ((q : Int) * q - 3 * q + 1) :=
      Int.mul_pos (Int.mul_pos hq_pos hq1_pos) hquad_pos
    omega
  refine ⟨?_, hge3⟩
  constructor
  · intro hlt
    by_cases hq2 : q = 2
    · exact hq2
    · have := hge3 (by omega); omega
  · intro hq2
    subst hq2; decide

/-- Explicit `7 × 7` cyclic difference-set incidence matrix of the Fano plane `PG(2, 2)`
    (difference set `{0, 1, 3} mod 7`). -/
def fanoInc (r ℓ : Fin 7) : Bool :=
  let d := (ℓ.val + 7 - r.val) % 7
  d == 0 || d == 1 || d == 3

/-- The explicit Fano plane `fanoInc` is a verified symmetric `(7, 3, 1)`-BIBD. -/
def fanoBIBD : SymmetricBIBD 7 3 1 where
  inc := fanoInc
  colWeight := by decide
  pairCooccur := by decide
  paramEq := by decide

/-- **Theorem 3.5 (Fano Plane `PG(2, 2)`: Exact `1D = 1` vs `6`-Simplex `= 2√2` Jump)**:
    1. Every 1D antipodal placement `p ∈ {±1}^7` on the 7 points of the Fano plane has
       some line `r` with `|v_r(p)| ≤ 1` (pure kernel `decide`, zero axioms!).
    2. Meanwhile, our regular 6-simplex in `ℝ^7` achieves `‖v_r‖_2^2 = 8` (`‖v_r‖_2 = 2√2`)
       simultaneously on ALL 7 lines of the Fano plane, matching the global Hilbert-space
       optimum `∑_{r=1}^7 ‖v_r‖_2^2 ≤ 56`! -/
theorem fano_plane_1d_ceiling_vs_simplex {F : Type} [OrderedSqrtField F] :
    (∀ p : Fin 7 → Bool, ∃ r : Fin 7,
      Int.natAbs (intBankSum (fanoInc r) p) ≤ 1) ∧
    (∃ p : Fin 7 → Fin 7 → F,
      (∀ ℓ, normSq (p ℓ) = one) ∧
      (∀ r : Fin 7, normSq (bankVector (fun _ => one) (bibdSign fanoBIBD r) p) = ofNat 8)) ∧
    (∀ {D : Nat} (p : Fin 7 → Fin D → F), (∀ ℓ, normSq (p ℓ) = one) →
      finSum (fun r : Fin 7 => normSq (bankVector (fun _ => one) (bibdSign fanoBIBD r) p)) ≤' ofNat 56) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Exhaustive verification over all `2^7 = 128` 1D placements via pure kernel `decide`!
    have hall : ∀ b0 b1 b2 b3 b4 b5 b6 : Bool,
        ∃ r : Fin 7,
          Int.natAbs (intBankSum (fanoInc r) (fun i =>
            match i.val with
            | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | _ => b6)) ≤ 1 := by
      decide
    intro p
    obtain ⟨r, hr⟩ := hall (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6)
    have hpeq : (fun i : Fin 7 => match i.val with
        | 0 => p 0 | 1 => p 1 | 2 => p 2 | 3 => p 3 | 4 => p 4 | 5 => p 5 | _ => p 6) = p := by
      funext i
      match i with
      | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
      | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl
    rw [hpeq] at hr
    exact ⟨r, hr⟩
  · obtain ⟨p, hunit, _, hnorm⟩ := regular_simplex_exact_bank_norm (F := F) (L := 7) (by omega)
    refine ⟨p, hunit, ?_⟩
    intro r
    have hrow : countTrue (fanoInc r) = 3 := by revert r; decide
    have hsign : bibdSign (F := F) fanoBIBD r = maskSign (fanoInc r) := rfl
    rw [hsign, hnorm (fanoInc r), hrow]
    -- `ofNat (4 * 3 * (7 - 3)) /' ofNat (7 - 1) = ofNat 48 /' ofNat 6 = ofNat 8`
    have h6pos : zero <' ofNat (F := F) 6 := ofNat_pos (by omega)
    have h48 : ofNat (F := F) (4 * 3 * (7 - 3)) = ofNat 8 *' ofNat 6 := by
      rw [← ofNat_mul]
    show ofNat (4 * 3 * (7 - 3)) /' ofNat 6 = ofNat 8
    rw [h48]; unfold div; rw [mul_assoc, mul_inv_cancel _ (ne_of_gt h6pos), mul_one]
  · intro D p hunit
    have hid := symmetric_bibd_exact_hilbert_identity (F := F) (by omega) (by omega) fanoBIBD p hunit
    dsimp only at hid
    -- `6 * ∑ ‖v_r‖^2 = 336 + (-6) * ‖Σ‖^2 ≤ 336`, divide by `6`!
    have hΔ : sq (ofNat (F := F) 7 -' ofNat 2 *' ofNat 3) -' ofNat 7 = neg (ofNat 6) := by
      have h23 : ofNat (F := F) 2 *' ofNat 3 = ofNat 6 := by rw [← ofNat_mul]
      have h76 : ofNat (F := F) 7 -' ofNat 6 = one := by
        have h : ofNat (F := F) 6 +' one = ofNat 7 := by rw [← ofNat_one_eq, ← ofNat_add]
        have := congrArg (fun z => z -' ofNat 6) h
        rw [add_comm, add_sub_cancel] at this
        exact this.symm
      have h17 : one -' ofNat (F := F) 7 = neg (ofNat 6) := by
        have h : ofNat (F := F) 6 +' one = ofNat 7 := by rw [← ofNat_one_eq, ← ofNat_add]
        rw [← h]; unfold sub; rw [neg_add]
        calc one +' (neg (ofNat 6) +' neg one) = neg (ofNat 6) +' (one +' neg one) := by ac_rfl
          _ = neg (ofNat 6) := by rw [add_neg, add_zero]
      rw [h23, h76]; unfold sq; rw [one_mul, h17]
    rw [hΔ] at hid
    have h6pos : zero <' ofNat (F := F) 6 := ofNat_pos (by omega)
    have hneg_le : neg (ofNat (F := F) 6) *' normSq (fun j => finSum (fun ℓ => p ℓ j)) ≤' zero := by
      rw [neg_mul]
      have hnonneg := mul_nonneg (le_of_lt h6pos) (normSq_nonneg (fun j => finSum (fun ℓ => p ℓ j)))
      have := neg_le_neg_of_le hnonneg
      rwa [neg_zero] at this
    have hle : ofNat (F := F) 6 *' finSum (fun r => normSq (bankVector (fun _ => one) (bibdSign fanoBIBD r) p)) ≤'
        ofNat (4 * 7 * 3 * (7 - 3)) := by
      rw [hid]
      have := add_le_add_left (ofNat (F := F) (4 * 7 * 3 * (7 - 3))) hneg_le
      rwa [add_zero] at this
    have h336 : ofNat (F := F) (4 * 7 * 3 * (7 - 3)) = ofNat 6 *' ofNat 56 := by rw [← ofNat_mul]
    rw [h336] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt (inv_pos h6pos))
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel _ (ne_of_gt h6pos), one_mul, one_mul] at hmul
    exact hmul

end SemidefiniteDualityAndDesigns

/-! ## 4. Infinite Sylvester–Hadamard 2-Design Family & Exact Bent-Function 1D Threshold -/

section SylvesterDesignAndBentFunctions

variable {F : Type} [OrderedSqrtField F]

/-- Row 0 and column 0 of `walsh s` are identically `+1`. -/
theorem walsh_row0 (s : Nat) (c : Fin (2 ^ s)) :
    walsh (F := F) s ⟨0, Nat.two_pow_pos s⟩ c = one := by
  induction s with
  | zero => rfl
  | succ k ih =>
    have h0 : (0 : Nat) < 2 ^ k := Nat.two_pow_pos k
    by_cases hc : c.val < 2 ^ k
    · rw [walsh_TL k _ _ h0 hc]; exact ih _
    · rw [walsh_TR k _ _ h0 hc]; exact ih _

theorem walsh_col0 (s : Nat) (r : Fin (2 ^ s)) :
    walsh (F := F) s r ⟨0, Nat.two_pow_pos s⟩ = one := by
  induction s with
  | zero => rfl
  | succ k ih =>
    have h0 : (0 : Nat) < 2 ^ k := Nat.two_pow_pos k
    by_cases hr : r.val < 2 ^ k
    · rw [walsh_TL k _ _ hr h0]; exact ih _
    · rw [walsh_BL k _ _ hr h0]; exact ih _

/-- Symmetry of the Sylvester–Walsh matrix: `walsh s r c = walsh s c r`. -/
theorem walsh_symm (s : Nat) (r c : Fin (2 ^ s)) :
    walsh (F := F) s r c = walsh s c r := by
  induction s with
  | zero => rfl
  | succ k ih =>
    by_cases hr : r.val < 2 ^ k <;> by_cases hc : c.val < 2 ^ k
    · rw [walsh_TL k _ _ hr hc, walsh_TL k _ _ hc hr]; exact ih _ _
    · rw [walsh_TR k _ _ hr hc, walsh_BL k _ _ hc hr]; exact ih _ _
    · rw [walsh_BL k _ _ hr hc, walsh_TR k _ _ hc hr]; exact ih _ _
    · rw [walsh_BR k _ _ hr hc, walsh_BR k _ _ hc hr]; rw [ih]

/-- The infinite Sylvester–Hadamard symmetric 2-design cut matrix `B_k` of order `L = 2^k - 1`,
    obtained by deleting row 0 and column 0 of `walsh k`. -/
def sylvesterDesign (k : Nat) (r ℓ : Fin (2 ^ k - 1)) : F :=
  walsh k ⟨r.val + 1, by have := r.isLt; have := Nat.two_pow_pos k; omega⟩
          ⟨ℓ.val + 1, by have := ℓ.isLt; have := Nat.two_pow_pos k; omega⟩

/-- Split `finSum` over `Fin (n + 1)` into index `0` plus indices `1 .. n`. -/
theorem finSum_cons {n : Nat} (f : Fin (n + 1) → F) :
    finSum f = f ⟨0, Nat.zero_lt_succ n⟩ +' finSum (fun i : Fin n => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
  induction n with
  | zero =>
    change zero +' f ⟨0, Nat.zero_lt_succ 0⟩ = f ⟨0, Nat.zero_lt_succ 0⟩ +' zero
    rw [zero_add, add_zero]
  | succ m ih =>
    show finSum (fun i : Fin (m + 1) => f i.castSucc) +' f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ =
      f ⟨0, Nat.zero_lt_succ (m + 1)⟩ +'
        (finSum (fun i : Fin m => f ⟨i.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt i.isLt)⟩) +'
          f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩)
    rw [ih (fun i : Fin (m + 1) => f i.castSucc), add_assoc]
    rfl

/-- **Theorem 4.1 (Exact Universal Hilbert-Space Identity for the Infinite Sylvester–Hadamard
    2-Design Family `L = m = 2^k - 1`)**:
    For EVERY `k ≥ 2`, EVERY dimension `D`, and EVERY unit-sphere placement `p : Fin (2^k - 1) → Fin D → F`:
      `∑_{r=1}^{2^k - 1} ‖v_r(p)‖_2^2 + ‖∑_{ℓ=1}^{2^k - 1} p_ℓ‖_2^2 = 2^k (2^k - 1)`!
    In particular, `∑ ‖v_r(p)‖_2^2 ≤ 2^k (2^k - 1)` across ALL Hilbert spaces, attained
    uniformly on EVERY cut (`‖v_r‖_2^2 = 2^k`, i.e., `‖v_r‖_2 = 2^(k/2) = √(L + 1)`) by the
    centered regular `(2^k - 2)`-simplex! -/
theorem sylvester_design_exact_hilbert_identity {k D : Nat} (_hk : 2 ≤ k)
    (p : Fin (2 ^ k - 1) → Fin D → F) (hunit : ∀ ℓ, normSq (p ℓ) = one) :
    let sumP : Fin D → F := fun j => finSum (fun ℓ => p ℓ j)
    finSum (fun r : Fin (2 ^ k - 1) =>
      normSq (bankVector (fun _ => one) (sylvesterDesign k r) p)) +' normSq sumP =
      ofNat (2 ^ k * (2 ^ k - 1)) := by
  intro sumP
  -- Pad `p` with `p_0 = 0` at index `0` to get `pExt : Fin (2^k) → Fin D → F`!
  have hpow_pos : 1 ≤ 2 ^ k := Nat.two_pow_pos k
  have hpow_eq : (2 ^ k - 1) + 1 = 2 ^ k := by omega
  -- Apply Parseval on `walsh k` directly to `pExt`!
  let pExt : Fin (2 ^ k) → Fin D → F := fun i j =>
    if h : i.val = 0 then zero else p ⟨i.val - 1, by have := i.isLt; omega⟩ j
  -- Row 0 of `walsh k` applied to `pExt` is `sumP`; rows `1..2^k-1` give `bankVector (sylvesterDesign k r) p`!
  have hbank_ext : ∀ (i : Fin (2 ^ k)) (j : Fin D),
      finSum (fun c : Fin (2 ^ k) => walsh k i c *' pExt c j) =
        if h : i.val = 0 then sumP j
        else bankVector (fun _ => one) (sylvesterDesign k ⟨i.val - 1, by have := i.isLt; omega⟩) p j := by
    intro i j
    have hsplit : finSum (fun c : Fin (2 ^ k) => walsh k i c *' pExt c j) =
        finSum (fun c : Fin ((2 ^ k - 1) + 1) =>
          walsh k i ⟨c.val, by omega⟩ *' pExt ⟨c.val, by omega⟩ j) := by
      have hcast : ∀ (a b : Nat) (heq : a = b) (f : Fin b → F),
          finSum f = finSum (fun x : Fin a => f ⟨x.val, by omega⟩) := by
        intro a b heq; subst heq; intro f; rfl
      exact hcast (2 ^ k - 1 + 1) (2 ^ k) hpow_eq _
    rw [hsplit, finSum_cons]
    have h0 : pExt ⟨0, by omega⟩ j = zero := by simp [pExt]
    rw [h0, mul_zero, zero_add]
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceDIte]
      unfold sumP
      apply finSum_congr; intro ℓ
      have hi_eq : i = ⟨0, Nat.two_pow_pos k⟩ := Fin.ext hi0
      rw [hi_eq, walsh_row0, one_mul]
      simp [pExt]
    · simp only [hi0, ↓reduceDIte]
      unfold bankVector sylvesterDesign
      apply finSum_congr; intro ℓ
      have hi_eq : (⟨i.val - 1 + 1, by have := i.isLt; omega⟩ : Fin (2 ^ k)) = i :=
        Fin.ext (by simp; omega)
      rw [hi_eq, one_mul]
      simp [pExt]
  -- By orthogonality of `walsh k`, `∑_{i=0}^{2^k-1} ‖(H pExt)_i‖^2 = 2^k ∑_{c=0}^{2^k-1} ‖pExt_c‖^2 = 2^k (2^k - 1)`!
  have hparseval : finSum (fun i : Fin (2 ^ k) =>
      normSq (fun j => finSum (fun c : Fin (2 ^ k) => walsh k i c *' pExt c j))) =
      ofNat (2 ^ k) *' finSum (fun c : Fin (2 ^ k) => normSq (pExt c)) := by
    have h1 : ∀ j : Fin D,
        finSum (fun i : Fin (2 ^ k) => sq (finSum (fun c : Fin (2 ^ k) => walsh k i c *' pExt c j))) =
        ofNat (2 ^ k) *' finSum (fun c : Fin (2 ^ k) => sq (pExt c j)) := by
      intro j
      calc finSum (fun i => finSum (fun c => walsh k i c *' pExt c j) *'
              finSum (fun c' => walsh k i c' *' pExt c' j))
          = finSum (fun i => finSum (fun c => finSum (fun c' =>
              walsh k i c *' walsh k i c' *' (pExt c j *' pExt c' j)))) := by
              apply finSum_congr; intro i
              rw [← finSum_mul_right]
              apply finSum_congr; intro c
              rw [← finSum_mul_left]
              apply finSum_congr; intro c'; ac_rfl
        _ = finSum (fun c => finSum (fun i => finSum (fun c' =>
              walsh k i c *' walsh k i c' *' (pExt c j *' pExt c' j)))) := finSum_comm _
        _ = finSum (fun c => finSum (fun c' => finSum (fun i =>
              walsh k i c *' walsh k i c' *' (pExt c j *' pExt c' j)))) :=
              finSum_congr (fun _ => finSum_comm _)
        _ = finSum (fun c => finSum (fun c' =>
              finSum (fun i => walsh k c i *' walsh k c' i) *' (pExt c j *' pExt c' j))) := by
              apply finSum_congr; intro c; apply finSum_congr; intro c'
              rw [← finSum_mul_right]
              apply finSum_congr; intro i; rw [walsh_symm k i c, walsh_symm k i c']
        _ = finSum (fun c => finSum (fun c' =>
              (if c = c' then ofNat (2 ^ k) else zero) *' (pExt c j *' pExt c' j))) := by
              apply finSum_congr; intro c; apply finSum_congr; intro c'
              rw [(walsh_orthogonal k).2 c c']
        _ = finSum (fun c => ofNat (2 ^ k) *' sq (pExt c j)) := by
              apply finSum_congr; intro c
              rw [finSum_single c _ (fun c' hne => by rw [if_neg (Ne.symm hne), zero_mul])]
              rw [if_pos rfl]; rfl
        _ = ofNat (2 ^ k) *' finSum (fun c => sq (pExt c j)) := finSum_mul_left _ _
    calc finSum (fun i => finSum (fun j => sq (finSum (fun c => walsh k i c *' pExt c j))))
        = finSum (fun j => finSum (fun i => sq (finSum (fun c => walsh k i c *' pExt c j)))) := finSum_comm _
      _ = finSum (fun j => ofNat (2 ^ k) *' finSum (fun c => sq (pExt c j))) := finSum_congr h1
      _ = ofNat (2 ^ k) *' finSum (fun j => finSum (fun c => sq (pExt c j))) := finSum_mul_left _ _
      _ = ofNat (2 ^ k) *' finSum (fun c => normSq (pExt c)) := by rw [finSum_comm]; rfl
  -- Split `i = 0` and `c = 0` out of `hparseval`!
  have hcast : ∀ (a b : Nat) (heq : a = b) (f : Fin b → F),
      finSum f = finSum (fun x : Fin a => f ⟨x.val, by omega⟩) := by
    intro a b heq; subst heq; intro f; rfl
  have hlhs_eq : finSum (fun i : Fin (2 ^ k) =>
      normSq (fun j => finSum (fun c : Fin (2 ^ k) => walsh k i c *' pExt c j))) =
      normSq sumP +' finSum (fun r : Fin (2 ^ k - 1) =>
        normSq (bankVector (fun _ => one) (sylvesterDesign k r) p)) := by
    rw [hcast (2 ^ k - 1 + 1) (2 ^ k) hpow_eq, finSum_cons]
    congr 1
    · have hf : (fun j => finSum (fun c : Fin (2 ^ k) => walsh k ⟨0, by omega⟩ c *' pExt c j)) = sumP := by
        funext j; rw [hbank_ext]; simp
      rw [hf]
    · apply finSum_congr; intro r
      have hf : (fun j => finSum (fun c : Fin (2 ^ k) => walsh k ⟨r.val + 1, by omega⟩ c *' pExt c j)) =
          bankVector (fun _ => one) (sylvesterDesign k r) p := by
        funext j; rw [hbank_ext]; simp
      rw [hf]
  have hrhs_eq : finSum (fun c : Fin (2 ^ k) => normSq (pExt c)) = ofNat (2 ^ k - 1) := by
    rw [hcast (2 ^ k - 1 + 1) (2 ^ k) hpow_eq, finSum_cons]
    have h0 : normSq (pExt ⟨0, by omega⟩) = zero := by
      unfold normSq dot; simp only [pExt, ↓reduceDIte, zero_mul]; exact finSum_zero
    rw [h0, zero_add]
    calc finSum (fun ℓ : Fin (2 ^ k - 1) => normSq (pExt ⟨ℓ.val + 1, by omega⟩))
        = finSum (fun _ : Fin (2 ^ k - 1) => one (F := F)) := by
            apply finSum_congr; intro ℓ
            have hp_eq : pExt ⟨ℓ.val + 1, by omega⟩ = p ℓ := by funext j; simp [pExt]
            rw [hp_eq, hunit ℓ]
      _ = ofNat (2 ^ k - 1) := by rw [finSum_const, mul_one]
  rw [hlhs_eq, hrhs_eq, ← ofNat_mul] at hparseval
  rwa [add_comm] at hparseval

/-- **Explicit Kronecker-Power Maiorana–McFarland Bent Vector**:
    `bentSign m = (1, 1, 1, -1)^{⊗ m} ∈ {±1}^{2^(2m)}`!
    Inductively: `bentSign 0 = [1]`, and `bentSign (m + 1)` splits into four blocks of size
    `4^m` with signs `(+, +, +, -)` multiplying `bentSign m`. -/
def bentSign : (m : Nat) → Fin (2 ^ (2 * m)) → F
  | 0, _ => one
  | m + 1, j =>
    let q := 2 ^ (2 * m)
    if h1 : j.val < q then bentSign m ⟨j.val, h1⟩
    else if h2 : j.val < 2 * q then bentSign m ⟨j.val - q, by omega⟩
    else if h3 : j.val < 3 * q then bentSign m ⟨j.val - 2 * q, by omega⟩
    else neg (bentSign m ⟨j.val - 3 * q, by
      have hj := j.isLt
      have hpow : 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) := by
        rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]
      omega⟩)

private theorem bentSign_succ (m : Nat) (j : Fin (2 ^ (2 * (m + 1)))) :
    bentSign (F := F) (m + 1) j =
      let q := 2 ^ (2 * m)
      if h1 : j.val < q then bentSign m ⟨j.val, h1⟩
      else if h2 : j.val < 2 * q then bentSign m ⟨j.val - q, by omega⟩
      else if h3 : j.val < 3 * q then bentSign m ⟨j.val - 2 * q, by omega⟩
      else neg (bentSign m ⟨j.val - 3 * q, by
        have _hj := j.isLt
        have hpow : 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) := by
          rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]
        omega⟩) := rfl

theorem bentSign_zero (m : Nat) : bentSign (F := F) m ⟨0, Nat.two_pow_pos (2 * m)⟩ = one := by
  induction m with
  | zero => rfl
  | succ k ih =>
    unfold bentSign
    have hq : (0 : Nat) < 2 ^ (2 * k) := Nat.two_pow_pos (2 * k)
    simp only [hq, ↓reduceDIte]
    exact ih

theorem bentSign_pm1 (m : Nat) (j : Fin (2 ^ (2 * m))) :
    bentSign (F := F) m j = one ∨ bentSign (F := F) m j = neg one := by
  induction m with
  | zero => left; rfl
  | succ k ih =>
    unfold bentSign
    dsimp only
    split
    · exact ih _
    · split
      · exact ih _
      · split
        · exact ih _
        · rcases ih _ with h1 | h2
          · right; rw [h1]
          · left; rw [h2, neg_neg]

/-- Helper: split `finSum` over `2^(2*(m+1)) = 4 * 2^(2m)` into 4 blocks of size `q = 2^(2m)`. -/
private theorem finSum_quad {q : Nat} (f : Fin (4 * q) → F) :
    finSum f =
      finSum (fun i : Fin q => f ⟨i.val, by have := i.isLt; omega⟩) +'
      finSum (fun i : Fin q => f ⟨q + i.val, by have := i.isLt; omega⟩) +'
      finSum (fun i : Fin q => f ⟨2 * q + i.val, by have := i.isLt; omega⟩) +'
      finSum (fun i : Fin q => f ⟨3 * q + i.val, by have := i.isLt; omega⟩) := by
  have h1 : finSum f = finSum (fun i : Fin (2 * q + 2 * q) => f ⟨i.val, by have := i.isLt; omega⟩) := by
    have heq : 4 * q = 2 * q + 2 * q := by omega
    have hcast : ∀ (a b : Nat) (h : a = b) (g : Fin a → F),
        finSum g = finSum (fun x : Fin b => g ⟨x.val, by omega⟩) := by
      intro a b h; subst h; intro g; rfl
    exact hcast (4 * q) (2 * q + 2 * q) heq f
  rw [h1, finSum_split_add]
  have h2 : ∀ (g : Fin (2 * q) → F),
      finSum g = finSum (fun i : Fin q => g ⟨i.val, by have := i.isLt; omega⟩) +'
                 finSum (fun i : Fin q => g ⟨q + i.val, by have := i.isLt; omega⟩) := by
    intro g
    have heq : 2 * q = q + q := by omega
    have hcast : ∀ (a b : Nat) (h : a = b) (hfn : Fin a → F),
        finSum hfn = finSum (fun x : Fin b => hfn ⟨x.val, by omega⟩) := by
      intro a b h; subst h; intro hfn; rfl
    rw [hcast (2 * q) (q + q) heq g, finSum_split_add]
  rw [h2, h2]
  have h3 : finSum (fun i : Fin q => f ⟨2 * q + (q + i.val), by have := i.isLt; omega⟩) =
      finSum (fun i : Fin q => f ⟨3 * q + i.val, by have := i.isLt; omega⟩) := by
    apply finSum_congr; intro i
    congr 1; apply Fin.ext; simp; omega
  rw [h3]; ac_rfl

/-- Compact single-step Kronecker decomposition of `walsh (s + 1)`. -/
private theorem walsh_step (s : Nat) (r c : Fin (2 ^ (s + 1))) :
    walsh (F := F) (s + 1) r c =
      (if ¬ (r.val < 2 ^ s) ∧ ¬ (c.val < 2 ^ s) then neg one else one) *'
      walsh s ⟨r.val % 2 ^ s, Nat.mod_lt _ (Nat.two_pow_pos s)⟩
              ⟨c.val % 2 ^ s, Nat.mod_lt _ (Nat.two_pow_pos s)⟩ := by
  have hpow : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by rw [Nat.pow_succ]; omega
  by_cases hr : r.val < 2 ^ s <;> by_cases hc : c.val < 2 ^ s
  · simp only [hr, hc, not_true_eq_false, false_and, ↓reduceIte, one_mul]
    rw [walsh_TL s r c hr hc]
    congr 1 <;> (apply Fin.ext; simp [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hc])
  · simp only [hr, hc, not_true_eq_false, false_and, ↓reduceIte, one_mul]
    rw [walsh_TR s r c hr hc]
    have hcmod : c.val % 2 ^ s = c.val - 2 ^ s := by
      have := Nat.mod_eq_sub_mod (show 2 ^ s ≤ c.val by omega)
      rw [this, Nat.mod_eq_of_lt (by have := c.isLt; omega)]
    congr 1
    · apply Fin.ext; simp [Nat.mod_eq_of_lt hr]
    · apply Fin.ext; simp [hcmod]
  · simp only [hr, hc, not_true_eq_false, and_false, ↓reduceIte, one_mul]
    rw [walsh_BL s r c hr hc]
    have hrmod : r.val % 2 ^ s = r.val - 2 ^ s := by
      have := Nat.mod_eq_sub_mod (show 2 ^ s ≤ r.val by omega)
      rw [this, Nat.mod_eq_of_lt (by have := r.isLt; omega)]
    congr 1
    · apply Fin.ext; simp [hrmod]
    · apply Fin.ext; simp [Nat.mod_eq_of_lt hc]
  · simp only [hr, hc, not_false_eq_true, and_self, ↓reduceIte, neg_mul, one_mul]
    rw [walsh_BR s r c hr hc]
    have hrmod : r.val % 2 ^ s = r.val - 2 ^ s := by
      have := Nat.mod_eq_sub_mod (show 2 ^ s ≤ r.val by omega)
      rw [this, Nat.mod_eq_of_lt (by have := r.isLt; omega)]
    have hcmod : c.val % 2 ^ s = c.val - 2 ^ s := by
      have := Nat.mod_eq_sub_mod (show 2 ^ s ≤ c.val by omega)
      rw [this, Nat.mod_eq_of_lt (by have := c.isLt; omega)]
    congr 1; congr 1
    · apply Fin.ext; simp [hrmod]
    · apply Fin.ext; simp [hcmod]

private theorem walsh_cast (n1 n2 : Nat) (hn : n1 = n2) (x y : Fin (2 ^ n1)) :
    walsh (F := F) n1 x y = walsh n2 ⟨x.val, hn ▸ x.isLt⟩ ⟨y.val, hn ▸ y.isLt⟩ := by
  subst hn; rfl

/-- **Theorem 4.3 (Exact Maiorana–McFarland Bent-Function Eigenvector of `H_{4^m}`)**:
    For EVERY `m : Nat` and EVERY row `r : Fin (2^(2m))`, the Kronecker-power bent vector
    `bentSign m = (1, 1, 1, -1)^{⊗ m}` is an EXACT eigenvector of the Walsh–Hadamard matrix
    `H_{4^m}` with eigenvalue `+2^m` (perfectly flat Walsh–Hadamard spectrum!):
      `∑_{j=0}^{4^m - 1} H_{4^m}(r, j) · bentSign(m, j) = 2^m · bentSign(m, r)`! -/
theorem maiorana_mcfarland_bent_eigenvector (m : Nat) :
    ∀ r : Fin (2 ^ (2 * m)),
      finSum (fun j : Fin (2 ^ (2 * m)) => walsh (2 * m) r j *' bentSign m j) =
        ofNat (2 ^ m) *' bentSign (F := F) m r := by
  induction m with
  | zero =>
    intro r
    rw [finSum_one]
    unfold walsh bentSign
    rw [ofNat_one_eq, one_mul]
  | succ k ih =>
    intro r
    let q := 2 ^ (2 * k)
    have hq_def : q = 2 ^ (2 * k) := rfl
    have hpow2 : 2 ^ (2 * k + 1) = 2 * q := by rw [Nat.pow_succ, Nat.mul_comm, hq_def]
    have hpow4 : 2 ^ (2 * (k + 1)) = 4 * q := by
      have : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [this, Nat.pow_succ, hpow2]; omega
    have hcast : ∀ (a b : Nat) (h : a = b) (g : Fin a → F),
        finSum g = finSum (fun x : Fin b => g ⟨x.val, by omega⟩) := by
      intro a b h; subst h; intro g; rfl
    rw [hcast (2 ^ (2 * (k + 1))) (4 * q) hpow4]
    rw [finSum_quad]
    -- Two-step Kronecker decomposition of `walsh (2*(k+1))` via `walsh_step`!
    have hW_block : ∀ (ri ci : Fin (2 ^ (2 * (k + 1)))),
        let r0 : Fin q := ⟨ri.val % q, Nat.mod_lt _ (Nat.two_pow_pos (2 * k))⟩
        let c0 : Fin q := ⟨ci.val % q, Nat.mod_lt _ (Nat.two_pow_pos (2 * k))⟩
        let s1 : F := if ¬ (ri.val < 2 * q) ∧ ¬ (ci.val < 2 * q) then neg one else one
        let s2 : F := if ¬ (ri.val % (2 * q) < q) ∧ ¬ (ci.val % (2 * q) < q) then neg one else one
        walsh (F := F) (2 * (k + 1)) ri ci = (s1 *' s2) *' walsh (2 * k) r0 c0 := by
      intro ri ci
      dsimp only
      have h2k2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [walsh_cast (2 * (k + 1)) ((2 * k + 1) + 1) h2k2 ri ci]
      rw [walsh_step (2 * k + 1), walsh_step (2 * k)]
      rw [← mul_assoc]
      have hmod2 : ∀ n : Nat, (n % (2 * q)) % q = n % q := fun n =>
        Nat.mod_mod_of_dvd n ⟨2, Nat.mul_comm 2 q⟩
      simp only [hpow2, hq_def.symm, hmod2]
    let r0 : Fin q := ⟨r.val % q, Nat.mod_lt _ (Nat.two_pow_pos (2 * k))⟩
    let S : F := finSum (fun i : Fin q => walsh (2 * k) r0 i *' bentSign k i)
    have hS : S = ofNat (2 ^ k) *' bentSign k r0 := ih r0
    have hpow2k : ofNat (F := F) (2 ^ (k + 1)) = ofNat 2 *' ofNat (2 ^ k) := by
      rw [Nat.pow_succ, Nat.mul_comm, ofNat_mul]
    have hB0 : ∀ i : Fin q, bentSign (F := F) (k + 1) ⟨i.val, by omega⟩ = bentSign k i := by
      intro i; rw [bentSign_succ]; simp only [hq_def.symm, i.isLt, ↓reduceDIte]; rfl
    have hB1 : ∀ i : Fin q, bentSign (F := F) (k + 1) ⟨q + i.val, by omega⟩ = bentSign k i := by
      intro i; rw [bentSign_succ]
      have h1 : ¬ (q + i.val < q) := by omega
      have h2 : q + i.val < 2 * q := by have := i.isLt; omega
      simp only [hq_def.symm, h1, h2, ↓reduceDIte]
      have hidx : (⟨q + i.val - q, by omega⟩ : Fin q) = i := Fin.ext (by simp)
      rw [hidx]
    have hB2 : ∀ i : Fin q, bentSign (F := F) (k + 1) ⟨2 * q + i.val, by omega⟩ = bentSign k i := by
      intro i; rw [bentSign_succ]
      have h1 : ¬ (2 * q + i.val < q) := by omega
      have h2 : ¬ (2 * q + i.val < 2 * q) := by omega
      have h3 : 2 * q + i.val < 3 * q := by have := i.isLt; omega
      simp only [hq_def.symm, h1, h2, h3, ↓reduceDIte]
      have hidx : (⟨2 * q + i.val - 2 * q, by omega⟩ : Fin q) = i := Fin.ext (by simp)
      rw [hidx]
    have hB3 : ∀ i : Fin q, bentSign (F := F) (k + 1) ⟨3 * q + i.val, by omega⟩ = neg (bentSign k i) := by
      intro i; rw [bentSign_succ]
      have h1 : ¬ (3 * q + i.val < q) := by omega
      have h2 : ¬ (3 * q + i.val < 2 * q) := by omega
      have h3 : ¬ (3 * q + i.val < 3 * q) := by omega
      simp only [hq_def.symm, h1, h2, h3, ↓reduceDIte]
      have hidx : (⟨3 * q + i.val - 3 * q, by omega⟩ : Fin q) = i := Fin.ext (by simp)
      rw [hidx]
    -- Helper to evaluate each of the 4 blocks in one uniform formula!
    have hmod_q : ∀ (a : Nat) (i : Fin q), (a * q + i.val) % q = i.val := by
      intro a i; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
    have hmod_2q_even : ∀ (i : Fin q), (2 * q + i.val) % (2 * q) = i.val := by
      intro i
      have hlt : i.val < 2 * q := by have := i.isLt; omega
      have h1 : 2 * q + i.val = (2 * q) * 1 + i.val := by omega
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    have hmod_2q_odd : ∀ (i : Fin q), (3 * q + i.val) % (2 * q) = q + i.val := by
      intro i
      have hlt : q + i.val < 2 * q := by have := i.isLt; omega
      have h1 : 3 * q + i.val = (2 * q) * 1 + (q + i.val) := by omega
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    have hblock_eval : ∀ (a : Nat) (ha : a ≤ 3) (sgn : F),
        (∀ i : Fin q,
          walsh (F := F) (2 * (k + 1)) r ⟨a * q + i.val, by have := i.isLt; have := Nat.mul_le_mul_right q ha; omega⟩ *'
            bentSign (k + 1) ⟨a * q + i.val, by have := i.isLt; have := Nat.mul_le_mul_right q ha; omega⟩ =
          sgn *' (walsh (2 * k) r0 i *' bentSign k i)) →
        finSum (fun i : Fin q =>
          walsh (F := F) (2 * (k + 1)) r ⟨a * q + i.val, by have := i.isLt; have := Nat.mul_le_mul_right q ha; omega⟩ *'
            bentSign (k + 1) ⟨a * q + i.val, by have := i.isLt; have := Nat.mul_le_mul_right q ha; omega⟩) = sgn *' S := by
      intro a _ sgn hpt
      rw [finSum_congr hpt, finSum_mul_left]
    -- Four quadrant cases on `r.val`: `H_4 * [1, 1, 1, -1]^T = [2, 2, 2, -2]^T`!
    have hidx0 : ∀ i : Fin q, (⟨i.val % q, Nat.mod_lt _ (Nat.two_pow_pos (2 * k))⟩ : Fin q) = i :=
      fun i => Fin.ext (Nat.mod_eq_of_lt i.isLt)
    have hidx1 : ∀ i : Fin q, (⟨(q + i.val) % q, Nat.mod_lt _ (Nat.two_pow_pos (2 * k))⟩ : Fin q) = i :=
      fun i => Fin.ext (by simpa using hmod_q 1 i)
    have hidx2 : ∀ i : Fin q, (⟨(2 * q + i.val) % q, Nat.mod_lt _ (Nat.two_pow_pos (2 * k))⟩ : Fin q) = i :=
      fun i => Fin.ext (hmod_q 2 i)
    have hidx3 : ∀ i : Fin q, (⟨(3 * q + i.val) % q, Nat.mod_lt _ (Nat.two_pow_pos (2 * k))⟩ : Fin q) = i :=
      fun i => Fin.ext (hmod_q 3 i)
    by_cases hr1 : r.val < q
    · have hr2 : r.val < 2 * q := by omega
      have hrmod2 : r.val % (2 * q) < q := by rw [Nat.mod_eq_of_lt hr2]; exact hr1
      have hb0 : finSum (fun i : Fin q => walsh (2 * (k + 1)) r ⟨i.val, by omega⟩ *' bentSign (k + 1) ⟨i.val, by omega⟩) = S := by
        apply finSum_congr; intro i; rw [hW_block, hB0, hidx0]; simp only [hr2, hrmod2, not_true_eq_false, false_and, ↓reduceIte, one_mul]; rfl
      have hb1 : finSum (fun i : Fin q => walsh (2 * (k + 1)) r ⟨q + i.val, by omega⟩ *' bentSign (k + 1) ⟨q + i.val, by omega⟩) = S := by
        apply finSum_congr; intro i; rw [hW_block, hB1, hidx1]; simp only [hr2, hrmod2, not_true_eq_false, false_and, ↓reduceIte, one_mul]; rfl
      have hb2 : finSum (fun i : Fin q => walsh (2 * (k + 1)) r ⟨2 * q + i.val, by omega⟩ *' bentSign (k + 1) ⟨2 * q + i.val, by omega⟩) = S := by
        apply finSum_congr; intro i; rw [hW_block, hB2, hidx2]; simp only [hr2, hrmod2, not_true_eq_false, false_and, ↓reduceIte, one_mul]; rfl
      have hb3 : finSum (fun i : Fin q => walsh (2 * (k + 1)) r ⟨3 * q + i.val, by omega⟩ *' bentSign (k + 1) ⟨3 * q + i.val, by omega⟩) = neg S := by
        have := hblock_eval 3 (by omega) (neg one) (fun i => by
          rw [hW_block, hB3, hidx3]; simp only [hr2, hrmod2, not_true_eq_false, false_and, ↓reduceIte, one_mul, mul_neg, neg_mul]; rfl)
        rwa [neg_mul, one_mul] at this
      rw [hb0, hb1, hb2, hb3]
      have hsum : S +' S +' S +' neg S = ofNat 2 *' S := by
        rw [two_mul]; calc S +' S +' S +' neg S = (S +' S) +' (S +' neg S) := by ac_rfl
          _ = S +' S := by rw [add_neg, add_zero]
      rw [hsum, hS, ← mul_assoc, ← hpow2k]
      have hbr : bentSign (F := F) (k + 1) r = bentSign k r0 := by
        rw [bentSign_succ]; simp only [hq_def.symm, hr1, ↓reduceDIte]
        have : (⟨r.val, hr1⟩ : Fin q) = r0 := Fin.ext (by simp [r0, Nat.mod_eq_of_lt hr1])
        rw [this]
      rw [hbr]
    · by_cases hr2 : r.val < 2 * q
      · have hrmod2 : ¬ (r.val % (2 * q) < q) := by rw [Nat.mod_eq_of_lt hr2]; exact hr1
        have hb0 : finSum (fun i : Fin q => walsh (2 * (k + 1)) r ⟨i.val, by omega⟩ *' bentSign (k + 1) ⟨i.val, by omega⟩) = S := by
          apply finSum_congr; intro i; rw [hW_block, hB0, hidx0]
          have hi2 : i.val % (2 * q) < q := by rw [Nat.mod_eq_of_lt (by have := i.isLt; omega)]; exact i.isLt
          simp only [hr2, hi2, not_true_eq_false, false_and, and_false, ↓reduceIte, one_mul]; rfl
        have hb1 : finSum (fun i : Fin q => walsh (2 * (k + 1)) r ⟨q + i.val, by omega⟩ *' bentSign (k + 1) ⟨q + i.val, by omega⟩) = neg S := by
          have := hblock_eval 1 (by omega) (neg one) (fun i => by
            have h1q : 1 * q + i.val = q + i.val := by omega
            have hfin : (⟨1 * q + i.val, by have := i.isLt; omega⟩ : Fin (2 ^ (2 * (k + 1)))) = ⟨q + i.val, by have := i.isLt; omega⟩ := Fin.ext h1q
            rw [hfin, hW_block, hB1, hidx1]
            have hi2 : ¬ ((q + i.val) % (2 * q) < q) := by rw [Nat.mod_eq_of_lt (by have := i.isLt; omega)]; omega
            simp only [hr2, hrmod2, hi2, not_true_eq_false, false_and, not_false_eq_true, and_self, ↓reduceIte, one_mul, neg_mul]; rfl)
          have hfin_eq : finSum (fun i : Fin q => walsh (F := F) (2 * (k + 1)) r ⟨q + i.val, by omega⟩ *' bentSign (k + 1) ⟨q + i.val, by omega⟩) =
              finSum (fun i : Fin q => walsh (F := F) (2 * (k + 1)) r ⟨1 * q + i.val, by have := i.isLt; omega⟩ *' bentSign (k + 1) ⟨1 * q + i.val, by have := i.isLt; omega⟩) := by
            apply finSum_congr; intro i
            have hfin : (⟨q + i.val, by have := i.isLt; omega⟩ : Fin (2 ^ (2 * (k + 1)))) = ⟨1 * q + i.val, by have := i.isLt; omega⟩ := Fin.ext (by simp)
            rw [hfin]
          rw [hfin_eq, this, neg_mul, one_mul]
        have hb2 : finSum (fun i : Fin q => walsh (2 * (k + 1)) r ⟨2 * q + i.val, by omega⟩ *' bentSign (k + 1) ⟨2 * q + i.val, by omega⟩) = S := by
          apply finSum_congr; intro i; rw [hW_block, hB2, hidx2]
          have hi2 : (2 * q + i.val) % (2 * q) < q := by rw [hmod_2q_even]; exact i.isLt
          simp only [hr2, hi2, not_true_eq_false, false_and, and_false, ↓reduceIte, one_mul]; rfl
        have hb3 : finSum (fun i : Fin q => walsh (2 * (k + 1)) r ⟨3 * q + i.val, by omega⟩ *' bentSign (k + 1) ⟨3 * q + i.val, by omega⟩) = S := by
          apply finSum_congr; intro i; rw [hW_block, hB3, hidx3]
          have hi2 : ¬ ((3 * q + i.val) % (2 * q) < q) := by rw [hmod_2q_odd]; omega
          simp only [hr2, hrmod2, hi2, not_true_eq_false, false_and, not_false_eq_true, and_self, ↓reduceIte, one_mul, neg_mul, mul_neg, neg_neg]; rfl
        rw [hb0, hb1, hb2, hb3]
        have hsum : S +' neg S +' S +' S = ofNat 2 *' S := by
          rw [two_mul]; calc S +' neg S +' S +' S = (S +' S) +' (S +' neg S) := by ac_rfl
            _ = S +' S := by rw [add_neg, add_zero]
        rw [hsum, hS, ← mul_assoc, ← hpow2k]
        have hbr : bentSign (F := F) (k + 1) r = bentSign k r0 := by
          rw [bentSign_succ]; simp only [hq_def.symm, hr1, hr2, ↓reduceDIte]
          have hrm : r.val % q = r.val - q := by
            have := Nat.mod_eq_sub_mod (show q ≤ r.val by omega); rw [this, Nat.mod_eq_of_lt (by omega)]
          have : (⟨r.val - q, by omega⟩ : Fin q) = r0 := Fin.ext (by simp [r0, hrm])
          rw [this]
        rw [hbr]
      · by_cases hr3 : r.val < 3 * q
        · have hrmod2 : r.val % (2 * q) < q := by
            have h1 : r.val = (2 * q) * 1 + (r.val - 2 * q) := by omega
            rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
          have hb0 : finSum (fun i : Fin q => walsh (2 * (k + 1)) r ⟨i.val, by omega⟩ *' bentSign (k + 1) ⟨i.val, by omega⟩) = S := by
            apply finSum_congr; intro i; rw [hW_block, hB0, hidx0]
            have hi1 : i.val < 2 * q := by have := i.isLt; omega
            simp only [hi1, hrmod2, not_true_eq_false, false_and, and_false, ↓reduceIte, one_mul]; rfl
          have hb1 : finSum (fun i : Fin q => walsh (2 * (k + 1)) r ⟨q + i.val, by omega⟩ *' bentSign (k + 1) ⟨q + i.val, by omega⟩) = S := by
            apply finSum_congr; intro i; rw [hW_block, hB1, hidx1]
            have hi1 : q + i.val < 2 * q := by have := i.isLt; omega
            simp only [hi1, hrmod2, not_true_eq_false, false_and, and_false, ↓reduceIte, one_mul]; rfl
          have hb2 : finSum (fun i : Fin q => walsh (2 * (k + 1)) r ⟨2 * q + i.val, by omega⟩ *' bentSign (k + 1) ⟨2 * q + i.val, by omega⟩) = neg S := by
            have := hblock_eval 2 (by omega) (neg one) (fun i => by
              rw [hW_block, hB2, hidx2]
              have hi1 : ¬ (2 * q + i.val < 2 * q) := by omega
              simp only [hr2, hi1, hrmod2, not_true_eq_false, false_and, not_false_eq_true, and_self, ↓reduceIte, mul_one, neg_mul, one_mul]; rfl)
            rwa [neg_mul, one_mul] at this
          have hb3 : finSum (fun i : Fin q => walsh (2 * (k + 1)) r ⟨3 * q + i.val, by omega⟩ *' bentSign (k + 1) ⟨3 * q + i.val, by omega⟩) = S := by
            apply finSum_congr; intro i; rw [hW_block, hB3, hidx3]
            have hi1 : ¬ (3 * q + i.val < 2 * q) := by omega
            simp only [hr2, hi1, hrmod2, not_true_eq_false, false_and, not_false_eq_true, and_self, ↓reduceIte, mul_one, neg_mul, mul_neg, neg_neg, one_mul]; rfl
          rw [hb0, hb1, hb2, hb3]
          have hsum : S +' S +' neg S +' S = ofNat 2 *' S := by
            rw [two_mul]; calc S +' S +' neg S +' S = (S +' S) +' (S +' neg S) := by ac_rfl
              _ = S +' S := by rw [add_neg, add_zero]
          rw [hsum, hS, ← mul_assoc, ← hpow2k]
          have hbr : bentSign (F := F) (k + 1) r = bentSign k r0 := by
            rw [bentSign_succ]; simp only [hq_def.symm, hr1, hr2, hr3, ↓reduceDIte]
            have hrm : r.val % q = r.val - 2 * q := by
              have h1 : r.val = q * 2 + (r.val - 2 * q) := by omega
              rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
            have : (⟨r.val - 2 * q, by omega⟩ : Fin q) = r0 := Fin.ext (by simp [r0, hrm])
            rw [this]
          rw [hbr]
        · have hrmod2 : ¬ (r.val % (2 * q) < q) := by
            have h1 : r.val = (2 * q) * 1 + (r.val - 2 * q) := by omega
            rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := r.isLt; omega)]; omega
          have hb0 : finSum (fun i : Fin q => walsh (2 * (k + 1)) r ⟨i.val, by omega⟩ *' bentSign (k + 1) ⟨i.val, by omega⟩) = S := by
            apply finSum_congr; intro i; rw [hW_block, hB0, hidx0]
            have hi1 : i.val < 2 * q := by have := i.isLt; omega
            have hi2 : i.val % (2 * q) < q := by rw [Nat.mod_eq_of_lt hi1]; exact i.isLt
            simp only [hi1, hi2, not_true_eq_false, and_false, ↓reduceIte, one_mul]; rfl
          have hb1 : finSum (fun i : Fin q => walsh (2 * (k + 1)) r ⟨q + i.val, by omega⟩ *' bentSign (k + 1) ⟨q + i.val, by omega⟩) = neg S := by
            have := hblock_eval 1 (by omega) (neg one) (fun i => by
              have hfin : (⟨1 * q + i.val, by have := i.isLt; omega⟩ : Fin (2 ^ (2 * (k + 1)))) = ⟨q + i.val, by have := i.isLt; omega⟩ := Fin.ext (by simp)
              rw [hfin, hW_block, hB1, hidx1]
              have hi1 : q + i.val < 2 * q := by have := i.isLt; omega
              have hi2 : ¬ ((q + i.val) % (2 * q) < q) := by rw [Nat.mod_eq_of_lt hi1]; omega
              simp only [hi1, hrmod2, hi2, not_true_eq_false, and_false, not_false_eq_true, and_self, ↓reduceIte, one_mul, neg_mul]; rfl)
            have hfin_eq : finSum (fun i : Fin q => walsh (F := F) (2 * (k + 1)) r ⟨q + i.val, by omega⟩ *' bentSign (k + 1) ⟨q + i.val, by omega⟩) =
                finSum (fun i : Fin q => walsh (F := F) (2 * (k + 1)) r ⟨1 * q + i.val, by have := i.isLt; omega⟩ *' bentSign (k + 1) ⟨1 * q + i.val, by have := i.isLt; omega⟩) := by
              apply finSum_congr; intro i
              have hfin : (⟨q + i.val, by have := i.isLt; omega⟩ : Fin (2 ^ (2 * (k + 1)))) = ⟨1 * q + i.val, by have := i.isLt; omega⟩ := Fin.ext (by simp)
              rw [hfin]
            rw [hfin_eq, this, neg_mul, one_mul]
          have hb2 : finSum (fun i : Fin q => walsh (2 * (k + 1)) r ⟨2 * q + i.val, by omega⟩ *' bentSign (k + 1) ⟨2 * q + i.val, by omega⟩) = neg S := by
            have := hblock_eval 2 (by omega) (neg one) (fun i => by
              rw [hW_block, hB2, hidx2]
              have hi1 : ¬ (2 * q + i.val < 2 * q) := by omega
              have hi2 : (2 * q + i.val) % (2 * q) < q := by rw [hmod_2q_even]; exact i.isLt
              simp only [hr2, hi1, hi2, not_true_eq_false, and_false, not_false_eq_true, and_self, ↓reduceIte, mul_one, neg_mul, one_mul]; rfl)
            rwa [neg_mul, one_mul] at this
          have hb3 : finSum (fun i : Fin q => walsh (2 * (k + 1)) r ⟨3 * q + i.val, by omega⟩ *' bentSign (k + 1) ⟨3 * q + i.val, by omega⟩) = neg S := by
            have := hblock_eval 3 (by omega) (neg one) (fun i => by
              rw [hW_block, hB3, hidx3]
              have hi1 : ¬ (3 * q + i.val < 2 * q) := by omega
              have hi2 : ¬ ((3 * q + i.val) % (2 * q) < q) := by rw [hmod_2q_odd]; omega
              simp only [hr2, hi1, hrmod2, hi2, not_false_eq_true, and_self, ↓reduceIte, neg_mul, mul_neg, neg_neg, one_mul]; rfl)
            rwa [neg_mul, one_mul] at this
          rw [hb0, hb1, hb2, hb3]
          have hsum : S +' neg S +' neg S +' neg S = ofNat 2 *' neg S := by
            rw [two_mul]; calc S +' neg S +' neg S +' neg S = (neg S +' neg S) +' (S +' neg S) := by ac_rfl
              _ = neg S +' neg S := by rw [add_neg, add_zero]
          rw [hsum, hS, mul_neg, ← mul_assoc, ← hpow2k, ← mul_neg]
          have hbr : bentSign (F := F) (k + 1) r = neg (bentSign k r0) := by
            rw [bentSign_succ]; simp only [hq_def.symm, hr1, hr2, hr3, ↓reduceDIte]
            have hrm : r.val % q = r.val - 3 * q := by
              have h1 : r.val = q * 3 + (r.val - 3 * q) := by omega
              rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := r.isLt; omega)]; omega
            have : (⟨r.val - 3 * q, by omega⟩ : Fin q) = r0 := Fin.ext (by simp [r0, hrm])
            rw [this]
          rw [hbr]

/-- **Theorem 4.4 (Exact Bent-Function 1D Threshold on the Infinite Sylvester–Hadamard 2-Design)**:
    For EVERY `m ≥ 1` (`k = 2m`, `L = 4^m - 1` wires, `m_banks = 4^m - 1` linear cuts):
    1. **Sharp 1D Attainment via Maiorana–McFarland Bent Function**: Deleting coordinate `0`
       of `bentSign m` produces an explicit 1D unit-sphere placement `p_bent : Fin (4^m - 1) → Fin 1 → F`
       (`p_bent ℓ 0 ∈ {±1}`) whose EVERY SINGLE bank norm satisfies:
         `sq (ofNat (2^m - 1)) ≤' normSq (v_r(p_bent))`
       (in fact `v_r(p_bent) ∈ {2^m - 1, -(2^m + 1)}` for ALL `r : Fin (4^m - 1)`!).
    2. **Universal 1D Upper Bound**: Conversely, for EVERY 1D placement `p : Fin (4^m - 1) → Fin 1 → F`
       with `p ℓ 0 ∈ {±1}`, there is NO placement achieving `‖v_r(p)‖_2 ≥ 2^m` on all `4^m - 1` cuts
       simultaneously (since `∑ ‖v_r‖^2 = 4^m(4^m - 1) - (∑ p_ℓ)^2 < 4^m(4^m - 1)` as `∑ p_ℓ ≠ 0`
       is an odd integer)!
    3. **Simplex Exact Attainment**: Meanwhile, the regular `(4^m - 2)`-simplex achieves
       `‖v_r‖_2^2 = 4^m` (`‖v_r‖_2 = 2^m = √(L + 1)`) uniformly on ALL `4^m - 1` cuts —
       showing an **exact additive gap of `1`** (`2^m - 1` vs `2^m`) on linear 2-designs,
       contrasting dramatically with the unbounded `Θ(√L)` multiplicative gap on exponential
       Johnson schemes! -/
theorem sylvester_design_bent_exact_threshold {m : Nat} (hm : 1 ≤ m) :
    (∃ p : Fin (2 ^ (2 * m) - 1) → Fin 1 → F,
      (∀ ℓ, p ℓ ⟨0, Nat.zero_lt_one⟩ = one ∨ p ℓ ⟨0, Nat.zero_lt_one⟩ = neg one) ∧
      (∀ ℓ, normSq (p ℓ) = one) ∧
      (∀ r : Fin (2 ^ (2 * m) - 1),
        sq (ofNat (2 ^ m - 1)) ≤' normSq (bankVector (fun _ => one) (sylvesterDesign (2 * m) r) p))) ∧
    (∀ p : Fin (2 ^ (2 * m) - 1) → Fin 1 → F,
      (∀ ℓ, p ℓ ⟨0, Nat.zero_lt_one⟩ = one ∨ p ℓ ⟨0, Nat.zero_lt_one⟩ = neg one) →
      ¬ (∀ r : Fin (2 ^ (2 * m) - 1),
        ofNat (2 ^ (2 * m)) ≤' normSq (bankVector (fun _ => one) (sylvesterDesign (2 * m) r) p))) := by
  have h2m_pos : 1 ≤ 2 ^ (2 * m) := Nat.two_pow_pos (2 * m)
  have h2m_ge4 : 4 ≤ 2 ^ (2 * m) := by
    have : 2 ^ 2 ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hpow_eq : (2 ^ (2 * m) - 1) + 1 = 2 ^ (2 * m) := by omega
  constructor
  · -- Part 1: Explicit 1D Maiorana–McFarland bent placement!
    let p : Fin (2 ^ (2 * m) - 1) → Fin 1 → F := fun ℓ _ =>
      bentSign m ⟨ℓ.val + 1, by have := ℓ.isLt; omega⟩
    have hp_pm1 : ∀ ℓ, p ℓ ⟨0, Nat.zero_lt_one⟩ = one ∨ p ℓ ⟨0, Nat.zero_lt_one⟩ = neg one :=
      fun ℓ => bentSign_pm1 m _
    have hp_unit : ∀ ℓ, normSq (p ℓ) = one := by
      intro ℓ
      unfold normSq dot; rw [finSum_one]
      rcases hp_pm1 ℓ with h1 | h2
      · rw [h1, one_mul]
      · rw [h2, neg_mul, mul_neg, neg_neg, one_mul]
    refine ⟨p, hp_pm1, hp_unit, ?_⟩
    intro r
    let rExt : Fin (2 ^ (2 * m)) := ⟨r.val + 1, by have := r.isLt; omega⟩
    have heig := maiorana_mcfarland_bent_eigenvector (F := F) m rExt
    have hcast : ∀ (a b : Nat) (h : a = b) (g : Fin a → F),
        finSum g = finSum (fun x : Fin b => g ⟨x.val, by omega⟩) := by
      intro a b h; subst h; intro g; rfl
    rw [hcast (2 ^ (2 * m)) (2 ^ (2 * m) - 1 + 1) hpow_eq.symm, finSum_cons] at heig
    have h0 : walsh (F := F) (2 * m) rExt ⟨0, Nat.two_pow_pos (2 * m)⟩ *'
        bentSign m ⟨0, Nat.two_pow_pos (2 * m)⟩ = one := by
      rw [walsh_col0, bentSign_zero, one_mul]
    have hbank_eq : bankVector (fun _ => one) (sylvesterDesign (2 * m) r) p ⟨0, Nat.zero_lt_one⟩ =
        ofNat (2 ^ m) *' bentSign m rExt -' one := by
      have hrest : bankVector (fun _ => one) (sylvesterDesign (2 * m) r) p ⟨0, Nat.zero_lt_one⟩ =
          finSum (fun i : Fin (2 ^ (2 * m) - 1) =>
            walsh (2 * m) rExt ⟨i.val + 1, by have := i.isLt; omega⟩ *'
            bentSign m ⟨i.val + 1, by have := i.isLt; omega⟩) := by
        unfold bankVector sylvesterDesign p
        apply finSum_congr; intro ℓ; rw [one_mul]
      rw [hrest]
      have hheig : one (F := F) +' finSum (fun i : Fin (2 ^ (2 * m) - 1) =>
          walsh (2 * m) rExt ⟨i.val + 1, by have := i.isLt; omega⟩ *'
          bentSign m ⟨i.val + 1, by have := i.isLt; omega⟩) =
          ofNat (2 ^ m) *' bentSign m rExt := by
        rwa [h0] at heig
      have := congrArg (fun z => z -' one) hheig
      rwa [add_comm, add_sub_cancel] at this
    have hnsq_eq : normSq (bankVector (fun _ => one) (sylvesterDesign (2 * m) r) p) =
        sq (ofNat (2 ^ m) *' bentSign m rExt -' one) := by
      unfold normSq dot; rw [finSum_one, hbank_eq]; rfl
    rw [hnsq_eq]
    have h2m_ge1 : 1 ≤ 2 ^ m := Nat.two_pow_pos m
    have hsub1 : ofNat (F := F) (2 ^ m - 1) = ofNat (2 ^ m) -' one := by
      have hn : (2 ^ m - 1) + 1 = 2 ^ m := by omega
      have hc := congrArg (ofNat (F := F)) hn
      rw [ofNat_add, ofNat_one_eq] at hc
      have := congrArg (fun z => z -' one) hc
      rwa [add_sub_cancel] at this
    rcases bentSign_pm1 (F := F) m rExt with h1 | h2
    · rw [h1, mul_one, hsub1]; exact le_refl _
    · rw [h2, mul_neg, mul_one]
      have hsq_eq : sq (neg (ofNat (F := F) (2 ^ m)) -' one) = sq (ofNat (2 ^ m) +' one) := by
        have : neg (ofNat (F := F) (2 ^ m)) -' one = neg (ofNat (2 ^ m) +' one) := by
          unfold sub; rw [neg_add]
        rw [this]; unfold sq; rw [neg_mul, mul_neg, neg_neg]
      rw [hsq_eq]
      have hle : ofNat (F := F) (2 ^ m - 1) ≤' ofNat (2 ^ m) +' one := by
        rw [hsub1]
        have hpos : zero ≤' ofNat (F := F) 2 := ofNat_nonneg 2
        have h2 : ofNat (F := F) (2 ^ m) -' one +' ofNat 2 = ofNat (2 ^ m) +' one := by
          rw [ofNat_two_eq]
          unfold sub
          calc (ofNat (2 ^ m) +' neg one) +' (one +' one)
              = ofNat (2 ^ m) +' one +' (one +' neg one) := by ac_rfl
            _ = ofNat (2 ^ m) +' one := by rw [add_neg, add_zero]
        have := add_le_add_left (ofNat (F := F) (2 ^ m) -' one) hpos
        rwa [add_zero, h2] at this
      exact sq_le_sq_of_le (ofNat_nonneg _) hle
  · -- Part 2: No 1D placement on `4^m - 1` (odd!) wires can have `‖Σ‖^2 = 0`, so `∑ ‖v_r‖^2 < 4^m(4^m - 1)`!
    intro p hp_pm1 hall
    have hp_unit : ∀ ℓ, normSq (p ℓ) = one := by
      intro ℓ; unfold normSq dot; rw [finSum_one]
      rcases hp_pm1 ℓ with h1 | h2
      · rw [h1, one_mul]
      · rw [h2, neg_mul, mul_neg, neg_neg, one_mul]
    have hid := sylvester_design_exact_hilbert_identity (F := F) (k := 2 * m) (by omega) p hp_unit
    dsimp only at hid
    -- Sum of `4^m - 1` entries in `{±1}` is an odd integer, hence nonzero in `F`!
    have hodd_ne0 : ∀ (n : Nat) (x : Fin (2 * n + 1) → F),
        (∀ i, x i = one ∨ x i = neg one) → finSum x ≠ zero := by
      intro n x hx
      -- Express `finSum x = ofNat (2k - (2n+1))` by counting `+1`s!
      have hex_int : ∀ (N : Nat) (y : Fin N → F), (∀ i, y i = one ∨ y i = neg one) →
          ∃ c : Nat, c ≤ N ∧ finSum y +' ofNat N = ofNat (2 * c) := by
        intro N; induction N with
        | zero => intro y _; exact ⟨0, Nat.le_refl 0, by simp [finSum, ofNat, add_zero]⟩
        | succ t iht =>
          intro y hy
          obtain ⟨c, hc, hsum⟩ := iht (fun i => y i.castSucc) (fun i => hy i.castSucc)
          unfold finSum
          rcases hy ⟨t, Nat.lt_succ_self t⟩ with h1 | h2
          · refine ⟨c + 1, by omega, ?_⟩
            rw [h1, ofNat_add t 1, ofNat_one_eq]
            have h2c : ofNat (F := F) (2 * (c + 1)) = ofNat (2 * c) +' (one +' one) := by
              have : 2 * (c + 1) = 2 * c + 2 := by omega
              rw [this, ofNat_add, ofNat_two_eq]
            rw [h2c, ← hsum]
            show (finSum (fun i : Fin t => y i.castSucc) +' one) +' (ofNat t +' one) =
              (finSum (fun i : Fin t => y i.castSucc) +' ofNat t) +' (one +' one)
            ac_rfl
          · refine ⟨c, by omega, ?_⟩
            rw [h2, ofNat_add t 1, ofNat_one_eq]
            show (finSum (fun i : Fin t => y i.castSucc) +' neg one) +' (ofNat t +' one) = ofNat (2 * c)
            calc (finSum (fun i : Fin t => y i.castSucc) +' neg one) +' (ofNat t +' one)
                = (finSum (fun i : Fin t => y i.castSucc) +' ofNat t) +' (one +' neg one) := by ac_rfl
              _ = ofNat (2 * c) := by rw [hsum, add_neg, add_zero]
      obtain ⟨c, _, hsum⟩ := hex_int (2 * n + 1) x hx
      intro hz
      rw [hz, zero_add] at hsum
      have hne_nat : 2 * n + 1 ≠ 2 * c := by omega
      have hofNat_inj : ∀ a b : Nat, ofNat (F := F) a = ofNat b → a = b := by
        intro a b hab
        rcases Nat.lt_trichotomy a b with hlt | heq | hgt
        · exfalso
          have hdiff : ofNat (F := F) b = ofNat a +' ofNat (b - a) := by
            rw [← ofNat_add]; congr 1; omega
          rw [hab] at hdiff
          have hpos : zero <' ofNat (F := F) (b - a) := ofNat_pos (by omega)
          have hltF := add_lt_add_left (ofNat (F := F) b) hpos
          rw [add_zero, ← hdiff] at hltF
          exact lt_irrefl _ hltF
        · exact heq
        · exfalso
          have hdiff : ofNat (F := F) a = ofNat b +' ofNat (a - b) := by
            rw [← ofNat_add]; congr 1; omega
          rw [← hab] at hdiff
          have hpos : zero <' ofNat (F := F) (a - b) := ofNat_pos (by omega)
          have hltF := add_lt_add_left (ofNat (F := F) a) hpos
          rw [add_zero, ← hdiff] at hltF
          exact lt_irrefl _ hltF
      exact hne_nat (hofNat_inj (2 * n + 1) (2 * c) hsum)
    -- `2^(2m) - 1` is odd!
    have hodd : ∃ n : Nat, 2 ^ (2 * m) - 1 = 2 * n + 1 := by
      have heven : ∃ q : Nat, 2 ^ (2 * m) = 2 * q := by
        have h1 : 2 * m = (2 * m - 1) + 1 := by omega
        refine ⟨2 ^ (2 * m - 1), ?_⟩
        have h2 : 2 ^ (2 * m) = 2 ^ ((2 * m - 1) + 1) := congrArg (2 ^ ·) h1
        rw [h2, Nat.pow_succ, Nat.mul_comm]
      obtain ⟨q, hq⟩ := heven
      refine ⟨q - 1, by omega⟩
    obtain ⟨n, hn⟩ := hodd
    have hsum_ne0 : finSum (fun ℓ : Fin (2 ^ (2 * m) - 1) => p ℓ ⟨0, Nat.zero_lt_one⟩) ≠ zero := by
      have hcast : ∀ (a b : Nat) (h : a = b) (g : Fin a → F),
          finSum g = finSum (fun x : Fin b => g ⟨x.val, by omega⟩) := by
        intro a b h; subst h; intro g; rfl
      rw [hcast (2 ^ (2 * m) - 1) (2 * n + 1) hn]
      exact hodd_ne0 n (fun x => p ⟨x.val, by omega⟩ ⟨0, Nat.zero_lt_one⟩) (fun x => hp_pm1 _)
    have hsum_sq_pos : zero <' normSq (fun j : Fin 1 => finSum (fun ℓ => p ℓ j)) := by
      unfold normSq dot; rw [finSum_one]
      rcases lt_trichotomy (finSum (fun ℓ : Fin (2 ^ (2 * m) - 1) => p ℓ ⟨0, Nat.zero_lt_one⟩)) zero with hlt | heq | hgt
      · have hpos : zero <' neg (finSum (fun ℓ => p ℓ ⟨0, Nat.zero_lt_one⟩)) := by
          have := add_lt_add_right (neg (finSum (fun ℓ => p ℓ ⟨0, Nat.zero_lt_one⟩))) hlt
          rwa [add_neg, zero_add] at this
        have : finSum (fun ℓ => p ℓ ⟨0, Nat.zero_lt_one⟩) *' finSum (fun ℓ => p ℓ ⟨0, Nat.zero_lt_one⟩) =
            neg (finSum (fun ℓ => p ℓ ⟨0, Nat.zero_lt_one⟩)) *' neg (finSum (fun ℓ => p ℓ ⟨0, Nat.zero_lt_one⟩)) := by
          rw [neg_mul, mul_neg, neg_neg]
        rw [this]; exact mul_pos hpos hpos
      · exact False.elim (hsum_ne0 heq)
      · exact mul_pos hgt hgt
    have hsum_ge : ofNat (F := F) (2 ^ (2 * m) * (2 ^ (2 * m) - 1)) ≤'
        finSum (fun r : Fin (2 ^ (2 * m) - 1) =>
          normSq (bankVector (fun _ => one) (sylvesterDesign (2 * m) r) p)) := by
      have hconst : ofNat (F := F) (2 ^ (2 * m) * (2 ^ (2 * m) - 1)) =
          finSum (fun _ : Fin (2 ^ (2 * m) - 1) => ofNat (F := F) (2 ^ (2 * m))) := by
        rw [finSum_const, ← ofNat_mul, Nat.mul_comm]
      rw [hconst]
      exact finSum_le_finSum hall
    have hlt := add_lt_add_left (finSum (fun r : Fin (2 ^ (2 * m) - 1) =>
      normSq (bankVector (fun _ => one) (sylvesterDesign (2 * m) r) p))) hsum_sq_pos
    rw [add_zero, hid] at hlt
    exact lt_irrefl _ (lt_of_le_of_lt hsum_ge hlt)

/-- **Corollary 4.5 (Regular Simplex Uniform Attainment on the Infinite Sylvester–Hadamard 2-Design)**:
    For EVERY `k ≥ 2`, the regular `(2^k - 2)`-simplex in `ℝ^(2^k - 1)` attains `‖v_r‖_2^2 = 2^k`
    (`‖v_r‖_2 = 2^(k/2) = √(L + 1)`) simultaneously on ALL `m = 2^k - 1` linear cuts! -/
theorem sylvester_design_simplex_exact_norm {k : Nat} (hk : 2 ≤ k) :
    ∃ p : Fin (2 ^ k - 1) → Fin (2 ^ k - 1) → F,
      (∀ ℓ, normSq (p ℓ) = one) ∧
      (∀ r : Fin (2 ^ k - 1),
        normSq (bankVector (fun _ => one) (sylvesterDesign k r) p) = ofNat (2 ^ k)) := by
  have h2k_ge4 : 4 ≤ 2 ^ k := by
    have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  have hL : 2 ≤ 2 ^ k - 1 := by omega
  obtain ⟨p, hunit, hcent, hnorm⟩ := regular_simplex_exact_bank_norm (F := F) hL
  refine ⟨p, hunit, ?_⟩
  intro r
  -- Compute row sum of `sylvesterDesign k r`: since row `r + 1` of `walsh k` is orthogonal to row `0` (all `+1`s),
  -- `1 + ∑_{ℓ=1}^{2^k - 1} sylvesterDesign k r ℓ = 0`, so `∑ sylvesterDesign k r ℓ = -1`!
  let rExt : Fin (2 ^ k) := ⟨r.val + 1, by have := r.isLt; omega⟩
  have hpow_eq : (2 ^ k - 1) + 1 = 2 ^ k := by omega
  have hrow_orth := (walsh_orthogonal (F := F) k).2 ⟨0, Nat.two_pow_pos k⟩ rExt
  have hne0 : (⟨0, Nat.two_pow_pos k⟩ : Fin (2 ^ k)) ≠ rExt := by
    intro h; have := congrArg Fin.val h; simp [rExt] at this
  rw [if_neg hne0] at hrow_orth
  have hcast : ∀ (a b : Nat) (h : a = b) (g : Fin a → F),
      finSum g = finSum (fun x : Fin b => g ⟨x.val, by omega⟩) := by
    intro a b h; subst h; intro g; rfl
  rw [hcast (2 ^ k) (2 ^ k - 1 + 1) hpow_eq.symm, finSum_cons] at hrow_orth
  have h0 : walsh (F := F) k ⟨0, Nat.two_pow_pos k⟩ ⟨0, by omega⟩ *'
      walsh k rExt ⟨0, by omega⟩ = one := by
    rw [walsh_row0, walsh_col0, one_mul]
  have hrow_sum : finSum (fun ℓ : Fin (2 ^ k - 1) => sylvesterDesign (F := F) k r ℓ) = neg one := by
    have hrew : finSum (fun ℓ : Fin (2 ^ k - 1) =>
        walsh (F := F) k ⟨0, Nat.two_pow_pos k⟩ ⟨ℓ.val + 1, by have := ℓ.isLt; omega⟩ *'
        walsh k rExt ⟨ℓ.val + 1, by have := ℓ.isLt; omega⟩) =
        finSum (fun ℓ : Fin (2 ^ k - 1) => sylvesterDesign k r ℓ) := by
      apply finSum_congr; intro ℓ; rw [walsh_row0, one_mul]; rfl
    rw [h0, hrew] at hrow_orth
    have := congrArg (fun z => z +' neg one) hrow_orth
    rw [zero_add, add_comm one _, add_assoc, add_neg, add_zero] at this
    exact this
  -- Convert `sylvesterDesign k r` to `maskSign S` where `countTrue S = 2^(k-1)`!
  classical
  let S : Fin (2 ^ k - 1) → Bool := fun ℓ => decide (sylvesterDesign (F := F) k r ℓ = neg one)
  have hmask : sylvesterDesign (F := F) k r = maskSign S := by
    funext ℓ; unfold maskSign S
    have hcut := walsh_isCutSign (F := F) k rExt ⟨ℓ.val + 1, by have := ℓ.isLt; omega⟩
    rcases hcut with h0' | h1' | hm1'
    · exfalso
      have hsq := walsh_sq_one (F := F) k rExt ⟨ℓ.val + 1, by have := ℓ.isLt; omega⟩
      rw [h0'] at hsq; unfold sq at hsq; rw [zero_mul] at hsq
      exact ne_of_gt zero_lt_one hsq.symm
    · have hne : sylvesterDesign (F := F) k r ℓ ≠ neg one := by
        show walsh k rExt ⟨ℓ.val + 1, by have := ℓ.isLt; omega⟩ ≠ neg one
        rw [h1']
        intro h
        have h2 : one +' one = zero (F := F) := by
          calc one +' one = one +' neg one := by rw [← h]
            _ = zero := add_neg one
        have hpos : zero <' one +' one (F := F) := by
          have := add_lt_add_left (one (F := F)) zero_lt_one
          rw [add_zero] at this
          exact lt_trans zero_lt_one this
        rw [h2] at hpos; exact lt_irrefl zero hpos
      simp [h1', sylvesterDesign, rExt]
    · have heq : sylvesterDesign (F := F) k r ℓ = neg one := hm1'
      simp [heq]
  have hS_count : countTrue S = 2 ^ (k - 1) := by
    have hsumS : finSum (fun ℓ : Fin (2 ^ k - 1) => maskSign (F := F) S ℓ) =
        ofNat (2 ^ k - 1) -' ofNat 2 *' ofNat (countTrue S) := finSum_bool_sign_eval S
    rw [← hmask, hrow_sum] at hsumS
    -- `neg one = ofNat (2^k - 1) - 2 * countTrue S` ⇒ `2 * countTrue S = 2^k` ⇒ `countTrue S = 2^(k-1)`!
    have hadd : ofNat (F := F) (2 * countTrue S) = ofNat (2 ^ k) := by
      have h1 := congrArg (fun z => z +' ofNat 2 *' ofNat (countTrue S) +' one) hsumS
      rw [sub_add_cancel] at h1
      have hL : neg (one (F := F)) +' ofNat 2 *' ofNat (countTrue S) +' one = ofNat (2 * countTrue S) := by
        rw [ofNat_mul]
        calc neg one +' ofNat 2 *' ofNat (countTrue S) +' one
            = ofNat 2 *' ofNat (countTrue S) +' (one +' neg one) := by ac_rfl
          _ = ofNat 2 *' ofNat (countTrue S) := by rw [add_neg, add_zero]
      have hR : ofNat (F := F) (2 ^ k - 1) +' one = ofNat (2 ^ k) := by
        rw [← ofNat_one_eq, ← ofNat_add]; exact congrArg ofNat hpow_eq
      rwa [hL, hR] at h1
    have hofNat_inj : ∀ a b : Nat, ofNat (F := F) a = ofNat b → a = b := by
      intro a b hab
      rcases Nat.lt_trichotomy a b with hlt | heq | hgt
      · exfalso
        have hdiff : ofNat (F := F) b = ofNat a +' ofNat (b - a) := by rw [← ofNat_add]; congr 1; omega
        rw [hab] at hdiff
        have hltF := add_lt_add_left (ofNat (F := F) b) (ofNat_pos (F := F) (by omega : 0 < b - a))
        rw [add_zero, ← hdiff] at hltF; exact lt_irrefl _ hltF
      · exact heq
      · exfalso
        have hdiff : ofNat (F := F) a = ofNat b +' ofNat (a - b) := by rw [← ofNat_add]; congr 1; omega
        rw [← hab] at hdiff
        have hltF := add_lt_add_left (ofNat (F := F) a) (ofNat_pos (F := F) (by omega : 0 < a - b))
        rw [add_zero, ← hdiff] at hltF; exact lt_irrefl _ hltF
    have heq_nat := hofNat_inj (2 * countTrue S) (2 ^ k) hadd
    have hpow_split : 2 ^ k = 2 * 2 ^ (k - 1) := by
      have : k = (k - 1) + 1 := by omega
      have h1 : 2 ^ k = 2 ^ ((k - 1) + 1) := congrArg (2 ^ ·) this
      rw [h1, Nat.pow_succ, Nat.mul_comm]
    omega
  rw [hmask, hnorm S, hS_count]
  -- `4 * 2^(k-1) * (2^k - 1 - 2^(k-1)) / (2^k - 1 - 1) = 2^k`!
  have hden_pos : zero <' ofNat (F := F) (2 ^ k - 1 - 1) := ofNat_pos (by omega)
  have hnum_eq : 4 * 2 ^ (k - 1) * (2 ^ k - 1 - 2 ^ (k - 1)) = 2 ^ k * (2 ^ k - 1 - 1) := by
    have hpow_split : 2 ^ k = 2 * 2 ^ (k - 1) := by
      have : k = (k - 1) + 1 := by omega
      have h1 : 2 ^ k = 2 ^ ((k - 1) + 1) := congrArg (2 ^ ·) this
      rw [h1, Nat.pow_succ, Nat.mul_comm]
    have hsub1 : 2 ^ k - 1 - 2 ^ (k - 1) = 2 ^ (k - 1) - 1 := by omega
    have hsub2 : 2 ^ k - 1 - 1 = 2 * (2 ^ (k - 1) - 1) := by omega
    rw [hsub1, hsub2, hpow_split]
    have h4 : 4 * 2 ^ (k - 1) * (2 ^ (k - 1) - 1) = 4 * (2 ^ (k - 1) * (2 ^ (k - 1) - 1)) := by ac_rfl
    have h22 : 2 * 2 ^ (k - 1) * (2 * (2 ^ (k - 1) - 1)) = 4 * (2 ^ (k - 1) * (2 ^ (k - 1) - 1)) := by
      calc 2 * 2 ^ (k - 1) * (2 * (2 ^ (k - 1) - 1))
          = (2 * 2) * (2 ^ (k - 1) * (2 ^ (k - 1) - 1)) := by ac_rfl
        _ = 4 * (2 ^ (k - 1) * (2 ^ (k - 1) - 1)) := rfl
    rw [h4, h22]
  rw [hnum_eq, ofNat_mul]
  unfold div
  rw [mul_assoc, mul_inv_cancel _ (ne_of_gt hden_pos), mul_one]

end SylvesterDesignAndBentFunctions

end ATG.Universal
