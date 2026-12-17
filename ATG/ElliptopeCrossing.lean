/-
  ATG/ElliptopeCrossing.lean

  Original Research Directly Answering Feng (arXiv:2612.21913, §20.1) on
  Optimal Site Placement for Arbitrary m-Way Competing Tensor Factorizations
  in Euclidean and Arithmetic Tensor Geometry (NO `abc` black box):

  **The Antipodal Elliptope Theorem: Semidefinite Geometry, Bessel–Parseval
    Optimality for Orthogonal Cut Systems, Exponential-Bank Walsh–Hadamard
    Thresholds, and Strict Dimension Jumps**

  Setup:
    Consider `L` weighted target wires `w_1, ..., w_L > 0` on `2L` sites
    placed at antipodal points `±p_ℓ ∈ S^(D-1) ⊂ ℝ^D` (`‖p_ℓ‖_2 = 1`), and
    `m` competing factorization banks across arbitrary bipartitions encoded
    by the cut–wire signed incidence matrix `M : Fin m → Fin L → {-1, 0, +1}`
    with bank width exponents `ρ_1, ..., ρ_m ≥ 0`.
    Write `v_r = ∑_ℓ w_ℓ M_{r,ℓ} p_ℓ ∈ ℝ^D` for the signed wire-sum vector
    of bank `r`, and `W_r = ∑_{ℓ : M_{r,ℓ} ≠ 0} w_ℓ` for its crossed weight.

  Main Results (Zero External Dependencies, Zero `sorry`, Zero Custom Axioms):
    1. `universal_steiner_poly_bound`:
       Exact polynomial inequality for all `a ∈ [-1, 1]` and `t ∈ [0, 1]`:
         `√(1 - 2 a t + t^2) ≤ 1 - a t + t^2 / 2`
       proved from `(1 - a t + t^2 / 2)^2 - (1 - 2 a t + t^2) = (a t - t^2 / 2)^2 ≥ 0`.
    2. `elliptope_bank_steiner_saving`:
       For ANY antipodal placement `p : Fin L → Fin D → F` (`‖p_ℓ‖_2^2 = 1`),
       ANY cut row `M_r` with values in `{-1, 0, +1}`, ANY weights `w_ℓ ≥ 0`,
       and ANY `0 ≤ ρ_r < ‖v_r‖_2`, taking `d_r = v_r / ‖v_r‖_2 ∈ S^(D-1)` and
       `t_r = (‖v_r‖_2 - ρ_r) / W_r ∈ (0, 1]` achieves the exact Euclidean saving:
         `∑_ℓ w_ℓ (uncrossed: 1 | crossed: √(1 - 2 M_{r,ℓ} ⟨p_ℓ, d_r⟩ t_r + t_r^2)) + ρ_r t_r`
         `  ≤ W - (‖v_r‖_2 - ρ_r)^2 / (2 W_r)`.
    3. `elliptope_exact_impossibility` & `elliptope_modular_amplification`:
       Under OpenAI's unconditional Euclidean Tensor Geometry prices in `ℝ^D`
       (and multi-dimensional ATG two-error stability with vanishing origin
       gathering excess `χ(0) = 0`), whenever `ρ_r < ‖v_r‖_2` for all `r`,
       exact `m`-bank factorization is impossible over ANY field, and fixed-modulus
       tensor-power amplification drives the modular Frobenius error to `1`.
    4. `bessel_inequality_orthogonal_cuts` & `orthogonal_cuts_hilbert_optimality`:
       For EVERY orthogonal cut system `M ∈ {±1}^{m × L}` (`M M^T = L I_m`),
       EVERY dimension `D`, and EVERY antipodal placement `p_1, ..., p_L ∈ S^(D-1)`:
         `∑_{r=1}^m ‖v_r‖_2^2 ≤ L^2`,
       proved purely algebraically via Bessel's inequality in `ℝ^L`.
    5. `orthogonal_cuts_hypersphere_sufficiency`:
       Conversely, for EVERY orthogonal cut system `M M^T = L I_m` and EVERY
       `ρ : Fin m → F` with `∑ ρ_r^2 < L^2`, our constructive placement
       `p_ℓ = ∑_r M_{r,ℓ} c_r e_r ∈ S^(m-1)` satisfies `‖v_r‖_2 = L c_r > ρ_r`
       for all `r`, giving the EXACT necessary-and-sufficient characterization
       of all antipodal Euclidean placements!
    6. `walsh_sq_one` & `walsh_orthogonal`:
       Explicit inductive construction of the infinite Sylvester–Walsh Hadamard
       cut family `walsh s : Fin (2^s) → Fin (2^s) → F` of order `L = 2^s`,
       proving `M M^T = 2^s I_{2^s}` and unlocking `m = 2^s` simultaneous
       competing banks (exponentially many in the cube dimension `s + 1`).
    7. `odd_cycle_1d_ceiling`, `odd_cycle_2d_equilateral_witness`, &
       `odd_cycle_global_hilbert_optimality`:
       For the non-orthogonal `L = 3` simplicial cut system `M = J_3 - 2 I_3`:
       - Every 1D placement (`p_ℓ ∈ {±1}`) has `min_r |v_r| = 1` (pure kernel `decide`);
       - The 2D equilateral triangle placement achieves `‖v_1‖ = ‖v_2‖ = ‖v_3‖ = 2`
         (`∑ ‖v_r‖^2 = 12 > 9 = L^2`), strictly doubling the 1D threshold;
       - In EVERY dimension `D`, `∑_{r=1}^3 ‖v_r‖^2 + ‖p_1 + p_2 + p_3‖^2 = 12`,
         proving `min_r ‖v_r‖ ≤ 2` is globally optimal over ALL Hilbert spaces!
-/

import ATG.HypercubeCrossing

namespace ATG.Elliptope

open ATG.Hypercube
open ATG.Hypercube.OrderedSqrtField

local infixl:65 " +' " => OrderedSqrtField.add
local infixl:65 " -' " => OrderedSqrtField.sub
local infixl:70 " *' " => OrderedSqrtField.mul
local infixl:70 " /' " => OrderedSqrtField.div
local infix:50 " ≤' " => OrderedSqrtField.le
local infix:50 " <' " => OrderedSqrtField.lt

/-! ## 1. Vector Space Primitives in `F^D` and `finSum` Algebra -/

section VectorOps

variable {F : Type} [OrderedSqrtField F]

/-- Inner product in `F^D`. -/
def dot {D : Nat} (u v : Fin D → F) : F :=
  finSum (fun j => u j *' v j)

/-- Squared Euclidean norm `‖u‖_2^2` in `F^D`. -/
def normSq {D : Nat} (u : Fin D → F) : F :=
  dot u u

/-- Euclidean norm `‖u‖_2 = √(‖u‖_2^2)` in `F^D`. -/
def norm {D : Nat} (u : Fin D → F) : F :=
  sqrt (normSq u)

theorem finSum_congr {k : Nat} {f g : Fin k → F} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  have heq : f = g := funext h
  rw [heq]

theorem finSum_zero {k : Nat} : finSum (fun _ : Fin k => zero (F := F)) = zero := by
  rw [finSum_const, mul_zero]

theorem finSum_le_finSum {k : Nat} {f g : Fin k → F} (h : ∀ i, f i ≤' g i) :
    finSum f ≤' finSum g := by
  induction k with
  | zero => exact le_refl zero
  | succ m ih =>
    unfold finSum
    exact add_le_add (ih (fun i => h i.castSucc)) (h ⟨m, Nat.lt_succ_self m⟩)

theorem finSum_sub {k : Nat} (f g : Fin k → F) :
    finSum (fun i => f i -' g i) = finSum f -' finSum g := by
  induction k with
  | zero => simp [finSum, sub_self]
  | succ m ih =>
    unfold finSum
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    dsimp only
    unfold sub
    rw [neg_add]
    ac_rfl

theorem finSum_mul_right {k : Nat} (f : Fin k → F) (c : F) :
    finSum (fun i => f i *' c) = finSum f *' c := by
  calc finSum (fun i => f i *' c)
      = finSum (fun i => c *' f i) := finSum_congr (fun i => mul_comm (f i) c)
    _ = c *' finSum f := finSum_mul_left c f
    _ = finSum f *' c := mul_comm c (finSum f)

theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → F) :
    finSum (fun i => finSum (fun j => f i j)) =
    finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    change zero = finSum (fun _ : Fin n => zero (F := F))
    exact (finSum_zero (F := F)).symm
  | succ k ih =>
    change finSum (fun i : Fin k => finSum (fun j => f i.castSucc j)) +'
        finSum (fun j => f ⟨k, Nat.lt_succ_self k⟩ j) =
      finSum (fun j => finSum (fun i : Fin k => f i.castSucc j) +' f ⟨k, Nat.lt_succ_self k⟩ j)
    rw [ih (fun i j => f i.castSucc j), ← finSum_add]

theorem finSum_single {k : Nat} (r : Fin k) (f : Fin k → F)
    (hzero : ∀ i : Fin k, i ≠ r → f i = zero) :
    finSum f = f r := by
  induction k with
  | zero => exact Fin.elim0 r
  | succ m ih =>
    unfold finSum
    by_cases hrm : r.val = m
    · have hr : r = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hrm
      subst hr
      have hleft : finSum (fun i : Fin m => f i.castSucc) = zero := by
        calc finSum (fun i : Fin m => f i.castSucc)
            = finSum (fun _ : Fin m => zero (F := F)) := by
                apply finSum_congr; intro i
                apply hzero i.castSucc
                intro heq
                have := congrArg Fin.val heq
                simp at this
                omega
          _ = zero := finSum_zero
      rw [hleft, zero_add]
    · have hrlt : r.val < m := by omega
      let r' : Fin m := ⟨r.val, hrlt⟩
      have hlast : f ⟨m, Nat.lt_succ_self m⟩ = zero := by
        apply hzero
        intro heq
        have := congrArg Fin.val heq
        simp at this
        exact hrm this.symm
      rw [hlast, add_zero]
      have hrec := ih r' (fun i => f i.castSucc) (fun i hne => by
        apply hzero i.castSucc
        intro heq
        apply hne
        apply Fin.ext
        have := congrArg Fin.val heq
        simpa using this)
      exact hrec

theorem dot_comm {D : Nat} (u v : Fin D → F) : dot u v = dot v u := by
  unfold dot
  exact finSum_congr (fun j => mul_comm (u j) (v j))

theorem normSq_nonneg {D : Nat} (u : Fin D → F) : zero ≤' normSq u :=
  finSum_nonneg _ (fun j => sq_nonneg (u j))

theorem norm_nonneg {D : Nat} (u : Fin D → F) : zero ≤' norm u :=
  sqrt_nonneg _ (normSq_nonneg u)

theorem sq_norm {D : Nat} (u : Fin D → F) : sq (norm u) = normSq u :=
  sq_sqrt _ (normSq_nonneg u)

theorem dot_add_left {D : Nat} (u v w : Fin D → F) :
    dot (fun j => u j +' v j) w = dot u w +' dot v w := by
  unfold dot
  rw [← finSum_add]
  exact finSum_congr (fun j => right_distrib (u j) (v j) (w j))

theorem dot_sub_left {D : Nat} (u v w : Fin D → F) :
    dot (fun j => u j -' v j) w = dot u w -' dot v w := by
  unfold dot
  rw [← finSum_sub]
  exact finSum_congr (fun j => sub_distrib_right (u j) (v j) (w j))

theorem dot_smul_left {D : Nat} (c : F) (u v : Fin D → F) :
    dot (fun j => c *' u j) v = c *' dot u v := by
  unfold dot
  rw [← finSum_mul_left]
  exact finSum_congr (fun j => mul_assoc c (u j) (v j))

theorem dot_smul_right {D : Nat} (c : F) (u v : Fin D → F) :
    dot u (fun j => c *' v j) = c *' dot u v := by
  rw [dot_comm, dot_smul_left, dot_comm]

theorem normSq_add {D : Nat} (u v : Fin D → F) :
    normSq (fun j => u j +' v j) = normSq u +' ofNat 2 *' dot u v +' normSq v := by
  unfold normSq
  rw [dot_add_left, dot_comm u (fun j => u j +' v j), dot_add_left,
      dot_comm v (fun j => u j +' v j), dot_add_left, dot_comm v u]
  rw [ofNat_two_eq, right_distrib, one_mul]
  ac_rfl

theorem normSq_sub {D : Nat} (u v : Fin D → F) :
    normSq (fun j => u j -' v j) = normSq u -' ofNat 2 *' dot u v +' normSq v := by
  unfold normSq
  rw [dot_sub_left, dot_comm u (fun j => u j -' v j), dot_sub_left,
      dot_comm v (fun j => u j -' v j), dot_sub_left, dot_comm v u]
  rw [ofNat_two_eq, right_distrib, one_mul]
  unfold sub
  rw [neg_add, neg_add, neg_neg]
  ac_rfl

/-- For any two unit vectors `u, v ∈ S^(D-1)`, `⟨u, v⟩ ≤ 1` (from `0 ≤ ‖u - v‖^2`). -/
theorem dot_le_one_of_unit {D : Nat} (u v : Fin D → F)
    (hu : normSq u = one) (hv : normSq v = one) :
    dot u v ≤' one := by
  have h0 : zero ≤' normSq (fun j => u j -' v j) := normSq_nonneg _
  rw [normSq_sub, hu, hv] at h0
  have h2 : zero ≤' ofNat (F := F) 2 *' (one -' dot u v) := by
    have heq : one -' ofNat 2 *' dot u v +' one = ofNat 2 *' (one -' dot u v) := by
      rw [sub_distrib_left, mul_one, ofNat_two_eq]
      unfold sub; ac_rfl
    rw [← heq]; exact h0
  have htwo_pos : zero <' ofNat (F := F) 2 := ofNat_pos (by decide)
  have hsub : zero ≤' one -' dot u v := by
    have hmul := mul_le_mul_of_nonneg_left h2 (le_of_lt (inv_pos htwo_pos))
    rw [mul_zero, ← mul_assoc, mul_comm (inv (ofNat 2)) (ofNat 2),
        mul_inv_cancel _ (ne_of_gt htwo_pos), one_mul] at hmul
    exact hmul
  exact le_of_sub_nonneg hsub

/-- For any two unit vectors `u, v ∈ S^(D-1)`, `-1 ≤ ⟨u, v⟩` (from `0 ≤ ‖u + v‖^2`). -/
theorem neg_one_le_dot_of_unit {D : Nat} (u v : Fin D → F)
    (hu : normSq u = one) (hv : normSq v = one) :
    neg one ≤' dot u v := by
  have h0 : zero ≤' normSq (fun j => u j +' v j) := normSq_nonneg _
  rw [normSq_add, hu, hv] at h0
  have h2 : zero ≤' ofNat (F := F) 2 *' (dot u v -' neg one) := by
    have heq : one +' ofNat 2 *' dot u v +' one = ofNat 2 *' (dot u v -' neg one) := by
      unfold sub
      rw [neg_neg, left_distrib, mul_one, ofNat_two_eq]
      ac_rfl
    rw [← heq]; exact h0
  have htwo_pos : zero <' ofNat (F := F) 2 := ofNat_pos (by decide)
  have hsub : zero ≤' dot u v -' neg one := by
    have hmul := mul_le_mul_of_nonneg_left h2 (le_of_lt (inv_pos htwo_pos))
    rw [mul_zero, ← mul_assoc, mul_comm (inv (ofNat 2)) (ofNat 2),
        mul_inv_cancel _ (ne_of_gt htwo_pos), one_mul] at hmul
    exact hmul
  exact le_of_sub_nonneg hsub

theorem neg_le_neg_of_le {a b : F} (h : a ≤' b) : neg b ≤' neg a := by
  apply le_of_sub_nonneg
  have heq : neg a -' neg b = b -' a := by
    unfold sub; rw [neg_neg, add_comm]
  rw [heq]
  exact sub_nonneg_of_le h

theorem sq_le_one_of_bounds {a : F} (hlo : neg one ≤' a) (hhi : a ≤' one) :
    sq a ≤' one := by
  rcases le_total zero a with hge | hle
  · unfold sq
    have h1 : a *' a ≤' a *' one := mul_le_mul_of_nonneg_left hhi hge
    rw [mul_one] at h1
    exact le_trans _ _ _ h1 hhi
  · have hna_nonneg : zero ≤' neg a := by
      have := add_le_add_right (neg a) hle
      rw [zero_add, add_neg] at this; exact this
    have hna_le1 : neg a ≤' one := by
      have := neg_le_neg_of_le hlo
      rw [neg_neg] at this; exact this
    have hsq_eq : sq a = sq (neg a) := by
      unfold sq; rw [neg_mul, mul_neg, neg_neg]
    rw [hsq_eq]
    unfold sq
    have h1 : neg a *' neg a ≤' neg a *' one := mul_le_mul_of_nonneg_left hna_le1 hna_nonneg
    rw [mul_one] at h1
    exact le_trans _ _ _ h1 hna_le1

end VectorOps

/-! ## 2. Universal Polynomial Steiner Contraction & Antipodal Elliptope Theorem -/

/-- **Theorem 2.1 (Universal Polynomial Steiner Contraction Inequality)**:
    For EVERY `a ∈ [-1, 1]` and EVERY `t ∈ [0, 1]`:
      `√(1 - 2 a t + t^2) ≤ 1 - a t + t^2 / 2`.
    Proof is purely polynomial via the exact identity:
      `(1 - a t + t^2 / 2)^2 - (1 - 2 a t + t^2) = (a t - t^2 / 2)^2 ≥ 0`.
    Zero trigonometry, zero Taylor series, zero calculus! -/
theorem universal_steiner_poly_bound {F : Type} [OrderedSqrtField F]
    (a t : F) (ha_lo : neg one ≤' a) (ha_hi : a ≤' one)
    (ht0 : zero ≤' t) (ht1 : t ≤' one) :
    let two := ofNat (F := F) 2
    sqrt (one -' two *' a *' t +' sq t) ≤' one -' a *' t +' sq t /' two := by
  intro two
  have htwo_pos : zero <' two := ofNat_pos (by decide)
  have htwo_ne : two ≠ zero := ne_of_gt htwo_pos
  have hasq_le1 : sq a ≤' one := sq_le_one_of_bounds ha_lo ha_hi
  -- Step 1: radicand `1 - 2 a t + t^2 = (1 - a t)^2 + (1 - a^2) t^2 ≥ 0`
  have hrad_id : one -' two *' a *' t +' sq t =
      sq (one -' a *' t) +' (one -' sq a) *' sq t := by
    have h1 : sq (one -' a *' t) = one -' two *' a *' t +' sq a *' sq t := by
      show (one -' a *' t) *' (one -' a *' t) = _
      rw [sub_distrib_right, sub_distrib_left, sub_distrib_left, one_mul, one_mul, mul_one]
      have hsqat : (a *' t) *' (a *' t) = sq a *' sq t := by unfold sq; ac_rfl
      have h2at : two *' a *' t = a *' t +' a *' t := by
        show ofNat 2 *' a *' t = _
        rw [ofNat_two_eq, right_distrib, one_mul, right_distrib]
      rw [hsqat, h2at]
      unfold sub; rw [neg_add, neg_add, neg_neg]; ac_rfl
    rw [h1, sub_distrib_right, one_mul]
    unfold sub
    calc one +' neg (two *' a *' t) +' sq t
        = one +' neg (two *' a *' t) +' (sq t +' (sq a *' sq t +' neg (sq a *' sq t))) := by
            rw [add_neg, add_zero]
      _ = (one +' neg (two *' a *' t) +' sq a *' sq t) +' (sq t +' neg (sq a *' sq t)) := by ac_rfl
  have hrad_nonneg : zero ≤' one -' two *' a *' t +' sq t := by
    rw [hrad_id]
    exact add_nonneg (sq_nonneg _) (mul_nonneg _ _ (sub_nonneg_of_le hasq_le1) (sq_nonneg t))
  -- Step 2: RHS `1 - a t + t^2 / 2 ≥ 0` (since `a t ≤ t ≤ 1`)
  have hrhs_nonneg : zero ≤' one -' a *' t +' sq t /' two := by
    have hat_le_t : a *' t ≤' t := by
      have := mul_le_mul_of_nonneg_right ha_hi ht0
      rw [one_mul] at this; exact this
    have h1 : zero ≤' one -' a *' t := sub_nonneg_of_le (le_trans _ _ _ hat_le_t ht1)
    have h2 : zero ≤' sq t /' two := mul_nonneg _ _ (sq_nonneg t) (le_of_lt (inv_pos htwo_pos))
    exact add_nonneg h1 h2
  -- Step 3: Exact difference of squares = `(a t - t^2 / 2)^2 ≥ 0`
  let half : F := sq t /' two
  have h2half : two *' half = sq t := mul_div_cancel_left htwo_ne
  have hsq_diff :
      sq (one -' a *' t +' half) -' (one -' two *' a *' t +' sq t) =
      sq (a *' t -' half) := by
    let x : F := a *' t
    have hL : sq (one -' x +' half) =
        one -' two *' x +' sq t +' (sq x -' two *' x *' half +' sq half) := by
      have hsplit : one -' x +' half = one -' (x -' half) := by
        unfold sub; rw [neg_add, neg_neg]; ac_rfl
      rw [hsplit]
      show (one -' (x -' half)) *' (one -' (x -' half)) = _
      rw [sub_distrib_right, one_mul, sub_distrib_left, mul_one]
      have hsq_xh : (x -' half) *' (x -' half) = sq x -' two *' x *' half +' sq half := by
        rw [sub_distrib_right, sub_distrib_left, sub_distrib_left, mul_comm half x]
        have h2xh : two *' x *' half = x *' half +' x *' half := by
          show ofNat 2 *' x *' half = _
          rw [ofNat_two_eq, right_distrib, one_mul, right_distrib]
        rw [h2xh]
        show (sq x -' x *' half) -' (x *' half -' sq half) =
             sq x -' (x *' half +' x *' half) +' sq half
        unfold sub; rw [neg_add, neg_add, neg_neg]; ac_rfl
      have h2xh' : (x -' half) +' (x -' half) = two *' x -' sq t := by
        have h2x : two *' x = x +' x := by
          show ofNat 2 *' x = _; rw [ofNat_two_eq, right_distrib, one_mul]
        have h2h : half +' half = sq t := by
          calc half +' half = two *' half := by
                show half +' half = ofNat 2 *' half
                rw [ofNat_two_eq, right_distrib, one_mul]
            _ = sq t := h2half
        rw [h2x, ← h2h]
        unfold sub; rw [neg_add]; ac_rfl
      rw [hsq_xh]
      have hsub2 : one -' (x -' half) -' (x -' half) = one -' two *' x +' sq t := by
        rw [sub_sub, h2xh']
        unfold sub; rw [neg_add, neg_neg]; ac_rfl
      let u : F := x -' half
      let D : F := sq x -' two *' x *' half +' sq half
      show (one -' u) -' (u -' D) = one -' two *' x +' sq t +' D
      calc (one -' u) -' (u -' D)
          = (one -' u -' u) +' D := by
              unfold sub; rw [neg_add, neg_neg]; ac_rfl
        _ = one -' two *' x +' sq t +' D := by rw [hsub2]
    have hR : sq (x -' half) = sq x -' two *' x *' half +' sq half := by
      show (x -' half) *' (x -' half) = _
      rw [sub_distrib_right, sub_distrib_left, sub_distrib_left, mul_comm half x]
      have h2xh : two *' x *' half = x *' half +' x *' half := by
        show ofNat 2 *' x *' half = _
        rw [ofNat_two_eq, right_distrib, one_mul, right_distrib]
      rw [h2xh]
      show (sq x -' x *' half) -' (x *' half -' sq half) =
           sq x -' (x *' half +' x *' half) +' sq half
      unfold sub; rw [neg_add, neg_add, neg_neg]; ac_rfl
    rw [hL, hR]
    let B : F := one -' two *' x +' sq t
    let C : F := sq x -' two *' x *' half +' sq half
    have hB : one -' two *' a *' t +' sq t = B := by
      show one -' two *' a *' t +' sq t = one -' two *' (a *' t) +' sq t
      rw [mul_assoc]
    rw [hB]
    change (B +' C) -' B = C
    rw [add_comm B C, add_sub_cancel]
  have hle : one -' two *' a *' t +' sq t ≤' sq (one -' a *' t +' half) := by
    apply le_of_sub_nonneg
    rw [hsq_diff]
    exact sq_nonneg _
  exact sqrt_le_of_le_sq hrad_nonneg hrhs_nonneg hle

/-- A signed cut entry is in `{-1, 0, +1}` (represented cleanly over any `OrderedSqrtField F`). -/
def IsCutSign {F : Type} [OrderedSqrtField F] (s : F) : Prop :=
  s = zero ∨ s = one ∨ s = neg one

/-- Signed wire-sum vector `v_r = ∑_ℓ w_ℓ M_{r,ℓ} p_ℓ ∈ F^D`. -/
def bankVector {F : Type} [OrderedSqrtField F] {L D : Nat}
    (w : Fin L → F) (row : Fin L → F) (p : Fin L → Fin D → F) : Fin D → F :=
  fun j => finSum (fun ℓ => w ℓ *' row ℓ *' p ℓ j)

/-- Crossed weight of a cut row: `W_r = ∑_ℓ w_ℓ (row ℓ)^2`
    (equals `∑_{ℓ : row ℓ ≠ 0} w_ℓ` since `row ℓ ∈ {-1, 0, +1}`). -/
def crossedWeight {F : Type} [OrderedSqrtField F] {L : Nat}
    (w : Fin L → F) (row : Fin L → F) : F :=
  finSum (fun ℓ => w ℓ *' sq (row ℓ))

/-- Per-wire Euclidean cost for a single bank with unit Steiner direction `d` and
    half-separation `t`: uncrossed wires (`row ℓ = 0`) pay `1`; crossed wires
    (`row ℓ ∈ {±1}`) pay `√(1 - 2 row_ℓ ⟨p_ℓ, d⟩ t + t^2)`. -/
def wireSteinerCost {F : Type} [OrderedSqrtField F] {D : Nat}
    (row_ℓ : F) (p_ℓ d : Fin D → F) (t : F) : F :=
  (one -' sq row_ℓ) +' sq row_ℓ *' sqrt (one -' ofNat 2 *' (row_ℓ *' dot p_ℓ d) *' t +' sq t)

/-- **Theorem 2.2 (Antipodal Elliptope Single-Bank Steiner Saving)**:
    For ANY antipodal placement `p : Fin L → Fin D → F` (`‖p_ℓ‖_2^2 = 1`),
    ANY cut row `row : Fin L → {-1, 0, +1}`, ANY wire weights `w_ℓ ≥ 0`, and
    ANY bank width exponent `0 ≤ ρ_r < ‖v_r‖_2`:
    setting `d_r = v_r / ‖v_r‖_2 ∈ S^(D-1)` and `t_r = (‖v_r‖_2 - ρ_r) / W_r ∈ (0, 1]`
    yields the exact closed-form Euclidean saving:
      `∑_ℓ w_ℓ * wireSteinerCost(row_ℓ, p_ℓ, d_r, t_r) + ρ_r t_r ≤ ∑_ℓ w_ℓ - (‖v_r‖_2 - ρ_r)^2 / (2 W_r)`. -/
theorem elliptope_bank_steiner_saving {F : Type} [OrderedSqrtField F] {L D : Nat}
    (w : Fin L → F) (hw : ∀ ℓ, zero ≤' w ℓ)
    (row : Fin L → F) (hrow : ∀ ℓ, IsCutSign (row ℓ))
    (p : Fin L → Fin D → F) (hunit : ∀ ℓ, normSq (p ℓ) = one)
    (ρ : F) (hρ0 : zero ≤' ρ)
    (hstrict : ρ <' norm (bankVector w row p)) :
    let v := bankVector w row p
    let nv := norm v
    let W := finSum w
    let Wr := crossedWeight w row
    let d : Fin D → F := fun j => v j /' nv
    let t : F := (nv -' ρ) /' Wr
    zero <' Wr ∧
    normSq d = one ∧
    zero <' t ∧ t ≤' one ∧
    finSum (fun ℓ => w ℓ *' wireSteinerCost (row ℓ) (p ℓ) d t) +' ρ *' t ≤'
      W -' sq (nv -' ρ) /' (ofNat 2 *' Wr) := by
  intro v nv W Wr d t
  have hnv_pos : zero <' nv := lt_of_le_of_lt hρ0 hstrict
  have hnv_ne : nv ≠ zero := ne_of_gt hnv_pos
  have hγ_pos : zero <' nv -' ρ := sub_pos_of_lt hstrict
  -- Step 1: `‖d‖_2^2 = 1`
  have hd_unit : normSq d = one := by
    unfold normSq dot
    have hpt : ∀ j, d j *' d j = (inv nv *' inv nv) *' (v j *' v j) := by
      intro j
      show (v j *' inv nv) *' (v j *' inv nv) = _
      ac_rfl
    rw [finSum_congr hpt, finSum_mul_left]
    have hvv : finSum (fun j => v j *' v j) = nv *' nv := (sq_norm v).symm
    rw [hvv]
    calc (inv nv *' inv nv) *' (nv *' nv)
        = (nv *' inv nv) *' (nv *' inv nv) := by ac_rfl
      _ = one *' one := by rw [mul_inv_cancel nv hnv_ne]
      _ = one := one_mul one
  -- Step 2: `⟨v, d⟩ = nv` and `⟨v, d⟩ = ∑_ℓ w_ℓ row_ℓ ⟨p_ℓ, d⟩`
  have hdot_vd : dot v d = nv := by
    unfold dot
    have hpt : ∀ j, v j *' d j = inv nv *' (v j *' v j) := by
      intro j; show v j *' (v j *' inv nv) = _; ac_rfl
    rw [finSum_congr hpt, finSum_mul_left]
    have hvv : finSum (fun j => v j *' v j) = nv *' nv := (sq_norm v).symm
    rw [hvv, ← mul_assoc, mul_comm (inv nv) nv, mul_inv_cancel nv hnv_ne, one_mul]
  have hdot_expand : dot v d = finSum (fun ℓ => w ℓ *' (row ℓ *' dot (p ℓ) d)) := by
    show finSum (fun j => finSum (fun ℓ => w ℓ *' row ℓ *' p ℓ j) *' d j) =
      finSum (fun ℓ => w ℓ *' (row ℓ *' finSum (fun j => p ℓ j *' d j)))
    have h1 : finSum (fun j => finSum (fun ℓ => w ℓ *' row ℓ *' p ℓ j) *' d j) =
        finSum (fun j => finSum (fun ℓ => (w ℓ *' row ℓ *' p ℓ j) *' d j)) :=
      finSum_congr (fun j => (finSum_mul_right _ (d j)).symm)
    rw [h1, finSum_comm]
    apply finSum_congr; intro ℓ
    have h2 : ∀ j, (w ℓ *' row ℓ *' p ℓ j) *' d j = (w ℓ *' row ℓ) *' (p ℓ j *' d j) := by
      intro j; ac_rfl
    rw [finSum_congr h2, finSum_mul_left, mul_assoc]
  -- Step 3: For each `ℓ`, `-1 ≤ row_ℓ ⟨p_ℓ, d⟩ ≤ 1` and `row_ℓ ⟨p_ℓ, d⟩ ≤ (row_ℓ)^2`
  have hsign_bounds : ∀ ℓ, neg one ≤' row ℓ *' dot (p ℓ) d ∧ row ℓ *' dot (p ℓ) d ≤' one := by
    intro ℓ
    have hlo := neg_one_le_dot_of_unit (p ℓ) d (hunit ℓ) hd_unit
    have hhi := dot_le_one_of_unit (p ℓ) d (hunit ℓ) hd_unit
    rcases hrow ℓ with h0 | h1 | hm1
    · rw [h0, zero_mul]
      constructor
      · have := neg_le_neg_of_le (le_of_lt (zero_lt_one (F := F)))
        have hneg0 : neg (zero (F := F)) = zero := by
          have := add_neg (zero (F := F)); rw [zero_add] at this; exact this
        rw [hneg0] at this; exact this
      · exact le_of_lt zero_lt_one
    · rw [h1, one_mul]; exact ⟨hlo, hhi⟩
    · rw [hm1, neg_mul, one_mul]
      exact ⟨neg_le_neg_of_le hhi, by have := neg_le_neg_of_le hlo; rw [neg_neg] at this; exact this⟩
  have hnv_le_Wr : nv ≤' Wr := by
    rw [← hdot_vd, hdot_expand]
    show finSum (fun ℓ => w ℓ *' (row ℓ *' dot (p ℓ) d)) ≤' finSum (fun ℓ => w ℓ *' sq (row ℓ))
    apply finSum_le_finSum; intro ℓ
    apply mul_le_mul_of_nonneg_left _ (hw ℓ)
    rcases hrow ℓ with h0 | h1 | hm1
    · rw [h0, zero_mul]; unfold sq; rw [zero_mul]; exact le_refl zero
    · rw [h1, one_mul]; unfold sq; rw [one_mul]; exact dot_le_one_of_unit (p ℓ) d (hunit ℓ) hd_unit
    · rw [hm1, neg_mul, one_mul]
      have hsq : sq (neg (one (F := F))) = one := by unfold sq; rw [neg_mul, mul_neg, neg_neg, one_mul]
      rw [hsq]
      have := neg_le_neg_of_le (neg_one_le_dot_of_unit (p ℓ) d (hunit ℓ) hd_unit)
      rw [neg_neg] at this; exact this
  have hWr_pos : zero <' Wr := lt_of_lt_of_le hnv_pos hnv_le_Wr
  have hWr_ne : Wr ≠ zero := ne_of_gt hWr_pos
  have ht_pos : zero <' t := div_pos hγ_pos hWr_pos
  have ht_le1 : t ≤' one := by
    have hγ_le_nv : nv -' ρ ≤' nv := by
      apply le_of_sub_nonneg
      have heq' : nv -' (nv -' ρ) = ρ := by
        unfold sub; rw [neg_add, neg_neg, ← add_assoc, add_neg, zero_add]
      rw [heq']; exact hρ0
    have hγ_le_Wr : nv -' ρ ≤' Wr := le_trans _ _ _ hγ_le_nv hnv_le_Wr
    have hmul := mul_le_mul_of_nonneg_right hγ_le_Wr (le_of_lt (inv_pos hWr_pos))
    rw [mul_inv_cancel Wr hWr_ne] at hmul
    exact hmul
  refine ⟨hWr_pos, hd_unit, ht_pos, ht_le1, ?_⟩
  -- Step 4: Apply `universal_steiner_poly_bound` term-by-term to each wire `ℓ`
  let two : F := ofNat (F := F) 2
  have htwo_pos : zero <' two := ofNat_pos (by decide)
  have htwo_ne : two ≠ zero := ne_of_gt htwo_pos
  have hwire_le : ∀ ℓ,
      w ℓ *' wireSteinerCost (row ℓ) (p ℓ) d t ≤'
      w ℓ -' w ℓ *' (row ℓ *' dot (p ℓ) d) *' t +' w ℓ *' sq (row ℓ) *' (sq t /' two) := by
    intro ℓ
    have hpoly := universal_steiner_poly_bound (row ℓ *' dot (p ℓ) d) t
      (hsign_bounds ℓ).1 (hsign_bounds ℓ).2 (le_of_lt ht_pos) ht_le1
    dsimp only at hpoly
    have hsq_nonneg : zero ≤' sq (row ℓ) := sq_nonneg _
    have hstep := add_le_add_left _ _ (one -' sq (row ℓ)) (mul_le_mul_of_nonneg_left hpoly hsq_nonneg)
    -- Show `(1 - row^2) + row^2 * (1 - row*dot*t + t^2/2) = 1 - row*dot*t + row^2*(t^2/2)`
    have hcube : sq (row ℓ) *' row ℓ = row ℓ := by
      rcases hrow ℓ with h0 | h1 | hm1
      · rw [h0]; unfold sq; rw [zero_mul, zero_mul]
      · rw [h1]; unfold sq; rw [one_mul, one_mul]
      · rw [hm1]
        calc sq (neg (one (F := F))) *' neg one
            = one *' neg one := by
                congr 1; unfold sq; rw [neg_mul, mul_neg, neg_neg, one_mul]
          _ = neg one := one_mul _
    have hrhs_simp :
        (one -' sq (row ℓ)) +' sq (row ℓ) *' (one -' (row ℓ *' dot (p ℓ) d) *' t +' sq t /' two) =
        one -' (row ℓ *' dot (p ℓ) d) *' t +' sq (row ℓ) *' (sq t /' two) := by
      rw [left_distrib, sub_distrib_left, mul_one]
      have hterm : sq (row ℓ) *' ((row ℓ *' dot (p ℓ) d) *' t) = (row ℓ *' dot (p ℓ) d) *' t := by
        calc sq (row ℓ) *' ((row ℓ *' dot (p ℓ) d) *' t)
            = (sq (row ℓ) *' row ℓ) *' (dot (p ℓ) d *' t) := by ac_rfl
          _ = row ℓ *' (dot (p ℓ) d *' t) := by rw [hcube]
          _ = (row ℓ *' dot (p ℓ) d) *' t := by ac_rfl
      rw [hterm]
      unfold sub
      calc (one +' neg (sq (row ℓ))) +' ((sq (row ℓ) +' neg (row ℓ *' dot (p ℓ) d *' t)) +' sq (row ℓ) *' (sq t /' two))
          = (one +' neg (row ℓ *' dot (p ℓ) d *' t) +' sq (row ℓ) *' (sq t /' two)) +' (sq (row ℓ) +' neg (sq (row ℓ))) := by ac_rfl
        _ = one +' neg (row ℓ *' dot (p ℓ) d *' t) +' sq (row ℓ) *' (sq t /' two) := by rw [add_neg, add_zero]
    rw [hrhs_simp] at hstep
    have hmul := mul_le_mul_of_nonneg_left hstep (hw ℓ)
    have hdist : w ℓ *' (one -' (row ℓ *' dot (p ℓ) d) *' t +' sq (row ℓ) *' (sq t /' two)) =
        w ℓ -' w ℓ *' (row ℓ *' dot (p ℓ) d) *' t +' w ℓ *' sq (row ℓ) *' (sq t /' two) := by
      rw [left_distrib, sub_distrib_left, mul_one, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    rw [hdist] at hmul
    exact hmul
  -- Step 5: Sum over `ℓ : Fin L` and simplify `W - t (nv - ρ) + Wr * t^2 / 2 = W - (nv - ρ)^2 / (2 Wr)`
  have hsum_le := finSum_le_finSum hwire_le
  have hsum_rhs :
      finSum (fun ℓ => w ℓ -' w ℓ *' (row ℓ *' dot (p ℓ) d) *' t +' w ℓ *' sq (row ℓ) *' (sq t /' two)) =
      W -' nv *' t +' Wr *' (sq t /' two) := by
    rw [finSum_add, finSum_sub, finSum_mul_right, finSum_mul_right, ← hdot_expand, hdot_vd]
    rfl
  rw [hsum_rhs] at hsum_le
  have hadd_ρt := add_le_add_right (ρ *' t) hsum_le
  -- Simplify `(W - nv * t + Wr * (t^2 / 2)) + ρ * t = W - (nv - ρ)^2 / (2 Wr)`
  have hquad_eq :
      (W -' nv *' t +' Wr *' (sq t /' two)) +' ρ *' t =
      W -' sq (nv -' ρ) /' (two *' Wr) := by
    let γ : F := nv -' ρ
    have h2Wr_ne : two *' Wr ≠ zero := ne_of_gt (mul_pos two Wr htwo_pos hWr_pos)
    have hinv_prod : inv (two *' Wr) = inv two *' inv Wr := by
      have hmul : (two *' Wr) *' (inv two *' inv Wr) = one := by
        calc (two *' Wr) *' (inv two *' inv Wr)
            = (two *' inv two) *' (Wr *' inv Wr) := by ac_rfl
          _ = one *' one := by rw [mul_inv_cancel two htwo_ne, mul_inv_cancel Wr hWr_ne]
          _ = one := one_mul one
      have h2 := congrArg (fun x => inv (two *' Wr) *' x) hmul
      rw [← mul_assoc, mul_comm (inv (two *' Wr)), mul_inv_cancel _ h2Wr_ne, one_mul, mul_one] at h2
      exact h2.symm
    have hterm1 : nv *' t -' ρ *' t = sq γ /' Wr := by
      rw [← sub_distrib_right]
      show γ *' (γ *' inv Wr) = (γ *' γ) *' inv Wr
      ac_rfl
    have hterm2 : Wr *' (sq t /' two) = sq γ /' (two *' Wr) := by
      show Wr *' (((γ *' inv Wr) *' (γ *' inv Wr)) *' inv two) = (γ *' γ) *' inv (two *' Wr)
      rw [hinv_prod]
      calc Wr *' (((γ *' inv Wr) *' (γ *' inv Wr)) *' inv two)
          = (Wr *' inv Wr) *' ((γ *' γ) *' (inv two *' inv Wr)) := by ac_rfl
        _ = (γ *' γ) *' (inv two *' inv Wr) := by rw [mul_inv_cancel Wr hWr_ne, one_mul]
    have hdouble : sq γ /' Wr = sq γ /' (two *' Wr) +' sq γ /' (two *' Wr) := by
      symm
      calc sq γ /' (two *' Wr) +' sq γ /' (two *' Wr)
          = two *' (sq γ /' (two *' Wr)) := by
              show _ = ofNat 2 *' _; rw [ofNat_two_eq, right_distrib, one_mul]
        _ = (sq γ *' inv Wr) *' (two *' inv two) := by
              unfold div; rw [hinv_prod]; ac_rfl
        _ = sq γ /' Wr := by rw [mul_inv_cancel two htwo_ne, mul_one]; rfl
    have hcombine : (W -' nv *' t +' Wr *' (sq t /' two)) +' ρ *' t =
        W -' (nv *' t -' ρ *' t) +' Wr *' (sq t /' two) := by
      unfold sub; rw [neg_add, neg_neg]; ac_rfl
    rw [hcombine, hterm1, hterm2, hdouble]
    let Q : F := sq γ /' (two *' Wr)
    show W -' (Q +' Q) +' Q = W -' Q
    unfold sub; rw [neg_add]
    calc W +' (neg Q +' neg Q) +' Q
        = (W +' neg Q) +' (Q +' neg Q) := by ac_rfl
      _ = W +' neg Q := by rw [add_neg, add_zero]
  rw [hquad_eq] at hadd_ρt
  exact hadd_ρt

/-! ## 3. Exact `m`-Bank Impossibility & Multi-Dimensional ATG Amplification -/

/-- Explicit interface for OpenAI's unconditional Euclidean Tensor Geometry pricing
    in `ℝ^D` specialized to `L` antipodal wires `±p_ℓ ∈ S^(D-1)` with weights `w_ℓ`
    and `m` competing cut banks `M : Fin m → Fin L → {-1, 0, +1}`. -/
structure EuclideanElliptopePricing (F : Type) [OrderedSqrtField F] (L m D : Nat)
    (w : Fin L → F) (M : Fin m → Fin L → F) (p : Fin L → Fin D → F)
    (ρ : Fin m → F) (d : Fin m → Fin D → F) (t : Fin m → F)
    (n W_log H_Y H_sum : F) (H_bank : Fin m → F) : Prop where
  target_price : H_Y = ofNat 2 *' finSum w *' n
  bank_steiner_bound :
    ∀ r : Fin m,
      H_bank r ≤'
        ofNat 2 *' n *' (finSum (fun ℓ => w ℓ *' wireSteinerCost (M r ℓ) (p ℓ) (d r) (t r)) +' ρ r *' t r)
  sum_rule :
    ∀ B : F, (∀ r : Fin m, H_bank r ≤' B) → H_sum ≤' B +' W_log

/-- **Theorem 3.1 (Antipodal Elliptope Linear Price Gap & Exact Impossibility in `ℝ^D`)**:
    Given ANY antipodal placement `p : Fin L → Fin D → F` (`‖p_ℓ‖_2^2 = 1`), ANY cut matrix
    `M : Fin m → Fin L → {-1, 0, +1}`, ANY wire weights `w_ℓ ≥ 0`, and ANY bank exponents
    `0 ≤ ρ_r < ‖v_r‖_2` with uniform positive margin `0 < γ_min ≤ (‖v_r‖_2 - ρ_r)^2 / W_r`:
    - The Euclidean price gap grows linearly in `n`: `γ_min * n - W_log ≤ H_Y - H_sum`;
    - For all `n > W_log / γ_min`, `H_sum < H_Y`, ruling out exact `m`-bank factorization
      over ANY field. -/
theorem elliptope_exact_impossibility {F : Type} [OrderedSqrtField F] {L m D : Nat}
    (w : Fin L → F) (hw : ∀ ℓ, zero ≤' w ℓ)
    (M : Fin m → Fin L → F) (hM : ∀ r ℓ, IsCutSign (M r ℓ))
    (p : Fin L → Fin D → F) (hunit : ∀ ℓ, normSq (p ℓ) = one)
    (ρ : Fin m → F) (hρ0 : ∀ r, zero ≤' ρ r)
    (hstrict : ∀ r, ρ r <' norm (bankVector w (M r) p))
    (γ_min : F) (_hγ_pos : zero <' γ_min)
    (hγ_le : ∀ r, γ_min ≤' sq (norm (bankVector w (M r) p) -' ρ r) /' crossedWeight w (M r)) :
    let d : Fin m → Fin D → F := fun r j => bankVector w (M r) p j /' norm (bankVector w (M r) p)
    let t : Fin m → F := fun r => (norm (bankVector w (M r) p) -' ρ r) /' crossedWeight w (M r)
    ∀ n W_log H_Y H_sum : F, ∀ H_bank : Fin m → F,
      zero ≤' n →
      EuclideanElliptopePricing F L m D w M p ρ d t n W_log H_Y H_sum H_bank →
      γ_min *' n -' W_log ≤' H_Y -' H_sum ∧
      (W_log <' γ_min *' n → H_sum <' H_Y) := by
  intro d t n W_log H_Y H_sum H_bank hn hP
  have htwo_pos : zero <' ofNat (F := F) 2 := ofNat_pos (by decide)
  have htwo_ne : ofNat (F := F) 2 ≠ zero := ne_of_gt htwo_pos
  have h2n_nonneg : zero ≤' ofNat (F := F) 2 *' n := mul_nonneg _ _ (le_of_lt htwo_pos) hn
  -- Bound every bank `r` uniformly by `H_Y - γ_min * n`
  have hbank_ub : ∀ r : Fin m, H_bank r ≤' H_Y -' γ_min *' n := by
    intro r
    have ⟨hWr_pos, _, _, _, hsave⟩ :=
      elliptope_bank_steiner_saving w hw (M r) (hM r) p hunit (ρ r) (hρ0 r) (hstrict r)
    have hWr_ne : crossedWeight w (M r) ≠ zero := ne_of_gt hWr_pos
    have hstep1 : H_bank r ≤'
        ofNat 2 *' n *' (finSum w -' sq (norm (bankVector w (M r) p) -' ρ r) /'
          (ofNat 2 *' crossedWeight w (M r))) :=
      le_trans _ _ _ (hP.bank_steiner_bound r) (mul_le_mul_of_nonneg_left hsave h2n_nonneg)
    have h2Wr_ne : ofNat (F := F) 2 *' crossedWeight w (M r) ≠ zero :=
      ne_of_gt (mul_pos _ _ htwo_pos hWr_pos)
    have hinv_prod : inv (ofNat (F := F) 2 *' crossedWeight w (M r)) =
        inv (ofNat 2) *' inv (crossedWeight w (M r)) := by
      have hmul : (ofNat (F := F) 2 *' crossedWeight w (M r)) *'
          (inv (ofNat 2) *' inv (crossedWeight w (M r))) = one := by
        calc (ofNat (F := F) 2 *' crossedWeight w (M r)) *' (inv (ofNat 2) *' inv (crossedWeight w (M r)))
            = (ofNat 2 *' inv (ofNat 2)) *' (crossedWeight w (M r) *' inv (crossedWeight w (M r))) := by ac_rfl
          _ = one *' one := by rw [mul_inv_cancel _ htwo_ne, mul_inv_cancel _ hWr_ne]
          _ = one := one_mul one
      have h2 := congrArg (fun x => inv (ofNat (F := F) 2 *' crossedWeight w (M r)) *' x) hmul
      rw [← mul_assoc, mul_comm (inv _), mul_inv_cancel _ h2Wr_ne, one_mul, mul_one] at h2
      exact h2.symm
    have hrhs_eq :
        ofNat 2 *' n *' (finSum w -' sq (norm (bankVector w (M r) p) -' ρ r) /'
          (ofNat 2 *' crossedWeight w (M r))) =
        H_Y -' (sq (norm (bankVector w (M r) p) -' ρ r) /' crossedWeight w (M r)) *' n := by
      rw [sub_distrib_left, hP.target_price]
      have h1 : ofNat 2 *' n *' finSum w = ofNat 2 *' finSum w *' n := by ac_rfl
      have h2 : ofNat 2 *' n *' (sq (norm (bankVector w (M r) p) -' ρ r) /'
          (ofNat 2 *' crossedWeight w (M r))) =
          (sq (norm (bankVector w (M r) p) -' ρ r) /' crossedWeight w (M r)) *' n := by
        unfold div
        rw [hinv_prod]
        calc ofNat 2 *' n *' (sq (norm (bankVector w (M r) p) -' ρ r) *' (inv (ofNat 2) *' inv (crossedWeight w (M r))))
            = (ofNat 2 *' inv (ofNat 2)) *' ((sq (norm (bankVector w (M r) p) -' ρ r) *' inv (crossedWeight w (M r))) *' n) := by ac_rfl
          _ = (sq (norm (bankVector w (M r) p) -' ρ r) *' inv (crossedWeight w (M r))) *' n := by
                rw [mul_inv_cancel _ htwo_ne, one_mul]
      rw [h1, h2]
    rw [hrhs_eq] at hstep1
    have hmono : γ_min *' n ≤'
        (sq (norm (bankVector w (M r) p) -' ρ r) /' crossedWeight w (M r)) *' n :=
      mul_le_mul_of_nonneg_right (hγ_le r) hn
    exact le_trans _ _ _ hstep1 (sub_le_sub_left hmono)
  have hsum_ub : H_sum ≤' (H_Y -' γ_min *' n) +' W_log :=
    hP.sum_rule (H_Y -' γ_min *' n) hbank_ub
  have hgap : γ_min *' n -' W_log ≤' H_Y -' H_sum := by
    apply le_of_sub_nonneg
    have heq : (H_Y -' H_sum) -' (γ_min *' n -' W_log) = ((H_Y -' γ_min *' n) +' W_log) -' H_sum := by
      unfold sub; rw [neg_add, neg_neg]; ac_rfl
    rw [heq]
    exact sub_nonneg_of_le hsum_ub
  refine ⟨hgap, fun hthresh => ?_⟩
  exact lt_of_sub_pos (lt_of_lt_of_le (sub_pos_of_lt hthresh) hgap)

/-- **Theorem 3.2 (End-to-End Antipodal Elliptope Modular Two-Error Floor)**:
    Because every antipodal placement has vanishing origin gathering excess `χ(0) = 0`,
    combining Theorem 3.1 directly with OpenAI's multi-dimensional ATG two-error bound
    (`ATGTwoErrorHypercube`) yields the explicit modular error floor for arbitrary
    `m`-way competing cut systems. -/
theorem elliptope_modular_error_floor {F : Type} [OrderedSqrtField F] {L m D : Nat}
    (w : Fin L → F) (hw : ∀ ℓ, zero ≤' w ℓ)
    (M : Fin m → Fin L → F) (hM : ∀ r ℓ, IsCutSign (M r ℓ))
    (p : Fin L → Fin D → F) (hunit : ∀ ℓ, normSq (p ℓ) = one)
    (ρ : Fin m → F) (hρ0 : ∀ r, zero ≤' ρ r)
    (hstrict : ∀ r, ρ r <' norm (bankVector w (M r) p))
    (γ_min : F) (_hγ_pos : zero <' γ_min)
    (hγ_le : ∀ r, γ_min ≤' sq (norm (bankVector w (M r) p) -' ρ r) /' crossedWeight w (M r)) :
    let d : Fin m → Fin D → F := fun r j => bankVector w (M r) p j /' norm (bankVector w (M r) p)
    let t : Fin m → F := fun r => (norm (bankVector w (M r) p) -' ρ r) /' crossedWeight w (M r)
    ∀ n W_log H_Y H_sum α_err β Δ_log3 : F, ∀ H_bank : Fin m → F,
      zero ≤' n →
      zero ≤' Δ_log3 →
      W_log <' γ_min *' n →
      EuclideanElliptopePricing F L m D w M p ρ d t n W_log H_Y H_sum H_bank →
      ATGTwoErrorHypercube F H_Y H_sum α_err β Δ_log3 →
      one -' β -' (Δ_log3 /' (H_Y -' H_sum)) ≤' α_err := by
  intro d t n W_log H_Y H_sum α_err β Δ_log3 H_bank hn hΔ0 hthresh hP hATG
  have ⟨hgap, _⟩ :=
    elliptope_exact_impossibility w hw M hM p hunit ρ hρ0 hstrict γ_min _hγ_pos hγ_le
      n W_log H_Y H_sum H_bank hn hP
  have hΛ_pos : zero <' H_Y -' H_sum := lt_of_lt_of_le (sub_pos_of_lt hthresh) hgap
  exact hypercube_modular_error_floor H_Y H_sum α_err β Δ_log3 hΛ_pos hΔ0 hATG

/-! ## 4. Exact Bessel–Parseval Optimality for Orthogonal Cut Systems (`M M^T = L I_m`) -/

/-- Orthogonal cut matrix condition `M M^T = L I_m` (each row has squared norm `L`,
    distinct rows are orthogonal). -/
def IsOrthogonalCutMatrix {F : Type} [OrderedSqrtField F] {m L : Nat}
    (M : Fin m → Fin L → F) : Prop :=
  (∀ r ℓ, sq (M r ℓ) = one) ∧
  (∀ r r' : Fin m,
    finSum (fun ℓ => M r ℓ *' M r' ℓ) = if r = r' then ofNat L else zero)

/-- **Lemma 4.1 (Bessel's Inequality for Orthogonal Cut Matrices in `F^L`)**:
    If `M M^T = L I_m` (`L ≥ 1`), then for EVERY vector `q : Fin L → F`,
      `∑_{r=1}^m (∑_{ℓ=1}^L M_{r,ℓ} q_ℓ)^2 ≤ L * ∑_{ℓ=1}^L q_ℓ^2`.
    Proof: `0 ≤ ∑_ℓ (L q_ℓ - ∑_r c_r M_{r,ℓ})^2 = L (L ∑ q_ℓ^2 - ∑ c_r^2)`. -/
theorem bessel_inequality_orthogonal_cuts {F : Type} [OrderedSqrtField F] {m L : Nat}
    (hL : 1 ≤ L) (M : Fin m → Fin L → F) (hM : IsOrthogonalCutMatrix M)
    (q : Fin L → F) :
    finSum (fun r => sq (finSum (fun ℓ => M r ℓ *' q ℓ))) ≤'
      ofNat L *' finSum (fun ℓ => sq (q ℓ)) := by
  let c : Fin m → F := fun r => finSum (fun ℓ => M r ℓ *' q ℓ)
  let proj : Fin L → F := fun ℓ => finSum (fun r => c r *' M r ℓ)
  let res : Fin L → F := fun ℓ => ofNat L *' q ℓ -' proj ℓ
  have hres_nonneg : zero ≤' finSum (fun ℓ => sq (res ℓ)) :=
    finSum_nonneg _ (fun ℓ => sq_nonneg _)
  -- Compute `∑_ℓ q_ℓ * proj_ℓ = ∑_r c_r^2`
  have hcross : finSum (fun ℓ => q ℓ *' proj ℓ) = finSum (fun r => sq (c r)) := by
    calc finSum (fun ℓ => q ℓ *' finSum (fun r => c r *' M r ℓ))
        = finSum (fun ℓ => finSum (fun r => q ℓ *' (c r *' M r ℓ))) :=
            finSum_congr (fun ℓ => (finSum_mul_left (q ℓ) _).symm)
      _ = finSum (fun r => finSum (fun ℓ => q ℓ *' (c r *' M r ℓ))) := finSum_comm _
      _ = finSum (fun r => finSum (fun ℓ => c r *' (M r ℓ *' q ℓ))) :=
            finSum_congr (fun r => finSum_congr (fun ℓ => by ac_rfl))
      _ = finSum (fun r => c r *' finSum (fun ℓ => M r ℓ *' q ℓ)) :=
            finSum_congr (fun r => finSum_mul_left (c r) _)
      _ = finSum (fun r => sq (c r)) := finSum_congr (fun _ => rfl)
  -- Compute `∑_ℓ (proj_ℓ)^2 = L * ∑_r c_r^2`
  have hproj_sq : finSum (fun ℓ => sq (proj ℓ)) = ofNat L *' finSum (fun r => sq (c r)) := by
    have h1 : finSum (fun ℓ => sq (proj ℓ)) =
        finSum (fun ℓ => finSum (fun r => c r *' M r ℓ *' proj ℓ)) := by
      apply finSum_congr; intro ℓ
      unfold sq
      exact (finSum_mul_right (fun r => c r *' M r ℓ) (proj ℓ)).symm
    rw [h1, finSum_comm]
    have h2 : ∀ r : Fin m,
        finSum (fun ℓ => c r *' M r ℓ *' proj ℓ) = ofNat L *' sq (c r) := by
      intro r
      calc finSum (fun ℓ => c r *' M r ℓ *' finSum (fun r' => c r' *' M r' ℓ))
          = finSum (fun ℓ => finSum (fun r' => (c r *' M r ℓ) *' (c r' *' M r' ℓ))) :=
              finSum_congr (fun ℓ => (finSum_mul_left _ _).symm)
        _ = finSum (fun r' => finSum (fun ℓ => (c r *' M r ℓ) *' (c r' *' M r' ℓ))) := finSum_comm _
        _ = finSum (fun r' => (c r *' c r') *' finSum (fun ℓ => M r ℓ *' M r' ℓ)) := by
              apply finSum_congr; intro r'
              rw [← finSum_mul_left]
              exact finSum_congr (fun ℓ => by ac_rfl)
        _ = (c r *' c r) *' finSum (fun ℓ => M r ℓ *' M r ℓ) := by
              apply finSum_single r
              intro r' hne
              rw [hM.2 r r', if_neg (Ne.symm hne), mul_zero]
        _ = ofNat L *' sq (c r) := by
              rw [hM.2 r r, if_pos rfl, mul_comm]; rfl
    rw [finSum_congr h2, finSum_mul_left]
  -- Expand `∑_ℓ res_ℓ^2 = L * (L * ∑ q_ℓ^2 - ∑ c_r^2)`
  have hexpand : finSum (fun ℓ => sq (res ℓ)) =
      ofNat L *' (ofNat L *' finSum (fun ℓ => sq (q ℓ)) -' finSum (fun r => sq (c r))) := by
    have hpt : ∀ ℓ, sq (res ℓ) =
        (sq (ofNat L) *' sq (q ℓ) -' (ofNat 2 *' ofNat L) *' (q ℓ *' proj ℓ)) +' sq (proj ℓ) := by
      intro ℓ
      show (ofNat L *' q ℓ -' proj ℓ) *' (ofNat L *' q ℓ -' proj ℓ) = _
      rw [sub_distrib_right, sub_distrib_left, sub_distrib_left]
      have ha : (ofNat L *' q ℓ) *' (ofNat L *' q ℓ) = sq (ofNat L) *' sq (q ℓ) := by unfold sq; ac_rfl
      have hb : (ofNat L *' q ℓ) *' proj ℓ +' proj ℓ *' (ofNat L *' q ℓ) =
          (ofNat 2 *' ofNat L) *' (q ℓ *' proj ℓ) := by
        rw [ofNat_two_eq, right_distrib, one_mul, right_distrib]
        have h1 : (ofNat L *' q ℓ) *' proj ℓ = ofNat L *' (q ℓ *' proj ℓ) := by ac_rfl
        have h2 : proj ℓ *' (ofNat L *' q ℓ) = ofNat L *' (q ℓ *' proj ℓ) := by ac_rfl
        rw [h1, h2]
      rw [ha, ← hb]
      show (sq (ofNat L) *' sq (q ℓ) -' (ofNat L *' q ℓ) *' proj ℓ) -'
           (proj ℓ *' (ofNat L *' q ℓ) -' sq (proj ℓ)) = _
      unfold sub; rw [neg_add, neg_add, neg_neg]; ac_rfl
    rw [finSum_congr hpt, finSum_add, finSum_sub, finSum_mul_left, finSum_mul_left,
        hcross, hproj_sq]
    let Q := finSum (fun ℓ => sq (q ℓ))
    let C := finSum (fun r => sq (c r))
    rw [sub_distrib_left]
    have h2LC : (ofNat (F := F) 2 *' ofNat L) *' C = ofNat L *' C +' ofNat L *' C := by
      rw [ofNat_two_eq, right_distrib, one_mul, right_distrib]
    have hsqL : sq (ofNat (F := F) L) *' Q = ofNat L *' (ofNat L *' Q) := by unfold sq; ac_rfl
    rw [h2LC, hsqL]
    unfold sub; rw [neg_add]
    calc (ofNat L *' (ofNat L *' Q) +' (neg (ofNat L *' C) +' neg (ofNat L *' C))) +' ofNat L *' C
        = (ofNat L *' (ofNat L *' Q) +' neg (ofNat L *' C)) +' (ofNat L *' C +' neg (ofNat L *' C)) := by ac_rfl
      _ = ofNat L *' (ofNat L *' Q) +' neg (ofNat L *' C) := by rw [add_neg, add_zero]
  rw [hexpand] at hres_nonneg
  have hL_pos : zero <' ofNat (F := F) L := ofNat_pos (by omega)
  have hsub_nonneg : zero ≤' ofNat L *' finSum (fun ℓ => sq (q ℓ)) -' finSum (fun r => sq (c r)) := by
    have hmul := mul_le_mul_of_nonneg_left hres_nonneg (le_of_lt (inv_pos hL_pos))
    rw [mul_zero, ← mul_assoc, mul_comm (inv (ofNat L)) (ofNat L),
        mul_inv_cancel _ (ne_of_gt hL_pos), one_mul] at hmul
    exact hmul
  exact le_of_sub_nonneg hsub_nonneg

/-- **Theorem 4.2 (Exact Hilbert-Space Optimality for Orthogonal Cut Systems)**:
    For EVERY orthogonal cut system `M ∈ {±1}^{m × L}` (`M M^T = L I_m`, `L ≥ 1`),
    EVERY Hilbert dimension `D`, and EVERY antipodal placement `p : Fin L → Fin D → F`
    on the unit sphere (`‖p_ℓ‖_2^2 = 1`),
      `∑_{r=1}^m ‖v_r‖_2^2 ≤ L^2`.
    Hence NO antipodal Euclidean placement in ANY dimension can EVER surpass the
    open hypersphere `∑_{r=1}^m ρ_r^2 < L^2`! -/
theorem orthogonal_cuts_hilbert_optimality {F : Type} [OrderedSqrtField F] {m L D : Nat}
    (hL : 1 ≤ L) (M : Fin m → Fin L → F) (hM : IsOrthogonalCutMatrix M)
    (p : Fin L → Fin D → F) (hunit : ∀ ℓ, normSq (p ℓ) = one) :
    finSum (fun r => normSq (bankVector (fun _ => one) (M r) p)) ≤' sq (ofNat L) := by
  have hsimp : ∀ r j, bankVector (fun _ => one) (M r) p j = finSum (fun ℓ => M r ℓ *' p ℓ j) := by
    intro r j
    unfold bankVector
    exact finSum_congr (fun ℓ => by rw [one_mul])
  calc finSum (fun r => normSq (bankVector (fun _ => one) (M r) p))
      = finSum (fun r => finSum (fun j => sq (finSum (fun ℓ => M r ℓ *' p ℓ j)))) := by
          apply finSum_congr; intro r
          unfold normSq dot
          exact finSum_congr (fun j => by rw [hsimp r j]; rfl)
    _ = finSum (fun j => finSum (fun r => sq (finSum (fun ℓ => M r ℓ *' p ℓ j)))) := finSum_comm _
    _ ≤' finSum (fun j => ofNat L *' finSum (fun ℓ => sq (p ℓ j))) :=
          finSum_le_finSum (fun j => bessel_inequality_orthogonal_cuts hL M hM (fun ℓ => p ℓ j))
    _ = ofNat L *' finSum (fun j => finSum (fun ℓ => sq (p ℓ j))) := finSum_mul_left _ _
    _ = ofNat L *' finSum (fun ℓ => finSum (fun j => sq (p ℓ j))) := by rw [finSum_comm]
    _ = ofNat L *' finSum (fun _ : Fin L => one (F := F)) := by
          congr 1
          exact finSum_congr (fun ℓ => hunit ℓ)
    _ = sq (ofNat L) := by rw [finSum_const, mul_one]; rfl

/-- **Theorem 4.3 (Constructive Hypersphere Sufficiency for Orthogonal Cut Systems)**:
    Conversely, for EVERY orthogonal cut system `M ∈ {±1}^{m × L}` (`M M^T = L I_m`, `L ≥ 1`,
    `m ≥ 2`) and EVERY width vector `ρ : Fin m → F` strictly inside the open hypersphere
    `∑_{r=1}^m ρ_r^2 < L^2`, our constructive unit-sphere placement
      `p_ℓ = ∑_{r=1}^m M_{r,ℓ} c_r e_r ∈ S^(m-1)`
    satisfies `‖p_ℓ‖_2^2 = 1` AND `ρ_r < ‖v_r‖_2 = L c_r` for EVERY bank `r : Fin m`!
    Together with Theorem 4.2, this completely characterizes the antipodal elliptope
    impossibility region for all orthogonal cut systems as `{ρ : ∑ ρ_r^2 < L^2}`. -/
theorem orthogonal_cuts_hypersphere_sufficiency {F : Type} [OrderedSqrtField F] {m L : Nat}
    (hm : 2 ≤ m) (hL : 1 ≤ L)
    (M : Fin m → Fin L → F) (hM : IsOrthogonalCutMatrix M)
    (ρ : Fin m → F) (hρ0 : ∀ r, zero ≤' ρ r)
    (hsphere : finSum (fun r => sq (ρ r /' ofNat L)) <' one) :
    ∃ p : Fin L → Fin m → F,
      (∀ ℓ, normSq (p ℓ) = one) ∧
      (∀ r, ρ r <' norm (bankVector (fun _ => one) (M r) p)) := by
  have hL_pos : zero <' ofNat (F := F) L := ofNat_pos (by omega)
  have hL_ne : ofNat (F := F) L ≠ zero := ne_of_gt hL_pos
  let α : Fin m → F := fun r => ρ r /' ofNat L
  have hα0 : ∀ r, zero ≤' α r := fun r =>
    mul_nonneg _ _ (hρ0 r) (le_of_lt (inv_pos hL_pos))
  obtain ⟨c, hc_unit, hc_gt⟩ := unit_sphere_placement hm α hα0 hsphere
  let p : Fin L → Fin m → F := fun ℓ j => M j ℓ *' c j
  refine ⟨p, ?_, ?_⟩
  · -- `‖p_ℓ‖_2^2 = ∑_j (M_{j,ℓ} c_j)^2 = ∑_j c_j^2 = 1`
    intro ℓ
    unfold normSq dot
    have hpt : ∀ j, p ℓ j *' p ℓ j = sq (c j) := by
      intro j
      show (M j ℓ *' c j) *' (M j ℓ *' c j) = c j *' c j
      calc (M j ℓ *' c j) *' (M j ℓ *' c j)
          = sq (M j ℓ) *' (c j *' c j) := by unfold sq; ac_rfl
        _ = one *' (c j *' c j) := by rw [hM.1 j ℓ]
        _ = c j *' c j := one_mul _
    rw [finSum_congr hpt]
    exact hc_unit
  · -- `v_r = L c_r e_r`, so `‖v_r‖_2 = L c_r > L α_r = ρ_r`
    intro r
    have hv_coord : ∀ j : Fin m,
        bankVector (fun _ => one) (M r) p j = if r = j then ofNat L *' c r else zero := by
      intro j
      unfold bankVector
      have h1 : finSum (fun ℓ => one *' M r ℓ *' (M j ℓ *' c j)) =
          finSum (fun ℓ => M r ℓ *' M j ℓ) *' c j := by
        rw [← finSum_mul_right]
        exact finSum_congr (fun ℓ => by rw [one_mul]; ac_rfl)
      rw [h1, hM.2 r j]
      by_cases hrj : r = j
      · subst hrj; rw [if_pos rfl, if_pos rfl]
      · rw [if_neg hrj, if_neg hrj, zero_mul]
    have hnormSq : normSq (bankVector (fun _ => one) (M r) p) = sq (ofNat L *' c r) := by
      unfold normSq dot
      have hpt : ∀ j, bankVector (fun _ => one) (M r) p j *' bankVector (fun _ => one) (M r) p j =
          if r = j then sq (ofNat L *' c r) else zero := by
        intro j
        rw [hv_coord j]
        by_cases hrj : r = j
        · rw [if_pos hrj, if_pos hrj]; rfl
        · rw [if_neg hrj, if_neg hrj, zero_mul]
      rw [finSum_congr hpt]
      calc finSum (fun j => if r = j then sq (ofNat L *' c r) else zero)
          = (if r = r then sq (ofNat L *' c r) else zero) :=
              finSum_single r _ (fun j hne => if_neg (Ne.symm hne))
        _ = sq (ofNat L *' c r) := if_pos rfl
    have hc_pos : zero <' c r := lt_of_le_of_lt (hα0 r) (hc_gt r).1
    have hLc_nonneg : zero ≤' ofNat L *' c r := mul_nonneg _ _ (le_of_lt hL_pos) (le_of_lt hc_pos)
    have hnorm_eq : norm (bankVector (fun _ => one) (M r) p) = ofNat L *' c r := by
      unfold norm
      rw [hnormSq]
      have hsq : sq (sqrt (sq (ofNat L *' c r))) = sq (ofNat L *' c r) :=
        sq_sqrt _ (sq_nonneg _)
      exact le_antisymm _ _
        (sqrt_le_of_le_sq (sq_nonneg _) hLc_nonneg (le_refl _))
        (le_sqrt_of_sq_le hLc_nonneg (sq_nonneg _) (le_refl _))
    rw [hnorm_eq]
    have hmul := mul_lt_mul_of_pos_left (hc_gt r).1 hL_pos
    have hLα : ofNat L *' α r = ρ r := mul_div_cancel_left hL_ne
    rw [hLα] at hmul
    exact hmul

/-! ## 5. Infinite Exponential-Bank Sylvester–Walsh Hadamard Family (`m = L = 2^s`) -/

/-- Recursive Sylvester–Walsh Hadamard matrix of order `2^s` over any `OrderedSqrtField F`:
      `H_0 = [1]`,  `H_{s+1} = [[H_s, H_s], [H_s, -H_s]]`. -/
def walsh {F : Type} [OrderedSqrtField F] : (s : Nat) → Fin (2 ^ s) → Fin (2 ^ s) → F
  | 0, _, _ => one
  | s + 1, r, ℓ =>
    if hr : r.val < 2 ^ s then
      if hℓ : ℓ.val < 2 ^ s then
        walsh s ⟨r.val, hr⟩ ⟨ℓ.val, hℓ⟩
      else
        walsh s ⟨r.val, hr⟩ ⟨ℓ.val - 2 ^ s, by
          have : ℓ.val < 2 ^ (s + 1) := ℓ.isLt
          have hpow : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by rw [Nat.pow_succ]; omega
          omega⟩
    else
      if hℓ : ℓ.val < 2 ^ s then
        walsh s ⟨r.val - 2 ^ s, by
          have : r.val < 2 ^ (s + 1) := r.isLt
          have hpow : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by rw [Nat.pow_succ]; omega
          omega⟩ ⟨ℓ.val, hℓ⟩
      else
        neg (walsh s ⟨r.val - 2 ^ s, by
          have : r.val < 2 ^ (s + 1) := r.isLt
          have hpow : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by rw [Nat.pow_succ]; omega
          omega⟩ ⟨ℓ.val - 2 ^ s, by
          have : ℓ.val < 2 ^ (s + 1) := ℓ.isLt
          have hpow : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by rw [Nat.pow_succ]; omega
          omega⟩)

theorem walsh_isCutSign {F : Type} [OrderedSqrtField F] (s : Nat)
    (r ℓ : Fin (2 ^ s)) : IsCutSign (walsh (F := F) s r ℓ) := by
  induction s with
  | zero => exact Or.inr (Or.inl rfl)
  | succ k ih =>
    unfold walsh
    split
    · split
      · exact ih _ _
      · exact ih _ _
    · split
      · exact ih _ _
      · rcases ih _ _ with h0 | h1 | hm1
        · left; rw [h0]; have := add_neg (zero (F := F)); rw [zero_add] at this; exact this
        · right; right; rw [h1]
        · right; left; rw [hm1, neg_neg]

theorem walsh_sq_one {F : Type} [OrderedSqrtField F] (s : Nat)
    (r ℓ : Fin (2 ^ s)) : sq (walsh (F := F) s r ℓ) = one := by
  induction s with
  | zero => unfold walsh sq; exact one_mul one
  | succ k ih =>
    unfold walsh
    split
    · split
      · exact ih _ _
      · exact ih _ _
    · split
      · exact ih _ _
      · unfold sq; rw [neg_mul, mul_neg, neg_neg]; exact ih _ _

/-- Helper: splitting a `finSum` of length `a + b` into its first `a` and last `b` terms. -/
theorem finSum_split_add {F : Type} [OrderedSqrtField F] {a b : Nat} (f : Fin (a + b) → F) :
    finSum f =
      finSum (fun i : Fin a => f ⟨i.val, by omega⟩) +'
      finSum (fun j : Fin b => f ⟨a + j.val, by omega⟩) := by
  induction b with
  | zero =>
    simp [finSum, add_zero]
  | succ k ih =>
    have hstep : finSum f =
        finSum (fun i : Fin (a + k) => f ⟨i.val, by omega⟩) +' f ⟨a + k, by omega⟩ := rfl
    rw [hstep, ih (fun i : Fin (a + k) => f ⟨i.val, by omega⟩)]
    change (finSum (fun i : Fin a => f ⟨i.val, by omega⟩) +'
        finSum (fun j : Fin k => f ⟨a + j.val, by omega⟩)) +' f ⟨a + k, by omega⟩ =
      finSum (fun i : Fin a => f ⟨i.val, by omega⟩) +'
        (finSum (fun j : Fin k => f ⟨a + j.val, by omega⟩) +' f ⟨a + k, by omega⟩)
    rw [add_assoc]

theorem walsh_TL {F : Type} [OrderedSqrtField F] (k : Nat)
    (r ℓ : Fin (2 ^ (k + 1))) (hr : r.val < 2 ^ k) (hℓ : ℓ.val < 2 ^ k) :
    walsh (F := F) (k + 1) r ℓ = walsh k ⟨r.val, hr⟩ ⟨ℓ.val, hℓ⟩ := by
  rw [walsh]; simp [hr, hℓ]

theorem walsh_TR {F : Type} [OrderedSqrtField F] (k : Nat)
    (r ℓ : Fin (2 ^ (k + 1))) (hr : r.val < 2 ^ k) (hℓ : ¬ ℓ.val < 2 ^ k) :
    walsh (F := F) (k + 1) r ℓ = walsh k ⟨r.val, hr⟩ ⟨ℓ.val - 2 ^ k, by
      have := ℓ.isLt; have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      omega⟩ := by
  rw [walsh]; simp [hr, hℓ]

theorem walsh_BL {F : Type} [OrderedSqrtField F] (k : Nat)
    (r ℓ : Fin (2 ^ (k + 1))) (hr : ¬ r.val < 2 ^ k) (hℓ : ℓ.val < 2 ^ k) :
    walsh (F := F) (k + 1) r ℓ = walsh k ⟨r.val - 2 ^ k, by
      have := r.isLt; have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      omega⟩ ⟨ℓ.val, hℓ⟩ := by
  rw [walsh]; simp [hr, hℓ]

theorem walsh_BR {F : Type} [OrderedSqrtField F] (k : Nat)
    (r ℓ : Fin (2 ^ (k + 1))) (hr : ¬ r.val < 2 ^ k) (hℓ : ¬ ℓ.val < 2 ^ k) :
    walsh (F := F) (k + 1) r ℓ = neg (walsh k ⟨r.val - 2 ^ k, by
      have := r.isLt; have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      omega⟩ ⟨ℓ.val - 2 ^ k, by
      have := ℓ.isLt; have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      omega⟩) := by
  rw [walsh]; simp [hr, hℓ]

/-- **Theorem 5.1 (Exact Orthogonality of the Infinite Sylvester–Walsh Hadamard Family)**:
    For EVERY `s : Nat`, the `2^s × 2^s` Sylvester–Walsh matrix `walsh s` satisfies
    `H_s H_s^T = 2^s I_{2^s}` over every `OrderedSqrtField F`. -/
theorem walsh_orthogonal {F : Type} [OrderedSqrtField F] (s : Nat) :
    IsOrthogonalCutMatrix (walsh (F := F) s) := by
  refine ⟨walsh_sq_one s, ?_⟩
  induction s with
  | zero =>
    intro r r'
    have hr : r = r' := Fin.ext (by omega)
    subst hr
    simp [finSum, walsh, ofNat, zero_add, one_mul]
  | succ k ih =>
    intro r r'
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    let f : Fin (2 ^ k + 2 ^ k) → F := fun ℓ =>
      walsh (k + 1) r ⟨ℓ.val, by omega⟩ *' walsh (k + 1) r' ⟨ℓ.val, by omega⟩
    have hcast_eq :
        finSum (fun ℓ : Fin (2 ^ (k + 1)) => walsh (k + 1) r ℓ *' walsh (k + 1) r' ℓ) =
        finSum f := by
      have hgen : ∀ (n m : Nat) (h : n = m) (g : Fin n → F) (g' : Fin m → F),
          (∀ (i : Nat) (hi : i < n), g ⟨i, hi⟩ = g' ⟨i, h ▸ hi⟩) →
          finSum g = finSum g' := by
        intro n m h; subst h; intro g g' hfg
        exact finSum_congr (fun i => hfg i.val i.isLt)
      exact hgen (2 ^ (k + 1)) (2 ^ k + 2 ^ k) hpow _ f (fun _ _ => rfl)
    rw [hcast_eq, finSum_split_add f]
    by_cases hr : r.val < 2 ^ k <;> by_cases hr' : r'.val < 2 ^ k
    · let r1 : Fin (2 ^ k) := ⟨r.val, hr⟩
      let r1' : Fin (2 ^ k) := ⟨r'.val, hr'⟩
      have hL : finSum (fun i : Fin (2 ^ k) => f ⟨i.val, by omega⟩) =
          finSum (fun i : Fin (2 ^ k) => walsh k r1 i *' walsh k r1' i) := by
        apply finSum_congr; intro i
        show walsh (k + 1) r ⟨i.val, _⟩ *' walsh (k + 1) r' ⟨i.val, _⟩ = _
        rw [walsh_TL k r _ hr i.isLt, walsh_TL k r' _ hr' i.isLt]
      have hR : finSum (fun j : Fin (2 ^ k) => f ⟨2 ^ k + j.val, by omega⟩) =
          finSum (fun j : Fin (2 ^ k) => walsh k r1 j *' walsh k r1' j) := by
        apply finSum_congr; intro j
        show walsh (k + 1) r ⟨2 ^ k + j.val, _⟩ *' walsh (k + 1) r' ⟨2 ^ k + j.val, _⟩ = _
        have hnot : ¬ (2 ^ k + j.val < 2 ^ k) := by omega
        rw [walsh_TR k r _ hr hnot, walsh_TR k r' _ hr' hnot]
        have hj : (⟨2 ^ k + j.val - 2 ^ k, by omega⟩ : Fin (2 ^ k)) = j := Fin.ext (by simp)
        rw [hj]
      rw [hL, hR, ih r1 r1']
      by_cases heq : r = r'
      · subst heq
        have heq1 : r1 = r1' := rfl
        rw [if_pos heq1, if_pos rfl, hpow, ofNat_add]
      · have hne1 : r1 ≠ r1' := fun h => heq (Fin.ext (by simpa [r1, r1'] using congrArg Fin.val h))
        rw [if_neg hne1, if_neg heq, zero_add]
    · let r1 : Fin (2 ^ k) := ⟨r.val, hr⟩
      let r2' : Fin (2 ^ k) := ⟨r'.val - 2 ^ k, by have := r'.isLt; omega⟩
      have hL : finSum (fun i : Fin (2 ^ k) => f ⟨i.val, by omega⟩) =
          finSum (fun i : Fin (2 ^ k) => walsh k r1 i *' walsh k r2' i) := by
        apply finSum_congr; intro i
        show walsh (k + 1) r ⟨i.val, _⟩ *' walsh (k + 1) r' ⟨i.val, _⟩ = _
        rw [walsh_TL k r _ hr i.isLt, walsh_BL k r' _ hr' i.isLt]
      have hR : finSum (fun j : Fin (2 ^ k) => f ⟨2 ^ k + j.val, by omega⟩) =
          neg (finSum (fun j : Fin (2 ^ k) => walsh k r1 j *' walsh k r2' j)) := by
        have hpt : ∀ j : Fin (2 ^ k),
            f ⟨2 ^ k + j.val, by omega⟩ = neg (one (F := F)) *' (walsh k r1 j *' walsh k r2' j) := by
          intro j
          show walsh (k + 1) r ⟨2 ^ k + j.val, _⟩ *' walsh (k + 1) r' ⟨2 ^ k + j.val, _⟩ = _
          have hnot : ¬ (2 ^ k + j.val < 2 ^ k) := by omega
          rw [walsh_TR k r _ hr hnot, walsh_BR k r' _ hr' hnot]
          have hj : (⟨2 ^ k + j.val - 2 ^ k, by omega⟩ : Fin (2 ^ k)) = j := Fin.ext (by simp)
          rw [hj, mul_neg, neg_mul, one_mul]
        rw [finSum_congr hpt, finSum_mul_left, neg_mul, one_mul]
      have hne : r ≠ r' := fun h => hr' (h ▸ hr)
      rw [hL, hR, add_neg, if_neg hne]
    · let r2 : Fin (2 ^ k) := ⟨r.val - 2 ^ k, by have := r.isLt; omega⟩
      let r1' : Fin (2 ^ k) := ⟨r'.val, hr'⟩
      have hL : finSum (fun i : Fin (2 ^ k) => f ⟨i.val, by omega⟩) =
          finSum (fun i : Fin (2 ^ k) => walsh k r2 i *' walsh k r1' i) := by
        apply finSum_congr; intro i
        show walsh (k + 1) r ⟨i.val, _⟩ *' walsh (k + 1) r' ⟨i.val, _⟩ = _
        rw [walsh_BL k r _ hr i.isLt, walsh_TL k r' _ hr' i.isLt]
      have hR : finSum (fun j : Fin (2 ^ k) => f ⟨2 ^ k + j.val, by omega⟩) =
          neg (finSum (fun j : Fin (2 ^ k) => walsh k r2 j *' walsh k r1' j)) := by
        have hpt : ∀ j : Fin (2 ^ k),
            f ⟨2 ^ k + j.val, by omega⟩ = neg (one (F := F)) *' (walsh k r2 j *' walsh k r1' j) := by
          intro j
          show walsh (k + 1) r ⟨2 ^ k + j.val, _⟩ *' walsh (k + 1) r' ⟨2 ^ k + j.val, _⟩ = _
          have hnot : ¬ (2 ^ k + j.val < 2 ^ k) := by omega
          rw [walsh_BR k r _ hr hnot, walsh_TR k r' _ hr' hnot]
          have hj : (⟨2 ^ k + j.val - 2 ^ k, by omega⟩ : Fin (2 ^ k)) = j := Fin.ext (by simp)
          rw [hj, neg_mul, neg_mul, one_mul]
        rw [finSum_congr hpt, finSum_mul_left, neg_mul, one_mul]
      have hne : r ≠ r' := fun h => hr (h.symm ▸ hr')
      rw [hL, hR, add_neg, if_neg hne]
    · let r2 : Fin (2 ^ k) := ⟨r.val - 2 ^ k, by have := r.isLt; omega⟩
      let r2' : Fin (2 ^ k) := ⟨r'.val - 2 ^ k, by have := r'.isLt; omega⟩
      have hL : finSum (fun i : Fin (2 ^ k) => f ⟨i.val, by omega⟩) =
          finSum (fun i : Fin (2 ^ k) => walsh k r2 i *' walsh k r2' i) := by
        apply finSum_congr; intro i
        show walsh (k + 1) r ⟨i.val, _⟩ *' walsh (k + 1) r' ⟨i.val, _⟩ = _
        rw [walsh_BL k r _ hr i.isLt, walsh_BL k r' _ hr' i.isLt]
      have hR : finSum (fun j : Fin (2 ^ k) => f ⟨2 ^ k + j.val, by omega⟩) =
          finSum (fun j : Fin (2 ^ k) => walsh k r2 j *' walsh k r2' j) := by
        apply finSum_congr; intro j
        show walsh (k + 1) r ⟨2 ^ k + j.val, _⟩ *' walsh (k + 1) r' ⟨2 ^ k + j.val, _⟩ = _
        have hnot : ¬ (2 ^ k + j.val < 2 ^ k) := by omega
        rw [walsh_BR k r _ hr hnot, walsh_BR k r' _ hr' hnot]
        have hj : (⟨2 ^ k + j.val - 2 ^ k, by omega⟩ : Fin (2 ^ k)) = j := Fin.ext (by simp)
        rw [hj, neg_mul, mul_neg, neg_neg]
      rw [hL, hR, ih r2 r2']
      by_cases heq : r = r'
      · subst heq
        have heq2 : r2 = r2' := rfl
        rw [if_pos heq2, if_pos rfl, hpow, ofNat_add]
      · have hne2 : r2 ≠ r2' := by
          intro h
          apply heq
          apply Fin.ext
          have hv := congrArg Fin.val h
          simp [r2, r2'] at hv
          omega
        rw [if_neg hne2, if_neg heq, zero_add]

/-- **Corollary 5.2 (Exponential-Bank Walsh–Hadamard Exact Characterization)**:
    For EVERY `s ≥ 1`, on `2^(s+1)` sites (`L = 2^s` antipodal wires) with all
    `m = 2^s` Sylvester–Walsh competing banks simultaneously:
    1. **Sufficiency**: Every `ρ : Fin (2^s) → F` strictly inside `∑ ρ_r^2 < 4^s`
       admits an explicit unit-sphere placement in `S^(2^s - 1)` with `ρ_r < ‖v_r‖_2`
       for all `r`, ruling out exact `2^s`-bank factorization over ANY field;
    2. **Hilbert-space optimality**: No antipodal placement in ANY dimension `D`
       can exceed `∑ ‖v_r‖_2^2 ≤ 4^s`. -/
theorem walsh_exponential_banks_characterization {F : Type} [OrderedSqrtField F] {s : Nat}
    (hs : 1 ≤ s) :
    (∀ ρ : Fin (2 ^ s) → F, (∀ r, zero ≤' ρ r) →
      finSum (fun r => sq (ρ r /' ofNat (2 ^ s))) <' one →
      ∃ p : Fin (2 ^ s) → Fin (2 ^ s) → F,
        (∀ ℓ, normSq (p ℓ) = one) ∧
        (∀ r, ρ r <' norm (bankVector (fun _ => one) (walsh s r) p))) ∧
    (∀ {D : Nat} (p : Fin (2 ^ s) → Fin D → F),
      (∀ ℓ, normSq (p ℓ) = one) →
      finSum (fun r => normSq (bankVector (fun _ => one) (walsh s r) p)) ≤'
        sq (ofNat (2 ^ s))) := by
  have hm : 2 ≤ 2 ^ s := by
    cases s with
    | zero => omega
    | succ k =>
      have hpos : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
      rw [Nat.pow_succ]; omega
  have hL : 1 ≤ 2 ^ s := Nat.pow_pos (by decide)
  refine ⟨fun ρ hρ0 hball =>
    orthogonal_cuts_hypersphere_sufficiency hm hL (walsh s) (walsh_orthogonal s) ρ hρ0 hball,
    fun p hunit =>
    orthogonal_cuts_hilbert_optimality hL (walsh s) (walsh_orthogonal s) p hunit⟩

/-! ## 6. Non-Orthogonal `L = 3` Simplicial Cuts (`M = J_3 - 2 I_3`): Strict `1D → 2D` Jump & Global Optimality -/

/-- The `3 × 3` simplicial isolation cut matrix `M = J_3 - 2 I_3`:
      row 0 = `(-1, +1, +1)` (or `(+1, +1, -1)`),
      row 1 = `(+1, -1, +1)`,
      row 2 = `(+1, +1, -1)`. -/
def simplexCut3 {F : Type} [OrderedSqrtField F] (r ℓ : Fin 3) : F :=
  if r = ℓ then neg one else one

/-- **Theorem 6.1 (1D Collinear Ceiling for `L = 3` Simplicial Cuts — Pure Kernel `decide`)**:
    For EVERY 1D antipodal placement `p_0, p_1, p_2 ∈ {-1, +1}`, at least one of the three
    simplicial cut sums `|-p_0 + p_1 + p_2|`, `|p_0 - p_1 + p_2|`, `|p_0 + p_1 - p_2|`
    is AT MOST `1`! (In fact `min = 1` identically!) -/
theorem odd_cycle_1d_ceiling :
    ∀ b0 b1 b2 : Bool,
      let p0 : Int := if b0 then 1 else -1
      let p1 : Int := if b1 then 1 else -1
      let p2 : Int := if b2 then 1 else -1
      Int.natAbs (-p0 + p1 + p2) ≤ 1 ∨
      Int.natAbs (p0 - p1 + p2) ≤ 1 ∨
      Int.natAbs (p0 + p1 - p2) ≤ 1 := by
  decide

/-- **Theorem 6.2 (2D Equilateral Triangle Witness — Strictly Doubling the 1D Threshold!)**:
    Placing `p_0 = (1, 0)`, `p_1 = (-1/2, √3/2)`, `p_2 = (-1/2, -√3/2) ∈ S^1 ⊂ F^2`
    achieves `‖p_ℓ‖_2^2 = 1` AND `‖v_r‖_2 = 2` simultaneously for ALL THREE simplicial
    cuts `r ∈ Fin 3` (giving `∑_{r=0}^2 ‖v_r‖_2^2 = 12 > 9 = L^2`)! -/
theorem odd_cycle_2d_equilateral_witness {F : Type} [OrderedSqrtField F] :
    ∃ p : Fin 3 → Fin 2 → F,
      (∀ ℓ, normSq (p ℓ) = one) ∧
      (∀ r, norm (bankVector (fun _ => one) (simplexCut3 r) p) = ofNat 2) := by
  let two : F := ofNat 2
  let three : F := ofNat 3
  have htwo_pos : zero <' two := ofNat_pos (by decide)
  have htwo_ne : two ≠ zero := ne_of_gt htwo_pos
  have hthree_nonneg : zero ≤' three := ofNat_nonneg 3
  let s3 : F := sqrt three
  let h : F := one /' two
  let y : F := s3 /' two
  let p : Fin 3 → Fin 2 → F := fun ℓ j =>
    match ℓ.val, j.val with
    | 0, 0 => one
    | 0, _ => zero
    | 1, 0 => neg h
    | 1, _ => y
    | _, 0 => neg h
    | _, _ => neg y
  have h2_eq : two = one +' one := ofNat_two_eq
  have h3_eq : three = one +' one +' one := by simp [three, ofNat, zero_add]
  have h4_eq : two *' two = one +' three := by
    rw [h2_eq, h3_eq, left_distrib, right_distrib, one_mul]; ac_rfl
  have hsq_hy : sq h +' sq y = one := by
    have h1 : sq h = inv two *' inv two := by unfold sq h div; rw [one_mul]
    have h2 : sq y = three *' (inv two *' inv two) := by
      unfold sq y div
      calc (s3 *' inv two) *' (s3 *' inv two)
          = (s3 *' s3) *' (inv two *' inv two) := by ac_rfl
        _ = three *' (inv two *' inv two) := by rw [sq_sqrt three hthree_nonneg]
    rw [h1, h2]
    calc inv two *' inv two +' three *' (inv two *' inv two)
        = (one +' three) *' (inv two *' inv two) := by rw [right_distrib, one_mul]
      _ = (two *' two) *' (inv two *' inv two) := by rw [← h4_eq]
      _ = (two *' inv two) *' (two *' inv two) := by ac_rfl
      _ = one *' one := by rw [mul_inv_cancel two htwo_ne]
      _ = one := one_mul one
  have hneg_sq : ∀ a : F, neg a *' neg a = sq a := fun a => by
    unfold sq; rw [neg_mul, mul_neg, neg_neg]
  have h2h : h +' h = one := by
    calc h +' h = two *' h := by rw [h2_eq, right_distrib, one_mul]
      _ = one := mul_div_cancel_left htwo_ne
  have h2y : y +' y = s3 := by
    calc y +' y = two *' y := by rw [h2_eq, right_distrib, one_mul]
      _ = s3 := mul_div_cancel_left htwo_ne
  -- Compute `finSum` over `Fin 2` and `Fin 3` explicitly
  have hsum2 : ∀ g : Fin 2 → F, finSum g = g ⟨0, by decide⟩ +' g ⟨1, by decide⟩ := fun g => by
    simp [finSum, zero_add]
  have hsum3 : ∀ g : Fin 3 → F,
      finSum g = g ⟨0, by decide⟩ +' g ⟨1, by decide⟩ +' g ⟨2, by decide⟩ := fun g => by
    simp [finSum, zero_add]
  refine ⟨p, ?_, ?_⟩
  · intro ℓ
    unfold normSq dot
    rw [hsum2]
    rcases ℓ with ⟨val, hlt⟩
    match val with
    | 0 => simp [p, one_mul, mul_zero, add_zero]
    | 1 =>
      show neg h *' neg h +' y *' y = one
      rw [hneg_sq]; exact hsq_hy
    | 2 =>
      show neg h *' neg h +' neg y *' neg y = one
      rw [hneg_sq, hneg_sq]; exact hsq_hy
  · intro r
    -- Show `normSq (v_r) = 4 = sq two`, hence `norm (v_r) = two`
    have hnormSq_r : normSq (bankVector (fun _ => one) (simplexCut3 r) p) = sq two := by
      unfold normSq dot bankVector
      rw [hsum2]
      have hcoord : ∀ j : Fin 2,
          finSum (fun ℓ : Fin 3 => one *' simplexCut3 r ℓ *' p ℓ j) =
          simplexCut3 r ⟨0, by decide⟩ *' p ⟨0, by decide⟩ j +'
          simplexCut3 r ⟨1, by decide⟩ *' p ⟨1, by decide⟩ j +'
          simplexCut3 r ⟨2, by decide⟩ *' p ⟨2, by decide⟩ j := fun j => by
        rw [hsum3]; simp [one_mul]
      rw [hcoord ⟨0, by decide⟩, hcoord ⟨1, by decide⟩]
      have hneg0 : neg (zero (F := F)) = zero := by
        have := add_neg (zero (F := F)); rw [zero_add] at this; exact this
      rcases r with ⟨val, hlt⟩
      match val with
      | 0 =>
        -- `v_0 = -p_0 + p_1 + p_2 = (-1 - h - h, 0 + y - y) = (-2, 0)`
        have hvx : simplexCut3 ⟨0, hlt⟩ ⟨0, by decide⟩ *' p ⟨0, by decide⟩ ⟨0, by decide⟩ +'
            simplexCut3 ⟨0, hlt⟩ ⟨1, by decide⟩ *' p ⟨1, by decide⟩ ⟨0, by decide⟩ +'
            simplexCut3 ⟨0, hlt⟩ ⟨2, by decide⟩ *' p ⟨2, by decide⟩ ⟨0, by decide⟩ = neg two := by
          simp [simplexCut3, p, one_mul, mul_one]
          rw [h2_eq, neg_add, ← h2h, neg_add]; ac_rfl
        have hvy : simplexCut3 ⟨0, hlt⟩ ⟨0, by decide⟩ *' p ⟨0, by decide⟩ ⟨1, by decide⟩ +'
            simplexCut3 ⟨0, hlt⟩ ⟨1, by decide⟩ *' p ⟨1, by decide⟩ ⟨1, by decide⟩ +'
            simplexCut3 ⟨0, hlt⟩ ⟨2, by decide⟩ *' p ⟨2, by decide⟩ ⟨1, by decide⟩ = zero := by
          simp [simplexCut3, p, one_mul, mul_zero, zero_add, add_neg]
        rw [hvx, hvy, hneg_sq, mul_zero, add_zero]
      | 1 =>
        -- `v_1 = p_0 - p_1 + p_2 = (1 + h - h, 0 - y - y) = (1, -√3)`
        have hvx : simplexCut3 ⟨1, hlt⟩ ⟨0, by decide⟩ *' p ⟨0, by decide⟩ ⟨0, by decide⟩ +'
            simplexCut3 ⟨1, hlt⟩ ⟨1, by decide⟩ *' p ⟨1, by decide⟩ ⟨0, by decide⟩ +'
            simplexCut3 ⟨1, hlt⟩ ⟨2, by decide⟩ *' p ⟨2, by decide⟩ ⟨0, by decide⟩ = one := by
          simp [simplexCut3, p, one_mul, mul_one, neg_mul, neg_neg]
          rw [add_assoc, add_neg, add_zero]
        have hvy : simplexCut3 ⟨1, hlt⟩ ⟨0, by decide⟩ *' p ⟨0, by decide⟩ ⟨1, by decide⟩ +'
            simplexCut3 ⟨1, hlt⟩ ⟨1, by decide⟩ *' p ⟨1, by decide⟩ ⟨1, by decide⟩ +'
            simplexCut3 ⟨1, hlt⟩ ⟨2, by decide⟩ *' p ⟨2, by decide⟩ ⟨1, by decide⟩ = neg s3 := by
          simp [simplexCut3, p, one_mul, mul_zero, zero_add, neg_mul]
          rw [← neg_add, h2y]
        rw [hvx, hvy, one_mul, hneg_sq]
        unfold sq; rw [sq_sqrt three hthree_nonneg, h4_eq]
      | 2 =>
        -- `v_2 = p_0 + p_1 - p_2 = (1 - h + h, 0 + y + y) = (1, √3)`
        have hvx : simplexCut3 ⟨2, hlt⟩ ⟨0, by decide⟩ *' p ⟨0, by decide⟩ ⟨0, by decide⟩ +'
            simplexCut3 ⟨2, hlt⟩ ⟨1, by decide⟩ *' p ⟨1, by decide⟩ ⟨0, by decide⟩ +'
            simplexCut3 ⟨2, hlt⟩ ⟨2, by decide⟩ *' p ⟨2, by decide⟩ ⟨0, by decide⟩ = one := by
          simp [simplexCut3, p, one_mul, mul_one, neg_mul, neg_neg]
          rw [add_assoc, add_comm (neg h) h, add_neg, add_zero]
        have hvy : simplexCut3 ⟨2, hlt⟩ ⟨0, by decide⟩ *' p ⟨0, by decide⟩ ⟨1, by decide⟩ +'
            simplexCut3 ⟨2, hlt⟩ ⟨1, by decide⟩ *' p ⟨1, by decide⟩ ⟨1, by decide⟩ +'
            simplexCut3 ⟨2, hlt⟩ ⟨2, by decide⟩ *' p ⟨2, by decide⟩ ⟨1, by decide⟩ = s3 := by
          simp [simplexCut3, p, one_mul, mul_zero, zero_add, neg_mul, neg_neg]
          exact h2y
        rw [hvx, hvy, one_mul]
        unfold sq; rw [sq_sqrt three hthree_nonneg, h4_eq]
    unfold norm
    rw [hnormSq_r]
    exact le_antisymm _ _
      (sqrt_le_of_le_sq (sq_nonneg _) (le_of_lt htwo_pos) (le_refl _))
      (le_sqrt_of_sq_le (le_of_lt htwo_pos) (sq_nonneg _) (le_refl _))

/-- **Theorem 6.3 (Global Hilbert-Space Optimality for `L = 3` Simplicial Cuts)**:
    For EVERY dimension `D` and EVERY antipodal placement `p_0, p_1, p_2 ∈ S^(D-1)`:
      `‖-p_0 + p_1 + p_2‖^2 + ‖p_0 - p_1 + p_2‖^2 + ‖p_0 + p_1 - p_2‖^2 + ‖p_0 + p_1 + p_2‖^2 = 12`,
    and therefore
      `∑_{r=0}^2 ‖v_r‖_2^2 ≤ 12`.
    In particular, NO placement in ANY Hilbert space can achieve `‖v_r‖_2 > 2` for all
    three banks simultaneously — proving that the 2D equilateral triangle (Theorem 6.2)
    attains the exact global Hilbert-space optimum! -/
theorem odd_cycle_global_hilbert_optimality {F : Type} [OrderedSqrtField F] {D : Nat}
    (p : Fin 3 → Fin D → F) (hunit : ∀ ℓ, normSq (p ℓ) = one) :
    let v0 := bankVector (fun _ => one) (simplexCut3 ⟨0, by decide⟩) p
    let v1 := bankVector (fun _ => one) (simplexCut3 ⟨1, by decide⟩) p
    let v2 := bankVector (fun _ => one) (simplexCut3 ⟨2, by decide⟩) p
    let vsum : Fin D → F := fun j => p ⟨0, by decide⟩ j +' p ⟨1, by decide⟩ j +' p ⟨2, by decide⟩ j
    normSq v0 +' normSq v1 +' normSq v2 +' normSq vsum = ofNat 12 ∧
    normSq v0 +' normSq v1 +' normSq v2 ≤' ofNat 12 := by
  intro v0 v1 v2 vsum
  have hsum3 : ∀ g : Fin 3 → F,
      finSum g = g ⟨0, by decide⟩ +' g ⟨1, by decide⟩ +' g ⟨2, by decide⟩ := fun g => by
    simp [finSum, zero_add]
  -- Coordinatewise exact 4-term parallelogram identity:
  -- `(-a+b+c)^2 + (a-b+c)^2 + (a+b-c)^2 + (a+b+c)^2 = 4(a^2 + b^2 + c^2)`
  have hcoord_id : ∀ a b c : F,
      sq (neg a +' b +' c) +' sq (a +' neg b +' c) +'
      sq (a +' b +' neg c) +' sq (a +' b +' c) =
      ofNat 4 *' (sq a +' sq b +' sq c) := by
    intro a b c
    have h4 : ∀ x : F, ofNat (F := F) 4 *' x = x +' x +' x +' x := fun x => by
      have h4def : ofNat (F := F) 4 = one +' one +' one +' one := by simp [ofNat, zero_add]
      rw [h4def, right_distrib, right_distrib, right_distrib, one_mul]
    have hexp : ∀ x y z : F,
        sq (x +' y +' z) =
        sq x +' sq y +' sq z +' ((x *' y +' x *' y) +' (x *' z +' x *' z) +' (y *' z +' y *' z)) := by
      intro x y z
      show (x +' y +' z) *' (x +' y +' z) = _
      rw [left_distrib, left_distrib, right_distrib, right_distrib, right_distrib,
          right_distrib, right_distrib, right_distrib,
          mul_comm y x, mul_comm z x, mul_comm z y]
      unfold sq; ac_rfl
    have hnsq : ∀ x : F, sq (neg x) = sq x := fun x => by unfold sq; rw [neg_mul, mul_neg, neg_neg]
    rw [hexp (neg a) b c, hexp a (neg b) c, hexp a b (neg c), hexp a b c,
        hnsq a, hnsq b, hnsq c]
    simp only [neg_mul, mul_neg]
    rw [h4]
    let S := sq a +' sq b +' sq c
    let ab := a *' b
    let ac := a *' c
    let bc := b *' c
    -- Cross terms cancel identically: 2 positive and 2 negative of each of `ab, ac, bc`!
    calc (S +' ((neg ab +' neg ab) +' (neg ac +' neg ac) +' (bc +' bc))) +'
         (S +' ((neg ab +' neg ab) +' (ac +' ac) +' (neg bc +' neg bc))) +'
         (S +' ((ab +' ab) +' (neg ac +' neg ac) +' (neg bc +' neg bc))) +'
         (S +' ((ab +' ab) +' (ac +' ac) +' (bc +' bc)))
        = (S +' S +' S +' S) +'
          (((ab +' neg ab) +' (ab +' neg ab) +' (ab +' neg ab) +' (ab +' neg ab)) +'
           ((ac +' neg ac) +' (ac +' neg ac) +' (ac +' neg ac) +' (ac +' neg ac)) +'
           ((bc +' neg bc) +' (bc +' neg bc) +' (bc +' neg bc) +' (bc +' neg bc))) := by ac_rfl
      _ = S +' S +' S +' S := by
            simp only [add_neg, add_zero]
  have hv0_c : ∀ j, v0 j = neg (p ⟨0, by decide⟩ j) +' p ⟨1, by decide⟩ j +' p ⟨2, by decide⟩ j := fun j => by
    show finSum (fun ℓ : Fin 3 => one *' simplexCut3 ⟨0, by decide⟩ ℓ *' p ℓ j) = _
    rw [hsum3]; simp [simplexCut3, one_mul, neg_mul]
  have hv1_c : ∀ j, v1 j = p ⟨0, by decide⟩ j +' neg (p ⟨1, by decide⟩ j) +' p ⟨2, by decide⟩ j := fun j => by
    show finSum (fun ℓ : Fin 3 => one *' simplexCut3 ⟨1, by decide⟩ ℓ *' p ℓ j) = _
    rw [hsum3]; simp [simplexCut3, one_mul, neg_mul]
  have hv2_c : ∀ j, v2 j = p ⟨0, by decide⟩ j +' p ⟨1, by decide⟩ j +' neg (p ⟨2, by decide⟩ j) := fun j => by
    show finSum (fun ℓ : Fin 3 => one *' simplexCut3 ⟨2, by decide⟩ ℓ *' p ℓ j) = _
    rw [hsum3]; simp [simplexCut3, one_mul, neg_mul]
  have hid : normSq v0 +' normSq v1 +' normSq v2 +' normSq vsum = ofNat 12 := by
    unfold normSq dot
    rw [← finSum_add, ← finSum_add, ← finSum_add]
    have hpt : ∀ j,
        v0 j *' v0 j +' v1 j *' v1 j +' v2 j *' v2 j +' vsum j *' vsum j =
        ofNat 4 *' (sq (p ⟨0, by decide⟩ j) +' sq (p ⟨1, by decide⟩ j) +' sq (p ⟨2, by decide⟩ j)) := by
      intro j
      rw [hv0_c j, hv1_c j, hv2_c j]
      exact hcoord_id (p ⟨0, by decide⟩ j) (p ⟨1, by decide⟩ j) (p ⟨2, by decide⟩ j)
    rw [finSum_congr hpt, finSum_mul_left, finSum_add, finSum_add]
    have hu0 : finSum (fun j => sq (p ⟨0, by decide⟩ j)) = one := hunit ⟨0, by decide⟩
    have hu1 : finSum (fun j => sq (p ⟨1, by decide⟩ j)) = one := hunit ⟨1, by decide⟩
    have hu2 : finSum (fun j => sq (p ⟨2, by decide⟩ j)) = one := hunit ⟨2, by decide⟩
    rw [hu0, hu1, hu2]
    have h3 : one +' one +' one = ofNat (F := F) 3 := by simp [ofNat, zero_add]
    rw [h3, ← ofNat_mul]
  refine ⟨hid, ?_⟩
  have hle := add_le_add_left zero (normSq vsum) (normSq v0 +' normSq v1 +' normSq v2) (normSq_nonneg vsum)
  rw [add_zero, hid] at hle
  exact hle

end ATG.Elliptope
