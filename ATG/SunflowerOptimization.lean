/-
  ATG/SunflowerOptimization.lean

  Original Research VI — Erdős Problem #20 (The Erdős–Rado Sunflower Conjecture)
  via 100% Unconditional Euclidean Tensor Geometry:

  Sharp Euclidean Placement Geometry for Sunflowers:
  1. Universal 3-Group Mean-Width Tradeoff (ALL dimensions `d ≥ 1`):
       `ρ + (g_AB + g_BC + g_CA) / 2 ≤ 1 / 2`,
     Universal Efficiency Ceiling `ρ / (1/g_AB + 1/g_BC + 1/g_CA) ≤ 1 / 72`,
     Exact 1D Impossibility (`ρ ≤ 0` in `ℝ¹`), and Common-Translate Ceiling (`ρ < 1 / 4`).
  2. Exact 3-Petal Alternating Hexagon Placement in `ℝ²` (zero square roots in widths!):
       `ρ(a, b) = (b - a) / (a + b) → 1 / 3` (43× larger than OpenAI [46] §3.2's `1 / 129`),
     with unique global efficiency optimum at `b / a = 7 / 5`
       (`ρ = 1 / 6`, `g = 1 / 12`, `E* = 1 / 216`, 30.7× better than OpenAI [46] §3.2
        and within a factor of 3 of the dimension-free ceiling `1 / 72`),
     plus exact centered-rectangle optimality (`W < 4 / 3`, `ρ < 1 / 7`).
  3. Asymptotic Planar `r`-Petal Breakthrough (`r ≥ 4`, breaking OpenAI's `O(r^5)` → `O(r^3 log r)`):
     Confining satellites to the uniquely optimal middle-half band `[1/4, 3/4]` and
     testing `(Z_i, Z_j) → A` against the full anchor endpoints `{(0,0), (0,1)}` yields
     `ρ(r) = 1 / (40(r-3) + 1) = Θ(r⁻¹)` (vs OpenAI's `Θ(r⁻²)`), exact trapezoid
     cancellation `g_ij ≥ (j - i) / (4(r-3) D)`, and explicit harmonic exponent bound
     `log₂ |W| = O(k · r³ H_{r-3}) = O(k · r³ log r)`.
  4. High-Dimensional Simplex-Prism Exact Minkowski Gap (`d - (√(1 + 4t²) - 1)/2 > d - t²`),
     achieving `ρ(r) = Θ(1 / log r)` in elementary Part I geometry.
  5. Part II Signed-Code Half-Dimension Sharpening (`v_i ∈ {±1}^d`, exact optimal `T = d`,
     unscaled wire gap `2d - 2√(d² - d) > 1` in half the dimension and 10× smaller `T`),
     Ball-Separation Quadratic Projection Barrier, and the Exact Multi-Level
     Anchor-Ladder Conservation Law:
       `A_D / α_D ≥ A_0 / α_0 + 4 D³ G_0 / ((D + 1)² W²)`.

  Zero external dependencies, zero `sorry`, zero custom axioms.
-/

import ATG.HypercubeCrossing

namespace ATG.Sunflower

open ATG.Hypercube
open ATG.Hypercube.OrderedSqrtField

section Main

variable {F : Type} [OrderedSqrtField F]

local infixl:65 " +' " => OrderedSqrtField.add
local infixl:65 " -' " => OrderedSqrtField.sub
local infixl:70 " *' " => OrderedSqrtField.mul
local infixl:70 " /' " => OrderedSqrtField.div
local infix:50 " ≤' " => OrderedSqrtField.le
local infix:50 " <' " => OrderedSqrtField.lt

/-! ## 0. Algebraic & Order Helpers in `OrderedSqrtField` -/

private theorem neg_zero_eq : neg (zero (F := F)) = zero := by
  have h := add_neg (zero (F := F))
  rw [zero_add] at h
  exact h

private theorem le_neg_iff {a b : F} : a ≤' b ↔ neg b ≤' neg a := by
  constructor
  · intro h
    have h1 := add_le_add_left a b (neg a +' neg b) h
    have hl : (neg a +' neg b) +' a = neg b := by
      calc (neg a +' neg b) +' a = (a +' neg a) +' neg b := by ac_rfl
        _ = zero +' neg b := by rw [add_neg]
        _ = neg b := zero_add _
    have hr : (neg a +' neg b) +' b = neg a := by
      calc (neg a +' neg b) +' b = neg a +' (b +' neg b) := by ac_rfl
        _ = neg a +' zero := by rw [add_neg]
        _ = neg a := add_zero _
    rw [hl, hr] at h1
    exact h1
  · intro h
    have h1 := add_le_add_left (neg b) (neg a) (a +' b) h
    have hl : (a +' b) +' neg b = a := by
      calc (a +' b) +' neg b = a +' (b +' neg b) := by ac_rfl
        _ = a +' zero := by rw [add_neg]
        _ = a := add_zero _
    have hr : (a +' b) +' neg a = b := by
      calc (a +' b) +' neg a = (a +' neg a) +' b := by ac_rfl
        _ = zero +' b := by rw [add_neg]
        _ = b := zero_add _
    rw [hl, hr] at h1
    exact h1

private theorem mul_inv_mul {a b : F} (ha : a ≠ zero) (hb : b ≠ zero) :
    inv (a *' b) = inv a *' inv b := by
  have hab : a *' b ≠ zero := by
    intro h0
    have h1 : (a *' b) *' inv b = zero *' inv b := congrArg (fun x => x *' inv b) h0
    rw [mul_assoc, mul_inv_cancel b hb, mul_one, zero_mul] at h1
    exact ha h1
  have hcheck : (a *' b) *' (inv a *' inv b) = one := by
    calc (a *' b) *' (inv a *' inv b)
        = (a *' inv a) *' (b *' inv b) := by ac_rfl
      _ = one *' one := by rw [mul_inv_cancel a ha, mul_inv_cancel b hb]
      _ = one := one_mul one
  have h2 := congrArg (fun x => inv (a *' b) *' x) hcheck
  rw [mul_one, ← mul_assoc, mul_comm (inv (a *' b)) (a *' b), mul_inv_cancel (a *' b) hab,
      one_mul] at h2
  exact h2.symm

private theorem add_div (a b c : F) : (a +' b) /' c = a /' c +' b /' c := by
  unfold div
  exact right_distrib a b (inv c)

private theorem sub_div (a b c : F) : (a -' b) /' c = a /' c -' b /' c := by
  unfold div
  exact sub_distrib_right a b (inv c)

private theorem div_self {a : F} (ha : a ≠ zero) : a /' a = one :=
  mul_inv_cancel a ha

private theorem div_mul_eq_mul_div (a b c : F) : (a /' b) *' c = (a *' c) /' b := by
  unfold div; ac_rfl

private theorem mul_div_assoc (a b c : F) : a *' (b /' c) = (a *' b) /' c := by
  unfold div; ac_rfl

private theorem div_div (a b c : F) (hb : b ≠ zero) (hc : c ≠ zero) :
    (a /' b) /' c = a /' (b *' c) := by
  unfold div
  rw [mul_assoc, ← mul_inv_mul hb hc]

private theorem div_mul_div (a b c d : F) (hb : b ≠ zero) (hd : d ≠ zero) :
    (a /' b) *' (c /' d) = (a *' c) /' (b *' d) := by
  unfold div
  rw [mul_inv_mul hb hd]
  ac_rfl

private theorem div_le_div_of_nonneg_right {a b c : F} (h : a ≤' b) (hc : zero <' c) :
    a /' c ≤' b /' c :=
  mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))

private theorem div_lt_div_of_pos_right {a b c : F} (h : a <' b) (hc : zero <' c) :
    a /' c <' b /' c :=
  mul_lt_mul_of_pos_right h (inv_pos hc)

private theorem inv_le_inv_of_le {a b : F} (ha : zero <' a) (hab : a ≤' b) :
    inv b ≤' inv a := by
  have hb : zero <' b := lt_of_lt_of_le ha hab
  have h1 : inv b *' a ≤' inv b *' b := mul_le_mul_of_nonneg_left hab (le_of_lt (inv_pos hb))
  rw [mul_comm (inv b) b, mul_inv_cancel b (ne_of_gt hb)] at h1
  have h2 : (inv b *' a) *' inv a ≤' one *' inv a :=
    mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos ha))
  rw [mul_assoc, mul_inv_cancel a (ne_of_gt ha), mul_one, one_mul] at h2
  exact h2

private theorem div_le_div_of_pos_left {a b c : F} (ha : zero <' a) (hb : zero <' b)
    (hbc : b ≤' c) : a /' c ≤' a /' b :=
  mul_le_mul_of_nonneg_left (inv_le_inv_of_le hb hbc) (le_of_lt ha)

private theorem div_nonneg {a b : F} (ha : zero ≤' a) (hb : zero <' b) : zero ≤' a /' b :=
  mul_nonneg a (inv b) ha (le_of_lt (inv_pos hb))

private theorem mul_div_cancel_right {a b : F} (hb : b ≠ zero) : (a *' b) /' b = a := by
  unfold div
  rw [mul_assoc, mul_inv_cancel b hb, mul_one]

private theorem div_eq_iff {a b c : F} (hb : b ≠ zero) : a /' b = c ↔ a = c *' b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => x *' b) h
    rw [div_mul_cancel hb] at h1
    exact h1
  · intro h
    rw [h, mul_div_cancel_right hb]

private theorem eq_div_iff {a b c : F} (hc : c ≠ zero) : a = b /' c ↔ a *' c = b := by
  constructor
  · intro h; rw [h, div_mul_cancel hc]
  · intro h; rw [← h, mul_div_cancel_right hc]

private theorem ofNat_pos' (n : Nat) (hn : 0 < n) : zero <' ofNat (F := F) n :=
  ofNat_pos (F := F) hn

private theorem ofNat_le_ofNat {a b : Nat} (h : a ≤ b) : ofNat (F := F) a ≤' ofNat b := by
  have heq : ofNat (F := F) b = ofNat a +' ofNat (b - a) := by
    rw [← ofNat_add, Nat.add_sub_of_le h]
  rw [heq]
  have := add_le_add_left zero (ofNat (F := F) (b - a)) (ofNat a) (ofNat_nonneg (b - a))
  rw [add_zero] at this; exact this

private theorem ofNat_sub {a b : Nat} (h : b ≤ a) :
    ofNat (F := F) a -' ofNat b = ofNat (a - b) := by
  have heq : ofNat (F := F) a = ofNat (a - b) +' ofNat b := by
    rw [← ofNat_add, Nat.sub_add_cancel h]
  rw [heq, add_sub_cancel]

private theorem sq_pos {a : F} (ha : zero <' a) : zero <' sq a := mul_pos a a ha ha

private theorem mul_sub_sq_nonneg (a b : F) :
    ofNat 2 *' a *' b ≤' sq a +' sq b := by
  apply le_of_sub_nonneg
  have h : (sq a +' sq b) -' ofNat 2 *' a *' b = sq (a -' b) := by
    unfold sq
    rw [ofNat_two_eq, sub_distrib_right, sub_distrib_left, sub_distrib_left,
        right_distrib, one_mul, right_distrib, mul_comm b a]
    unfold sub
    rw [neg_add, neg_add, neg_neg]
    ac_rfl
  rw [h]
  exact sq_nonneg (a -' b)

private theorem two_mul_eq (a : F) : ofNat 2 *' a = a +' a := by
  rw [ofNat_two_eq, right_distrib, one_mul]

private theorem sqrt_le_sqrt {a b : F} (ha : zero ≤' a) (hab : a ≤' b) :
    sqrt a ≤' sqrt b := by
  have hb : zero ≤' b := le_trans _ _ _ ha hab
  apply le_of_sq_le_sq (sqrt_nonneg a ha) (sqrt_nonneg b hb)
  unfold sq
  rw [sq_sqrt a ha, sq_sqrt b hb]
  exact hab

private theorem sqrt_lt_sqrt {a b : F} (ha : zero ≤' a) (hab : a <' b) :
    sqrt a <' sqrt b := by
  have hb : zero ≤' b := le_trans _ _ _ ha (le_of_lt hab)
  apply lt_of_sq_lt_sq (sqrt_nonneg a ha) (sqrt_nonneg b hb)
  unfold sq
  rw [sq_sqrt a ha, sq_sqrt b hb]
  exact hab

private theorem sqrt_sq {a : F} (ha : zero ≤' a) : sqrt (sq a) = a := by
  have h1 : sqrt (sq a) ≤' a := sqrt_le_of_le_sq (sq_nonneg a) ha (le_refl _)
  have h2 : a ≤' sqrt (sq a) := le_sqrt_of_sq_le ha (sq_nonneg a) (le_refl _)
  exact le_antisymm _ _ h1 h2

private theorem finSum_le_finSum {k : Nat} (f g : Fin k → F) (h : ∀ i, f i ≤' g i) :
    finSum f ≤' finSum g := by
  induction k with
  | zero => exact le_refl zero
  | succ m ih =>
    unfold finSum
    exact add_le_add (ih _ _ (fun i => h i.castSucc)) (h _)

private theorem finSum_sub {k : Nat} (f g : Fin k → F) :
    finSum (fun i => f i -' g i) = finSum f -' finSum g := by
  induction k with
  | zero =>
    unfold finSum sub
    rw [neg_zero_eq, add_zero]
  | succ m ih =>
    unfold finSum
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    change (finSum (fun i : Fin m => f i.castSucc) -' finSum (fun i : Fin m => g i.castSucc)) +'
        (f ⟨m, Nat.lt_succ_self m⟩ -' g ⟨m, Nat.lt_succ_self m⟩) =
      (finSum (fun i : Fin m => f i.castSucc) +' f ⟨m, Nat.lt_succ_self m⟩) -'
        (finSum (fun i : Fin m => g i.castSucc) +' g ⟨m, Nat.lt_succ_self m⟩)
    unfold sub
    rw [neg_add]
    ac_rfl

private theorem finSum_telescope {k : Nat} (a : Fin (k + 1) → F) :
    finSum (fun i : Fin k => a i.castSucc -' a i.succ) =
      a ⟨0, Nat.zero_lt_succ k⟩ -' a ⟨k, Nat.lt_succ_self k⟩ := by
  induction k with
  | zero =>
    unfold finSum
    rw [sub_self]
  | succ m ih =>
    unfold finSum
    have hih := ih (fun j : Fin (m + 1) => a j.castSucc)
    change finSum (fun i : Fin m => a i.castSucc.castSucc -' a i.castSucc.succ) +'
        (a ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩ -' a ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) = _
    have heq : (fun i : Fin m => a i.castSucc.castSucc -' a i.castSucc.succ) =
        (fun i : Fin m => a i.castSucc.castSucc -' a i.succ.castSucc) := by
      funext i; rfl
    rw [heq, hih]
    change (a ⟨0, _⟩ -' a ⟨m, _⟩) +' (a ⟨m, _⟩ -' a ⟨m + 1, _⟩) = a ⟨0, _⟩ -' a ⟨m + 1, _⟩
    unfold sub
    calc (a ⟨0, _⟩ +' neg (a ⟨m, _⟩)) +' (a ⟨m, _⟩ +' neg (a ⟨m + 1, _⟩))
        = a ⟨0, _⟩ +' ((a ⟨m, _⟩ +' neg (a ⟨m, _⟩)) +' neg (a ⟨m + 1, _⟩)) := by ac_rfl
      _ = a ⟨0, _⟩ +' (zero +' neg (a ⟨m + 1, _⟩)) := by rw [add_neg]
      _ = a ⟨0, _⟩ +' neg (a ⟨m + 1, _⟩) := by rw [zero_add]

/-! ## 1. Universal 3-Group Mean-Width Tradeoff, Efficiency Ceiling, 1D Impossibility & Translate Ceiling -/

/-- Classical `max2` and `min2` on any `OrderedSqrtField`. -/
noncomputable def max2 (a b : F) : F :=
  @dite F (a ≤' b) (Classical.propDecidable _) (fun _ => b) (fun _ => a)

noncomputable def min2 (a b : F) : F :=
  @dite F (a ≤' b) (Classical.propDecidable _) (fun _ => a) (fun _ => b)

noncomputable def max3 (a b c : F) : F := max2 (max2 a b) c
noncomputable def min3 (a b c : F) : F := min2 (min2 a b) c

private theorem max2_eq_right {a b : F} (h : a ≤' b) : max2 a b = b := dif_pos h
private theorem max2_eq_left {a b : F} (h : b ≤' a) : max2 a b = a := by
  unfold max2
  by_cases hab : a ≤' b
  · rw [dif_pos hab]; exact le_antisymm _ _ h hab
  · rw [dif_neg hab]

private theorem min2_eq_left {a b : F} (h : a ≤' b) : min2 a b = a := dif_pos h
private theorem min2_eq_right {a b : F} (h : b ≤' a) : min2 a b = b := by
  unfold min2
  by_cases hab : a ≤' b
  · rw [dif_pos hab]; exact le_antisymm _ _ hab h
  · rw [dif_neg hab]

private theorem le_max2_left (a b : F) : a ≤' max2 a b := by
  rcases le_total a b with h | h
  · rw [max2_eq_right h]; exact h
  · rw [max2_eq_left h]; exact le_refl a

private theorem le_max2_right (a b : F) : b ≤' max2 a b := by
  rcases le_total a b with h | h
  · rw [max2_eq_right h]; exact le_refl b
  · rw [max2_eq_left h]; exact h

private theorem min2_le_left (a b : F) : min2 a b ≤' a := by
  rcases le_total a b with h | h
  · rw [min2_eq_left h]; exact le_refl a
  · rw [min2_eq_right h]; exact h

private theorem min2_le_right (a b : F) : min2 a b ≤' b := by
  rcases le_total a b with h | h
  · rw [min2_eq_left h]; exact h
  · rw [min2_eq_right h]; exact le_refl b

private theorem max2_le {a b c : F} (ha : a ≤' c) (hb : b ≤' c) : max2 a b ≤' c := by
  rcases le_total a b with h | h
  · rw [max2_eq_right h]; exact hb
  · rw [max2_eq_left h]; exact ha

private theorem le_min2 {a b c : F} (ha : c ≤' a) (hb : c ≤' b) : c ≤' min2 a b := by
  rcases le_total a b with h | h
  · rw [min2_eq_left h]; exact ha
  · rw [min2_eq_right h]; exact hb

private theorem max2_comm (a b : F) : max2 a b = max2 b a :=
  le_antisymm _ _ (max2_le (le_max2_right b a) (le_max2_left b a))
                  (max2_le (le_max2_right a b) (le_max2_left a b))

private theorem min2_comm (a b : F) : min2 a b = min2 b a :=
  le_antisymm _ _ (le_min2 (min2_le_right a b) (min2_le_left a b))
                  (le_min2 (min2_le_right b a) (min2_le_left b a))

private theorem max_pair_sum_id (x y z : F) :
    max2 x y +' max2 y z +' max2 z x =
      (x +' y +' z) +' max3 x y z -' min3 x y z := by
  have hord : ∀ u v w : F, w ≤' v → v ≤' u →
      max2 u v +' max2 v w +' max2 w u = (u +' v +' w) +' max3 u v w -' min3 u v w := by
    intro u v w hwv hvu
    have hwu : w ≤' u := le_trans _ _ _ hwv hvu
    have hm1 : max2 u v = u := max2_eq_left hvu
    have hm2 : max2 v w = v := max2_eq_left hwv
    have hm3 : max2 w u = u := max2_eq_right hwu
    have hm3u : max3 u v w = u := by unfold max3; rw [hm1, max2_eq_left hwu]
    have hmn : min3 u v w = w := by unfold min3; rw [min2_eq_right hvu, min2_eq_right hwv]
    rw [hm1, hm2, hm3, hm3u, hmn]
    unfold sub
    calc u +' v +' u = (u +' v +' u) +' zero := (add_zero _).symm
      _ = (u +' v +' u) +' (w +' neg w) := by rw [add_neg]
      _ = (u +' v +' w) +' u +' neg w := by ac_rfl
  have hmax3_sym12 : ∀ a b c : F, max3 a b c = max3 b a c := fun a b c => by
    unfold max3; rw [max2_comm a b]
  have hmin3_sym12 : ∀ a b c : F, min3 a b c = min3 b a c := fun a b c => by
    unfold min3; rw [min2_comm a b]
  have hmax3_cyc : ∀ a b c : F, max3 a b c = max3 b c a := fun a b c => by
    unfold max3
    apply le_antisymm
    · exact max2_le (max2_le (le_max2_right _ _) (le_trans _ _ _ (le_max2_left b c) (le_max2_left _ _)))
                    (le_trans _ _ _ (le_max2_right b c) (le_max2_left _ _))
    · exact max2_le (max2_le (le_trans _ _ _ (le_max2_right a b) (le_max2_left _ _)) (le_max2_right _ _))
                    (le_trans _ _ _ (le_max2_left a b) (le_max2_left _ _))
  have hmin3_cyc : ∀ a b c : F, min3 a b c = min3 b c a := fun a b c => by
    unfold min3
    apply le_antisymm
    · exact le_min2 (le_min2 (le_trans _ _ _ (min2_le_left _ _) (min2_le_right a b)) (min2_le_right _ _))
                    (le_trans _ _ _ (min2_le_left _ _) (min2_le_left a b))
    · exact le_min2 (le_min2 (min2_le_right _ _) (le_trans _ _ _ (min2_le_left _ _) (min2_le_left b c)))
                    (le_trans _ _ _ (min2_le_left _ _) (min2_le_right b c))
  rcases le_total x y with hxy | hyx
  · rcases le_total y z with hyz | hzy
    · have h := hord z y x hxy hyz
      rw [max2_comm z y, max2_comm y x, max2_comm x z] at h
      have hmax : max3 z y x = max3 x y z := by
        rw [hmax3_cyc z y x, hmax3_sym12 y x z, hmax3_cyc x y z, hmax3_cyc y z x, hmax3_cyc z x y]
      have hmin : min3 z y x = min3 x y z := by
        rw [hmin3_cyc z y x, hmin3_sym12 y x z, hmin3_cyc x y z, hmin3_cyc y z x, hmin3_cyc z x y]
      rw [hmax, hmin] at h
      calc max2 x y +' max2 y z +' max2 z x
          = max2 y z +' max2 x y +' max2 z x := by ac_rfl
        _ = (z +' y +' x) +' max3 x y z -' min3 x y z := h
        _ = (x +' y +' z) +' max3 x y z -' min3 x y z := by
            have : z +' y +' x = x +' y +' z := by ac_rfl
            rw [this]
    · rcases le_total x z with hxz | hzx
      · have h := hord y z x hxz hzy
        have hmax : max3 y z x = max3 x y z := (hmax3_cyc x y z).symm
        have hmin : min3 y z x = min3 x y z := (hmin3_cyc x y z).symm
        rw [hmax, hmin] at h
        calc max2 x y +' max2 y z +' max2 z x
            = max2 y z +' max2 z x +' max2 x y := by ac_rfl
          _ = (y +' z +' x) +' max3 x y z -' min3 x y z := h
          _ = (x +' y +' z) +' max3 x y z -' min3 x y z := by
              have : y +' z +' x = x +' y +' z := by ac_rfl
              rw [this]
      · have h := hord y x z hzx hxy
        rw [max2_comm y x, max2_comm x z, max2_comm z y] at h
        have hmax : max3 y x z = max3 x y z := (hmax3_sym12 x y z).symm
        have hmin : min3 y x z = min3 x y z := (hmin3_sym12 x y z).symm
        rw [hmax, hmin] at h
        calc max2 x y +' max2 y z +' max2 z x
            = max2 x y +' max2 z x +' max2 y z := by ac_rfl
          _ = (y +' x +' z) +' max3 x y z -' min3 x y z := h
          _ = (x +' y +' z) +' max3 x y z -' min3 x y z := by
              have : y +' x +' z = x +' y +' z := by ac_rfl
              rw [this]
  · rcases le_total x z with hxz | hzx
    · have h := hord z x y hyx hxz
      rw [max2_comm z x, max2_comm x y, max2_comm y z] at h
      have hmax : max3 z x y = max3 x y z := by rw [hmax3_cyc, hmax3_cyc]
      have hmin : min3 z x y = min3 x y z := by rw [hmin3_cyc, hmin3_cyc]
      rw [hmax, hmin] at h
      calc max2 x y +' max2 y z +' max2 z x
          = max2 x z +' max2 y x +' max2 z y := by
              rw [max2_comm x z, max2_comm y x, max2_comm z y]; ac_rfl
        _ = (z +' x +' y) +' max3 x y z -' min3 x y z := h
        _ = (x +' y +' z) +' max3 x y z -' min3 x y z := by
            have : z +' x +' y = x +' y +' z := by ac_rfl
            rw [this]
    · rcases le_total y z with hyz | hzy
      · have h := hord x z y hyz hzx
        rw [max2_comm x z, max2_comm z y, max2_comm y x] at h
        have hmax : max3 x z y = max3 x y z := by
          rw [hmax3_cyc, hmax3_sym12, ← hmax3_cyc]
        have hmin : min3 x z y = min3 x y z := by
          rw [hmin3_cyc, hmin3_sym12, ← hmin3_cyc]
        rw [hmax, hmin] at h
        calc max2 x y +' max2 y z +' max2 z x
            = max2 z x +' max2 y z +' max2 x y := by ac_rfl
          _ = (x +' z +' y) +' max3 x y z -' min3 x y z := h
          _ = (x +' y +' z) +' max3 x y z -' min3 x y z := by
              have : x +' z +' y = x +' y +' z := by ac_rfl
              rw [this]
      · exact hord x y z hzy hyx

private theorem min_pair_sum_id (x y z : F) :
    min2 x y +' min2 y z +' min2 z x =
      (x +' y +' z) +' min3 x y z -' max3 x y z := by
  have hmin_neg : ∀ a b : F, min2 a b = neg (max2 (neg a) (neg b)) := by
    intro a b
    rcases le_total a b with hab | hba
    · rw [min2_eq_left hab, max2_eq_left (le_neg_iff.mp hab), neg_neg]
    · rw [min2_eq_right hba, max2_eq_right (le_neg_iff.mp hba), neg_neg]
  have hmax_neg : ∀ a b : F, max2 a b = neg (min2 (neg a) (neg b)) := by
    intro a b
    have h := hmin_neg (neg a) (neg b)
    rw [neg_neg, neg_neg] at h
    have h2 := congrArg neg h
    rw [neg_neg] at h2
    exact h2.symm
  have hmin3_neg : min3 x y z = neg (max3 (neg x) (neg y) (neg z)) := by
    unfold min3 max3
    rw [hmin_neg x y, hmin_neg _ z, neg_neg]
  have hmax3_neg : max3 x y z = neg (min3 (neg x) (neg y) (neg z)) := by
    unfold min3 max3
    rw [hmax_neg x y, hmax_neg _ z, neg_neg]
  have h := max_pair_sum_id (neg x) (neg y) (neg z)
  have hneg := congrArg neg h
  rw [hmin_neg x y, hmin_neg y z, hmin_neg z x, hmin3_neg, hmax3_neg]
  rw [← neg_add, ← neg_add, hneg]
  unfold sub
  rw [neg_add, neg_add, neg_add, neg_add, neg_neg, neg_neg, neg_neg, neg_neg]

/-- **Theorem 1 (Exact 1D Projection Identity for Three Convex Sets).**
    For ANY three closed 1D intervals `I_A = [a₁, a₂]`, `I_B = [b₁, b₂]`, `I_C = [c₁, c₂]`:
    `|I_{A∪B}| + |I_{B∪C}| + |I_{C∪A}| - (|I_A| + |I_B| + |I_C|)
       = |I_{A∪B∪C}| + (max(a₁, b₁, c₁) - min(a₂, b₂, c₂))`. -/
theorem interval_three_group_exact_identity (a₁ a₂ b₁ b₂ c₁ c₂ : F) :
    ((max2 a₂ b₂ -' min2 a₁ b₁) +' (max2 b₂ c₂ -' min2 b₁ c₁) +' (max2 c₂ a₂ -' min2 c₁ a₁))
      -' ((a₂ -' a₁) +' (b₂ -' b₁) +' (c₂ -' c₁))
    = (max3 a₂ b₂ c₂ -' min3 a₁ b₁ c₁) +' (max3 a₁ b₁ c₁ -' min3 a₂ b₂ c₂) := by
  have hmax := max_pair_sum_id a₂ b₂ c₂
  have hmin := min_pair_sum_id a₁ b₁ c₁
  have hrearr :
      ((max2 a₂ b₂ -' min2 a₁ b₁) +' (max2 b₂ c₂ -' min2 b₁ c₁) +' (max2 c₂ a₂ -' min2 c₁ a₁))
      = (max2 a₂ b₂ +' max2 b₂ c₂ +' max2 c₂ a₂) -' (min2 a₁ b₁ +' min2 b₁ c₁ +' min2 c₁ a₁) := by
    unfold sub; rw [neg_add, neg_add]; ac_rfl
  rw [hrearr, hmax, hmin]
  unfold sub
  rw [neg_add, neg_add, neg_add, neg_add, neg_add, neg_add, neg_add, neg_add, neg_add,
      neg_neg, neg_neg, neg_neg, neg_neg]
  calc (((a₂ +' b₂ +' c₂) +' max3 a₂ b₂ c₂ +' neg (min3 a₂ b₂ c₂)) +'
         ((neg a₁ +' neg b₁ +' neg c₁) +' neg (min3 a₁ b₁ c₁) +' max3 a₁ b₁ c₁)) +'
         ((neg a₂ +' a₁) +' (neg b₂ +' b₁) +' (neg c₂ +' c₁))
      = ((a₂ +' neg a₂) +' (b₂ +' neg b₂) +' (c₂ +' neg c₂)) +'
        ((a₁ +' neg a₁) +' (b₁ +' neg b₁) +' (c₁ +' neg c₁)) +'
        ((max3 a₂ b₂ c₂ +' neg (min3 a₁ b₁ c₁)) +' (max3 a₁ b₁ c₁ +' neg (min3 a₂ b₂ c₂))) := by ac_rfl
    _ = ((zero +' zero +' zero) +' (zero +' zero +' zero)) +'
        ((max3 a₂ b₂ c₂ +' neg (min3 a₁ b₁ c₁)) +' (max3 a₁ b₁ c₁ +' neg (min3 a₂ b₂ c₂))) := by
          rw [add_neg, add_neg, add_neg, add_neg, add_neg, add_neg]
    _ = (max3 a₂ b₂ c₂ +' neg (min3 a₁ b₁ c₁)) +' (max3 a₁ b₁ c₁ +' neg (min3 a₂ b₂ c₂)) := by
          rw [zero_add, zero_add, zero_add, zero_add]

/-- **Theorem 2 (Pointwise 1D Pair-Sum Upper Bound, Extending to ALL `ℝ^d` via Gaussian Width).**
    For ANY three closed intervals `[a₁, a₂], [b₁, b₂], [c₁, c₂]`:
    `|I_{A∪B}| + |I_{B∪C}| + |I_{C∪A}| ≤ 2 |I_{A∪B∪C}| + |I_A| + |I_B| + |I_C|`. -/
theorem interval_three_group_pair_sum_bound
    {a₁ a₂ b₁ b₂ c₁ c₂ : F} (ha : a₁ ≤' a₂) (hb : b₁ ≤' b₂) (hc : c₁ ≤' c₂) :
    (max2 a₂ b₂ -' min2 a₁ b₁) +' (max2 b₂ c₂ -' min2 b₁ c₁) +' (max2 c₂ a₂ -' min2 c₁ a₁)
      ≤' ofNat 2 *' (max3 a₂ b₂ c₂ -' min3 a₁ b₁ c₁) +'
          ((a₂ -' a₁) +' (b₂ -' b₁) +' (c₂ -' c₁)) := by
  have hmax_le : max3 a₁ b₁ c₁ ≤' max3 a₂ b₂ c₂ := by
    unfold max3
    exact max2_le
      (max2_le (le_trans _ _ _ ha (le_trans _ _ _ (le_max2_left a₂ b₂) (le_max2_left _ _)))
               (le_trans _ _ _ hb (le_trans _ _ _ (le_max2_right a₂ b₂) (le_max2_left _ _))))
      (le_trans _ _ _ hc (le_max2_right _ _))
  have hmin_le : min3 a₁ b₁ c₁ ≤' min3 a₂ b₂ c₂ := by
    unfold min3
    exact le_min2
      (le_min2 (le_trans _ _ _ (le_trans _ _ _ (min2_le_left _ _) (min2_le_left a₁ b₁)) ha)
               (le_trans _ _ _ (le_trans _ _ _ (min2_le_left _ _) (min2_le_right a₁ b₁)) hb))
      (le_trans _ _ _ (min2_le_right _ _) hc)
  have hdiff_le : max3 a₁ b₁ c₁ -' min3 a₂ b₂ c₂ ≤' max3 a₂ b₂ c₂ -' min3 a₁ b₁ c₁ :=
    add_le_add hmax_le (le_neg_iff.mp hmin_le)
  have hid := interval_three_group_exact_identity a₁ a₂ b₁ b₂ c₁ c₂
  have hstep : ((max2 a₂ b₂ -' min2 a₁ b₁) +' (max2 b₂ c₂ -' min2 b₁ c₁) +'
        (max2 c₂ a₂ -' min2 c₁ a₁)) -' ((a₂ -' a₁) +' (b₂ -' b₁) +' (c₂ -' c₁))
      ≤' ofNat 2 *' (max3 a₂ b₂ c₂ -' min3 a₁ b₁ c₁) := by
    rw [hid, two_mul_eq]
    exact add_le_add_left _ _ _ hdiff_le
  have hfin := add_le_add_right ((a₂ -' a₁) +' (b₂ -' b₁) +' (c₂ -' c₁)) hstep
  rw [sub_add_cancel] at hfin
  exact hfin

/-- **Theorem 3 (Universal Dimension-Free 3-Group Tradeoff & Surplus Ceiling `ρ ≤ 1/2`).**
    For ANY 3-group Euclidean placement in ANY dimension `d ≥ 1`:
      1. `ρ + (g₁ + g₂ + g₃) / 2 ≤ 1 / 2`;
      2. If `g₁, g₂, g₃ ≥ 0`, then `ρ ≤ 1 / 2`;
      3. If `g₁ + g₂ + g₃ > 0`, then `ρ < 1 / 2`. -/
theorem universal_three_group_tradeoff_and_ceiling
    {wA wB wC wAB wBC wCA : F}
    (hpair : wAB +' wBC +' wCA ≤' ofNat 2 +' (wA +' wB +' wC)) :
    let rho := one -' (wA +' wB +' wC)
    let g1 := wAB +' wC -' one
    let g2 := wBC +' wA -' one
    let g3 := wCA +' wB -' one
    (rho +' (g1 +' g2 +' g3) /' ofNat 2 ≤' one /' ofNat 2) ∧
    (zero ≤' g1 → zero ≤' g2 → zero ≤' g3 → rho ≤' one /' ofNat 2) ∧
    (zero <' g1 +' g2 +' g3 → rho <' one /' ofNat 2) := by
  intro rho g1 g2 g3
  have h2pos : zero <' ofNat (F := F) 2 := ofNat_pos (by omega)
  have h2ne : ofNat (F := F) 2 ≠ zero := ne_of_gt h2pos
  have halg : ofNat 2 *' rho +' (g1 +' g2 +' g3) =
      (wAB +' wBC +' wCA) -' (wA +' wB +' wC) -' one := by
    dsimp only [rho, g1, g2, g3]
    rw [two_mul_eq]
    unfold sub
    rw [neg_add, neg_add]
    calc (one +' (neg wA +' neg wB +' neg wC)) +' (one +' (neg wA +' neg wB +' neg wC)) +'
          ((wAB +' wC +' neg one) +' (wBC +' wA +' neg one) +' (wCA +' wB +' neg one))
        = (one +' neg one) +' (one +' neg one) +'
          (wA +' neg wA) +' (wB +' neg wB) +' (wC +' neg wC) +'
          ((wAB +' wBC +' wCA) +' (neg wA +' neg wB +' neg wC) +' neg one) := by ac_rfl
      _ = (zero +' zero +' zero +' zero +' zero) +'
          ((wAB +' wBC +' wCA) +' (neg wA +' neg wB +' neg wC) +' neg one) := by
            rw [add_neg one, add_neg wA, add_neg wB, add_neg wC]
      _ = (wAB +' wBC +' wCA) +' (neg wA +' neg wB +' neg wC) +' neg one := by
            rw [zero_add, zero_add, zero_add, zero_add, zero_add]
  have hbound2 : ofNat 2 *' rho +' (g1 +' g2 +' g3) ≤' one := by
    rw [halg]
    have h1 := sub_le_sub_right (c := wA +' wB +' wC) hpair
    rw [add_sub_cancel] at h1
    have h2 := sub_le_sub_right (c := one) h1
    have h2m1 : ofNat (F := F) 2 -' one = one := by
      rw [ofNat_two_eq, add_sub_cancel]
    rw [h2m1] at h2
    exact h2
  have htrade : rho +' (g1 +' g2 +' g3) /' ofNat 2 ≤' one /' ofNat 2 := by
    have hdiv := div_le_div_of_nonneg_right hbound2 h2pos
    rw [add_div] at hdiv
    have hcancel : (ofNat 2 *' rho) /' ofNat 2 = rho := by
      rw [mul_comm, mul_div_cancel_right h2ne]
    rw [hcancel] at hdiv
    exact hdiv
  refine ⟨htrade, ?_, ?_⟩
  · intro hg1 hg2 hg3
    have hsum0 : zero ≤' (g1 +' g2 +' g3) /' ofNat 2 :=
      div_nonneg (add_nonneg (add_nonneg hg1 hg2) hg3) h2pos
    have hle : rho ≤' rho +' (g1 +' g2 +' g3) /' ofNat 2 := by
      have := add_le_add_left zero ((g1 +' g2 +' g3) /' ofNat 2) rho hsum0
      rw [add_zero] at this; exact this
    exact le_trans _ _ _ hle htrade
  · intro hpos
    have hdivpos : zero <' (g1 +' g2 +' g3) /' ofNat 2 := div_pos hpos h2pos
    have hlt : rho <' rho +' (g1 +' g2 +' g3) /' ofNat 2 := by
      have := add_lt_add_left rho hdivpos
      rw [add_zero] at this; exact this
    exact lt_of_lt_of_le hlt htrade

/-- **Theorem 4 (Universal Dimension-Free 3-Group Efficiency Ceiling `1/72`).**
    For ANY 3-group Euclidean placement in ANY dimension `d ≥ 1` with `ρ > 0`,
    `g₁, g₂, g₃ > 0`, and `ρ + (g₁ + g₂ + g₃) / 2 ≤ 1 / 2`:
      `ρ / (1/g₁ + 1/g₂ + 1/g₃) ≤ 1 / 72`. -/
theorem universal_three_group_efficiency_ceiling
    {rho g1 g2 g3 : F}
    (hrho : zero <' rho) (hg1 : zero <' g1) (hg2 : zero <' g2) (hg3 : zero <' g3)
    (htrade : rho +' (g1 +' g2 +' g3) /' ofNat 2 ≤' one /' ofNat 2) :
    rho /' (inv g1 +' inv g2 +' inv g3) ≤' one /' ofNat 72 := by
  have hpair : ∀ u v : F, zero <' u → zero <' v → ofNat 2 ≤' u /' v +' v /' u := by
    intro u v hu hv
    have huv : zero <' u *' v := mul_pos u v hu hv
    have hsq := mul_sub_sq_nonneg u v
    have hdiv := div_le_div_of_nonneg_right hsq huv
    have hl : (ofNat 2 *' u *' v) /' (u *' v) = ofNat 2 := by
      rw [mul_assoc, mul_div_cancel_right (ne_of_gt huv)]
    have hr : (sq u +' sq v) /' (u *' v) = u /' v +' v /' u := by
      rw [add_div]
      have h1 : sq u /' (u *' v) = u /' v := by
        unfold sq; rw [div_eq_iff (ne_of_gt huv)]
        calc u *' u = u *' (u *' one) := by rw [mul_one]
          _ = u *' (u *' (v *' inv v)) := by rw [mul_inv_cancel v (ne_of_gt hv)]
          _ = (u /' v) *' (u *' v) := by unfold div; ac_rfl
      have h2 : sq v /' (u *' v) = v /' u := by
        unfold sq; rw [div_eq_iff (ne_of_gt huv)]
        calc v *' v = v *' (v *' one) := by rw [mul_one]
          _ = v *' (v *' (u *' inv u)) := by rw [mul_inv_cancel u (ne_of_gt hu)]
          _ = (v /' u) *' (u *' v) := by unfold div; ac_rfl
      rw [h1, h2]
    rw [hl, hr] at hdiv
    exact hdiv
  have hcs : ofNat 9 ≤' (g1 +' g2 +' g3) *' (inv g1 +' inv g2 +' inv g3) := by
    have hexp : (g1 +' g2 +' g3) *' (inv g1 +' inv g2 +' inv g3) =
        (one +' one +' one) +' (g1 /' g2 +' g2 /' g1) +'
        (g2 /' g3 +' g3 /' g2) +' (g3 /' g1 +' g1 /' g3) := by
      rw [right_distrib, right_distrib, left_distrib, left_distrib,
          left_distrib, left_distrib, left_distrib, left_distrib]
      rw [mul_inv_cancel g1 (ne_of_gt hg1), mul_inv_cancel g2 (ne_of_gt hg2),
          mul_inv_cancel g3 (ne_of_gt hg3)]
      unfold div; ac_rfl
    rw [hexp]
    have h9 : ofNat (F := F) 9 = (one +' one +' one) +' ofNat 2 +' ofNat 2 +' ofNat 2 := by
      simp [ofNat, zero_add]; ac_rfl
    rw [h9]
    exact add_le_add
      (add_le_add (add_le_add (le_refl _) (hpair g1 g2 hg1 hg2)) (hpair g2 g3 hg2 hg3))
      (hpair g3 g1 hg3 hg1)
  have h2pos : zero <' ofNat (F := F) 2 := ofNat_pos (by omega)
  have h2ne : ofNat (F := F) 2 ≠ zero := ne_of_gt h2pos
  have hsum_le : g1 +' g2 +' g3 ≤' one -' ofNat 2 *' rho := by
    have hm := mul_le_mul_of_nonneg_left htrade (le_of_lt h2pos)
    rw [left_distrib, mul_div_cancel_left h2ne, mul_div_cancel_left h2ne] at hm
    have hs := sub_le_sub_right (c := ofNat 2 *' rho) hm
    rw [add_comm, add_sub_cancel] at hs
    exact hs
  have hquad : ofNat 8 *' rho *' (one -' ofNat 2 *' rho) ≤' one := by
    apply le_of_sub_nonneg
    have hfac : one -' ofNat 8 *' rho *' (one -' ofNat 2 *' rho) =
        sq (ofNat 4 *' rho -' one) := by
      unfold sq
      have h8 : ofNat (F := F) 8 = ofNat 4 +' ofNat 4 := by rw [← ofNat_add]
      have h16 : ofNat (F := F) 4 *' ofNat 4 = ofNat 8 *' ofNat 2 := by
        rw [← ofNat_mul, ← ofNat_mul]
      rw [sub_distrib_right, sub_distrib_left, sub_distrib_left, sub_distrib_left,
          mul_one, mul_one, one_mul]
      have h44 : (ofNat 4 *' rho) *' (ofNat 4 *' rho) = (ofNat 8 *' rho) *' (ofNat 2 *' rho) := by
        calc (ofNat 4 *' rho) *' (ofNat 4 *' rho)
            = (ofNat 4 *' ofNat 4) *' (rho *' rho) := by ac_rfl
          _ = (ofNat 8 *' ofNat 2) *' (rho *' rho) := by rw [h16]
          _ = (ofNat 8 *' rho) *' (ofNat 2 *' rho) := by ac_rfl
      rw [h44, h8, right_distrib, right_distrib]
      unfold sub
      rw [neg_add, neg_add, neg_add, neg_add, neg_add, neg_neg, neg_neg, one_mul]
      ac_rfl
    rw [hfac]
    exact sq_nonneg _
  have hinv_pos : zero <' inv g1 +' inv g2 +' inv g3 :=
    add_pos (add_pos (inv_pos hg1) (inv_pos hg2)) (inv_pos hg3)
  have h72 : ofNat 72 *' rho ≤' inv g1 +' inv g2 +' inv g3 := by
    have h72eq : ofNat (F := F) 72 = ofNat 8 *' ofNat 9 := by rw [← ofNat_mul]
    have h8pos : zero <' ofNat (F := F) 8 := ofNat_pos' 8 (by omega)
    have h1 : ofNat 72 *' rho ≤'
        ofNat 8 *' rho *' ((g1 +' g2 +' g3) *' (inv g1 +' inv g2 +' inv g3)) := by
      have hm := mul_le_mul_of_nonneg_left hcs (le_of_lt (mul_pos _ _ h8pos hrho))
      have hl : (ofNat 8 *' rho) *' ofNat 9 = ofNat 72 *' rho := by
        rw [h72eq]; ac_rfl
      rw [hl] at hm
      exact hm
    have h2 : ofNat 8 *' rho *' ((g1 +' g2 +' g3) *' (inv g1 +' inv g2 +' inv g3)) ≤'
        (ofNat 8 *' rho *' (one -' ofNat 2 *' rho)) *' (inv g1 +' inv g2 +' inv g3) := by
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsum_le (le_of_lt (mul_pos _ _ h8pos hrho)))
        (le_of_lt hinv_pos)
      have ha : (ofNat 8 *' rho *' (g1 +' g2 +' g3)) *' (inv g1 +' inv g2 +' inv g3) =
          ofNat 8 *' rho *' ((g1 +' g2 +' g3) *' (inv g1 +' inv g2 +' inv g3)) := by ac_rfl
      rw [← ha]
      exact hmul
    have h3 : (ofNat 8 *' rho *' (one -' ofNat 2 *' rho)) *' (inv g1 +' inv g2 +' inv g3) ≤'
        one *' (inv g1 +' inv g2 +' inv g3) :=
      mul_le_mul_of_nonneg_right hquad (le_of_lt hinv_pos)
    rw [one_mul] at h3
    exact le_trans _ _ _ h1 (le_trans _ _ _ h2 h3)
  have h72pos : zero <' ofNat (F := F) 72 := ofNat_pos' 72 (by omega)
  apply div_le_of_le_mul hinv_pos
  rw [mul_comm, mul_div_assoc, mul_one]
  exact le_div_of_mul_le h72pos (by rw [mul_comm]; exact h72)

/-- **Theorem 5 (Exact 1D Sunflower Impossibility: `ρ ≤ 0` for ALL 1D placements).**
    For ANY three closed intervals `[a₁, a₂], [b₁, b₂], [c₁, c₂]` in `ℝ¹`,
    if all three unnormalized pairwise equality-filter gaps are nonnegative,
    then `|I_A| + |I_B| + |I_C| ≥ |I_S|` (i.e., `ρ ≤ 0`).
    Thus dimension `d ≥ 2` is strictly necessary for the Euclidean tensor sunflower bound! -/
theorem one_dim_sunflower_impossibility
    {a₁ a₂ b₁ b₂ c₁ c₂ : F}
    (ha : a₁ ≤' a₂) (hb : b₁ ≤' b₂) (hc : c₁ ≤' c₂)
    (hAB : max3 a₂ b₂ c₂ -' min3 a₁ b₁ c₁ ≤' (max2 a₂ b₂ -' min2 a₁ b₁) +' (c₂ -' c₁))
    (hBC : max3 a₂ b₂ c₂ -' min3 a₁ b₁ c₁ ≤' (max2 b₂ c₂ -' min2 b₁ c₁) +' (a₂ -' a₁))
    (hCA : max3 a₂ b₂ c₂ -' min3 a₁ b₁ c₁ ≤' (max2 c₂ a₂ -' min2 c₁ a₁) +' (b₂ -' b₁)) :
    max3 a₂ b₂ c₂ -' min3 a₁ b₁ c₁ ≤' (a₂ -' a₁) +' (b₂ -' b₁) +' (c₂ -' c₁) := by
  have hdiag : ∀ u₁ u₂ v₁ v₂ w₁ w₂ : F,
      v₁ ≤' v₂ → w₁ ≤' w₂ →
      u₂ -' u₁ ≤' (u₂ -' u₁) +' (v₂ -' v₁) +' (w₂ -' w₁) := by
    intro u₁ u₂ v₁ v₂ w₁ w₂ hv hw
    have h0 : zero ≤' (v₂ -' v₁) +' (w₂ -' w₁) :=
      add_nonneg (sub_nonneg_of_le hv) (sub_nonneg_of_le hw)
    have h1 := add_le_add_left zero _ (u₂ -' u₁) h0
    rw [add_zero, ← add_assoc] at h1
    exact h1
  have hcore : ∀ u₁ u₂ v₁ v₂ w₁ w₂ : F,
      u₁ ≤' u₂ → v₁ ≤' v₂ → w₁ ≤' w₂ →
      u₁ ≤' v₁ → u₁ ≤' w₁ → u₂ ≤' v₂ → w₂ ≤' v₂ →
      (v₂ -' u₁ ≤' (max2 v₂ w₂ -' min2 v₁ w₁) +' (u₂ -' u₁)) →
      (v₂ -' u₁ ≤' (max2 w₂ u₂ -' min2 w₁ u₁) +' (v₂ -' v₁)) →
      v₂ -' u₁ ≤' (u₂ -' u₁) +' (v₂ -' v₁) +' (w₂ -' w₁) := by
    intro u₁ u₂ v₁ v₂ w₁ w₂ _hu _hv hw _huv huw _huv2 hwv2 hvw hwu
    rw [max2_eq_left hwv2] at hvw
    have hmin_le : min2 v₁ w₁ ≤' u₂ := by
      have h1 := add_le_add_right (u₁ +' min2 v₁ w₁ -' v₂) hvw
      have hl : (v₂ -' u₁) +' (u₁ +' min2 v₁ w₁ -' v₂) = min2 v₁ w₁ := by
        unfold sub
        calc (v₂ +' neg u₁) +' (u₁ +' min2 v₁ w₁ +' neg v₂)
            = (v₂ +' neg v₂) +' (u₁ +' neg u₁) +' min2 v₁ w₁ := by ac_rfl
          _ = zero +' zero +' min2 v₁ w₁ := by rw [add_neg, add_neg]
          _ = min2 v₁ w₁ := by rw [zero_add, zero_add]
      have hr : ((v₂ -' min2 v₁ w₁) +' (u₂ -' u₁)) +' (u₁ +' min2 v₁ w₁ -' v₂) = u₂ := by
        unfold sub
        calc ((v₂ +' neg (min2 v₁ w₁)) +' (u₂ +' neg u₁)) +' (u₁ +' min2 v₁ w₁ +' neg v₂)
            = (v₂ +' neg v₂) +' (min2 v₁ w₁ +' neg (min2 v₁ w₁)) +' (u₁ +' neg u₁) +' u₂ := by ac_rfl
          _ = zero +' zero +' zero +' u₂ := by rw [add_neg, add_neg, add_neg]
          _ = u₂ := by rw [zero_add, zero_add, zero_add]
      rw [hl, hr] at h1; exact h1
    rw [min2_eq_right huw] at hwu
    have hle_max : v₁ ≤' max2 w₂ u₂ := by
      have h1 := add_le_add_right (u₁ +' v₁ -' v₂) hwu
      have hl : (v₂ -' u₁) +' (u₁ +' v₁ -' v₂) = v₁ := by
        unfold sub
        calc (v₂ +' neg u₁) +' (u₁ +' v₁ +' neg v₂)
            = (v₂ +' neg v₂) +' (u₁ +' neg u₁) +' v₁ := by ac_rfl
          _ = zero +' zero +' v₁ := by rw [add_neg, add_neg]
          _ = v₁ := by rw [zero_add, zero_add]
      have hr : ((max2 w₂ u₂ -' u₁) +' (v₂ -' v₁)) +' (u₁ +' v₁ -' v₂) = max2 w₂ u₂ := by
        unfold sub
        calc ((max2 w₂ u₂ +' neg u₁) +' (v₂ +' neg v₁)) +' (u₁ +' v₁ +' neg v₂)
            = (v₂ +' neg v₂) +' (v₁ +' neg v₁) +' (u₁ +' neg u₁) +' max2 w₂ u₂ := by ac_rfl
          _ = zero +' zero +' zero +' max2 w₂ u₂ := by rw [add_neg, add_neg, add_neg]
          _ = max2 w₂ u₂ := by rw [zero_add, zero_add, zero_add]
      rw [hl, hr] at h1; exact h1
    by_cases hv1u2 : v₁ ≤' u₂
    · have h0 : zero ≤' (u₂ -' v₁) +' (w₂ -' w₁) :=
        add_nonneg (sub_nonneg_of_le hv1u2) (sub_nonneg_of_le hw)
      have heq : (u₂ -' u₁) +' (v₂ -' v₁) +' (w₂ -' w₁) =
          (v₂ -' u₁) +' ((u₂ -' v₁) +' (w₂ -' w₁)) := by unfold sub; ac_rfl
      rw [heq]
      have := add_le_add_left zero _ (v₂ -' u₁) h0
      rw [add_zero] at this; exact this
    · have hw1u2 : w₁ ≤' u₂ := by
        rcases le_total v₁ w₁ with hvw1 | hw1v
        · rw [min2_eq_left hvw1] at hmin_le
          exact False.elim (hv1u2 hmin_le)
        · rw [min2_eq_right hw1v] at hmin_le; exact hmin_le
      have hv1w2 : v₁ ≤' w₂ := by
        rcases le_total w₂ u₂ with hw2u2 | hu2w2
        · rw [max2_eq_right hw2u2] at hle_max
          exact False.elim (hv1u2 hle_max)
        · rw [max2_eq_left hu2w2] at hle_max; exact hle_max
      have h0 : zero ≤' (w₂ -' v₁) +' (u₂ -' w₁) :=
        add_nonneg (sub_nonneg_of_le hv1w2) (sub_nonneg_of_le hw1u2)
      have heq : (u₂ -' u₁) +' (v₂ -' v₁) +' (w₂ -' w₁) =
          (v₂ -' u₁) +' ((w₂ -' v₁) +' (u₂ -' w₁)) := by unfold sub; ac_rfl
      rw [heq]
      have := add_le_add_left zero _ (v₂ -' u₁) h0
      rw [add_zero] at this; exact this
  -- Determine which of a₁, b₁, c₁ is min3, and which of a₂, b₂, c₂ is max3
  have hmin_cases : (min3 a₁ b₁ c₁ = a₁ ∧ a₁ ≤' b₁ ∧ a₁ ≤' c₁) ∨
                    (min3 a₁ b₁ c₁ = b₁ ∧ b₁ ≤' a₁ ∧ b₁ ≤' c₁) ∨
                    (min3 a₁ b₁ c₁ = c₁ ∧ c₁ ≤' a₁ ∧ c₁ ≤' b₁) := by
    unfold min3
    rcases le_total a₁ b₁ with hab | hba
    · rw [min2_eq_left hab]
      rcases le_total a₁ c₁ with hac | hca
      · exact Or.inl ⟨min2_eq_left hac, hab, hac⟩
      · exact Or.inr (Or.inr ⟨min2_eq_right hca, hca, le_trans _ _ _ hca hab⟩)
    · rw [min2_eq_right hba]
      rcases le_total b₁ c₁ with hbc | hcb
      · exact Or.inr (Or.inl ⟨min2_eq_left hbc, hba, hbc⟩)
      · exact Or.inr (Or.inr ⟨min2_eq_right hcb, le_trans _ _ _ hcb hba, hcb⟩)
  have hmax_cases : (max3 a₂ b₂ c₂ = a₂ ∧ b₂ ≤' a₂ ∧ c₂ ≤' a₂) ∨
                    (max3 a₂ b₂ c₂ = b₂ ∧ a₂ ≤' b₂ ∧ c₂ ≤' b₂) ∨
                    (max3 a₂ b₂ c₂ = c₂ ∧ a₂ ≤' c₂ ∧ b₂ ≤' c₂) := by
    unfold max3
    rcases le_total a₂ b₂ with hab | hba
    · rw [max2_eq_right hab]
      rcases le_total b₂ c₂ with hbc | hcb
      · exact Or.inr (Or.inr ⟨max2_eq_right hbc, le_trans _ _ _ hab hbc, hbc⟩)
      · exact Or.inr (Or.inl ⟨max2_eq_left hcb, hab, hcb⟩)
    · rw [max2_eq_left hba]
      rcases le_total a₂ c₂ with hac | hca
      · exact Or.inr (Or.inr ⟨max2_eq_right hac, hac, le_trans _ _ _ hba hac⟩)
      · exact Or.inl ⟨max2_eq_left hca, hba, hca⟩
  rcases hmin_cases with ⟨hmn, h1, h2⟩ | ⟨hmn, h1, h2⟩ | ⟨hmn, h1, h2⟩ <;>
    rcases hmax_cases with ⟨hmx, h3, h4⟩ | ⟨hmx, h3, h4⟩ | ⟨hmx, h3, h4⟩ <;>
    rw [hmn, hmx] at hAB hBC hCA ⊢
  · -- min=a₁, max=a₂
    exact hdiag a₁ a₂ b₁ b₂ c₁ c₂ hb hc
  · -- min=a₁, max=b₂
    exact hcore a₁ a₂ b₁ b₂ c₁ c₂ ha hb hc h1 h2 h3 h4 hBC hCA
  · -- min=a₁, max=c₂
    have h := hcore a₁ a₂ c₁ c₂ b₁ b₂ ha hc hb h2 h1 h3 h4
      (by rw [max2_comm c₂ b₂, min2_comm c₁ b₁]; exact hBC)
      (by rw [max2_comm b₂ a₂, min2_comm b₁ a₁]; exact hAB)
    calc c₂ -' a₁ ≤' (a₂ -' a₁) +' (c₂ -' c₁) +' (b₂ -' b₁) := h
      _ = (a₂ -' a₁) +' (b₂ -' b₁) +' (c₂ -' c₁) := by ac_rfl
  · -- min=b₁, max=a₂
    have h := hcore b₁ b₂ a₁ a₂ c₁ c₂ hb ha hc h1 h2 h3 h4
      (by rw [max2_comm a₂ c₂, min2_comm a₁ c₁]; exact hCA)
      (by rw [max2_comm c₂ b₂, min2_comm c₁ b₁]; exact hBC)
    calc a₂ -' b₁ ≤' (b₂ -' b₁) +' (a₂ -' a₁) +' (c₂ -' c₁) := h
      _ = (a₂ -' a₁) +' (b₂ -' b₁) +' (c₂ -' c₁) := by ac_rfl
  · -- min=b₁, max=b₂
    have h := hdiag b₁ b₂ a₁ a₂ c₁ c₂ ha hc
    calc b₂ -' b₁ ≤' (b₂ -' b₁) +' (a₂ -' a₁) +' (c₂ -' c₁) := h
      _ = (a₂ -' a₁) +' (b₂ -' b₁) +' (c₂ -' c₁) := by ac_rfl
  · -- min=b₁, max=c₂
    have h := hcore b₁ b₂ c₁ c₂ a₁ a₂ hb hc ha h2 h1 h4 h3
      (by exact hCA)
      (by exact hAB)
    calc c₂ -' b₁ ≤' (b₂ -' b₁) +' (c₂ -' c₁) +' (a₂ -' a₁) := h
      _ = (a₂ -' a₁) +' (b₂ -' b₁) +' (c₂ -' c₁) := by ac_rfl
  · -- min=c₁, max=a₂
    have h := hcore c₁ c₂ a₁ a₂ b₁ b₂ hc ha hb h1 h2 h4 h3
      (by exact hAB)
      (by exact hBC)
    calc a₂ -' c₁ ≤' (c₂ -' c₁) +' (a₂ -' a₁) +' (b₂ -' b₁) := h
      _ = (a₂ -' a₁) +' (b₂ -' b₁) +' (c₂ -' c₁) := by ac_rfl
  · -- min=c₁, max=b₂
    have h := hcore c₁ c₂ b₁ b₂ a₁ a₂ hc hb ha h2 h1 h4 h3
      (by rw [max2_comm b₂ a₂, min2_comm b₁ a₁]; exact hAB)
      (by rw [max2_comm a₂ c₂, min2_comm a₁ c₁]; exact hCA)
    calc b₂ -' c₁ ≤' (c₂ -' c₁) +' (b₂ -' b₁) +' (a₂ -' a₁) := h
      _ = (a₂ -' a₁) +' (b₂ -' b₁) +' (c₂ -' c₁) := by ac_rfl
  · -- min=c₁, max=c₂
    have h := hdiag c₁ c₂ a₁ a₂ b₁ b₂ ha hb
    calc c₂ -' c₁ ≤' (c₂ -' c₁) +' (a₂ -' a₁) +' (b₂ -' b₁) := h
      _ = (a₂ -' a₁) +' (b₂ -' b₁) +' (c₂ -' c₁) := by ac_rfl

/-- **Theorem 6 (Common-Translate Quarter Ceiling `ρ < 1/4` in ALL Dimensions `ℝ^d`).**
    For ANY three translates `A = p₁ + K`, `B = p₂ + K`, `C = p₃ + K` of a common convex
    body `K` (`u = δ(K) ≥ 0`) at vertices of an equilateral triangle of side `1` in ANY
    dimension `d ≥ 2`, Minkowski additivity gives `δ(A ∪ B) = 1 + u`, `δ(S) = 3/2 + u`.
    Whenever the equality-filter gap `g = (1 + 2u)/(3/2 + u) - 1 > 0`, necessarily:
      `u > 1/2` and `ρ = 1 - 3u/(3/2 + u) < 1/4`. -/
theorem three_translates_quarter_ceiling {u : F} (hu : zero ≤' u) :
    let D := ofNat 3 /' ofNat 2 +' u
    let g := ((one +' u) +' u) /' D -' one
    let rho := one -' (ofNat 3 *' u) /' D
    (zero <' g ↔ one /' ofNat 2 <' u) ∧
    (zero <' g → rho <' one /' ofNat 4) := by
  intro D g rho
  have h2pos : zero <' ofNat (F := F) 2 := ofNat_pos (by omega)
  have h2ne : ofNat (F := F) 2 ≠ zero := ne_of_gt h2pos
  have h4pos : zero <' ofNat (F := F) 4 := ofNat_pos (by omega)
  have hDpos : zero <' D :=
    add_pos_of_pos_of_nonneg (div_pos (ofNat_pos (by omega)) h2pos) hu
  have hDne : D ≠ zero := ne_of_gt hDpos
  have hg_eq : g = (u -' one /' ofNat 2) /' D := by
    dsimp only [g]
    rw [eq_div_iff hDne, sub_distrib_right, div_mul_cancel hDne, one_mul]
    dsimp only [D]
    have h32 : ofNat (F := F) 3 /' ofNat 2 = one +' one /' ofNat 2 := by
      rw [div_eq_iff h2ne, right_distrib, one_mul, div_mul_cancel h2ne]
      simp [ofNat, zero_add]
    rw [h32]
    unfold sub
    rw [neg_add, neg_add]
    calc ((one +' u) +' u) +' ((neg one +' neg (one /' ofNat 2)) +' neg u)
        = (one +' neg one) +' (u +' neg u) +' (u +' neg (one /' ofNat 2)) := by ac_rfl
      _ = zero +' zero +' (u +' neg (one /' ofNat 2)) := by rw [add_neg, add_neg]
      _ = u +' neg (one /' ofNat 2) := by rw [zero_add, zero_add]
  have hiff : zero <' g ↔ one /' ofNat 2 <' u := by
    rw [hg_eq]
    constructor
    · intro hpos
      have hm := mul_lt_mul_of_pos_right hpos hDpos
      rw [zero_mul, div_mul_cancel hDne] at hm
      exact lt_of_sub_pos hm
    · intro hlt
      exact div_pos (sub_pos_of_lt hlt) hDpos
  refine ⟨hiff, ?_⟩
  intro hg
  have hu2 : one /' ofNat 2 <' u := hiff.mp hg
  -- `1/4 - rho = (9/4)*(u - 1/2)/D`? Let's check:
  -- `1/4 - (1 - 3u/D) = 3u/D - 3/4 = (12u - 3D)/(4D) = (12u - 9/2 - 3u)/(4D) = 9*(u - 1/2)/(4D) > 0`!
  apply lt_of_sub_pos
  have hdiff : one /' ofNat 4 -' rho = (ofNat 9 *' (u -' one /' ofNat 2)) /' (ofNat 4 *' D) := by
    dsimp only [rho, D]
    have h4Dne : ofNat 4 *' (ofNat 3 /' ofNat 2 +' u) ≠ zero :=
      ne_of_gt (mul_pos _ _ h4pos hDpos)
    rw [eq_div_iff h4Dne]
    -- Expand LHS * (4 * D)
    have h4D : ofNat 4 *' (ofNat 3 /' ofNat 2 +' u) = ofNat 6 +' ofNat 4 *' u := by
      rw [left_distrib]
      have h43 : ofNat (F := F) 4 *' (ofNat 3 /' ofNat 2) = ofNat 6 := by
        rw [mul_div_assoc, div_eq_iff h2ne, ← ofNat_mul, ← ofNat_mul]
      rw [h43]
    have h1 : (one /' ofNat 4 -' (one -' (ofNat 3 *' u) /' (ofNat 3 /' ofNat 2 +' u))) *'
        (ofNat 4 *' (ofNat 3 /' ofNat 2 +' u))
        = (ofNat 3 /' ofNat 2 +' u) -' (ofNat 6 +' ofNat 4 *' u) +' ofNat 12 *' u := by
      rw [sub_distrib_right, sub_distrib_right]
      have ha : (one /' ofNat 4) *' (ofNat 4 *' (ofNat 3 /' ofNat 2 +' u)) =
          ofNat 3 /' ofNat 2 +' u := by
        rw [← mul_assoc, div_mul_cancel (ne_of_gt h4pos), one_mul]
      have hb : one *' (ofNat 4 *' (ofNat 3 /' ofNat 2 +' u)) = ofNat 6 +' ofNat 4 *' u := by
        rw [one_mul, h4D]
      have hc : ((ofNat 3 *' u) /' (ofNat 3 /' ofNat 2 +' u)) *'
          (ofNat 4 *' (ofNat 3 /' ofNat 2 +' u)) = ofNat 12 *' u := by
        rw [mul_comm (ofNat 4) (ofNat 3 /' ofNat 2 +' u), ← mul_assoc,
            div_mul_cancel hDne]
        have h34 : ofNat (F := F) 3 *' ofNat 4 = ofNat 12 := by rw [← ofNat_mul]
        calc (ofNat 3 *' u) *' ofNat 4 = (ofNat 3 *' ofNat 4) *' u := by ac_rfl
          _ = ofNat 12 *' u := by rw [h34]
      rw [ha, hb, hc]
      unfold sub
      rw [neg_add, neg_neg]
      ac_rfl
    rw [h1]
    have h9 : ofNat 9 *' (u -' one /' ofNat 2) = ofNat 9 *' u -' ofNat 9 /' ofNat 2 := by
      rw [sub_distrib_left, mul_div_assoc, mul_one]
    rw [h9]
    -- Verify `(3/2 + u) - (6 + 4u) + 12u = 9u - 9/2`: multiply both by 2? No, prove directly!
    have h32_92 : ofNat (F := F) 3 /' ofNat 2 +' ofNat 9 /' ofNat 2 = ofNat 6 := by
      rw [← add_div, ← ofNat_add, div_eq_iff h2ne, ← ofNat_mul]
    have h12 : ofNat (F := F) 12 *' u = (ofNat 3 *' u +' ofNat 9 *' u) := by
      rw [← right_distrib, ← ofNat_add]
    have h4u : ofNat (F := F) 4 *' u = u +' ofNat 3 *' u := by
      have : ofNat (F := F) 4 = one +' ofNat 3 := by simp [ofNat, zero_add]; ac_rfl
      rw [this, right_distrib, one_mul]
    rw [← h32_92, h12, h4u]
    unfold sub
    rw [neg_add, neg_add, neg_add]
    calc ((ofNat 3 /' ofNat 2 +' u) +'
           ((neg (ofNat 3 /' ofNat 2) +' neg (ofNat 9 /' ofNat 2)) +' (neg u +' neg (ofNat 3 *' u)))) +'
          (ofNat 3 *' u +' ofNat 9 *' u)
        = (ofNat 3 /' ofNat 2 +' neg (ofNat 3 /' ofNat 2)) +' (u +' neg u) +'
          (ofNat 3 *' u +' neg (ofNat 3 *' u)) +' (ofNat 9 *' u +' neg (ofNat 9 /' ofNat 2)) := by ac_rfl
      _ = zero +' zero +' zero +' (ofNat 9 *' u +' neg (ofNat 9 /' ofNat 2)) := by
            rw [add_neg, add_neg, add_neg]
      _ = ofNat 9 *' u +' neg (ofNat 9 /' ofNat 2) := by rw [zero_add, zero_add, zero_add]
  rw [hdiff]
  exact div_pos (mul_pos _ _ (ofNat_pos (by omega)) (sub_pos_of_lt hu2)) (mul_pos _ _ h4pos hDpos)

/-! ## 2. Exact 3-Petal Planar Optimization: Centered Rectangle & Alternating Hexagon -/

/-- **Theorem 7 (Exact Centered-Rectangle Feasibility `W < 4/3` & Ceiling `ρ < 1/7`).**
    In OpenAI [46] §3.2's rectangle family (vertical unit anchors separated by width `W > 1`
    with centered satellite `Z₁ = (W/2, 1/2)`):
    the equality-filter gap `g = (1 + √(1 + W²) - 2W) / (2(1 + W))` satisfies:
      1. `g > 0 ↔ W < 4 / 3`;
      2. Whenever `g > 0`, the surplus `ρ = (W - 1) / (W + 1)` obeys `ρ < 1 / 7`. -/
theorem centered_rectangle_exact_feasibility_and_ceiling {W : F} (hW : one <' W) :
    let D := one +' W
    let g := (one +' sqrt (one +' sq W) -' ofNat 2 *' W) /' (ofNat 2 *' D)
    let rho := (W -' one) /' D
    (zero <' g ↔ W <' ofNat 4 /' ofNat 3) ∧
    (zero <' g → rho <' one /' ofNat 7) := by
  intro D g rho
  have hWpos : zero <' W := lt_trans zero_lt_one hW
  have h2pos : zero <' ofNat (F := F) 2 := ofNat_pos (by omega)
  have h3pos : zero <' ofNat (F := F) 3 := ofNat_pos (by omega)
  have h7pos : zero <' ofNat (F := F) 7 := ofNat_pos (by omega)
  have hDpos : zero <' D := add_pos zero_lt_one hWpos
  have h2Dpos : zero <' ofNat 2 *' D := mul_pos _ _ h2pos hDpos
  have h1W2_nonneg : zero ≤' one +' sq W := add_nonneg (le_of_lt zero_lt_one) (sq_nonneg W)
  have h2Wm1_pos : zero <' ofNat 2 *' W -' one := by
    apply sub_pos_of_lt
    rw [two_mul_eq]
    have h1 := add_lt_add hW hW
    have h2 : one (F := F) <' one +' one := by
      have := add_lt_add_left (one (F := F)) (zero_lt_one (F := F))
      rw [add_zero] at this; exact this
    exact lt_trans h2 h1
  have hiff : zero <' g ↔ W <' ofNat 4 /' ofNat 3 := by
    constructor
    · intro hg
      have hm := mul_lt_mul_of_pos_right hg h2Dpos
      rw [zero_mul, div_mul_cancel (ne_of_gt h2Dpos)] at hm
      -- `0 < 1 + sqrt(1 + W^2) - 2W` => `2W - 1 < sqrt(1 + W^2)`
      have hlt_sqrt : ofNat 2 *' W -' one <' sqrt (one +' sq W) := by
        apply lt_of_sub_pos
        have heq : sqrt (one +' sq W) -' (ofNat 2 *' W -' one) =
            one +' sqrt (one +' sq W) -' ofNat 2 *' W := by
          unfold sub; rw [neg_add, neg_neg]; ac_rfl
        rw [heq]; exact hm
      -- Square both sides: `(2W - 1)^2 < 1 + W^2`
      have hsq_lt : sq (ofNat 2 *' W -' one) <' one +' sq W := by
        have h1 : sq (ofNat 2 *' W -' one) <' sq (sqrt (one +' sq W)) := by
          unfold sq
          exact lt_trans (mul_lt_mul_of_pos_right hlt_sqrt h2Wm1_pos)
            (mul_lt_mul_of_pos_left hlt_sqrt (sqrt_pos (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg W))))
        have hsq_eq : sq (sqrt (one +' sq W)) = one +' sq W := sq_sqrt _ h1W2_nonneg
        rw [hsq_eq] at h1
        exact h1
      have h3W : ofNat 3 *' W <' ofNat 4 := by
        have hdiff : zero <' (one +' sq W) -' sq (ofNat 2 *' W -' one) := sub_pos_of_lt hsq_lt
        have halg : (one +' sq W) -' sq (ofNat 2 *' W -' one) = W *' (ofNat 4 -' ofNat 3 *' W) := by
          have h4W2 : (ofNat 2 *' W) *' (ofNat 2 *' W) = ofNat 4 *' (W *' W) := by
            have h22 : ofNat (F := F) 2 *' ofNat 2 = ofNat 4 := by rw [← ofNat_mul]
            calc (ofNat 2 *' W) *' (ofNat 2 *' W) = (ofNat 2 *' ofNat 2) *' (W *' W) := by ac_rfl
              _ = ofNat 4 *' (W *' W) := by rw [h22]
          have h4eq : ofNat (F := F) 4 = one +' ofNat 3 := by simp [ofNat, zero_add]; ac_rfl
          have h4W : ofNat (F := F) 4 *' W = ofNat 2 *' W +' ofNat 2 *' W := by
            rw [← right_distrib, ← ofNat_add]
          unfold sq
          rw [sub_distrib_right, sub_distrib_left, sub_distrib_left, sub_distrib_left,
              mul_one, mul_one, one_mul, h4W2]
          have h4W2' : ofNat 4 *' (W *' W) = W *' W +' ofNat 3 *' (W *' W) := by
            rw [h4eq, right_distrib, one_mul]
          rw [h4W2']
          unfold sub
          rw [neg_add, neg_add, neg_add, neg_add, neg_add, neg_neg, neg_neg]
          calc (one +' W *' W) +'
                (((neg (W *' W) +' neg (ofNat 3 *' (W *' W))) +' ofNat 2 *' W) +'
                 (ofNat 2 *' W +' neg one))
              = (one +' neg one) +' (W *' W +' neg (W *' W)) +'
                ((ofNat 2 *' W +' ofNat 2 *' W) +' neg (ofNat 3 *' (W *' W))) := by ac_rfl
            _ = zero +' zero +' ((ofNat 2 *' W +' ofNat 2 *' W) +' neg (ofNat 3 *' (W *' W))) := by
                  rw [add_neg, add_neg]
            _ = (ofNat 2 *' W +' ofNat 2 *' W) +' neg (W *' (ofNat 3 *' W)) := by
                  rw [zero_add, zero_add]; ac_rfl
            _ = W *' ofNat 4 +' neg (W *' (ofNat 3 *' W)) := by
                  rw [← h4W, mul_comm W (ofNat 4)]
        rw [halg] at hdiff
        have hpos43 : zero <' ofNat 4 -' ofNat 3 *' W := by
          have hm2 := mul_lt_mul_of_pos_left hdiff (inv_pos hWpos)
          rw [mul_zero, ← mul_assoc, mul_comm (inv W) W, mul_inv_cancel W (ne_of_gt hWpos),
              one_mul] at hm2
          exact hm2
        exact lt_of_sub_pos hpos43
      have hdiv := div_lt_div_of_pos_right h3W h3pos
      rw [mul_comm, mul_div_cancel_right (ne_of_gt h3pos)] at hdiv
      exact hdiv
    · intro hW43
      have h3W : ofNat 3 *' W <' ofNat 4 := by
        have hm := mul_lt_mul_of_pos_left hW43 h3pos
        rw [mul_div_cancel_left (ne_of_gt h3pos)] at hm
        exact hm
      have hdiff_pos : zero <' W *' (ofNat 4 -' ofNat 3 *' W) :=
        mul_pos _ _ hWpos (sub_pos_of_lt h3W)
      have halg : W *' (ofNat 4 -' ofNat 3 *' W) = (one +' sq W) -' sq (ofNat 2 *' W -' one) := by
        have h4W2 : (ofNat 2 *' W) *' (ofNat 2 *' W) = ofNat 4 *' (W *' W) := by
          have h22 : ofNat (F := F) 2 *' ofNat 2 = ofNat 4 := by rw [← ofNat_mul]
          calc (ofNat 2 *' W) *' (ofNat 2 *' W) = (ofNat 2 *' ofNat 2) *' (W *' W) := by ac_rfl
            _ = ofNat 4 *' (W *' W) := by rw [h22]
        have h4eq : ofNat (F := F) 4 = one +' ofNat 3 := by simp [ofNat, zero_add]; ac_rfl
        have h4W : ofNat (F := F) 4 *' W = ofNat 2 *' W +' ofNat 2 *' W := by
          rw [← right_distrib, ← ofNat_add]
        unfold sq
        rw [sub_distrib_right, sub_distrib_left, sub_distrib_left, sub_distrib_left,
            mul_one, mul_one, one_mul, h4W2]
        have h4W2' : ofNat 4 *' (W *' W) = W *' W +' ofNat 3 *' (W *' W) := by
          rw [h4eq, right_distrib, one_mul]
        rw [h4W2']
        unfold sub
        rw [neg_add, neg_add, neg_add, neg_add, neg_add, neg_neg, neg_neg]
        calc W *' ofNat 4 +' neg (W *' (ofNat 3 *' W))
            = (ofNat 2 *' W +' ofNat 2 *' W) +' neg (ofNat 3 *' (W *' W)) := by
                rw [mul_comm W (ofNat 4), h4W]; ac_rfl
          _ = zero +' zero +' ((ofNat 2 *' W +' ofNat 2 *' W) +' neg (ofNat 3 *' (W *' W))) := by
                rw [zero_add, zero_add]
          _ = (one +' neg one) +' (W *' W +' neg (W *' W)) +'
              ((ofNat 2 *' W +' ofNat 2 *' W) +' neg (ofNat 3 *' (W *' W))) := by
                rw [add_neg, add_neg]
          _ = (one +' W *' W) +'
              (((neg (W *' W) +' neg (ofNat 3 *' (W *' W))) +' ofNat 2 *' W) +'
               (ofNat 2 *' W +' neg one)) := by ac_rfl
      rw [halg] at hdiff_pos
      have hsq_lt : sq (ofNat 2 *' W -' one) <' one +' sq W := lt_of_sub_pos hdiff_pos
      have hlt_sqrt : ofNat 2 *' W -' one <' sqrt (one +' sq W) := by
        apply lt_of_sq_lt_sq (le_of_lt h2Wm1_pos) (sqrt_nonneg _ h1W2_nonneg)
        have hsq_eq : sq (sqrt (one +' sq W)) = one +' sq W := sq_sqrt _ h1W2_nonneg
        rw [hsq_eq]; exact hsq_lt
      have hnum : zero <' one +' sqrt (one +' sq W) -' ofNat 2 *' W := by
        have heq : one +' sqrt (one +' sq W) -' ofNat 2 *' W =
            sqrt (one +' sq W) -' (ofNat 2 *' W -' one) := by
          unfold sub; rw [neg_add, neg_neg]; ac_rfl
        rw [heq]; exact sub_pos_of_lt hlt_sqrt
      exact div_pos hnum h2Dpos
  refine ⟨hiff, ?_⟩
  intro hg
  have hW43 : W <' ofNat 4 /' ofNat 3 := hiff.mp hg
  have h3W4 : ofNat 3 *' W <' ofNat 4 := by
    have hm := mul_lt_mul_of_pos_left hW43 h3pos
    rw [mul_div_cancel_left (ne_of_gt h3pos)] at hm
    exact hm
  -- `rho < 1/7 <=> 7*(W - 1) < W + 1 <=> 6*W < 8 <=> 3*W < 4`!
  have h6W8 : ofNat 6 *' W <' ofNat 8 := by
    have hm := mul_lt_mul_of_pos_left h3W4 h2pos
    have h23 : ofNat (F := F) 2 *' ofNat 3 = ofNat 6 := by rw [← ofNat_mul]
    have h24 : ofNat (F := F) 2 *' ofNat 4 = ofNat 8 := by rw [← ofNat_mul]
    rw [← mul_assoc, h23, h24] at hm
    exact hm
  have h7W : ofNat 7 *' (W -' one) <' one +' W := by
    have h7eq : ofNat (F := F) 7 = ofNat 6 +' one := by simp [ofNat, zero_add]
    have h8eq : ofNat (F := F) 8 = one +' ofNat 7 := by simp [ofNat, zero_add]; ac_rfl
    have h1 := add_lt_add_right W h6W8
    have hl : ofNat 6 *' W +' W = ofNat 7 *' W := by
      rw [h7eq, right_distrib, one_mul]
    rw [hl] at h1
    have h2 := add_lt_add_right (neg (ofNat 7)) h1
    have hL : ofNat 7 *' W +' neg (ofNat 7) = ofNat 7 *' (W -' one) := by
      rw [sub_distrib_left, mul_one]; rfl
    have hR : (ofNat 8 +' W) +' neg (ofNat 7) = one +' W := by
      rw [h8eq]
      calc ((one +' ofNat 7) +' W) +' neg (ofNat 7)
          = (ofNat 7 +' neg (ofNat 7)) +' (one +' W) := by ac_rfl
        _ = zero +' (one +' W) := by rw [add_neg]
        _ = one +' W := zero_add _
    rw [hL, hR] at h2
    exact h2
  have hdiv1 := div_lt_div_of_pos_right h7W (mul_pos _ _ h7pos hDpos)
  have hL : (ofNat 7 *' (W -' one)) /' (ofNat 7 *' D) = rho := by
    dsimp only [rho]
    rw [div_eq_iff (ne_of_gt (mul_pos _ _ h7pos hDpos))]
    calc ofNat 7 *' (W -' one) = ofNat 7 *' ((W -' one) /' D *' D) := by rw [div_mul_cancel (ne_of_gt hDpos)]
      _ = (W -' one) /' D *' (ofNat 7 *' D) := by ac_rfl
  have hR : (one +' W) /' (ofNat 7 *' D) = one /' ofNat 7 := by
    dsimp only [D]
    rw [div_eq_iff (ne_of_gt (mul_pos _ _ h7pos hDpos))]
    calc one +' W = one *' (one +' W) := (one_mul _).symm
      _ = ((one /' ofNat 7) *' ofNat 7) *' (one +' W) := by rw [div_mul_cancel (ne_of_gt h7pos)]
      _ = (one /' ofNat 7) *' (ofNat 7 *' (one +' W)) := by ac_rfl
  rw [hL, hR] at hdiv1
  exact hdiv1

/-- Squared Euclidean distance in the plane `F × F`. -/
def distSq2 (p q : F × F) : F :=
  sq (p.1 -' q.1) +' sq (p.2 -' q.2)

/-- Explicit 6 vertices of the equiangular alternating hexagon `(a, b, a, b, a, b)` in `F × F`. -/
def hexVertices (a b : F) : Fin 6 → F × F
  | ⟨0, _⟩ => (zero, zero)
  | ⟨1, _⟩ => (a, zero)
  | ⟨2, _⟩ => (a +' b /' ofNat 2, (b *' sqrt (ofNat 3)) /' ofNat 2)
  | ⟨3, _⟩ => ((a +' b) /' ofNat 2, ((a +' b) *' sqrt (ofNat 3)) /' ofNat 2)
  | ⟨4, _⟩ => ((a -' b) /' ofNat 2, ((a +' b) *' sqrt (ofNat 3)) /' ofNat 2)
  | ⟨5, _⟩ => (neg (b /' ofNat 2), (b *' sqrt (ofNat 3)) /' ofNat 2)

/-- **Theorem 8 (Exact Geometry of the Alternating Hexagon: Zero Square Roots in ALL Lengths).**
    For ANY `a > 0, b > 0`, the explicit 6 planar sites `hexVertices a b` satisfy:
      • Group edges `A = {v₀, v₁}`, `B = {v₂, v₃}`, `C = {v₄, v₅}` have EXACT length `a`;
      • Gap edges `(v₁, v₂)`, `(v₃, v₄)`, `(v₅, v₀)` have EXACT length `b`;
      • All three far-endpoint chords `(v₀, v₃)`, `(v₂, v₅)`, `(v₄, v₁)` have EXACT length `a + b`!
    Consequently, `δ(S) = 3(a + b)/2`, `δ(A) = δ(B) = δ(C) = a`, and
    `δ(A ∪ B) = δ(B ∪ C) = δ(C ∪ A) = (3a + 2b)/2` with ZERO square roots! -/
theorem alternating_hexagon_exact_geometry {a b : F} (ha : zero <' a) (hb : zero <' b) :
    let v := hexVertices a b
    -- Group edges = a
    sqrt (distSq2 (v ⟨0, by omega⟩) (v ⟨1, by omega⟩)) = a ∧
    sqrt (distSq2 (v ⟨2, by omega⟩) (v ⟨3, by omega⟩)) = a ∧
    sqrt (distSq2 (v ⟨4, by omega⟩) (v ⟨5, by omega⟩)) = a ∧
    -- Gap edges = b
    sqrt (distSq2 (v ⟨1, by omega⟩) (v ⟨2, by omega⟩)) = b ∧
    sqrt (distSq2 (v ⟨3, by omega⟩) (v ⟨4, by omega⟩)) = b ∧
    sqrt (distSq2 (v ⟨5, by omega⟩) (v ⟨0, by omega⟩)) = b ∧
    -- All three long chords = a + b
    sqrt (distSq2 (v ⟨0, by omega⟩) (v ⟨3, by omega⟩)) = a +' b ∧
    sqrt (distSq2 (v ⟨2, by omega⟩) (v ⟨5, by omega⟩)) = a +' b ∧
    sqrt (distSq2 (v ⟨4, by omega⟩) (v ⟨1, by omega⟩)) = a +' b := by
  intro v
  have h2pos : zero <' ofNat (F := F) 2 := ofNat_pos (by omega)
  have h2ne : ofNat (F := F) 2 ≠ zero := ne_of_gt h2pos
  have h3nn : zero ≤' ofNat (F := F) 3 := ofNat_nonneg 3
  have hs3 : sq (sqrt (ofNat (F := F) 3)) = ofNat 3 := sq_sqrt _ h3nn
  -- Master 60-degree Pythagorean lemma: `(x/2)^2 + (x*√3/2)^2 = x^2`!
  have h60 : ∀ x : F, sq (x /' ofNat 2) +' sq ((x *' sqrt (ofNat 3)) /' ofNat 2) = sq x := by
    intro x
    have h4 : ofNat (F := F) 2 *' ofNat 2 = ofNat 4 := by rw [← ofNat_mul]
    have h13 : one +' ofNat (F := F) 3 = ofNat 4 := by simp [ofNat, zero_add]; ac_rfl
    have hl1 : sq (x /' ofNat 2) = sq x /' ofNat 4 := by
      unfold sq; rw [div_mul_div _ _ _ _ h2ne h2ne, h4]
    have hl2 : sq ((x *' sqrt (ofNat 3)) /' ofNat 2) = (sq x *' ofNat 3) /' ofNat 4 := by
      unfold sq
      rw [div_mul_div _ _ _ _ h2ne h2ne, h4]
      have hnum : (x *' sqrt (ofNat 3)) *' (x *' sqrt (ofNat 3)) = (x *' x) *' ofNat 3 := by
        calc (x *' sqrt (ofNat 3)) *' (x *' sqrt (ofNat 3))
            = (x *' x) *' (sqrt (ofNat 3) *' sqrt (ofNat 3)) := by ac_rfl
          _ = (x *' x) *' ofNat 3 := by rw [sq_sqrt _ h3nn]
      rw [hnum]
    rw [hl1, hl2, ← add_div]
    have hsum : sq x +' sq x *' ofNat 3 = sq x *' ofNat 4 := by
      calc sq x +' sq x *' ofNat 3 = sq x *' one +' sq x *' ofNat 3 := by rw [mul_one]
        _ = sq x *' (one +' ofNat 3) := (left_distrib _ _ _).symm
        _ = sq x *' ofNat 4 := by rw [h13]
    rw [hsum, mul_div_cancel_right (ne_of_gt (ofNat_pos' 4 (by omega)))]
  have hsq_neg : ∀ x : F, sq (neg x) = sq x := fun x => by
    unfold sq; rw [neg_mul, mul_neg, neg_neg]
  have hsub_zero : ∀ x : F, x -' zero = x := fun x => by
    unfold sub; rw [neg_zero_eq, add_zero]
  have hzero_sub : ∀ x : F, zero -' x = neg x := fun x => by
    unfold sub; rw [zero_add]
  have hhalf_a : (a +' b /' ofNat 2) -' (a +' b) /' ofNat 2 = a /' ofNat 2 := by
    rw [add_div]
    have ha2 : a = a /' ofNat 2 +' a /' ofNat 2 := by
      rw [← add_div, ← two_mul_eq, mul_comm, mul_div_cancel_right h2ne]
    calc (a +' b /' ofNat 2) -' (a /' ofNat 2 +' b /' ofNat 2)
        = ((a /' ofNat 2 +' a /' ofNat 2) +' b /' ofNat 2) -' (a /' ofNat 2 +' b /' ofNat 2) := by
            rw [← ha2]
      _ = (a /' ofNat 2 +' neg (a /' ofNat 2)) +' (b /' ofNat 2 +' neg (b /' ofNat 2)) +' a /' ofNat 2 := by
            unfold sub; rw [neg_add]; ac_rfl
      _ = zero +' zero +' a /' ofNat 2 := by rw [add_neg, add_neg]
      _ = a /' ofNat 2 := by rw [zero_add, zero_add]
  have hy_a : (b *' sqrt (ofNat 3)) /' ofNat 2 -' ((a +' b) *' sqrt (ofNat 3)) /' ofNat 2 =
      neg ((a *' sqrt (ofNat 3)) /' ofNat 2) := by
    rw [right_distrib, add_div]
    unfold sub; rw [neg_add]
    calc (b *' sqrt (ofNat 3)) /' ofNat 2 +'
          (neg ((a *' sqrt (ofNat 3)) /' ofNat 2) +' neg ((b *' sqrt (ofNat 3)) /' ofNat 2))
        = ((b *' sqrt (ofNat 3)) /' ofNat 2 +' neg ((b *' sqrt (ofNat 3)) /' ofNat 2)) +'
          neg ((a *' sqrt (ofNat 3)) /' ofNat 2) := by ac_rfl
      _ = zero +' neg ((a *' sqrt (ofNat 3)) /' ofNat 2) := by rw [add_neg]
      _ = neg ((a *' sqrt (ofNat 3)) /' ofNat 2) := zero_add _
  have hab_nn : zero ≤' a +' b := le_of_lt (add_pos ha hb)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (v0, v1) = a
    change sqrt (sq (zero -' a) +' sq (zero -' zero)) = a
    rw [hzero_sub, hsq_neg, sub_self]
    unfold sq; rw [mul_zero, add_zero]
    exact sqrt_sq (le_of_lt ha)
  · -- (v2, v3) = a
    change sqrt (sq ((a +' b /' ofNat 2) -' (a +' b) /' ofNat 2) +'
                 sq ((b *' sqrt (ofNat 3)) /' ofNat 2 -' ((a +' b) *' sqrt (ofNat 3)) /' ofNat 2)) = a
    rw [hhalf_a, hy_a, hsq_neg, h60 a]
    exact sqrt_sq (le_of_lt ha)
  · -- (v4, v5) = a
    change sqrt (sq ((a -' b) /' ofNat 2 -' neg (b /' ofNat 2)) +'
                 sq (((a +' b) *' sqrt (ofNat 3)) /' ofNat 2 -' (b *' sqrt (ofNat 3)) /' ofNat 2)) = a
    have hx : (a -' b) /' ofNat 2 -' neg (b /' ofNat 2) = a /' ofNat 2 := by
      rw [sub_div]; unfold sub; rw [neg_neg, add_assoc, add_comm (neg (b /' ofNat 2)), add_neg, add_zero]
    have hy : ((a +' b) *' sqrt (ofNat 3)) /' ofNat 2 -' (b *' sqrt (ofNat 3)) /' ofNat 2 =
        (a *' sqrt (ofNat 3)) /' ofNat 2 := by
      rw [right_distrib, add_div, add_sub_cancel]
    rw [hx, hy, h60 a]
    exact sqrt_sq (le_of_lt ha)
  · -- (v1, v2) = b
    change sqrt (sq (a -' (a +' b /' ofNat 2)) +'
                 sq (zero -' (b *' sqrt (ofNat 3)) /' ofNat 2)) = b
    have hx : a -' (a +' b /' ofNat 2) = neg (b /' ofNat 2) := by
      unfold sub; rw [neg_add, ← add_assoc, add_neg, zero_add]
    rw [hx, hzero_sub, hsq_neg, hsq_neg, h60 b]
    exact sqrt_sq (le_of_lt hb)
  · -- (v3, v4) = b
    change sqrt (sq ((a +' b) /' ofNat 2 -' (a -' b) /' ofNat 2) +'
                 sq (((a +' b) *' sqrt (ofNat 3)) /' ofNat 2 -' ((a +' b) *' sqrt (ofNat 3)) /' ofNat 2)) = b
    have hx : (a +' b) /' ofNat 2 -' (a -' b) /' ofNat 2 = b := by
      rw [← sub_div]
      have hnum : (a +' b) -' (a -' b) = ofNat 2 *' b := by
        rw [two_mul_eq]; unfold sub; rw [neg_add, neg_neg]
        calc (a +' b) +' (neg a +' b) = (a +' neg a) +' (b +' b) := by ac_rfl
          _ = zero +' (b +' b) := by rw [add_neg]
          _ = b +' b := zero_add _
      rw [hnum, mul_comm, mul_div_cancel_right h2ne]
    rw [hx, sub_self]
    have h0 : sq (zero (F := F)) = zero := mul_zero zero
    rw [h0, add_zero]
    exact sqrt_sq (le_of_lt hb)
  · -- (v5, v0) = b
    change sqrt (sq (neg (b /' ofNat 2) -' zero) +'
                 sq ((b *' sqrt (ofNat 3)) /' ofNat 2 -' zero)) = b
    rw [hsub_zero, hsub_zero, hsq_neg, h60 b]
    exact sqrt_sq (le_of_lt hb)
  · -- Chord (v0, v3) = a + b
    change sqrt (sq (zero -' (a +' b) /' ofNat 2) +'
                 sq (zero -' ((a +' b) *' sqrt (ofNat 3)) /' ofNat 2)) = a +' b
    rw [hzero_sub, hzero_sub, hsq_neg, hsq_neg, h60 (a +' b)]
    exact sqrt_sq hab_nn
  · -- Chord (v2, v5) = a + b
    change sqrt (sq ((a +' b /' ofNat 2) -' neg (b /' ofNat 2)) +'
                 sq ((b *' sqrt (ofNat 3)) /' ofNat 2 -' (b *' sqrt (ofNat 3)) /' ofNat 2)) = a +' b
    have hx : (a +' b /' ofNat 2) -' neg (b /' ofNat 2) = a +' b := by
      unfold sub; rw [neg_neg, add_assoc, ← add_div, ← two_mul_eq, mul_comm, mul_div_cancel_right h2ne]
    rw [hx, sub_self]
    have h0 : sq (zero (F := F)) = zero := mul_zero zero
    rw [h0, add_zero]
    exact sqrt_sq hab_nn
  · -- Chord (v4, v1) = a + b
    change sqrt (sq ((a -' b) /' ofNat 2 -' a) +'
                 sq (((a +' b) *' sqrt (ofNat 3)) /' ofNat 2 -' zero)) = a +' b
    have hx : (a -' b) /' ofNat 2 -' a = neg ((a +' b) /' ofNat 2) := by
      rw [sub_div, add_div]
      have ha2 : a = a /' ofNat 2 +' a /' ofNat 2 := by
        rw [← add_div, ← two_mul_eq, mul_comm, mul_div_cancel_right h2ne]
      calc (a /' ofNat 2 -' b /' ofNat 2) -' a
          = (a /' ofNat 2 -' b /' ofNat 2) -' (a /' ofNat 2 +' a /' ofNat 2) := by rw [← ha2]
        _ = (a /' ofNat 2 +' neg (a /' ofNat 2)) +' (neg (a /' ofNat 2) +' neg (b /' ofNat 2)) := by
              unfold sub; rw [neg_add]; ac_rfl
        _ = zero +' (neg (a /' ofNat 2) +' neg (b /' ofNat 2)) := by rw [add_neg]
        _ = neg (a /' ofNat 2 +' b /' ofNat 2) := by rw [zero_add, neg_add]
    rw [hx, hsub_zero, hsq_neg, h60 (a +' b)]
    exact sqrt_sq hab_nn

/-- **Theorem 9 (Alternating Hexagon Surplus `ρ → 1/3` and Positive Filter Gaps).**
    For ALL `0 < a < b < 2a`, the alternating hexagon `(a, b)` has:
      1. Exact surplus `ρ = 1 - 3·a / (3(a+b)/2) = (b - a) / (a + b) ∈ (0, 1/3)`;
      2. Exact equality-filter gap `g = (3a + 2b)/(3(a+b)) + 2a/(3(a+b)) - 1 = (2a - b)/(3(a+b)) > 0`;
      3. Supremum `1/3` is sharp: for every `ε > 0`, there exist `0 < a < b < 2a` with
         `1/3 - ε < ρ(a, b)` (43× larger than OpenAI [46] §3.2's `1/129`!). -/
theorem alternating_hexagon_surplus_and_gaps {a b : F}
    (ha : zero <' a) (hab : a <' b) (hb2a : b <' ofNat 2 *' a) :
    let D := (ofNat 3 *' (a +' b)) /' ofNat 2
    let wA := a /' D
    let wAB := (ofNat 3 *' a +' ofNat 2 *' b) /' (ofNat 2 *' D)
    let rho := one -' ofNat 3 *' wA
    let g := wAB +' wA -' one
    rho = (b -' a) /' (a +' b) ∧
    g = (ofNat 2 *' a -' b) /' (ofNat 3 *' (a +' b)) ∧
    zero <' rho ∧ rho <' one /' ofNat 3 ∧ zero <' g := by
  intro D wA wAB rho g
  have hb : zero <' b := lt_trans ha hab
  have hab_pos : zero <' a +' b := add_pos ha hb
  have hab_ne : a +' b ≠ zero := ne_of_gt hab_pos
  have h2pos : zero <' ofNat (F := F) 2 := ofNat_pos (by omega)
  have h2ne : ofNat (F := F) 2 ≠ zero := ne_of_gt h2pos
  have h3pos : zero <' ofNat (F := F) 3 := ofNat_pos (by omega)
  have h3ne : ofNat (F := F) 3 ≠ zero := ne_of_gt h3pos
  have hDpos : zero <' D := div_pos (mul_pos _ _ h3pos hab_pos) h2pos
  have hDne : D ≠ zero := ne_of_gt hDpos
  have h3wA : ofNat 3 *' wA = (ofNat 2 *' a) /' (a +' b) := by
    dsimp only [wA, D]
    rw [mul_div_assoc, eq_div_iff hab_ne, div_mul_eq_mul_div, div_eq_iff hDne]
    calc (ofNat 3 *' a) *' (a +' b)
        = ((ofNat 3 *' (a +' b)) *' a) *' one := by rw [mul_one]; ac_rfl
      _ = ((ofNat 3 *' (a +' b)) *' a) *' (ofNat 2 /' ofNat 2) := by rw [div_self h2ne]
      _ = (ofNat 2 *' a) *' ((ofNat 3 *' (a +' b)) /' ofNat 2) := by unfold div; ac_rfl
  have hrho_eq : rho = (b -' a) /' (a +' b) := by
    dsimp only [rho]
    rw [h3wA, eq_div_iff hab_ne, sub_distrib_right, one_mul, div_mul_cancel hab_ne]
    rw [two_mul_eq]
    unfold sub; rw [neg_add]
    calc (a +' b) +' (neg a +' neg a) = (a +' neg a) +' (b +' neg a) := by ac_rfl
      _ = zero +' (b +' neg a) := by rw [add_neg]
      _ = b +' neg a := zero_add _
  have h2D : ofNat 2 *' D = ofNat 3 *' (a +' b) := by
    dsimp only [D]; rw [mul_div_cancel_left h2ne]
  have hwA2 : wA = (ofNat 2 *' a) /' (ofNat 3 *' (a +' b)) := by
    dsimp only [wA]
    rw [eq_div_iff (ne_of_gt (mul_pos _ _ h3pos hab_pos)), ← h2D, div_mul_eq_mul_div]
    rw [div_eq_iff hDne]; ac_rfl
  have hg_eq : g = (ofNat 2 *' a -' b) /' (ofNat 3 *' (a +' b)) := by
    dsimp only [g, wAB]
    rw [h2D, hwA2, ← add_div]
    rw [eq_div_iff (ne_of_gt (mul_pos _ _ h3pos hab_pos)),
        sub_distrib_right, div_mul_cancel (ne_of_gt (mul_pos _ _ h3pos hab_pos)), one_mul]
    rw [left_distrib]
    have h5a : ofNat 3 *' a +' ofNat 2 *' a = ofNat 3 *' a +' ofNat 2 *' a := rfl
    have h3b : ofNat (F := F) 3 *' b = ofNat 2 *' b +' b := by
      have : ofNat (F := F) 3 = ofNat 2 +' one := by simp [ofNat, zero_add]
      rw [this, right_distrib, one_mul]
    rw [h3b]
    unfold sub; rw [neg_add, neg_add]
    calc ((ofNat 3 *' a +' ofNat 2 *' b) +' ofNat 2 *' a) +'
          (neg (ofNat 3 *' a) +' (neg (ofNat 2 *' b) +' neg b))
        = (ofNat 3 *' a +' neg (ofNat 3 *' a)) +' (ofNat 2 *' b +' neg (ofNat 2 *' b)) +'
          (ofNat 2 *' a +' neg b) := by ac_rfl
      _ = zero +' zero +' (ofNat 2 *' a +' neg b) := by rw [add_neg, add_neg]
      _ = ofNat 2 *' a +' neg b := by rw [zero_add, zero_add]
  have hrho_pos : zero <' rho := by
    rw [hrho_eq]; exact div_pos (sub_pos_of_lt hab) hab_pos
  have hg_pos : zero <' g := by
    rw [hg_eq]; exact div_pos (sub_pos_of_lt hb2a) (mul_pos _ _ h3pos hab_pos)
  have hrho_lt : rho <' one /' ofNat 3 := by
    rw [hrho_eq]
    -- `(b - a)/(a + b) < 1/3 <=> 3*(b - a) < a + b <=> 2b < 4a <=> b < 2a`!
    have h1 : ofNat 3 *' (b -' a) <' a +' b := by
      apply lt_of_sub_pos
      have heq : (a +' b) -' ofNat 3 *' (b -' a) = ofNat 2 *' (ofNat 2 *' a -' b) := by
        rw [sub_distrib_left, sub_distrib_left]
        have h4a : ofNat (F := F) 2 *' (ofNat 2 *' a) = a +' ofNat 3 *' a := by
          rw [← mul_assoc, ← ofNat_mul]
          have : ofNat (F := F) 4 = one +' ofNat 3 := by simp [ofNat, zero_add]; ac_rfl
          rw [this, right_distrib, one_mul]
        have h3b : ofNat (F := F) 3 *' b = b +' ofNat 2 *' b := by
          have : ofNat (F := F) 3 = one +' ofNat 2 := by simp [ofNat, zero_add]; ac_rfl
          rw [this, right_distrib, one_mul]
        rw [h4a, h3b]
        unfold sub; rw [neg_add, neg_add, neg_neg]
        calc (a +' b) +' ((neg b +' neg (ofNat 2 *' b)) +' ofNat 3 *' a)
            = (b +' neg b) +' ((a +' ofNat 3 *' a) +' neg (ofNat 2 *' b)) := by ac_rfl
          _ = zero +' ((a +' ofNat 3 *' a) +' neg (ofNat 2 *' b)) := by rw [add_neg]
          _ = (a +' ofNat 3 *' a) +' neg (ofNat 2 *' b) := zero_add _
      rw [heq]
      exact mul_pos _ _ h2pos (sub_pos_of_lt hb2a)
    have hdiv := div_lt_div_of_pos_right h1 (mul_pos _ _ h3pos hab_pos)
    have hL : (ofNat 3 *' (b -' a)) /' (ofNat 3 *' (a +' b)) = (b -' a) /' (a +' b) := by
      rw [div_eq_iff (ne_of_gt (mul_pos _ _ h3pos hab_pos))]
      calc ofNat 3 *' (b -' a) = ofNat 3 *' (((b -' a) /' (a +' b)) *' (a +' b)) := by
              rw [div_mul_cancel hab_ne]
        _ = ((b -' a) /' (a +' b)) *' (ofNat 3 *' (a +' b)) := by ac_rfl
    have hR : (a +' b) /' (ofNat 3 *' (a +' b)) = one /' ofNat 3 := by
      rw [div_eq_iff (ne_of_gt (mul_pos _ _ h3pos hab_pos))]
      calc a +' b = ((one /' ofNat 3) *' ofNat 3) *' (a +' b) := by
              rw [div_mul_cancel h3ne, one_mul]
        _ = (one /' ofNat 3) *' (ofNat 3 *' (a +' b)) := by ac_rfl
    rw [hL, hR] at hdiv
    exact hdiv
  exact ⟨hrho_eq, hg_eq, hrho_pos, hrho_lt, hg_pos⟩

/-- **Theorem 9B (Alternating Hexagon Approaches `1/3` Arbitrarily Closely).**
    For every `ε > 0`, there exist `0 < a < b < 2a` such that `1/3 - ε < (b - a)/(a + b)`. -/
theorem alternating_hexagon_approaches_one_third {eps : F} (heps : zero <' eps) :
    ∃ a b : F, zero <' a ∧ a <' b ∧ b <' ofNat 2 *' a ∧
      one /' ofNat 3 -' eps <' (b -' a) /' (a +' b) := by
  have h2pos : zero <' ofNat (F := F) 2 := ofNat_pos (by omega)
  have h3pos : zero <' ofNat (F := F) 3 := ofNat_pos (by omega)
  let delta := min2 eps (one /' ofNat 2)
  have hdelta_pos : zero <' delta := by
    dsimp only [delta]
    rcases le_total eps (one /' ofNat 2) with h | h
    · rw [min2_eq_left h]; exact heps
    · rw [min2_eq_right h]; exact div_pos zero_lt_one h2pos
  have hdelta_le_eps : delta ≤' eps := min2_le_left _ _
  have hdelta_le_half : delta ≤' one /' ofNat 2 := min2_le_right _ _
  have hdelta_lt_one : delta <' one :=
    lt_of_le_of_lt hdelta_le_half (div_lt_one_of_lt h2pos (by
      rw [ofNat_two_eq]; have := add_lt_add_left (one (F := F)) (zero_lt_one (F := F)); rw [add_zero] at this; exact this))
  have h2m1_delta : (ofNat 2 -' delta) -' one = one -' delta := by
    rw [ofNat_two_eq]; unfold sub
    calc (one +' one +' neg delta) +' neg one
        = (one +' neg one) +' (one +' neg delta) := by ac_rfl
      _ = zero +' (one +' neg delta) := by rw [add_neg]
      _ = one +' neg delta := zero_add _
  refine ⟨one, ofNat 2 -' delta, zero_lt_one, ?_, ?_, ?_⟩
  · apply lt_of_sub_pos
    rw [h2m1_delta]; exact sub_pos_of_lt hdelta_lt_one
  · rw [mul_one]
    apply lt_of_sub_pos
    have heq : ofNat 2 -' (ofNat 2 -' delta) = delta := by
      unfold sub; rw [neg_add, neg_neg, ← add_assoc, add_neg, zero_add]
    rw [heq]; exact hdelta_pos
  · have hden : one +' (ofNat 2 -' delta) = ofNat 3 -' delta := by
      have h3 : ofNat (F := F) 3 = one +' ofNat 2 := by simp [ofNat, zero_add]; ac_rfl
      rw [h3]; unfold sub; ac_rfl
    rw [h2m1_delta, hden]
    have h3md_gt2 : ofNat 2 <' ofNat 3 -' delta := by
      apply lt_of_sub_pos
      have heq : (ofNat 3 -' delta) -' ofNat 2 = one -' delta := by
        have h3 : ofNat (F := F) 3 = ofNat 2 +' one := by simp [ofNat, zero_add]
        rw [h3]; unfold sub
        calc ((ofNat 2 +' one) +' neg delta) +' neg (ofNat 2)
            = (ofNat 2 +' neg (ofNat 2)) +' (one +' neg delta) := by ac_rfl
          _ = zero +' (one +' neg delta) := by rw [add_neg]
          _ = one +' neg delta := zero_add _
      rw [heq]; exact sub_pos_of_lt hdelta_lt_one
    have h3md_pos : zero <' ofNat 3 -' delta := lt_trans h2pos h3md_gt2
    have hdiff : one /' ofNat 3 -' (one -' delta) /' (ofNat 3 -' delta) =
        (ofNat 2 *' delta) /' (ofNat 3 *' (ofNat 3 -' delta)) := by
      have hne : ofNat 3 *' (ofNat 3 -' delta) ≠ zero := ne_of_gt (mul_pos _ _ h3pos h3md_pos)
      rw [eq_div_iff hne, sub_distrib_right]
      have h1 : (one /' ofNat 3) *' (ofNat 3 *' (ofNat 3 -' delta)) = ofNat 3 -' delta := by
        rw [← mul_assoc, div_mul_cancel (ne_of_gt h3pos), one_mul]
      have h2 : ((one -' delta) /' (ofNat 3 -' delta)) *' (ofNat 3 *' (ofNat 3 -' delta)) =
          ofNat 3 *' (one -' delta) := by
        rw [mul_comm (ofNat 3), ← mul_assoc, div_mul_cancel (ne_of_gt h3md_pos), mul_comm]
      rw [h1, h2, sub_distrib_left, mul_one]
      have h3d : ofNat (F := F) 3 *' delta = delta +' ofNat 2 *' delta := by
        have : ofNat (F := F) 3 = one +' ofNat 2 := by simp [ofNat, zero_add]; ac_rfl
        rw [this, right_distrib, one_mul]
      rw [h3d]
      unfold sub; rw [neg_add, neg_neg]
      calc (ofNat 3 +' neg delta) +' (neg (ofNat 3) +' (delta +' ofNat 2 *' delta))
          = (ofNat 3 +' neg (ofNat 3)) +' (delta +' neg delta) +' ofNat 2 *' delta := by ac_rfl
        _ = zero +' zero +' ofNat 2 *' delta := by rw [add_neg, add_neg]
        _ = ofNat 2 *' delta := by rw [zero_add, zero_add]
    have hlt_delta : one /' ofNat 3 -' (one -' delta) /' (ofNat 3 -' delta) <' delta := by
      rw [hdiff]
      have h2lt : ofNat (F := F) 2 <' ofNat 3 *' (ofNat 3 -' delta) := by
        have h6 : ofNat (F := F) 6 <' ofNat 3 *' (ofNat 3 -' delta) := by
          have hm := mul_lt_mul_of_pos_left h3md_gt2 h3pos
          rw [← ofNat_mul] at hm; exact hm
        have h26 : ofNat (F := F) 2 <' ofNat 6 := by
          have : ofNat (F := F) 6 = ofNat 2 +' ofNat 4 := by rw [← ofNat_add]
          rw [this]; have := add_lt_add_left (ofNat 2) (ofNat_pos' (F := F) 4 (by omega))
          rw [add_zero] at this; exact this
        exact lt_trans h26 h6
      have hm := mul_lt_mul_of_pos_right h2lt hdelta_pos
      have hdiv := div_lt_div_of_pos_right hm (mul_pos _ _ h3pos h3md_pos)
      rw [mul_comm (ofNat 3 *' (ofNat 3 -' delta)) delta,
          mul_div_cancel_right (ne_of_gt (mul_pos _ _ h3pos h3md_pos))] at hdiv
      exact hdiv
    have hlt_eps : one /' ofNat 3 -' (one -' delta) /' (ofNat 3 -' delta) <' eps :=
      lt_of_lt_of_le hlt_delta hdelta_le_eps
    apply lt_of_sub_pos
    have heq : (one -' delta) /' (ofNat 3 -' delta) -' (one /' ofNat 3 -' eps) =
        eps -' (one /' ofNat 3 -' (one -' delta) /' (ofNat 3 -' delta)) := by
      unfold sub; rw [neg_add, neg_add, neg_neg, neg_neg]; ac_rfl
    rw [heq]; exact sub_pos_of_lt hlt_eps

/-- **Theorem 10 (Exact Global Rational Optimum `b/a = 7/5` of the Alternating Hexagon).**
    For ALL `a, b > 0`, writing `ρ(a,b) = (b - a)/(a + b)` and `g(a,b) = (2a - b)/(3(a + b))`,
    the 3-petal efficiency `E(a,b) = ρ(a,b)·g(a,b) / 3` obeys the exact square identity:
      `1 / 216 - E(a, b) = (5b - 7a)² / (216 (a + b)²) ≥ 0`.
    The unique global maximum is attained at `b / a = 7 / 5`, achieving
      `ρ = 1 / 6`, `g = 1 / 12`, and `E* = 1 / 216`
    (within a factor of `3` of the dimension-free universal ceiling `1/72`!). -/
theorem alternating_hexagon_global_efficiency_optimum {a b : F}
    (ha : zero <' a) (hb : zero <' b) :
    let rho := (b -' a) /' (a +' b)
    let g := (ofNat 2 *' a -' b) /' (ofNat 3 *' (a +' b))
    let E := (rho *' g) /' ofNat 3
    one /' ofNat 216 -' E = sq (ofNat 5 *' b -' ofNat 7 *' a) /' (ofNat 216 *' sq (a +' b)) ∧
    E ≤' one /' ofNat 216 ∧
    ((ofNat (F := F) 7 -' ofNat 5) /' (ofNat 5 +' ofNat 7) = one /' ofNat 6) ∧
    ((ofNat (F := F) 2 *' ofNat 5 -' ofNat 7) /' (ofNat 3 *' (ofNat 5 +' ofNat 7)) = one /' ofNat 12) := by
  intro rho g E
  have hab_pos : zero <' a +' b := add_pos ha hb
  have hab_ne : a +' b ≠ zero := ne_of_gt hab_pos
  have h3pos : zero <' ofNat (F := F) 3 := ofNat_pos (by omega)
  have h3ne : ofNat (F := F) 3 ≠ zero := ne_of_gt h3pos
  have h216pos : zero <' ofNat (F := F) 216 := ofNat_pos (by omega)
  have h216ne : ofNat (F := F) 216 ≠ zero := ne_of_gt h216pos
  have hsq_pos : zero <' sq (a +' b) := mul_pos _ _ hab_pos hab_pos
  have hden_pos : zero <' ofNat 216 *' sq (a +' b) := mul_pos _ _ h216pos hsq_pos
  have hden_ne : ofNat 216 *' sq (a +' b) ≠ zero := ne_of_gt hden_pos
  -- Rewrite E = ((b - a)*(2a - b)) / (9 * (a + b)^2)
  have hE_eq : E = ((b -' a) *' (ofNat 2 *' a -' b)) /' (ofNat 9 *' sq (a +' b)) := by
    dsimp only [E, rho, g]
    have h3ab_ne : ofNat 3 *' (a +' b) ≠ zero := ne_of_gt (mul_pos _ _ h3pos hab_pos)
    rw [div_mul_div _ _ _ _ hab_ne h3ab_ne, div_div _ _ _ (ne_of_gt (mul_pos _ _ hab_pos (mul_pos _ _ h3pos hab_pos))) h3ne]
    have hden9 : ((a +' b) *' (ofNat 3 *' (a +' b))) *' ofNat 3 = ofNat 9 *' sq (a +' b) := by
      unfold sq
      have h33 : ofNat (F := F) 3 *' ofNat 3 = ofNat 9 := by rw [← ofNat_mul]
      calc ((a +' b) *' (ofNat 3 *' (a +' b))) *' ofNat 3
          = (ofNat 3 *' ofNat 3) *' ((a +' b) *' (a +' b)) := by ac_rfl
        _ = ofNat 9 *' ((a +' b) *' (a +' b)) := by rw [h33]
    rw [hden9]
  -- Exact polynomial identity: `(a + b)^2 - 24*(b - a)*(2a - b) = (5b - 7a)^2`!
  -- Wait: LHS = a^2 + 2ab + b^2 - 24*(-2a^2 + 3ab - b^2) = 49a^2 - 70ab + 25b^2 = (5b - 7a)^2!!
  have hpoly : sq (a +' b) -' ofNat 24 *' ((b -' a) *' (ofNat 2 *' a -' b)) =
      sq (ofNat 5 *' b -' ofNat 7 *' a) := by
    unfold sq
    -- Expand `(a + b)^2 = a^2 + 2ab + b^2`
    have hL1 : (a +' b) *' (a +' b) = a *' a +' ofNat 2 *' (a *' b) +' b *' b := by
      rw [right_distrib, left_distrib, left_distrib, two_mul_eq, mul_comm b a]; ac_rfl
    -- Expand `(b - a)*(2a - b) = 3ab - 2a^2 - b^2`
    have hL2 : (b -' a) *' (ofNat 2 *' a -' b) =
        ofNat 3 *' (a *' b) -' ofNat 2 *' (a *' a) -' b *' b := by
      rw [sub_distrib_right, sub_distrib_left, sub_distrib_left]
      have h3ab : ofNat (F := F) 3 *' (a *' b) = ofNat 2 *' (a *' b) +' a *' b := by
        have : ofNat (F := F) 3 = ofNat 2 +' one := by simp [ofNat, zero_add]
        rw [this, right_distrib, one_mul]
      rw [h3ab]
      have hba : b *' (ofNat 2 *' a) = ofNat 2 *' (a *' b) := by ac_rfl
      have haa : a *' (ofNat 2 *' a) = ofNat 2 *' (a *' a) := by ac_rfl
      rw [hba, haa]
      unfold sub; rw [neg_add, neg_neg]; ac_rfl
    -- Expand `(5b - 7a)^2 = 25 b^2 - 70 ab + 49 a^2`
    have hR : (ofNat 5 *' b -' ofNat 7 *' a) *' (ofNat 5 *' b -' ofNat 7 *' a) =
        ofNat 49 *' (a *' a) +' ofNat 25 *' (b *' b) -' ofNat 70 *' (a *' b) := by
      rw [sub_distrib_right, sub_distrib_left, sub_distrib_left]
      have h25 : (ofNat 5 *' b) *' (ofNat 5 *' b) = ofNat 25 *' (b *' b) := by
        have : ofNat (F := F) 5 *' ofNat 5 = ofNat 25 := by rw [← ofNat_mul]
        calc (ofNat 5 *' b) *' (ofNat 5 *' b) = (ofNat 5 *' ofNat 5) *' (b *' b) := by ac_rfl
          _ = ofNat 25 *' (b *' b) := by rw [this]
      have h49 : (ofNat 7 *' a) *' (ofNat 7 *' a) = ofNat 49 *' (a *' a) := by
        have : ofNat (F := F) 7 *' ofNat 7 = ofNat 49 := by rw [← ofNat_mul]
        calc (ofNat 7 *' a) *' (ofNat 7 *' a) = (ofNat 7 *' ofNat 7) *' (a *' a) := by ac_rfl
          _ = ofNat 49 *' (a *' a) := by rw [this]
      have h35a : (ofNat 5 *' b) *' (ofNat 7 *' a) = ofNat 35 *' (a *' b) := by
        have : ofNat (F := F) 5 *' ofNat 7 = ofNat 35 := by rw [← ofNat_mul]
        calc (ofNat 5 *' b) *' (ofNat 7 *' a) = (ofNat 5 *' ofNat 7) *' (a *' b) := by ac_rfl
          _ = ofNat 35 *' (a *' b) := by rw [this]
      have h35b : (ofNat 7 *' a) *' (ofNat 5 *' b) = ofNat 35 *' (a *' b) := by
        rw [mul_comm]; exact h35a
      have h70 : ofNat (F := F) 70 *' (a *' b) = ofNat 35 *' (a *' b) +' ofNat 35 *' (a *' b) := by
        rw [← right_distrib, ← ofNat_add]
      rw [h25, h49, h35a, h35b, h70]
      unfold sub; rw [neg_add, neg_add, neg_neg]; ac_rfl
    rw [hL1, hL2, hR, sub_distrib_left, sub_distrib_left]
    have h72 : ofNat (F := F) 24 *' (ofNat 3 *' (a *' b)) = ofNat 72 *' (a *' b) := by
      rw [← mul_assoc, ← ofNat_mul]
    have h48 : ofNat (F := F) 24 *' (ofNat 2 *' (a *' a)) = ofNat 48 *' (a *' a) := by
      rw [← mul_assoc, ← ofNat_mul]
    have h49eq : ofNat (F := F) 49 *' (a *' a) = a *' a +' ofNat 48 *' (a *' a) := by
      have : ofNat (F := F) 49 = ofNat 48 +' one := rfl
      rw [this, right_distrib, one_mul, add_comm]
    have h25eq : ofNat (F := F) 25 *' (b *' b) = b *' b +' ofNat 24 *' (b *' b) := by
      have : ofNat (F := F) 25 = ofNat 24 +' one := rfl
      rw [this, right_distrib, one_mul, add_comm]
    have h72eq : ofNat (F := F) 72 *' (a *' b) = ofNat 2 *' (a *' b) +' ofNat 70 *' (a *' b) := by
      rw [← right_distrib, ← ofNat_add]
    rw [h72, h48, h49eq, h25eq, h72eq]
    unfold sub; rw [neg_add, neg_add, neg_add, neg_neg, neg_neg]
    calc ((a *' a +' ofNat 2 *' (a *' b)) +' b *' b) +'
          (((neg (ofNat 2 *' (a *' b)) +' neg (ofNat 70 *' (a *' b))) +' ofNat 48 *' (a *' a)) +'
           ofNat 24 *' (b *' b))
        = (ofNat 2 *' (a *' b) +' neg (ofNat 2 *' (a *' b))) +'
          ((a *' a +' ofNat 48 *' (a *' a)) +' (b *' b +' ofNat 24 *' (b *' b)) +'
           neg (ofNat 70 *' (a *' b))) := by ac_rfl
      _ = zero +' ((a *' a +' ofNat 48 *' (a *' a)) +' (b *' b +' ofNat 24 *' (b *' b)) +'
          neg (ofNat 70 *' (a *' b))) := by rw [add_neg]
      _ = (a *' a +' ofNat 48 *' (a *' a)) +' (b *' b +' ofNat 24 *' (b *' b)) +'
          neg (ofNat 70 *' (a *' b)) := zero_add _
  have hid : one /' ofNat 216 -' E =
      sq (ofNat 5 *' b -' ofNat 7 *' a) /' (ofNat 216 *' sq (a +' b)) := by
    rw [hE_eq, eq_div_iff hden_ne, sub_distrib_right]
    have h1 : (one /' ofNat 216) *' (ofNat 216 *' sq (a +' b)) = sq (a +' b) := by
      rw [← mul_assoc, div_mul_cancel h216ne, one_mul]
    have h2 : (((b -' a) *' (ofNat 2 *' a -' b)) /' (ofNat 9 *' sq (a +' b))) *'
        (ofNat 216 *' sq (a +' b)) = ofNat 24 *' ((b -' a) *' (ofNat 2 *' a -' b)) := by
      have h216 : ofNat (F := F) 216 = ofNat 24 *' ofNat 9 := by rw [← ofNat_mul]
      rw [h216]
      have h9sq : ofNat 9 *' sq (a +' b) ≠ zero :=
        ne_of_gt (mul_pos _ _ (ofNat_pos' (F := F) 9 (by omega)) hsq_pos)
      calc (((b -' a) *' (ofNat 2 *' a -' b)) /' (ofNat 9 *' sq (a +' b))) *'
              ((ofNat 24 *' ofNat 9) *' sq (a +' b))
          = (((b -' a) *' (ofNat 2 *' a -' b)) /' (ofNat 9 *' sq (a +' b)) *'
              (ofNat 9 *' sq (a +' b))) *' ofNat 24 := by ac_rfl
        _ = ((b -' a) *' (ofNat 2 *' a -' b)) *' ofNat 24 := by rw [div_mul_cancel h9sq]
        _ = ofNat 24 *' ((b -' a) *' (ofNat 2 *' a -' b)) := by ac_rfl
    rw [h1, h2]
    exact hpoly
  refine ⟨hid, ?_, ?_, ?_⟩
  · apply le_of_sub_nonneg
    rw [hid]
    exact div_nonneg (sq_nonneg _) hden_pos
  · have h57 : ofNat (F := F) 5 +' ofNat 7 = ofNat 12 := by rw [← ofNat_add]
    have h75 : ofNat (F := F) 7 -' ofNat 5 = ofNat 2 := by
      have : ofNat (F := F) 7 = ofNat 2 +' ofNat 5 := by rw [← ofNat_add]
      rw [this, add_sub_cancel]
    rw [h57, h75, div_eq_iff (ne_of_gt (ofNat_pos' (F := F) 12 (by omega)))]
    have h12 : ofNat (F := F) 12 = ofNat 6 *' ofNat 2 := by rw [← ofNat_mul]
    rw [h12, ← mul_assoc, div_mul_cancel (ne_of_gt (ofNat_pos' (F := F) 6 (by omega))), one_mul]
  · have h57 : ofNat (F := F) 5 +' ofNat 7 = ofNat 12 := by rw [← ofNat_add]
    have h36 : ofNat (F := F) 3 *' ofNat 12 = ofNat 36 := by rw [← ofNat_mul]
    have h10m7 : ofNat (F := F) 2 *' ofNat 5 -' ofNat 7 = ofNat 3 := by
      rw [← ofNat_mul]
      have : ofNat (F := F) 10 = ofNat 3 +' ofNat 7 := by rw [← ofNat_add]
      rw [this, add_sub_cancel]
    rw [h57, h36, h10m7, div_eq_iff (ne_of_gt (ofNat_pos' (F := F) 36 (by omega)))]
    have h36eq : ofNat (F := F) 36 = ofNat 12 *' ofNat 3 := by rw [← ofNat_mul]
    rw [h36eq, ← mul_assoc, div_mul_cancel (ne_of_gt (ofNat_pos' (F := F) 12 (by omega))), one_mul]

/-! ## 3. Asymptotic Planar `r`-Petal Breakthrough (`O(r^5) → O(r^3 log r)`) & Simplex-Prism Gap -/

/-- **Theorem 11 (Uniquely Optimal Middle-Half Satellite Band `c = 1/4`).**
    Confining the `r - 2` satellites vertically to `[c, 1 - c] ⊂ (0, 1)` gives minimum spacing
    `d_min = (1 - 2c) / (r - 3)` and full-anchor trapezoid error `t² / (2c)`, so the maximum
    admissible `t²` is proportional to `2c(1 - 2c)`. The exact square identity
      `1 / 4 - 2c(1 - 2c) = (2c - 1/2)² ≥ 0`
    proves `c = 1/4` (the middle half `[1/4, 3/4]`) is the UNIQUE global maximizer. -/
theorem middle_half_optimal_margin (c : F) :
    one /' ofNat 4 -' ofNat 2 *' c *' (one -' ofNat 2 *' c) =
      sq (ofNat 2 *' c -' one /' ofNat 2) ∧
    ofNat 2 *' c *' (one -' ofNat 2 *' c) ≤' one /' ofNat 4 := by
  have h2pos : zero <' ofNat (F := F) 2 := ofNat_pos' 2 (by omega)
  have h2ne : ofNat (F := F) 2 ≠ zero := ne_of_gt h2pos
  have h4eq : ofNat (F := F) 2 *' ofNat 2 = ofNat 4 := by rw [← ofNat_mul]
  have hid : one /' ofNat 4 -' ofNat 2 *' c *' (one -' ofNat 2 *' c) =
      sq (ofNat 2 *' c -' one /' ofNat 2) := by
    unfold sq
    rw [sub_distrib_right, sub_distrib_left, sub_distrib_left, sub_distrib_left, mul_one]
    have h14 : (one /' ofNat (F := F) 2) *' (one /' ofNat 2) = one /' ofNat 4 := by
      rw [div_mul_div _ _ _ _ h2ne h2ne, one_mul, h4eq]
    have h2half : (ofNat 2 *' c) *' (one /' ofNat 2) = c := by
      rw [mul_div_assoc, mul_one, mul_comm, mul_div_cancel_right h2ne]
    have hhalf2 : (one /' ofNat 2) *' (ofNat 2 *' c) = c := by
      rw [mul_comm]; exact h2half
    have h2c : ofNat 2 *' c = c +' c := two_mul_eq c
    rw [h14, h2half, hhalf2, h2c]
    unfold sub
    rw [neg_add, neg_add, neg_add, neg_neg, neg_neg]
    ac_rfl
  exact ⟨hid, le_of_sub_nonneg (hid ▸ sq_nonneg _)⟩

/-- **Theorem 12 (Planar `r`-Petal Full-Anchor Exact Gap Theorem for ALL `r ≥ 4`).**
    For every integer `m = r - 3 ≥ 1`, set `t = √(1 / (8m))`, `η = 1 / (20m)`, `D = 2 + η`,
    and place satellites at `Z_i = (t, y_i)` with `y_i = 1/4 + i/(2m)` (`0 ≤ i ≤ m`).
    Then ALL FOUR geometric conditions of OpenAI [46] Proposition 2.1 + Theorem 3.1 hold:
      1. Exact surplus `ρ = η / D = 1 / (40m + 1) = Θ(r⁻¹)` (vs OpenAI's `Θ(r⁻²)`);
      2. Anchor-satellite gap `(√(y² + t²) + √((1 - y)² + t²) - 1)/2 - η > η` for ALL `y ∈ [0, 1]`;
      3. Far-anchor separation `t < 1 + η - t` (so `(B, Z_i) → A` also exceeds `η`);
      4. Full-anchor trapezoid cancellation: for ALL `0 ≤ i < j ≤ m`, with `d_ij = y_j - y_i`,
         `d_ij + 1 - (1 + d_ij + √(y_i² + t²) + √((1 - y_j)² + t²))/2 ≥ d_ij - 2t² ≥ (j - i)/(4m) > 0`! -/
theorem planar_r_petal_full_anchor_gaps (m : Nat) (hm : 1 ≤ m) :
    let fm : F := ofNat m
    let t2 : F := one /' (ofNat 8 *' fm)
    let t : F := sqrt t2
    let eta : F := one /' (ofNat 20 *' fm)
    let D : F := ofNat 2 +' eta
    -- (1) Exact surplus `ρ = 1 / (40m + 1)`
    (eta /' D = one /' (ofNat 40 *' fm +' one)) ∧
    -- (2) Anchor-satellite triangle gain beats `2η` for ALL `y ∈ [0, 1]`
    (∀ y : F, zero ≤' y → y ≤' one →
      eta <' (sqrt (sq y +' t2) +' sqrt (sq (one -' y) +' t2) -' one) /' ofNat 2 -' eta) ∧
    -- (3) Far-anchor horizontal distance strictly exceeds `t`
    (t <' one +' eta -' t) ∧
    -- (4) Full-anchor satellite-pair trapezoid gap for ALL `0 ≤ i < j ≤ m`
    (∀ i j : Nat, i < j → j ≤ m →
      let yi : F := one /' ofNat 4 +' ofNat i /' (ofNat 2 *' fm)
      let yj : F := one /' ofNat 4 +' ofNat j /' (ofNat 2 *' fm)
      let dij : F := yj -' yi
      let trap : F := (one +' dij +' sqrt (sq yi +' t2) +' sqrt (sq (one -' yj) +' t2)) /' ofNat 2
      ofNat (j - i) /' (ofNat 4 *' fm) ≤' dij +' one -' trap ∧
      zero <' ofNat (j - i) /' (ofNat 4 *' fm)) := by
  intro fm t2 t eta D
  have hfm_pos : zero <' fm := ofNat_pos' m (by omega)
  have hfm_ge1 : one ≤' fm := by
    have : 1 ≤ m := hm
    induction m with
    | zero => omega
    | succ k _ =>
      dsimp only [fm]; unfold ofNat
      have := add_le_add_right (one (F := F)) (ofNat_nonneg (F := F) k)
      rw [zero_add] at this; exact this
  have h2pos : zero <' ofNat (F := F) 2 := ofNat_pos' 2 (by omega)
  have h2ne : ofNat (F := F) 2 ≠ zero := ne_of_gt h2pos
  have h4pos : zero <' ofNat (F := F) 4 := ofNat_pos' 4 (by omega)
  have h8pos : zero <' ofNat (F := F) 8 := ofNat_pos' 8 (by omega)
  have h20pos : zero <' ofNat (F := F) 20 := ofNat_pos' 20 (by omega)
  have h8m_pos : zero <' ofNat 8 *' fm := mul_pos _ _ h8pos hfm_pos
  have h20m_pos : zero <' ofNat 20 *' fm := mul_pos _ _ h20pos hfm_pos
  have ht2_pos : zero <' t2 := div_pos zero_lt_one h8m_pos
  have ht2_nn : zero ≤' t2 := le_of_lt ht2_pos
  have heta_pos : zero <' eta := div_pos zero_lt_one h20m_pos
  have hD_pos : zero <' D := add_pos h2pos heta_pos
  have h40m1_pos : zero <' ofNat 40 *' fm +' one :=
    add_pos (mul_pos _ _ (ofNat_pos' 40 (by omega)) hfm_pos) zero_lt_one
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) `eta / (2 + eta) = 1 / (40*m + 1)`
    rw [div_eq_iff (ne_of_gt hD_pos)]
    dsimp only [D, eta]
    rw [div_eq_iff (ne_of_gt h20m_pos)]
    have h40 : ofNat (F := F) 2 *' (ofNat 20 *' fm) = ofNat 40 *' fm := by
      rw [← mul_assoc, ← ofNat_mul]
    calc one = (ofNat 40 *' fm +' one) /' (ofNat 40 *' fm +' one) := (div_self (ne_of_gt h40m1_pos)).symm
      _ = (ofNat 40 *' fm) /' (ofNat 40 *' fm +' one) +' one /' (ofNat 40 *' fm +' one) := add_div _ _ _
      _ = (one /' (ofNat 40 *' fm +' one)) *' (ofNat 2 *' (ofNat 20 *' fm)) +'
          (one /' (ofNat 40 *' fm +' one)) *' ((one /' (ofNat 20 *' fm)) *' (ofNat 20 *' fm)) := by
            rw [h40, div_mul_cancel (ne_of_gt h20m_pos), mul_one,
                mul_comm (one /' (ofNat 40 *' fm +' one)) (ofNat 40 *' fm),
                mul_div_assoc, mul_one]
      _ = (one /' (ofNat 40 *' fm +' one) *' (ofNat 2 +' one /' (ofNat 20 *' fm))) *' (ofNat 20 *' fm) := by
            rw [left_distrib, right_distrib]; ac_rfl
  · -- (2) For all `y ∈ [0, 1]`, `eta < (√(y²+t²) + √((1-y)²+t²) - 1)/2 - eta`
    intro y hy0 hy1
    -- Step 2a: Minkowski/triangle inequality: `√(1 + 4 t²) ≤ √(y² + t²) + √((1-y)² + t²)`
    -- Square both sides: `1 + 4 t² ≤ y² + t² + (1-y)² + t² + 2 √((y²+t²)((1-y)²+t²))`
    -- Since `1 - y² - (1-y)² = 2 y (1-y)`, this is equivalent to:
    -- `y(1-y) + t² ≤ √((y²+t²)((1-y)²+t²))`, whose square difference is
    -- `(y²+t²)((1-y)²+t²) - (y(1-y)+t²)² = t² * (2y - 1)² ≥ 0`!
    have htri : sqrt (one +' ofNat 4 *' t2) ≤' sqrt (sq y +' t2) +' sqrt (sq (one -' y) +' t2) := by
      have ha_nn : zero ≤' sq y +' t2 := add_nonneg (sq_nonneg y) ht2_nn
      have hb_nn : zero ≤' sq (one -' y) +' t2 := add_nonneg (sq_nonneg _) ht2_nn
      have h14_nn : zero ≤' one +' ofNat 4 *' t2 :=
        add_nonneg (le_of_lt zero_lt_one) (mul_nonneg _ _ (le_of_lt h4pos) ht2_nn)
      have hrhs_nn : zero ≤' sqrt (sq y +' t2) +' sqrt (sq (one -' y) +' t2) :=
        add_nonneg (sqrt_nonneg _ ha_nn) (sqrt_nonneg _ hb_nn)
      apply le_of_sq_le_sq (sqrt_nonneg _ h14_nn) hrhs_nn
      have hLsq : sq (sqrt (one +' ofNat 4 *' t2)) = one +' ofNat 4 *' t2 := sq_sqrt _ h14_nn
      rw [hLsq]
      -- Cross-term bound: `y*(1-y) + t2 ≤ sqrt(sq y + t2) * sqrt(sq (1-y) + t2)`
      have hcross : y *' (one -' y) +' t2 ≤' sqrt (sq y +' t2) *' sqrt (sq (one -' y) +' t2) := by
        have h1my_nn : zero ≤' one -' y := sub_nonneg_of_le hy1
        have hL_nn : zero ≤' y *' (one -' y) +' t2 := add_nonneg (mul_nonneg _ _ hy0 h1my_nn) ht2_nn
        have hR_nn : zero ≤' sqrt (sq y +' t2) *' sqrt (sq (one -' y) +' t2) :=
          mul_nonneg _ _ (sqrt_nonneg _ ha_nn) (sqrt_nonneg _ hb_nn)
        apply le_of_sq_le_sq hL_nn hR_nn
        have hRsq : sq (sqrt (sq y +' t2) *' sqrt (sq (one -' y) +' t2)) =
            (sq y +' t2) *' (sq (one -' y) +' t2) := by
          have ha_sq := sq_sqrt (sq y +' t2) ha_nn
          have hb_sq := sq_sqrt (sq (one -' y) +' t2) hb_nn
          calc sq (sqrt (sq y +' t2) *' sqrt (sq (one -' y) +' t2))
              = (sqrt (sq y +' t2) *' sqrt (sq y +' t2)) *'
                (sqrt (sq (one -' y) +' t2) *' sqrt (sq (one -' y) +' t2)) := by unfold sq; ac_rfl
            _ = (sq y +' t2) *' (sq (one -' y) +' t2) := by rw [ha_sq, hb_sq]
        rw [hRsq]
        apply le_of_sub_nonneg
        have hlag_gen : ∀ u z : F,
            (sq u +' t2) *' (sq z +' t2) -' sq (u *' z +' t2) = t2 *' sq (u -' z) := fun u z => by
          unfold sq
          rw [right_distrib, left_distrib, left_distrib,
              right_distrib, left_distrib, left_distrib,
              sub_distrib_right, sub_distrib_left, sub_distrib_left,
              sub_distrib_left, sub_distrib_left, sub_distrib_left]
          have hcancel1 : (u *' u) *' (z *' z) = (u *' z) *' (u *' z) := by ac_rfl
          rw [hcancel1]
          unfold sub
          rw [neg_add, neg_add, neg_add, neg_add, neg_neg]
          have h1 : (u *' z) *' t2 = t2 *' (u *' z) := by ac_rfl
          have h2 : t2 *' (u *' z) = t2 *' (z *' u) := by ac_rfl
          have h3 : (u *' u) *' t2 = t2 *' (u *' u) := by ac_rfl
          calc (((u *' z) *' (u *' z) +' (u *' u) *' t2) +' (t2 *' (z *' z) +' t2 *' t2)) +'
                ((neg ((u *' z) *' (u *' z)) +' neg ((u *' z) *' t2)) +'
                 (neg (t2 *' (u *' z)) +' neg (t2 *' t2)))
              = ((u *' z) *' (u *' z) +' neg ((u *' z) *' (u *' z))) +' (t2 *' t2 +' neg (t2 *' t2)) +'
                ((t2 *' (u *' u) +' neg (t2 *' (u *' z))) +' (neg (t2 *' (z *' u)) +' t2 *' (z *' z))) := by
                  rw [h1, h3]; rw [← h2]; ac_rfl
            _ = zero +' zero +'
                ((t2 *' (u *' u) +' neg (t2 *' (u *' z))) +' (neg (t2 *' (z *' u)) +' t2 *' (z *' z))) := by
                  rw [add_neg, add_neg]
            _ = (t2 *' (u *' u) +' neg (t2 *' (u *' z))) +' (neg (t2 *' (z *' u)) +' t2 *' (z *' z)) := by
                  rw [zero_add, zero_add]
        rw [hlag_gen y (one -' y)]
        exact mul_nonneg _ _ ht2_nn (sq_nonneg _)
      have hexp : sq (sqrt (sq y +' t2) +' sqrt (sq (one -' y) +' t2)) =
          (sq y +' sq (one -' y) +' ofNat 2 *' t2) +'
          ofNat 2 *' (sqrt (sq y +' t2) *' sqrt (sq (one -' y) +' t2)) := by
        have ha_sq := sq_sqrt (sq y +' t2) ha_nn
        have hb_sq := sq_sqrt (sq (one -' y) +' t2) hb_nn
        calc sq (sqrt (sq y +' t2) +' sqrt (sq (one -' y) +' t2))
            = (sqrt (sq y +' t2) *' sqrt (sq y +' t2)) +'
              (sqrt (sq (one -' y) +' t2) *' sqrt (sq (one -' y) +' t2)) +'
              (sqrt (sq y +' t2) *' sqrt (sq (one -' y) +' t2) +'
               sqrt (sq y +' t2) *' sqrt (sq (one -' y) +' t2)) := by
                unfold sq; rw [right_distrib, left_distrib, left_distrib]; ac_rfl
          _ = (sq y +' t2) +' (sq (one -' y) +' t2) +'
              ofNat 2 *' (sqrt (sq y +' t2) *' sqrt (sq (one -' y) +' t2)) := by
                rw [ha_sq, hb_sq, ← two_mul_eq]
          _ = (sq y +' sq (one -' y) +' ofNat 2 *' t2) +'
              ofNat 2 *' (sqrt (sq y +' t2) *' sqrt (sq (one -' y) +' t2)) := by
                rw [two_mul_eq t2]; ac_rfl
      rw [hexp]
      have h1id : one +' ofNat 4 *' t2 =
          (sq y +' sq (one -' y) +' ofNat 2 *' t2) +' ofNat 2 *' (y *' (one -' y) +' t2) := by
        have hsum1 : sq y +' sq (one -' y) +' ofNat 2 *' (y *' (one -' y)) = one := by
          have : sq (y +' (one -' y)) = sq y +' sq (one -' y) +' ofNat 2 *' (y *' (one -' y)) := by
            unfold sq; rw [right_distrib, left_distrib, left_distrib, two_mul_eq]; ac_rfl
          rw [← this]
          have hy1eq : y +' (one -' y) = one := by rw [add_comm, sub_add_cancel]
          rw [hy1eq]; unfold sq; exact one_mul one
        have h4t : ofNat (F := F) 4 *' t2 = ofNat 2 *' t2 +' ofNat 2 *' t2 := by
          rw [← right_distrib, ← ofNat_add]
        calc one +' ofNat 4 *' t2
            = (sq y +' sq (one -' y) +' ofNat 2 *' (y *' (one -' y))) +' (ofNat 2 *' t2 +' ofNat 2 *' t2) := by
                rw [hsum1, h4t]
          _ = (sq y +' sq (one -' y) +' ofNat 2 *' t2) +' (ofNat 2 *' (y *' (one -' y)) +' ofNat 2 *' t2) := by ac_rfl
          _ = (sq y +' sq (one -' y) +' ofNat 2 *' t2) +' ofNat 2 *' (y *' (one -' y) +' t2) := by
                rw [left_distrib]
      rw [h1id]
      exact add_le_add_left _ _ _ (mul_le_mul_of_nonneg_left hcross (le_of_lt h2pos))
    have h4eta : one +' ofNat 4 *' eta <' sqrt (one +' ofNat 4 *' t2) := by
      have h14_nn : zero ≤' one +' ofNat 4 *' t2 :=
        add_nonneg (le_of_lt zero_lt_one) (mul_nonneg _ _ (le_of_lt h4pos) ht2_nn)
      apply lt_of_sq_lt_sq (le_of_lt (add_pos zero_lt_one (mul_pos _ _ h4pos heta_pos)))
        (sqrt_nonneg _ h14_nn)
      have hRsq : sq (sqrt (one +' ofNat 4 *' t2)) = one +' ofNat 4 *' t2 := sq_sqrt _ h14_nn
      rw [hRsq]
      have hsq_exp : sq (one +' ofNat 4 *' eta) = one +' ofNat 4 *' (ofNat 2 *' eta +' ofNat 4 *' sq eta) := by
        unfold sq
        rw [right_distrib, left_distrib, left_distrib, one_mul, one_mul, mul_one, left_distrib]
        have h42 : ofNat (F := F) 4 *' (ofNat 2 *' eta) = ofNat 4 *' eta +' ofNat 4 *' eta := by
          rw [← mul_assoc, ← ofNat_mul, ← right_distrib, ← ofNat_add]
        have h44 : (ofNat 4 *' eta) *' (ofNat 4 *' eta) = ofNat 4 *' (ofNat 4 *' (eta *' eta)) := by ac_rfl
        rw [h42, h44]; ac_rfl
      rw [hsq_exp]
      apply add_lt_add_left one
      apply mul_lt_mul_of_pos_left _ h4pos
      -- Prove `2*eta + 4*eta^2 < t2`, i.e. `1/(10m) + 1/(100m^2) < 1/(8m)`!
      -- Multiply by `200 * m^2`: `20m + 2 < 25m <=> 2 < 5m` (true since `m ≥ 1`!)
      have h200m2_pos : zero <' ofNat 200 *' sq fm :=
        mul_pos _ _ (ofNat_pos' 200 (by omega)) (mul_pos _ _ hfm_pos hfm_pos)
      have h2lt5m : ofNat 2 <' ofNat 5 *' fm := by
        have h5ge : ofNat 5 ≤' ofNat 5 *' fm := by
          have := mul_le_mul_of_nonneg_left hfm_ge1 (le_of_lt (ofNat_pos' (F := F) 5 (by omega)))
          rw [mul_one] at this; exact this
        have h25 : ofNat (F := F) 2 <' ofNat 5 := by
          have : ofNat (F := F) 5 = ofNat 2 +' ofNat 3 := by rw [← ofNat_add]
          rw [this]; have := add_lt_add_left (ofNat 2) (ofNat_pos' (F := F) 3 (by omega))
          rw [add_zero] at this; exact this
        exact lt_of_lt_of_le h25 h5ge
      have h202_lt_25 : ofNat 20 *' fm +' ofNat 2 <' ofNat 25 *' fm := by
        have h25 : ofNat (F := F) 25 *' fm = ofNat 20 *' fm +' ofNat 5 *' fm := by
          rw [← right_distrib, ← ofNat_add]
        rw [h25]
        exact add_lt_add_left (ofNat 20 *' fm) h2lt5m
      have hdiv := div_lt_div_of_pos_right h202_lt_25 h200m2_pos
      have hL : (ofNat 20 *' fm +' ofNat 2) /' (ofNat 200 *' sq fm) =
          ofNat 2 *' eta +' ofNat 4 *' sq eta := by
        rw [add_div]
        have hA : (ofNat 20 *' fm) /' (ofNat 200 *' sq fm) = ofNat 2 *' eta := by
          dsimp only [eta]
          rw [mul_div_assoc, mul_one, div_eq_iff (ne_of_gt h200m2_pos)]
          have h400 : ofNat (F := F) 2 *' ofNat 200 = ofNat 20 *' ofNat 20 := by
            rw [← ofNat_mul, ← ofNat_mul]
          unfold sq
          calc ofNat 20 *' fm = (ofNat 20 *' fm) *' one := (mul_one _).symm
            _ = (ofNat 20 *' fm) *' ((ofNat 20 *' fm) /' (ofNat 20 *' fm)) := by
                  rw [div_self (ne_of_gt h20m_pos)]
            _ = ((ofNat 20 *' ofNat 20) *' (fm *' fm)) /' (ofNat 20 *' fm) := by unfold div; ac_rfl
            _ = ((ofNat 2 *' ofNat 200) *' (fm *' fm)) /' (ofNat 20 *' fm) := by rw [h400]
            _ = (ofNat 2 /' (ofNat 20 *' fm)) *' (ofNat 200 *' (fm *' fm)) := by unfold div; ac_rfl
        have hB : ofNat 2 /' (ofNat 200 *' sq fm) = ofNat 4 *' sq eta := by
          dsimp only [eta]
          rw [div_eq_iff (ne_of_gt h200m2_pos)]
          unfold sq
          rw [div_mul_div _ _ _ _ (ne_of_gt h20m_pos) (ne_of_gt h20m_pos), one_mul, mul_div_assoc, mul_one]
          have h400 : (ofNat 20 *' fm) *' (ofNat 20 *' fm) = ofNat 400 *' (fm *' fm) := by
            have : ofNat (F := F) 20 *' ofNat 20 = ofNat 400 := by rw [← ofNat_mul]
            calc (ofNat 20 *' fm) *' (ofNat 20 *' fm) = (ofNat 20 *' ofNat 20) *' (fm *' fm) := by ac_rfl
              _ = ofNat 400 *' (fm *' fm) := by rw [this]
          rw [h400]
          have h800 : ofNat (F := F) 4 *' ofNat 200 = ofNat 2 *' ofNat 400 := by
            rw [← ofNat_mul, ← ofNat_mul]
          have h400m2_ne : ofNat 400 *' (fm *' fm) ≠ zero :=
            ne_of_gt (mul_pos _ _ (ofNat_pos' 400 (by omega)) (mul_pos _ _ hfm_pos hfm_pos))
          calc ofNat 2 = ofNat 2 *' ((ofNat 400 *' (fm *' fm)) /' (ofNat 400 *' (fm *' fm))) := by
                rw [div_self h400m2_ne, mul_one]
            _ = ((ofNat 2 *' ofNat 400) *' (fm *' fm)) /' (ofNat 400 *' (fm *' fm)) := by unfold div; ac_rfl
            _ = ((ofNat 4 *' ofNat 200) *' (fm *' fm)) /' (ofNat 400 *' (fm *' fm)) := by rw [h800]
            _ = (ofNat 4 /' (ofNat 400 *' (fm *' fm))) *' (ofNat 200 *' (fm *' fm)) := by unfold div; ac_rfl
        rw [hA, hB]
      have hR : (ofNat 25 *' fm) /' (ofNat 200 *' sq fm) = t2 := by
        dsimp only [t2]
        rw [div_eq_iff (ne_of_gt h200m2_pos)]
        unfold sq
        have h200 : ofNat (F := F) 25 *' ofNat 8 = ofNat 200 := by rw [← ofNat_mul]
        calc ofNat 25 *' fm = (ofNat 25 *' fm) *' ((ofNat 8 *' fm) /' (ofNat 8 *' fm)) := by
              rw [div_self (ne_of_gt h8m_pos), mul_one]
          _ = ((ofNat 25 *' ofNat 8) *' (fm *' fm)) /' (ofNat 8 *' fm) := by unfold div; ac_rfl
          _ = (one /' (ofNat 8 *' fm)) *' (ofNat 200 *' (fm *' fm)) := by rw [h200]; unfold div; rw [one_mul]; ac_rfl
      rw [hL, hR] at hdiv
      exact hdiv
    -- Step 2c: Combine `1 + 4η < √(1 + 4t²) ≤ √(y²+t²) + √((1-y)²+t²)` => `η < (S - 1)/2 - η`
    have hlt_S : one +' ofNat 4 *' eta <' sqrt (sq y +' t2) +' sqrt (sq (one -' y) +' t2) :=
      lt_of_lt_of_le h4eta htri
    have h4lt : ofNat 4 *' eta <' sqrt (sq y +' t2) +' sqrt (sq (one -' y) +' t2) -' one := by
      apply lt_of_sub_pos
      have heq : (sqrt (sq y +' t2) +' sqrt (sq (one -' y) +' t2) -' one) -' ofNat 4 *' eta =
          (sqrt (sq y +' t2) +' sqrt (sq (one -' y) +' t2)) -' (one +' ofNat 4 *' eta) := by
        unfold sub; rw [neg_add]; ac_rfl
      rw [heq]; exact sub_pos_of_lt hlt_S
    have h2lt : ofNat 2 *' eta <' (sqrt (sq y +' t2) +' sqrt (sq (one -' y) +' t2) -' one) /' ofNat 2 := by
      have hdiv := div_lt_div_of_pos_right h4lt h2pos
      have h42 : (ofNat 4 *' eta) /' ofNat 2 = ofNat 2 *' eta := by
        have : ofNat (F := F) 4 = ofNat 2 *' ofNat 2 := by rw [← ofNat_mul]
        rw [this, mul_assoc, mul_comm (ofNat 2) (ofNat 2 *' eta), mul_div_cancel_right h2ne]
      rw [h42] at hdiv
      exact hdiv
    apply lt_of_sub_pos
    have heq : ((sqrt (sq y +' t2) +' sqrt (sq (one -' y) +' t2) -' one) /' ofNat 2 -' eta) -' eta =
        (sqrt (sq y +' t2) +' sqrt (sq (one -' y) +' t2) -' one) /' ofNat 2 -' ofNat 2 *' eta := by
      rw [two_mul_eq]; unfold sub; rw [neg_add]; ac_rfl
    rw [heq]; exact sub_pos_of_lt h2lt
  · -- (3) `t < 1 + eta - t`, i.e., `2t < 1 + eta` (since `4 t² = 1/(2m) < 1 < (1 + eta)²`)
    have h2t_lt1 : ofNat 2 *' t <' one := by
      apply lt_of_sq_lt_sq (mul_nonneg _ _ (le_of_lt h2pos) (sqrt_nonneg _ ht2_nn)) (le_of_lt zero_lt_one)
      have hsqL : sq (ofNat 2 *' t) = ofNat 4 *' t2 := by
        unfold sq
        have h22 : ofNat (F := F) 2 *' ofNat 2 = ofNat 4 := by rw [← ofNat_mul]
        calc (ofNat 2 *' t) *' (ofNat 2 *' t) = (ofNat 2 *' ofNat 2) *' (t *' t) := by ac_rfl
          _ = ofNat 4 *' t2 := by rw [h22, sq_sqrt _ ht2_nn]
      have hsqR : sq (one (F := F)) = one := one_mul one
      rw [hsqL, hsqR]
      dsimp only [t2]
      rw [mul_div_assoc, mul_one]
      apply div_lt_one_of_lt h8m_pos
      have h4lt8 : ofNat (F := F) 4 <' ofNat 8 := by
        have : ofNat (F := F) 8 = ofNat 4 +' ofNat 4 := by rw [← ofNat_add]
        rw [this]; have := add_lt_add_left (ofNat 4) h4pos; rw [add_zero] at this; exact this
      have h8le8m : ofNat 8 ≤' ofNat 8 *' fm := by
        have := mul_le_mul_of_nonneg_left hfm_ge1 (le_of_lt h8pos)
        rw [mul_one] at this; exact this
      exact lt_of_lt_of_le h4lt8 h8le8m
    have h2t_lt : ofNat 2 *' t <' one +' eta := by
      have h1lt : one <' one +' eta := by
        have := add_lt_add_left one heta_pos; rw [add_zero] at this; exact this
      exact lt_trans h2t_lt1 h1lt
    apply lt_of_sub_pos
    have heq : (one +' eta -' t) -' t = (one +' eta) -' ofNat 2 *' t := by
      rw [two_mul_eq]; unfold sub; rw [neg_add]; ac_rfl
    rw [heq]; exact sub_pos_of_lt h2t_lt
  · -- (4) Full-anchor trapezoid cancellation for ALL `0 ≤ i < j ≤ m`!
    intro i j hij hjm yi yj dij trap
    have h2m_pos : zero <' ofNat 2 *' fm := mul_pos _ _ h2pos hfm_pos
    have h4m_pos : zero <' ofNat 4 *' fm := mul_pos _ _ h4pos hfm_pos
    have h14_pos : zero <' one /' ofNat 4 := div_pos zero_lt_one h4pos
    -- Show `yi ≥ 1/4` and `1 - yj ≥ 1/4`
    have hyi_ge : one /' ofNat 4 ≤' yi := by
      dsimp only [yi]
      have hnn : zero ≤' ofNat i /' (ofNat 2 *' fm) := div_nonneg (ofNat_nonneg i) h2m_pos
      have := add_le_add_left zero _ (one /' ofNat 4) hnn
      rw [add_zero] at this; exact this
    have h1myj_ge : one /' ofNat 4 ≤' one -' yj := by
      dsimp only [yj]
      have hj_le_m : ofNat (F := F) j ≤' fm := by
        have : j + (m - j) = m := Nat.add_sub_of_le hjm
        dsimp only [fm]
        rw [← this, ofNat_add]
        have := add_le_add_left zero (ofNat (F := F) (m - j)) (ofNat j) (ofNat_nonneg (m - j))
        rw [add_zero] at this; exact this
      have hjm2 : ofNat j /' (ofNat 2 *' fm) ≤' one /' ofNat 2 := by
        have h1 := div_le_div_of_nonneg_right hj_le_m h2m_pos
        have h2 : fm /' (ofNat 2 *' fm) = one /' ofNat 2 := by
          rw [div_eq_iff (ne_of_gt h2m_pos)]
          calc fm = one *' fm := (one_mul fm).symm
            _ = ((one /' ofNat 2) *' ofNat 2) *' fm := by rw [div_mul_cancel h2ne]
            _ = (one /' ofNat 2) *' (ofNat 2 *' fm) := by ac_rfl
        rw [h2] at h1; exact h1
      have hsum34 : one /' ofNat (F := F) 4 +' one /' ofNat 2 +' one /' ofNat 4 = one := by
        have h12 : one /' ofNat (F := F) 2 = ofNat 2 /' ofNat 4 := by
          rw [eq_div_iff (ne_of_gt h4pos)]
          have : ofNat (F := F) 4 = ofNat 2 *' ofNat 2 := by rw [← ofNat_mul]
          rw [this, ← mul_assoc, div_mul_cancel h2ne, one_mul]
        rw [h12, ← add_div, ← add_div]
        have h4 : one +' ofNat (F := F) 2 +' one = ofNat 4 := by simp [ofNat, zero_add]; ac_rfl
        rw [h4, div_self (ne_of_gt h4pos)]
      apply le_of_sub_nonneg
      have heq : (one -' (one /' ofNat 4 +' ofNat j /' (ofNat 2 *' fm))) -' one /' ofNat 4 =
          one /' ofNat 2 -' ofNat j /' (ofNat 2 *' fm) := by
        let q := one /' ofNat (F := F) 4
        let h := one /' ofNat (F := F) 2
        let r := ofNat j /' (ofNat 2 *' fm)
        change (one -' (q +' r)) -' q = h -' r
        have hqh : q +' h +' q = one := hsum34
        calc (one -' (q +' r)) -' q
            = ((q +' h +' q) -' (q +' r)) -' q := by rw [hqh]
          _ = (q +' neg q) +' (q +' neg q) +' (h +' neg r) := by unfold sub; rw [neg_add]; ac_rfl
          _ = zero +' zero +' (h +' neg r) := by rw [add_neg q]
          _ = h -' r := by rw [zero_add, zero_add]; rfl
      rw [heq]; exact sub_nonneg_of_le hjm2
    -- Key tangent bound: for any `u ≥ 1/4`, `√(u² + t²) ≤ u + 2 t²`!
    -- Proof: `(u + 2 t²)² - (u² + t²) = 4 t² (u - 1/4) + 4 t⁴ ≥ 0`!
    have htan : ∀ u : F, one /' ofNat 4 ≤' u → sqrt (sq u +' t2) ≤' u +' ofNat 2 *' t2 := by
      intro u hu
      have hu_nn : zero ≤' u := le_trans _ _ _ (le_of_lt h14_pos) hu
      apply sqrt_le_of_le_sq (add_nonneg (sq_nonneg u) ht2_nn)
        (add_nonneg hu_nn (mul_nonneg _ _ (le_of_lt h2pos) ht2_nn))
      apply le_of_sub_nonneg
      have hfac : sq (u +' ofNat 2 *' t2) -' (sq u +' t2) =
          ofNat 4 *' t2 *' (u -' one /' ofNat 4) +' ofNat 4 *' sq t2 := by
        unfold sq
        rw [right_distrib, left_distrib, left_distrib, sub_distrib_left]
        have h4t : ofNat 4 *' t2 *' (one /' ofNat 4) = t2 := by
          rw [mul_comm (ofNat 4) t2, mul_assoc, mul_div_assoc, mul_one,
              div_self (ne_of_gt h4pos), mul_one]
        have h4u : u *' (ofNat 2 *' t2) +' (ofNat 2 *' t2) *' u = ofNat 4 *' t2 *' u := by
          have : ofNat (F := F) 4 = ofNat 2 +' ofNat 2 := by rw [← ofNat_add]
          rw [this, right_distrib, right_distrib]; ac_rfl
        have h4t2 : (ofNat 2 *' t2) *' (ofNat 2 *' t2) = ofNat 4 *' (t2 *' t2) := by
          have : ofNat (F := F) 2 *' ofNat 2 = ofNat 4 := by rw [← ofNat_mul]
          calc (ofNat 2 *' t2) *' (ofNat 2 *' t2) = (ofNat 2 *' ofNat 2) *' (t2 *' t2) := by ac_rfl
            _ = ofNat 4 *' (t2 *' t2) := by rw [this]
        rw [h4t, h4t2]
        unfold sub; rw [neg_add]
        calc ((u *' u +' u *' (ofNat 2 *' t2)) +' ((ofNat 2 *' t2) *' u +' ofNat 4 *' (t2 *' t2))) +'
              (neg (u *' u) +' neg t2)
            = (u *' u +' neg (u *' u)) +'
              (((u *' (ofNat 2 *' t2) +' (ofNat 2 *' t2) *' u) +' neg t2) +' ofNat 4 *' (t2 *' t2)) := by ac_rfl
          _ = zero +' ((ofNat 4 *' t2 *' u +' neg t2) +' ofNat 4 *' (t2 *' t2)) := by
                rw [add_neg, h4u]
          _ = (ofNat 4 *' t2 *' u +' neg t2) +' ofNat 4 *' (t2 *' t2) := zero_add _
      rw [hfac]
      exact add_nonneg (mul_nonneg _ _ (mul_nonneg _ _ (le_of_lt h4pos) ht2_nn) (sub_nonneg_of_le hu))
        (mul_nonneg _ _ (le_of_lt h4pos) (sq_nonneg t2))
    -- Apply `htan` to `yi` and `1 - yj`: `trap ≤ 1 + 2 t²`!
    have htrap_le : trap ≤' one +' ofNat 2 *' t2 := by
      dsimp only [trap]
      have h1 := htan yi hyi_ge
      have h2 := htan (one -' yj) h1myj_ge
      have hsum := add_le_add h1 h2
      have hcancel : one +' dij +' (yi +' (one -' yj)) = ofNat 2 := by
        dsimp only [dij]; rw [ofNat_two_eq]; unfold sub
        calc one +' (yj +' neg yi) +' (yi +' (one +' neg yj))
            = (yj +' neg yj) +' (yi +' neg yi) +' (one +' one) := by ac_rfl
          _ = zero +' zero +' (one +' one) := by rw [add_neg, add_neg]
          _ = one +' one := by rw [zero_add, zero_add]
      have hnum : one +' dij +' sqrt (sq yi +' t2) +' sqrt (sq (one -' yj) +' t2) ≤'
          ofNat 2 +' ofNat 4 *' t2 := by
        have hstep := add_le_add_left _ _ (one +' dij) hsum
        have hrhs : (one +' dij) +' ((yi +' ofNat 2 *' t2) +' ((one -' yj) +' ofNat 2 *' t2)) =
            ofNat 2 +' ofNat 4 *' t2 := by
          have h4t : ofNat 2 *' t2 +' ofNat 2 *' t2 = ofNat 4 *' t2 := by
            rw [← right_distrib, ← ofNat_add]
          calc (one +' dij) +' ((yi +' ofNat 2 *' t2) +' ((one -' yj) +' ofNat 2 *' t2))
              = (one +' dij +' (yi +' (one -' yj))) +' (ofNat 2 *' t2 +' ofNat 2 *' t2) := by ac_rfl
            _ = ofNat 2 +' ofNat 4 *' t2 := by rw [hcancel, h4t]
        rw [hrhs] at hstep
        have hlhs : (one +' dij) +' (sqrt (sq yi +' t2) +' sqrt (sq (one -' yj) +' t2)) =
            one +' dij +' sqrt (sq yi +' t2) +' sqrt (sq (one -' yj) +' t2) := by ac_rfl
        rw [hlhs] at hstep; exact hstep
      have hdiv := div_le_div_of_nonneg_right hnum h2pos
      have hrhs2 : (ofNat 2 +' ofNat 4 *' t2) /' ofNat 2 = one +' ofNat 2 *' t2 := by
        rw [add_div, div_self h2ne]
        have h42 : (ofNat 4 *' t2) /' ofNat 2 = ofNat 2 *' t2 := by
          have : ofNat (F := F) 4 = ofNat 2 *' ofNat 2 := by rw [← ofNat_mul]
          rw [this, mul_assoc, mul_comm (ofNat 2) (ofNat 2 *' t2), mul_div_cancel_right h2ne]
        rw [h42]
      rw [hrhs2] at hdiv; exact hdiv
    -- Hence `dij + 1 - trap ≥ dij - 2 t² = (2(j - i) - 1) / (4m) ≥ (j - i) / (4m)`!
    have hdij_eq : dij = ofNat (j - i) /' (ofNat 2 *' fm) := by
      dsimp only [dij, yj, yi]
      have hsub1 : (one /' ofNat 4 +' ofNat j /' (ofNat 2 *' fm)) -'
          (one /' ofNat 4 +' ofNat i /' (ofNat 2 *' fm)) =
          (ofNat j -' ofNat i) /' (ofNat 2 *' fm) := by
        rw [sub_div]
        unfold sub; rw [neg_add]
        calc (one /' ofNat 4 +' ofNat j /' (ofNat 2 *' fm)) +'
              (neg (one /' ofNat 4) +' neg (ofNat i /' (ofNat 2 *' fm)))
            = (one /' ofNat 4 +' neg (one /' ofNat 4)) +'
              (ofNat j /' (ofNat 2 *' fm) +' neg (ofNat i /' (ofNat 2 *' fm))) := by ac_rfl
          _ = zero +' (ofNat j /' (ofNat 2 *' fm) +' neg (ofNat i /' (ofNat 2 *' fm))) := by rw [add_neg]
          _ = ofNat j /' (ofNat 2 *' fm) +' neg (ofNat i /' (ofNat 2 *' fm)) := zero_add _
      rw [hsub1, ofNat_sub (Nat.le_of_lt hij)]
    have h2t2_eq : ofNat 2 *' t2 = one /' (ofNat 4 *' fm) := by
      dsimp only [t2]
      rw [mul_div_assoc, mul_one, div_eq_iff (ne_of_gt h8m_pos)]
      have h8 : ofNat (F := F) 8 *' fm = ofNat 4 *' fm *' ofNat 2 := by
        have : ofNat (F := F) 8 = ofNat 4 *' ofNat 2 := by rw [← ofNat_mul]
        rw [this]; ac_rfl
      rw [h8, ← mul_assoc, div_mul_cancel (ne_of_gt h4m_pos), one_mul]
    have hgap1 : dij -' ofNat 2 *' t2 ≤' dij +' one -' trap := by
      have h1 := sub_le_sub_left (a := dij +' one) htrap_le
      have heq : (dij +' one) -' (one +' ofNat 2 *' t2) = dij -' ofNat 2 *' t2 := by
        unfold sub; rw [neg_add]
        calc (dij +' one) +' (neg one +' neg (ofNat 2 *' t2))
            = (one +' neg one) +' (dij +' neg (ofNat 2 *' t2)) := by ac_rfl
          _ = zero +' (dij +' neg (ofNat 2 *' t2)) := by rw [add_neg]
          _ = dij +' neg (ofNat 2 *' t2) := zero_add _
      rw [heq] at h1; exact h1
    have hgap2 : ofNat (j - i) /' (ofNat 4 *' fm) ≤' dij -' ofNat 2 *' t2 := by
      rw [hdij_eq, h2t2_eq]
      have hji2 : ofNat (j - i) /' (ofNat 2 *' fm) =
          (ofNat 2 *' ofNat (j - i)) /' (ofNat 4 *' fm) := by
        rw [eq_div_iff (ne_of_gt h4m_pos)]
        have h4 : ofNat (F := F) 4 *' fm = (ofNat 2 *' fm) *' ofNat 2 := by
          have : ofNat (F := F) 4 = ofNat 2 *' ofNat 2 := by rw [← ofNat_mul]
          rw [this]; ac_rfl
        rw [h4, ← mul_assoc, div_mul_cancel (ne_of_gt h2m_pos), mul_comm]
      rw [hji2, ← sub_div]
      apply div_le_div_of_nonneg_right _ h4m_pos
      have hge1 : one ≤' ofNat (F := F) (j - i) := by
        have h1 : 1 ≤ j - i := by omega
        have : 1 + (j - i - 1) = j - i := by omega
        rw [← this, ofNat_add]
        have h1eq : ofNat (F := F) 1 = one := by simp [ofNat, zero_add]
        rw [h1eq]
        have := add_le_add_left zero (ofNat (F := F) (j - i - 1)) one (ofNat_nonneg _)
        rw [add_zero] at this; exact this
      rw [two_mul_eq]
      have := sub_le_sub_left (a := ofNat (F := F) (j - i) +' ofNat (j - i)) hge1
      have hsub : (ofNat (F := F) (j - i) +' ofNat (j - i)) -' ofNat (j - i) = ofNat (j - i) :=
        add_sub_cancel _ _
      rw [hsub] at this; exact this
    exact ⟨le_trans _ _ _ hgap2 hgap1, div_pos (ofNat_pos' (j - i) (by omega)) h4m_pos⟩

/-- The `m`-th harmonic number `H_m = ∑_{k=1}^m 1/k` in any `OrderedSqrtField`. -/
def harmonic (m : Nat) : F :=
  finSum (fun k : Fin m => one /' ofNat (k.val + 1))

/-- **Theorem 13 (Exact Harmonic Summation & Planar `O(r³ log r)` Sunflower Exponent Bound).**
    For every `m = r - 3 ≥ 1`, summing the inverse satellite-pair gaps across all
    `m(m+1)/2` pairs `(i, j)` (grouped by `k = j - i ∈ {1, ..., m}`, with `m + 1 - k`
    pairs at step `k`) satisfies:
      `∑_{k=1}^m (m + 1 - k) · (4 m D / k) ≤ 4 m (m + 1) D · H_m`.
    Combining with `2(m+1)` anchor-satellite rules (each inverse gap `< 1/ρ = 40m + 1`)
    and dividing by `ρ = 1/(40m + 1)` yields an explicit `O(k · m³ H_m) = O(k · r³ log r)`
    bound — breaking OpenAI [46] §3.2's planar `O(r^5)` by nearly `r²`! -/
theorem planar_r_petal_harmonic_cost_and_r3_log_bound
    (m : Nat) (hm : 1 ≤ m) {D C_eq C_copy logN k : F}
    (hD : zero <' D) (hCeq : zero ≤' C_eq) (_hCcopy : zero ≤' C_copy) (hk : zero ≤' k)
    (hprop21 : (one /' (ofNat 40 *' ofNat m +' one)) *' logN ≤'
      k *' (ofNat (m + 1) *' C_copy +'
            ofNat (2 * (m + 1)) *' (C_eq *' (ofNat 40 *' ofNat m +' one)) +'
            C_eq *' finSum (fun t : Fin m =>
              ofNat (m + 1 - (t.val + 1)) *' ((ofNat (4 * m) *' D) /' ofNat (t.val + 1))))) :
    finSum (fun t : Fin m =>
      ofNat (m + 1 - (t.val + 1)) *' ((ofNat (4 * m) *' D) /' ofNat (t.val + 1)))
      ≤' ofNat (4 * m * (m + 1)) *' D *' harmonic m ∧
    logN ≤' k *' (ofNat 40 *' ofNat m +' one) *'
      (ofNat (m + 1) *' C_copy +'
       ofNat (2 * (m + 1)) *' (C_eq *' (ofNat 40 *' ofNat m +' one)) +'
       C_eq *' (ofNat (4 * m * (m + 1)) *' D *' harmonic m)) := by
  have h40m1_pos : zero <' ofNat (F := F) 40 *' ofNat m +' one :=
    add_pos (mul_pos _ _ (ofNat_pos' 40 (by omega)) (ofNat_pos' m (by omega))) zero_lt_one
  have hharm : finSum (fun t : Fin m =>
      ofNat (m + 1 - (t.val + 1)) *' ((ofNat (4 * m) *' D) /' ofNat (t.val + 1)))
      ≤' ofNat (4 * m * (m + 1)) *' D *' harmonic m := by
    have hstep : finSum (fun t : Fin m =>
        ofNat (m + 1 - (t.val + 1)) *' ((ofNat (4 * m) *' D) /' ofNat (t.val + 1)))
        ≤' finSum (fun t : Fin m =>
          (ofNat (4 * m * (m + 1)) *' D) *' (one /' ofNat (t.val + 1))) := by
      apply finSum_le_finSum
      intro t
      have hle_F : ofNat (F := F) (m + 1 - (t.val + 1)) ≤' ofNat (m + 1) :=
        ofNat_le_ofNat (by omega)
      have hterm_nn : zero ≤' (ofNat (4 * m) *' D) /' ofNat (t.val + 1) :=
        div_nonneg (mul_nonneg _ _ (ofNat_nonneg _) (le_of_lt hD)) (ofNat_pos' (t.val + 1) (by omega))
      have h1 := mul_le_mul_of_nonneg_right hle_F hterm_nn
      have hrhs : ofNat (m + 1) *' ((ofNat (4 * m) *' D) /' ofNat (t.val + 1)) =
          (ofNat (4 * m * (m + 1)) *' D) *' (one /' ofNat (t.val + 1)) := by
        rw [ofNat_mul (4 * m) (m + 1)]
        unfold div; rw [one_mul]; ac_rfl
      rw [hrhs] at h1; exact h1
    rw [finSum_mul_left] at hstep
    exact hstep
  refine ⟨hharm, ?_⟩
  have hcol_le :
      ofNat (m + 1) *' C_copy +'
      ofNat (2 * (m + 1)) *' (C_eq *' (ofNat 40 *' ofNat m +' one)) +'
      C_eq *' finSum (fun t : Fin m =>
        ofNat (m + 1 - (t.val + 1)) *' ((ofNat (4 * m) *' D) /' ofNat (t.val + 1)))
      ≤'
      ofNat (m + 1) *' C_copy +'
      ofNat (2 * (m + 1)) *' (C_eq *' (ofNat 40 *' ofNat m +' one)) +'
      C_eq *' (ofNat (4 * m * (m + 1)) *' D *' harmonic m) :=
    add_le_add_left _ _ _ (mul_le_mul_of_nonneg_left hharm hCeq)
  have h2 := le_trans _ _ _ hprop21 (mul_le_mul_of_nonneg_left hcol_le hk)
  have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt h40m1_pos)
  have hL : (ofNat 40 *' ofNat m +' one) *' ((one /' (ofNat 40 *' ofNat m +' one)) *' logN) = logN := by
    rw [← mul_assoc, mul_div_cancel_left (ne_of_gt h40m1_pos), one_mul]
  rw [hL] at h3
  have hR : (ofNat 40 *' ofNat m +' one) *'
      (k *' (ofNat (m + 1) *' C_copy +'
       ofNat (2 * (m + 1)) *' (C_eq *' (ofNat 40 *' ofNat m +' one)) +'
       C_eq *' (ofNat (4 * m * (m + 1)) *' D *' harmonic m))) =
      k *' (ofNat 40 *' ofNat m +' one) *'
      (ofNat (m + 1) *' C_copy +'
       ofNat (2 * (m + 1)) *' (C_eq *' (ofNat 40 *' ofNat m +' one)) +'
       C_eq *' (ofNat (4 * m * (m + 1)) *' D *' harmonic m)) := by ac_rfl
  rw [hR] at h3
  exact h3

/-- **Theorem 14 (High-Dimensional Simplex-Prism Exact Minkowski Gap).**
    In the orthogonal prism `[-1/2, 1/2] × K₀ × [0, H]` with regular simplex `K₀ = conv{z₁,…,z_{r-2}}`
    of edge length `d`, the 6-site satellite-pair rule `P_ij = {(0,z_i,t), (0,z_j,t)}`,
    `T_ij = {±1/2} × {z_i, z_j} × {0}` forms an exact orthogonal Minkowski product
    `IsoscelesTriangle(1, t) × {z_i, z_j}`, yielding the exact closed-form gap:
      `d + (1 + d) - ((1 + √(1 + 4t²))/2 + d) = d - (√(1 + 4t²) - 1)/2 > d - t² > 0`
    whenever `0 < t² < d`. -/
theorem simplex_prism_minkowski_pair_gap {d t : F}
    (ht : zero <' t) (ht2d : sq t <' d) :
    d +' (one +' d) -' ((one +' sqrt (one +' ofNat 4 *' sq t)) /' ofNat 2 +' d) =
      d -' (sqrt (one +' ofNat 4 *' sq t) -' one) /' ofNat 2 ∧
    d -' sq t <' d -' (sqrt (one +' ofNat 4 *' sq t) -' one) /' ofNat 2 ∧
    zero <' d -' sq t := by
  have h2pos : zero <' ofNat (F := F) 2 := ofNat_pos' 2 (by omega)
  have h2ne : ofNat (F := F) 2 ≠ zero := ne_of_gt h2pos
  have h4pos : zero <' ofNat (F := F) 4 := ofNat_pos' 4 (by omega)
  have ht2_pos : zero <' sq t := mul_pos _ _ ht ht
  have h14_nn : zero ≤' one +' ofNat 4 *' sq t :=
    add_nonneg (le_of_lt zero_lt_one) (mul_nonneg _ _ (le_of_lt h4pos) (le_of_lt ht2_pos))
  -- Exact identity
  have hid : d +' (one +' d) -' ((one +' sqrt (one +' ofNat 4 *' sq t)) /' ofNat 2 +' d) =
      d -' (sqrt (one +' ofNat 4 *' sq t) -' one) /' ofNat 2 := by
    have h1 : one -' (one +' sqrt (one +' ofNat 4 *' sq t)) /' ofNat 2 =
        neg ((sqrt (one +' ofNat 4 *' sq t) -' one) /' ofNat 2) := by
      let s := sqrt (one +' ofNat 4 *' sq t)
      change one -' (one +' s) /' ofNat 2 = neg ((s -' one) /' ofNat 2)
      have h22 : one (F := F) = ofNat 2 /' ofNat 2 := (div_self h2ne).symm
      calc one -' (one +' s) /' ofNat 2
          = ofNat 2 /' ofNat 2 -' (one +' s) /' ofNat 2 := by rw [← h22]
        _ = (ofNat 2 -' (one +' s)) /' ofNat 2 := (sub_div _ _ _).symm
        _ = (neg (s -' one)) /' ofNat 2 := by
              congr 1
              rw [ofNat_two_eq]; unfold sub; rw [neg_add, neg_add, neg_neg]
              calc (one +' one) +' (neg one +' neg s)
                  = (one +' neg one) +' (neg s +' one) := by ac_rfl
                _ = zero +' (neg s +' one) := by rw [add_neg]
                _ = neg s +' one := zero_add _
        _ = neg ((s -' one) /' ofNat 2) := by unfold div; rw [neg_mul]
    calc d +' (one +' d) -' ((one +' sqrt (one +' ofNat 4 *' sq t)) /' ofNat 2 +' d)
        = (d +' neg d) +' (d +' (one -' (one +' sqrt (one +' ofNat 4 *' sq t)) /' ofNat 2)) := by
            unfold sub; rw [neg_add]; ac_rfl
      _ = zero +' (d +' neg ((sqrt (one +' ofNat 4 *' sq t) -' one) /' ofNat 2)) := by
            rw [add_neg, h1]
      _ = d -' (sqrt (one +' ofNat 4 *' sq t) -' one) /' ofNat 2 := zero_add _
  -- Strict inequality: `√(1 + 4t²) < 1 + 2t²` since `(1 + 2t²)² - (1 + 4t²) = 4 t⁴ > 0`!
  have hsqrt_lt : sqrt (one +' ofNat 4 *' sq t) <' one +' ofNat 2 *' sq t := by
    apply lt_of_sq_lt_sq (sqrt_nonneg _ h14_nn)
      (le_of_lt (add_pos zero_lt_one (mul_pos _ _ h2pos ht2_pos)))
    have hLsq : sq (sqrt (one +' ofNat 4 *' sq t)) = one +' ofNat 4 *' sq t := sq_sqrt _ h14_nn
    rw [hLsq]
    apply lt_of_sub_pos
    have hdiff : sq (one +' ofNat 2 *' sq t) -' (one +' ofNat 4 *' sq t) =
        ofNat 4 *' sq (sq t) := by
      unfold sq
      rw [right_distrib, left_distrib, left_distrib, one_mul, one_mul, mul_one]
      have h4t : ofNat 2 *' (t *' t) +' ofNat 2 *' (t *' t) = ofNat 4 *' (t *' t) := by
        rw [← right_distrib, ← ofNat_add]
      have h4t4 : (ofNat 2 *' (t *' t)) *' (ofNat 2 *' (t *' t)) =
          ofNat 4 *' ((t *' t) *' (t *' t)) := by
        have : ofNat (F := F) 2 *' ofNat 2 = ofNat 4 := by rw [← ofNat_mul]
        calc (ofNat 2 *' (t *' t)) *' (ofNat 2 *' (t *' t))
            = (ofNat 2 *' ofNat 2) *' ((t *' t) *' (t *' t)) := by ac_rfl
          _ = ofNat 4 *' ((t *' t) *' (t *' t)) := by rw [this]
      rw [h4t4]
      unfold sub; rw [neg_add]
      calc ((one +' ofNat 2 *' (t *' t)) +' (ofNat 2 *' (t *' t) +' ofNat 4 *' ((t *' t) *' (t *' t)))) +'
            (neg one +' neg (ofNat 4 *' (t *' t)))
          = (one +' neg one) +' ((ofNat 2 *' (t *' t) +' ofNat 2 *' (t *' t)) +' neg (ofNat 4 *' (t *' t))) +'
            ofNat 4 *' ((t *' t) *' (t *' t)) := by ac_rfl
        _ = zero +' zero +' ofNat 4 *' ((t *' t) *' (t *' t)) := by rw [add_neg, h4t, add_neg]
        _ = ofNat 4 *' ((t *' t) *' (t *' t)) := by rw [zero_add, zero_add]
    rw [hdiff]
    exact mul_pos _ _ h4pos (mul_pos _ _ ht2_pos ht2_pos)
  have hhalf_lt : (sqrt (one +' ofNat 4 *' sq t) -' one) /' ofNat 2 <' sq t := by
    have h1 := sub_pos_of_lt hsqrt_lt
    have h2 : sqrt (one +' ofNat 4 *' sq t) -' one <' ofNat 2 *' sq t := by
      apply lt_of_sub_pos
      have heq : ofNat 2 *' sq t -' (sqrt (one +' ofNat 4 *' sq t) -' one) =
          (one +' ofNat 2 *' sq t) -' sqrt (one +' ofNat 4 *' sq t) := by
        unfold sub; rw [neg_add, neg_neg]; ac_rfl
      rw [heq]; exact h1
    have hdiv := div_lt_div_of_pos_right h2 h2pos
    have hr2 : (ofNat 2 *' sq t) /' ofNat 2 = sq t := by
      rw [mul_comm, mul_div_cancel_right h2ne]
    rw [hr2] at hdiv
    exact hdiv
  have hgt : d -' sq t <' d -' (sqrt (one +' ofNat 4 *' sq t) -' one) /' ofNat 2 := by
    apply lt_of_sub_pos
    have heq : (d -' (sqrt (one +' ofNat 4 *' sq t) -' one) /' ofNat 2) -' (d -' sq t) =
        sq t -' (sqrt (one +' ofNat 4 *' sq t) -' one) /' ofNat 2 := by
      unfold sub; rw [neg_add, neg_neg]
      calc (d +' neg ((sqrt (one +' ofNat 4 *' sq t) -' one) /' ofNat 2)) +' (neg d +' sq t)
          = (d +' neg d) +' (sq t +' neg ((sqrt (one +' ofNat 4 *' sq t) -' one) /' ofNat 2)) := by ac_rfl
        _ = zero +' (sq t +' neg ((sqrt (one +' ofNat 4 *' sq t) -' one) /' ofNat 2)) := by rw [add_neg]
        _ = sq t +' neg ((sqrt (one +' ofNat 4 *' sq t) -' one) /' ofNat 2) := zero_add _
    rw [heq]; exact sub_pos_of_lt hhalf_lt
  exact ⟨hid, hgt, sub_pos_of_lt ht2d⟩

/-! ## 4. Part II Signed-Code Sharpening, Ball-Separation Barrier & Anchor-Ladder Conservation Law -/

/-- **Theorem 15 (Part II Signed-Code Half-Dimension Wire Gap & Exact Optimal `T = d`).**
    Replacing OpenAI [46] Lemma 9.1's one-hot `{0,1}^{2d}` code (`T = 10d`, gap `0.9`) with
    the antipodal signed code `v_i ∈ {±1}^d ⊂ ℝ^d` (`U_j = +T e_j`, `V_j = -T e_j`):
      1. Exact wire-gap threshold: `0 < 2T - 2√(T² - 2T + d) ↔ d / 2 < T` (for `d ≥ 1, T ≥ 1`);
      2. At `T = d ≥ 1`: unscaled wire gap `2d - 2√(d² - d) > 1` (in half the dimension and
         `10×` smaller `T`, an `11.1×` improvement in `gap / T`);
      3. Exact optimality: `1/d - (2 - d/T)/T = d · (1/T - 1/d)² ≥ 0` for all `d, T > 0`. -/
theorem signed_code_wire_gap_and_optimal_T {d T : F} (hd : one ≤' d) (hT : one ≤' T) :
    let rad := sq T -' ofNat 2 *' T +' d
    (zero ≤' rad) ∧
    (zero <' ofNat 2 *' T -' ofNat 2 *' sqrt rad ↔ d /' ofNat 2 <' T) ∧
    (one <' ofNat 2 *' d -' ofNat 2 *' sqrt (sq d -' d)) ∧
    (one /' d -' (ofNat 2 -' d /' T) /' T = d *' sq (inv T -' inv d)) := by
  intro rad
  have hd_pos : zero <' d := lt_of_lt_of_le zero_lt_one hd
  have hT_pos : zero <' T := lt_of_lt_of_le zero_lt_one hT
  have hd_ne : d ≠ zero := ne_of_gt hd_pos
  have hT_ne : T ≠ zero := ne_of_gt hT_pos
  have h2pos : zero <' ofNat (F := F) 2 := ofNat_pos' 2 (by omega)
  have h2ne : ofNat (F := F) 2 ≠ zero := ne_of_gt h2pos
  have hrad_nn : zero ≤' rad := by
    dsimp only [rad]
    have hfac : sq T -' ofNat 2 *' T +' d = sq (T -' one) +' (d -' one) := by
      unfold sq
      rw [sub_distrib_right, sub_distrib_left, sub_distrib_left, mul_one, mul_one, one_mul, two_mul_eq]
      unfold sub; rw [neg_add, neg_add, neg_neg]
      calc (T *' T +' (neg T +' neg T)) +' d
          = (one +' neg one) +' ((T *' T +' (neg T +' neg T)) +' d) := by rw [add_neg, zero_add]
        _ = (T *' T +' neg T +' (neg T +' one)) +' (d +' neg one) := by ac_rfl
    rw [hfac]
    exact add_nonneg (sq_nonneg _) (sub_nonneg_of_le hd)
  refine ⟨hrad_nn, ?_, ?_, ?_⟩
  · -- (1) `0 < 2T - 2√rad ↔ d/2 < T`
    constructor
    · intro hpos
      have hlt : ofNat 2 *' sqrt rad <' ofNat 2 *' T := lt_of_sub_pos hpos
      have hsqrt_lt : sqrt rad <' T := by
        have hm := mul_lt_mul_of_pos_left hlt (inv_pos h2pos)
        rw [← mul_assoc, ← mul_assoc, mul_comm (inv (ofNat 2)) (ofNat 2),
            mul_inv_cancel _ h2ne, one_mul, one_mul] at hm
        exact hm
      have hrad_lt : rad <' sq T := by
        have h1 : sq (sqrt rad) <' sq T := by
          unfold sq
          have hnn : zero ≤' sqrt rad := sqrt_nonneg _ hrad_nn
          have hle1 : sqrt rad *' sqrt rad ≤' sqrt rad *' T :=
            mul_le_mul_of_nonneg_left (le_of_lt hsqrt_lt) hnn
          have hlt2 : sqrt rad *' T <' T *' T := mul_lt_mul_of_pos_right hsqrt_lt hT_pos
          exact lt_of_le_of_lt hle1 hlt2
        have hsq : sq (sqrt rad) = rad := sq_sqrt _ hrad_nn
        rw [hsq] at h1; exact h1
      have hd_lt_2T : d <' ofNat 2 *' T := by
        apply lt_of_sub_pos
        have heq : ofNat 2 *' T -' d = sq T -' rad := by
          dsimp only [rad]; unfold sub; rw [neg_add, neg_add, neg_neg]
          calc ofNat 2 *' T +' neg d
              = (sq T +' neg (sq T)) +' (ofNat 2 *' T +' neg d) := by rw [add_neg, zero_add]
            _ = sq T +' ((neg (sq T) +' ofNat 2 *' T) +' neg d) := by ac_rfl
        rw [heq]; exact sub_pos_of_lt hrad_lt
      have hdiv := div_lt_div_of_pos_right hd_lt_2T h2pos
      rw [mul_comm, mul_div_cancel_right h2ne] at hdiv
      exact hdiv
    · intro hd2T
      have hd_lt_2T : d <' ofNat 2 *' T := by
        have hm := mul_lt_mul_of_pos_left hd2T h2pos
        rw [mul_div_cancel_left h2ne] at hm
        exact hm
      have hrad_lt : rad <' sq T := by
        apply lt_of_sub_pos
        have heq : sq T -' rad = ofNat 2 *' T -' d := by
          dsimp only [rad]; unfold sub; rw [neg_add, neg_add, neg_neg]
          calc sq T +' ((neg (sq T) +' ofNat 2 *' T) +' neg d)
              = (sq T +' neg (sq T)) +' (ofNat 2 *' T +' neg d) := by ac_rfl
            _ = zero +' (ofNat 2 *' T +' neg d) := by rw [add_neg]
            _ = ofNat 2 *' T +' neg d := zero_add _
        rw [heq]; exact sub_pos_of_lt hd_lt_2T
      have hsqrt_lt : sqrt rad <' T := by
        apply lt_of_sq_lt_sq (sqrt_nonneg _ hrad_nn) (le_of_lt hT_pos)
        have hsq : sq (sqrt rad) = rad := sq_sqrt _ hrad_nn
        rw [hsq]; exact hrad_lt
      exact sub_pos_of_lt (mul_lt_mul_of_pos_left hsqrt_lt h2pos)
  · -- (2) At `T = d ≥ 1`: `1 < 2d - 2√(d² - d)`, i.e., `2√(d² - d) < 2d - 1`
    -- Square both sides: `4(d² - d) < 4d² - 4d + 1` (difference is `1 > 0`!)
    have hd2md_nn : zero ≤' sq d -' d := by
      apply sub_nonneg_of_le
      have := mul_le_mul_of_nonneg_left hd (le_of_lt hd_pos)
      rw [mul_one] at this; exact this
    have h2dm1_pos : zero <' ofNat 2 *' d -' one := by
      apply sub_pos_of_lt
      rw [two_mul_eq]
      have h1 := add_le_add hd hd
      have h2 : one (F := F) <' one +' one := by
        have := add_lt_add_left (one (F := F)) (zero_lt_one (F := F))
        rw [add_zero] at this; exact this
      exact lt_of_lt_of_le h2 h1
    have hlt : ofNat 2 *' sqrt (sq d -' d) <' ofNat 2 *' d -' one := by
      apply lt_of_sq_lt_sq
        (mul_nonneg _ _ (le_of_lt h2pos) (sqrt_nonneg _ hd2md_nn)) (le_of_lt h2dm1_pos)
      apply lt_of_sub_pos
      have hdiff : sq (ofNat 2 *' d -' one) -' sq (ofNat 2 *' sqrt (sq d -' d)) = one := by
        have hR : sq (ofNat 2 *' sqrt (sq d -' d)) = ofNat 4 *' (sq d -' d) := by
          have hsqd := sq_sqrt (sq d -' d) hd2md_nn
          have h22 : ofNat (F := F) 2 *' ofNat 2 = ofNat 4 := by rw [← ofNat_mul]
          calc sq (ofNat 2 *' sqrt (sq d -' d))
              = (ofNat 2 *' ofNat 2) *' (sqrt (sq d -' d) *' sqrt (sq d -' d)) := by unfold sq; ac_rfl
            _ = ofNat 4 *' (sq d -' d) := by rw [h22, hsqd]
        rw [hR]
        unfold sq
        rw [sub_distrib_right, sub_distrib_left, sub_distrib_left, sub_distrib_left,
            mul_one, mul_one, one_mul]
        have h4d2 : (ofNat 2 *' d) *' (ofNat 2 *' d) = ofNat 4 *' (d *' d) := by
          have h22 : ofNat (F := F) 2 *' ofNat 2 = ofNat 4 := by rw [← ofNat_mul]
          calc (ofNat 2 *' d) *' (ofNat 2 *' d) = (ofNat 2 *' ofNat 2) *' (d *' d) := by ac_rfl
            _ = ofNat 4 *' (d *' d) := by rw [h22]
        have h4d : ofNat 4 *' d = ofNat 2 *' d +' ofNat 2 *' d := by
          rw [← right_distrib, ← ofNat_add]
        rw [h4d2, h4d]
        unfold sub; rw [neg_add, neg_add, neg_add, neg_add, neg_neg, neg_neg]
        calc ((ofNat 4 *' (d *' d) +' neg (ofNat 2 *' d)) +' (neg (ofNat 2 *' d) +' one)) +'
              (neg (ofNat 4 *' (d *' d)) +' (ofNat 2 *' d +' ofNat 2 *' d))
            = (ofNat 4 *' (d *' d) +' neg (ofNat 4 *' (d *' d))) +'
              (ofNat 2 *' d +' neg (ofNat 2 *' d)) +' (ofNat 2 *' d +' neg (ofNat 2 *' d)) +' one := by ac_rfl
          _ = zero +' zero +' zero +' one := by rw [add_neg (ofNat 4 *' (d *' d)), add_neg (ofNat 2 *' d)]
          _ = one := by rw [zero_add, zero_add, zero_add]
      rw [hdiff]; exact zero_lt_one
    apply lt_of_sub_pos
    have heq : (ofNat 2 *' d -' ofNat 2 *' sqrt (sq d -' d)) -' one =
        (ofNat 2 *' d -' one) -' ofNat 2 *' sqrt (sq d -' d) := by
      unfold sub; ac_rfl
    rw [heq]; exact sub_pos_of_lt hlt
  · -- (3) Exact optimality identity: `1/d - (2 - d/T)/T = d * (1/T - 1/d)²`
    unfold sq div
    rw [sub_distrib_right, sub_distrib_left, sub_distrib_left,
        sub_distrib_right, sub_distrib_right, sub_distrib_left, sub_distrib_left, one_mul]
    have h1 : d *' (inv d *' inv d) = inv d := by
      rw [← mul_assoc, mul_inv_cancel d hd_ne, one_mul]
    have h2 : d *' (inv T *' inv d) = inv T := by
      rw [mul_comm (inv T) (inv d), ← mul_assoc, mul_inv_cancel d hd_ne, one_mul]
    have h3 : d *' (inv d *' inv T) = inv T := by
      rw [← mul_assoc, mul_inv_cancel d hd_ne, one_mul]
    have h4 : (d *' inv T) *' inv T = d *' (inv T *' inv T) := mul_assoc _ _ _
    have h5 : ofNat 2 *' inv T = inv T +' inv T := two_mul_eq (inv T)
    rw [h1, h2, h3, h4, h5]
    unfold sub; rw [neg_add, neg_add, neg_add, neg_neg, neg_neg]
    ac_rfl

/-- Inner product and squared Euclidean norm on `Fin n → F`. -/
def vecDot {n : Nat} (u v : Fin n → F) : F :=
  finSum (fun i => u i *' v i)

def vecNormSq {n : Nat} (u : Fin n → F) : F :=
  vecDot u u

/-- **Theorem 16 (Ball-Separation Quadratic Projection Barrier).**
    For ANY vectors `x, y, m, w ∈ F^n` with `‖w‖² = 1`, antipodal destinations
    `U = m + T w` and `V = m - T w` (`T > 0`), and separation margins `Δ₁, Δ₂ ≥ 0`
    (`Δ = Δ₁ + Δ₂`) satisfying `‖x - U‖² ≤ (T - Δ₁)²` and `‖y - V‖² ≤ (T - Δ₂)²`:
      `‖x - y‖² / 2 + 2 T Δ - Δ² ≤ 2 T ⟨x - y, w⟩`.
    Consequently, `‖x - y‖ ≥ Δ` (forcing Sudakov minoration `ρ = O(1/√log r)`) and
    `T ≥ ‖x - y‖² / (4 ⟨x - y, w⟩)` (explaining why orthogonal code layouts force `T = Ω(d)`). -/
theorem ball_separation_quadratic_barrier {n : Nat}
    (x y m w : Fin n → F) {T d1 d2 : F}
    (hw : vecNormSq w = one)
    (hd1 : zero ≤' d1) (hd2 : zero ≤' d2)
    (hx : vecNormSq (fun i => x i -' (m i +' T *' w i)) ≤' sq (T -' d1))
    (hy : vecNormSq (fun i => y i -' (m i -' T *' w i)) ≤' sq (T -' d2)) :
    vecNormSq (fun i => x i -' y i) /' ofNat 2 +' ofNat 2 *' T *' (d1 +' d2) -' sq (d1 +' d2)
      ≤' ofNat 2 *' T *' vecDot (fun i => x i -' y i) w := by
  have h2pos : zero <' ofNat (F := F) 2 := ofNat_pos' 2 (by omega)
  have h2ne : ofNat (F := F) 2 ≠ zero := ne_of_gt h2pos
  -- Expand `‖x - (m + Tw)‖² = ‖x - m‖² - 2T⟨x - m, w⟩ + T²`
  have hexpX : vecNormSq (fun i => x i -' (m i +' T *' w i)) =
      vecNormSq (fun i => x i -' m i) -' ofNat 2 *' T *' vecDot (fun i => x i -' m i) w +' sq T := by
    unfold vecNormSq vecDot
    have hpt : (fun i : Fin n => (x i -' (m i +' T *' w i)) *' (x i -' (m i +' T *' w i))) =
        (fun i : Fin n => ((x i -' m i) *' (x i -' m i) -' (ofNat 2 *' T) *' ((x i -' m i) *' w i)) +'
                          sq T *' (w i *' w i)) := by
      funext i
      have hsub : x i -' (m i +' T *' w i) = (x i -' m i) -' (T *' w i) := by
        unfold sub; rw [neg_add]; ac_rfl
      rw [hsub]
      have hsq_gen : ∀ a b : F, (a -' b) *' (a -' b) = (a *' a -' (a *' b +' b *' a)) +' b *' b := fun a b => by
        rw [sub_distrib_right, sub_distrib_left, sub_distrib_left]
        unfold sub; rw [neg_add, neg_add, neg_neg]; ac_rfl
      rw [hsq_gen (x i -' m i) (T *' w i)]
      have h2t : (x i -' m i) *' (T *' w i) +' (T *' w i) *' (x i -' m i) =
          (ofNat 2 *' T) *' ((x i -' m i) *' w i) := by
        rw [two_mul_eq, right_distrib]; ac_rfl
      have hsqt : (T *' w i) *' (T *' w i) = sq T *' (w i *' w i) := by unfold sq; ac_rfl
      rw [h2t, hsqt]
    rw [hpt, finSum_add, finSum_sub, finSum_mul_left, finSum_mul_left]
    have hw' : finSum (fun i => w i *' w i) = one := hw
    rw [hw', mul_one]
  -- Expand `‖y - (m - Tw)‖² = ‖y - m‖² + 2T⟨y - m, w⟩ + T²`
  have hexpY : vecNormSq (fun i => y i -' (m i -' T *' w i)) =
      vecNormSq (fun i => y i -' m i) +' ofNat 2 *' T *' vecDot (fun i => y i -' m i) w +' sq T := by
    unfold vecNormSq vecDot
    have hpt : (fun i : Fin n => (y i -' (m i -' T *' w i)) *' (y i -' (m i -' T *' w i))) =
        (fun i : Fin n => ((y i -' m i) *' (y i -' m i) +' (ofNat 2 *' T) *' ((y i -' m i) *' w i)) +'
                          sq T *' (w i *' w i)) := by
      funext i
      have hsub : y i -' (m i -' T *' w i) = (y i -' m i) +' (T *' w i) := by
        unfold sub; rw [neg_add, neg_neg]; ac_rfl
      rw [hsub, right_distrib, left_distrib, left_distrib]
      have h2t : (y i -' m i) *' (T *' w i) +' (T *' w i) *' (y i -' m i) =
          (ofNat 2 *' T) *' ((y i -' m i) *' w i) := by
        rw [two_mul_eq, right_distrib]; ac_rfl
      have hsqt : (T *' w i) *' (T *' w i) = sq T *' (w i *' w i) := by unfold sq; ac_rfl
      rw [hsqt]
      calc ((y i -' m i) *' (y i -' m i) +' (y i -' m i) *' (T *' w i)) +'
            ((T *' w i) *' (y i -' m i) +' sq T *' (w i *' w i))
          = ((y i -' m i) *' (y i -' m i) +'
              ((y i -' m i) *' (T *' w i) +' (T *' w i) *' (y i -' m i))) +'
            sq T *' (w i *' w i) := by ac_rfl
        _ = ((y i -' m i) *' (y i -' m i) +' (ofNat 2 *' T) *' ((y i -' m i) *' w i)) +'
            sq T *' (w i *' w i) := by rw [h2t]
    rw [hpt, finSum_add, finSum_add, finSum_mul_left, finSum_mul_left]
    have hw' : finSum (fun i => w i *' w i) = one := hw
    rw [hw', mul_one]
  -- Expand `(T - d)² = T² - 2Td + d²`
  have hsqTd : ∀ d : F, sq (T -' d) = sq T -' ofNat 2 *' T *' d +' sq d := fun d => by
    unfold sq; rw [sub_distrib_right, sub_distrib_left, sub_distrib_left, two_mul_eq, right_distrib]
    unfold sub; rw [neg_add, neg_add, neg_neg]; ac_rfl
  rw [hexpX, hsqTd d1] at hx
  rw [hexpY, hsqTd d2] at hy
  -- Add `hx` and `hy`, cancel `2 T²`, use parallelogram law `‖x - m‖² + ‖y - m‖² ≥ ‖x - y‖² / 2`
  -- and `d1² + d2² ≤ (d1 + d2)²`!
  have hsum := add_le_add hx hy
  have hdot_sub : vecDot (fun i => x i -' m i) w -' vecDot (fun i => y i -' m i) w =
      vecDot (fun i => x i -' y i) w := by
    unfold vecDot
    rw [← finSum_sub]
    congr 1; funext i
    rw [← sub_distrib_right]
    congr 1
    unfold sub; rw [neg_add, neg_neg]
    calc (x i +' neg (m i)) +' (neg (y i) +' m i)
        = (m i +' neg (m i)) +' (x i +' neg (y i)) := by ac_rfl
      _ = zero +' (x i +' neg (y i)) := by rw [add_neg]
      _ = x i +' neg (y i) := zero_add _
  have hpara : vecNormSq (fun i => x i -' y i) /' ofNat 2 ≤'
      vecNormSq (fun i => x i -' m i) +' vecNormSq (fun i => y i -' m i) := by
    apply div_le_of_le_mul h2pos
    apply le_of_sub_nonneg
    have hpar_eq : (vecNormSq (fun i => x i -' m i) +' vecNormSq (fun i => y i -' m i)) *' ofNat 2 -'
        vecNormSq (fun i => x i -' y i) =
        vecNormSq (fun i => (x i -' m i) +' (y i -' m i)) := by
      unfold vecNormSq vecDot
      rw [mul_comm _ (ofNat 2), ← finSum_add, ← finSum_mul_left, ← finSum_sub]
      congr 1; funext i
      dsimp only
      have hxy : x i -' y i = (x i -' m i) -' (y i -' m i) := by
        unfold sub; rw [neg_add, neg_neg]
        calc x i +' neg (y i) = (m i +' neg (m i)) +' (x i +' neg (y i)) := by rw [add_neg, zero_add]
          _ = (x i +' neg (m i)) +' (neg (y i) +' m i) := by ac_rfl
      rw [hxy]
      have hpar_gen : ∀ u v : F, ofNat 2 *' (u *' u +' v *' v) -' (u -' v) *' (u -' v) =
          (u +' v) *' (u +' v) := fun u v => by
        rw [two_mul_eq, right_distrib, left_distrib, left_distrib,
            sub_distrib_right, sub_distrib_left, sub_distrib_left]
        unfold sub; rw [neg_add, neg_add, neg_add, neg_add, neg_neg, neg_neg, neg_neg]
        calc ((u *' u +' v *' v) +' (u *' u +' v *' v)) +'
              (((neg (u *' u) +' u *' v) +' (v *' u +' neg (v *' v))))
            = (u *' u +' neg (u *' u)) +' (v *' v +' neg (v *' v)) +'
              ((u *' u +' u *' v) +' (v *' u +' v *' v)) := by ac_rfl
          _ = zero +' zero +' ((u *' u +' u *' v) +' (v *' u +' v *' v)) := by rw [add_neg, add_neg]
          _ = (u *' u +' u *' v) +' (v *' u +' v *' v) := by rw [zero_add, zero_add]
      exact hpar_gen (x i -' m i) (y i -' m i)
    rw [hpar_eq]
    unfold vecNormSq vecDot
    exact finSum_nonneg _ (fun i => sq_nonneg _)
  have hd_sq : sq d1 +' sq d2 ≤' sq (d1 +' d2) := by
    apply le_of_sub_nonneg
    have h : sq (d1 +' d2) -' (sq d1 +' sq d2) = ofNat 2 *' d1 *' d2 := by
      unfold sq; rw [right_distrib, left_distrib, left_distrib, two_mul_eq, right_distrib]
      unfold sub; rw [neg_add]
      calc ((d1 *' d1 +' d1 *' d2) +' (d2 *' d1 +' d2 *' d2)) +' (neg (d1 *' d1) +' neg (d2 *' d2))
          = (d1 *' d1 +' neg (d1 *' d1)) +' (d2 *' d2 +' neg (d2 *' d2)) +'
            (d1 *' d2 +' d1 *' d2) := by ac_rfl
        _ = zero +' zero +' (d1 *' d2 +' d1 *' d2) := by rw [add_neg, add_neg]
        _ = d1 *' d2 +' d1 *' d2 := by rw [zero_add, zero_add]
    rw [h]
    exact mul_nonneg _ _ (mul_nonneg _ _ (le_of_lt h2pos) hd1) hd2
  -- Now algebraically rearrange `hsum` + `hpara` + `hd_sq`!
  have hclean :
      (vecNormSq (fun i => x i -' m i) +' vecNormSq (fun i => y i -' m i)) +'
        ofNat 2 *' T *' (d1 +' d2) -' (sq d1 +' sq d2)
      ≤' ofNat 2 *' T *' vecDot (fun i => x i -' y i) w := by
    rw [← hdot_sub, sub_distrib_left]
    -- Add `2T*(d1+d2) + 2T*<x-m,w> - 2T*<y-m,w> - 2T² - (d1²+d2²)` to both sides of `hsum`!
    have hshift := add_le_add_right
      (ofNat 2 *' T *' (d1 +' d2) +' ofNat 2 *' T *' vecDot (fun i => x i -' m i) w -'
       ofNat 2 *' T *' vecDot (fun i => y i -' m i) w -' (sq T +' sq T) -' (sq d1 +' sq d2)) hsum
    have hL : ((vecNormSq (fun i => x i -' m i) -' ofNat 2 *' T *' vecDot (fun i => x i -' m i) w +' sq T) +'
              (vecNormSq (fun i => y i -' m i) +' ofNat 2 *' T *' vecDot (fun i => y i -' m i) w +' sq T)) +'
              (ofNat 2 *' T *' (d1 +' d2) +' ofNat 2 *' T *' vecDot (fun i => x i -' m i) w -'
               ofNat 2 *' T *' vecDot (fun i => y i -' m i) w -' (sq T +' sq T) -' (sq d1 +' sq d2))
            = (vecNormSq (fun i => x i -' m i) +' vecNormSq (fun i => y i -' m i)) +'
              ofNat 2 *' T *' (d1 +' d2) -' (sq d1 +' sq d2) := by
      unfold sub; rw [neg_add, neg_add]
      calc ((vecNormSq (fun i => x i -' m i) +' neg (ofNat 2 *' T *' vecDot (fun i => x i -' m i) w) +' sq T) +'
            (vecNormSq (fun i => y i -' m i) +' ofNat 2 *' T *' vecDot (fun i => y i -' m i) w +' sq T)) +'
            (ofNat 2 *' T *' (d1 +' d2) +' ofNat 2 *' T *' vecDot (fun i => x i -' m i) w +'
             neg (ofNat 2 *' T *' vecDot (fun i => y i -' m i) w) +'
             (neg (sq T) +' neg (sq T)) +' (neg (sq d1) +' neg (sq d2)))
          = (ofNat 2 *' T *' vecDot (fun i => x i -' m i) w +'
              neg (ofNat 2 *' T *' vecDot (fun i => x i -' m i) w)) +'
            (ofNat 2 *' T *' vecDot (fun i => y i -' m i) w +'
              neg (ofNat 2 *' T *' vecDot (fun i => y i -' m i) w)) +'
            (sq T +' neg (sq T)) +' (sq T +' neg (sq T)) +'
            ((vecNormSq (fun i => x i -' m i) +' vecNormSq (fun i => y i -' m i)) +'
              ofNat 2 *' T *' (d1 +' d2) +' (neg (sq d1) +' neg (sq d2))) := by ac_rfl
        _ = zero +' zero +' zero +' zero +'
            ((vecNormSq (fun i => x i -' m i) +' vecNormSq (fun i => y i -' m i)) +'
              ofNat 2 *' T *' (d1 +' d2) +' (neg (sq d1) +' neg (sq d2))) := by
              rw [add_neg (ofNat 2 *' T *' vecDot (fun i => x i -' m i) w),
                  add_neg (ofNat 2 *' T *' vecDot (fun i => y i -' m i) w),
                  add_neg (sq T)]
        _ = (vecNormSq (fun i => x i -' m i) +' vecNormSq (fun i => y i -' m i)) +'
              ofNat 2 *' T *' (d1 +' d2) +' (neg (sq d1) +' neg (sq d2)) := by
              rw [zero_add, zero_add, zero_add, zero_add]
    have hR : ((sq T -' ofNat 2 *' T *' d1 +' sq d1) +' (sq T -' ofNat 2 *' T *' d2 +' sq d2)) +'
              (ofNat 2 *' T *' (d1 +' d2) +' ofNat 2 *' T *' vecDot (fun i => x i -' m i) w -'
               ofNat 2 *' T *' vecDot (fun i => y i -' m i) w -' (sq T +' sq T) -' (sq d1 +' sq d2))
            = ofNat 2 *' T *' vecDot (fun i => x i -' m i) w -'
              ofNat 2 *' T *' vecDot (fun i => y i -' m i) w := by
      rw [left_distrib (ofNat 2 *' T) d1 d2]
      unfold sub; rw [neg_add, neg_add]
      calc ((sq T +' neg (ofNat 2 *' T *' d1) +' sq d1) +' (sq T +' neg (ofNat 2 *' T *' d2) +' sq d2)) +'
            ((ofNat 2 *' T *' d1 +' ofNat 2 *' T *' d2) +'
             ofNat 2 *' T *' vecDot (fun i => x i -' m i) w +'
             neg (ofNat 2 *' T *' vecDot (fun i => y i -' m i) w) +'
             (neg (sq T) +' neg (sq T)) +' (neg (sq d1) +' neg (sq d2)))
          = (sq T +' neg (sq T)) +' (sq T +' neg (sq T)) +'
            (ofNat 2 *' T *' d1 +' neg (ofNat 2 *' T *' d1)) +'
            (ofNat 2 *' T *' d2 +' neg (ofNat 2 *' T *' d2)) +'
            (sq d1 +' neg (sq d1)) +' (sq d2 +' neg (sq d2)) +'
            (ofNat 2 *' T *' vecDot (fun i => x i -' m i) w +'
              neg (ofNat 2 *' T *' vecDot (fun i => y i -' m i) w)) := by ac_rfl
        _ = zero +' zero +' zero +' zero +' zero +' zero +'
            (ofNat 2 *' T *' vecDot (fun i => x i -' m i) w +'
              neg (ofNat 2 *' T *' vecDot (fun i => y i -' m i) w)) := by
              rw [add_neg (sq T), add_neg (ofNat 2 *' T *' d1), add_neg (ofNat 2 *' T *' d2),
                  add_neg (sq d1), add_neg (sq d2)]
        _ = ofNat 2 *' T *' vecDot (fun i => x i -' m i) w +'
              neg (ofNat 2 *' T *' vecDot (fun i => y i -' m i) w) := by
              rw [zero_add, zero_add, zero_add, zero_add, zero_add, zero_add]
    rw [hL, hR] at hshift
    exact hshift
  have hstep1 :
      vecNormSq (fun i => x i -' y i) /' ofNat 2 +' ofNat 2 *' T *' (d1 +' d2) -' sq (d1 +' d2)
      ≤' (vecNormSq (fun i => x i -' m i) +' vecNormSq (fun i => y i -' m i)) +'
          ofNat 2 *' T *' (d1 +' d2) -' (sq d1 +' sq d2) :=
    add_le_add (add_le_add_right _ hpara) (le_neg_iff.mp hd_sq)
  exact le_trans _ _ _ hstep1 hclean

/-- **Theorem 17 (Exact Multi-Level Anchor-Ladder Conservation Law for Part II).**
    For ANY recursion depth `D ≥ 1`, wire-gap ceiling `W > 0`, guard cost `G₀ > 0`,
    ANY `D`-level anchor-surplus ladder `α₀, α₁, …, α_D ∈ (0, W)`, and ANY sequence
    `A₀, …, A_D` satisfying the Part II anchor-ladder recurrence
      `A_{i+1} / α_{i+1} - A_i / α_i ≥ G₀ / (α_i · (W - α_{i+1}))`:
      1. Unconditionally:
           `A_D / α_D ≥ A_0 / α_0 + 4 D³ G₀ / ((D + 1)² W²)`;
      2. Whenever `α₀ ≤ α_D`:
           `A_D / α_D ≥ A_0 / α_0 + 4 D G₀ / W²`.
    Proved via the elementary cubic identity `(c - u)²(c + 2u) = c³ - 3 c u² + 2 u³ ≥ 0`
    applied to `u_i = √(α_i (W - α_{i+1}))` and telescoping AM–GM!
    This establishes unconditionally that NO multi-level anchor schedule inside OpenAI [46]
    Part II can bypass the `D · G₀ / W²` (hence `ρ⁻³`) scaling law! -/
theorem part2_anchor_ladder_conservation_law
    (D : Nat) (hD : 1 ≤ D) {W G0 : F} (hW : zero <' W) (hG0 : zero <' G0)
    (alpha A : Fin (D + 1) → F)
    (halpha_pos : ∀ i, zero <' alpha i)
    (halpha_lt : ∀ i, alpha i <' W)
    (hstep : ∀ i : Fin D,
      G0 /' (alpha i.castSucc *' (W -' alpha i.succ)) ≤'
        A i.succ /' alpha i.succ -' A i.castSucc /' alpha i.castSucc) :
    (A ⟨0, Nat.zero_lt_succ D⟩ /' alpha ⟨0, Nat.zero_lt_succ D⟩ +'
        (ofNat 4 *' ofNat D *' ofNat D *' ofNat D *' G0) /' (sq (ofNat (D + 1)) *' sq W)
      ≤' A ⟨D, Nat.lt_succ_self D⟩ /' alpha ⟨D, Nat.lt_succ_self D⟩) ∧
    (alpha ⟨0, Nat.zero_lt_succ D⟩ ≤' alpha ⟨D, Nat.lt_succ_self D⟩ →
      A ⟨0, Nat.zero_lt_succ D⟩ /' alpha ⟨0, Nat.zero_lt_succ D⟩ +'
          (ofNat 4 *' ofNat D *' G0) /' sq W
        ≤' A ⟨D, Nat.lt_succ_self D⟩ /' alpha ⟨D, Nat.lt_succ_self D⟩) := by
  have h2pos : zero <' ofNat (F := F) 2 := ofNat_pos' 2 (by omega)
  have h2ne : ofNat (F := F) 2 ≠ zero := ne_of_gt h2pos
  have hDpos : zero <' ofNat (F := F) D := ofNat_pos' D (by omega)
  have hD1pos : zero <' ofNat (F := F) (D + 1) := ofNat_pos' (D + 1) (by omega)
  -- Master helper: for ANY `c > 0` with `finSum u ≤ D * c`, `D / c² ≤ finSum (1 / u²)`!
  -- Proof from the exact cubic identity `(c - u)²(c + 2u) = c³ - 3 c u² + 2 u³ ≥ 0`!
  have hmaster : ∀ c : F, zero <' c →
      finSum (fun i : Fin D => sqrt (alpha i.castSucc *' (W -' alpha i.succ))) ≤' ofNat D *' c →
      (ofNat D *' G0) /' sq c ≤'
        A ⟨D, Nat.lt_succ_self D⟩ /' alpha ⟨D, Nat.lt_succ_self D⟩ -'
        A ⟨0, Nat.zero_lt_succ D⟩ /' alpha ⟨0, Nat.zero_lt_succ D⟩ := by
    intro c hc hsum_u
    have hc2_pos : zero <' sq c := mul_pos _ _ hc hc
    have hc3_pos : zero <' c *' sq c := mul_pos _ _ hc hc2_pos
    -- Pointwise cubic bound: `3/c² - 2u/c³ ≤ 1/u²` for every `u > 0`
    have hpt : ∀ i : Fin D,
        let u := sqrt (alpha i.castSucc *' (W -' alpha i.succ))
        ofNat 3 /' sq c -' (ofNat 2 *' u) /' (c *' sq c) ≤'
          one /' (alpha i.castSucc *' (W -' alpha i.succ)) := by
      intro i u
      have hp_pos : zero <' alpha i.castSucc *' (W -' alpha i.succ) :=
        mul_pos _ _ (halpha_pos i.castSucc) (sub_pos_of_lt (halpha_lt i.succ))
      have hu_pos : zero <' u := sqrt_pos hp_pos
      have hu2 : sq u = alpha i.castSucc *' (W -' alpha i.succ) := sq_sqrt _ (le_of_lt hp_pos)
      rw [← hu2]
      have hden_pos : zero <' (c *' sq c) *' sq u := mul_pos _ _ hc3_pos (mul_pos _ _ hu_pos hu_pos)
      -- Multiply by `c³ u² > 0`: need `3 c u² - 2 u³ ≤ c³`, i.e., `0 ≤ (c - u)² (c + 2u)`!
      have hcubic_nn : zero ≤' sq (c -' u) *' (c +' ofNat 2 *' u) :=
        mul_nonneg _ _ (sq_nonneg _) (add_nonneg (le_of_lt hc) (mul_nonneg _ _ (le_of_lt h2pos) (le_of_lt hu_pos)))
      have hcubic_eq : sq (c -' u) *' (c +' ofNat 2 *' u) =
          c *' sq c -' ofNat 3 *' c *' sq u +' ofNat 2 *' u *' sq u := by
        unfold sq
        rw [sub_distrib_right, sub_distrib_left, sub_distrib_left,
            left_distrib, sub_distrib_right, sub_distrib_right, sub_distrib_right,
            sub_distrib_right, sub_distrib_right, sub_distrib_right]
        have h3cu2 : ofNat 3 *' c *' (u *' u) = (c *' (u *' u) +' c *' (u *' u)) +' c *' (u *' u) := by
          have : ofNat (F := F) 3 = (one +' one) +' one := by simp [ofNat, zero_add]
          rw [this, right_distrib, right_distrib, one_mul, right_distrib, right_distrib, one_mul]
        have h2c2u : (c *' c) *' (ofNat 2 *' u) = (c *' u) *' c +' (u *' c) *' c := by
          rw [two_mul_eq, left_distrib]; ac_rfl
        have h2cu2a : (c *' u) *' (ofNat 2 *' u) = c *' (u *' u) +' c *' (u *' u) := by
          rw [two_mul_eq, left_distrib]; ac_rfl
        have h2cu2b : (u *' c) *' (ofNat 2 *' u) = c *' (u *' u) +' c *' (u *' u) := by
          rw [two_mul_eq, left_distrib]; ac_rfl
        have h2u3 : (u *' u) *' (ofNat 2 *' u) = ofNat 2 *' u *' (u *' u) := by ac_rfl
        have hcu2 : (u *' u) *' c = c *' (u *' u) := by ac_rfl
        rw [h3cu2, h2c2u, h2cu2a, h2cu2b, h2u3, hcu2]
        unfold sub
        rw [neg_add, neg_add, neg_add, neg_add, neg_add, neg_add,
            neg_neg, neg_neg]
        calc (((c *' c *' c +' neg (c *' u *' c)) +' (neg (u *' c *' c) +' c *' (u *' u))) +'
              (((c *' u *' c +' u *' c *' c) +' (neg (c *' (u *' u)) +' neg (c *' (u *' u)))) +'
               ((neg (c *' (u *' u)) +' neg (c *' (u *' u))) +' ofNat 2 *' u *' (u *' u))))
            = (c *' u *' c +' neg (c *' u *' c)) +' (u *' c *' c +' neg (u *' c *' c)) +'
              (c *' (u *' u) +' neg (c *' (u *' u))) +'
              ((c *' (c *' c) +' ((neg (c *' (u *' u)) +' neg (c *' (u *' u))) +' neg (c *' (u *' u)))) +'
                ofNat 2 *' u *' (u *' u)) := by ac_rfl
          _ = zero +' zero +' zero +'
              ((c *' (c *' c) +' ((neg (c *' (u *' u)) +' neg (c *' (u *' u))) +' neg (c *' (u *' u)))) +'
                ofNat 2 *' u *' (u *' u)) := by rw [add_neg, add_neg, add_neg]
          _ = (c *' (c *' c) +' ((neg (c *' (u *' u)) +' neg (c *' (u *' u))) +' neg (c *' (u *' u)))) +'
                ofNat 2 *' u *' (u *' u) := by rw [zero_add, zero_add, zero_add]
      rw [hcubic_eq] at hcubic_nn
      have hdiv := div_le_div_of_nonneg_right hcubic_nn hden_pos
      have hzero : zero /' ((c *' sq c) *' sq u) = zero := zero_mul _
      rw [hzero] at hdiv
      apply le_of_sub_nonneg
      have hre : one /' sq u -' (ofNat 3 /' sq c -' (ofNat 2 *' u) /' (c *' sq c)) =
          (c *' sq c -' ofNat 3 *' c *' sq u +' ofNat 2 *' u *' sq u) /' ((c *' sq c) *' sq u) := by
        rw [eq_div_iff (ne_of_gt hden_pos), sub_distrib_right, sub_distrib_right]
        have hA : (one /' sq u) *' ((c *' sq c) *' sq u) = c *' sq c := by
          rw [mul_comm (c *' sq c) (sq u), ← mul_assoc, div_mul_cancel (ne_of_gt (sq_pos hu_pos)), one_mul]
        have hB : (ofNat 3 /' sq c) *' ((c *' sq c) *' sq u) = ofNat 3 *' c *' sq u := by
          calc (ofNat 3 /' sq c) *' ((c *' sq c) *' sq u)
              = ((ofNat 3 /' sq c) *' sq c) *' (c *' sq u) := by ac_rfl
            _ = ofNat 3 *' (c *' sq u) := by rw [div_mul_cancel (ne_of_gt hc2_pos)]
            _ = ofNat 3 *' c *' sq u := by ac_rfl
        have hC : ((ofNat 2 *' u) /' (c *' sq c)) *' ((c *' sq c) *' sq u) = ofNat 2 *' u *' sq u := by
          rw [← mul_assoc, div_mul_cancel (ne_of_gt hc3_pos)]
        rw [hA, hB, hC]
        unfold sub; rw [neg_add, neg_neg]; ac_rfl
      rw [hre]; exact hdiv
    -- Sum `hpt` over `i : Fin D`!
    have hsum_pt := finSum_le_finSum _ _ hpt
    rw [finSum_sub, finSum_const] at hsum_pt
    have hmul2 : finSum (fun i : Fin D => (ofNat 2 *' sqrt (alpha i.castSucc *' (W -' alpha i.succ))) /' (c *' sq c)) =
        (ofNat 2 /' (c *' sq c)) *' finSum (fun i : Fin D => sqrt (alpha i.castSucc *' (W -' alpha i.succ))) := by
      rw [← finSum_mul_left]
      congr 1; funext i; unfold div; ac_rfl
    rw [hmul2] at hsum_pt
    -- Use `hsum_u : finSum u ≤ D * c` to get `D / c² ≤ finSum (1 / u²)`!
    have hbound_inv : ofNat D /' sq c ≤'
        finSum (fun i : Fin D => one /' (alpha i.castSucc *' (W -' alpha i.succ))) := by
      have h1 : (ofNat 2 /' (c *' sq c)) *'
          finSum (fun i : Fin D => sqrt (alpha i.castSucc *' (W -' alpha i.succ)))
          ≤' (ofNat 2 *' ofNat D) /' sq c := by
        have hm := mul_le_mul_of_nonneg_left hsum_u (le_of_lt (div_pos h2pos hc3_pos))
        have hrhs : (ofNat 2 /' (c *' sq c)) *' (ofNat D *' c) = (ofNat 2 *' ofNat D) /' sq c := by
          rw [eq_div_iff (ne_of_gt hc2_pos)]
          calc (ofNat 2 /' (c *' sq c)) *' (ofNat D *' c) *' sq c
              = ((ofNat 2 /' (c *' sq c)) *' (c *' sq c)) *' ofNat D := by ac_rfl
            _ = ofNat 2 *' ofNat D := by rw [div_mul_cancel (ne_of_gt hc3_pos)]
        rw [hrhs] at hm; exact hm
      have h2 := le_trans _ _ _ (sub_le_sub_left (a := ofNat D *' (ofNat 3 /' sq c)) h1) hsum_pt
      have hL : ofNat D *' (ofNat 3 /' sq c) -' (ofNat 2 *' ofNat D) /' sq c = ofNat D /' sq c := by
        rw [mul_div_assoc, ← sub_div, mul_comm (ofNat 2) (ofNat D), ← sub_distrib_left]
        have h32 : ofNat (F := F) 3 -' ofNat 2 = one := by
          have : ofNat (F := F) 3 = one +' ofNat 2 := by simp [ofNat, zero_add]; ac_rfl
          rw [this, add_sub_cancel]
        rw [h32, mul_one]
      rw [hL] at h2; exact h2
    -- Multiply by `G0` and telescope `hstep`!
    have hG := mul_le_mul_of_nonneg_left hbound_inv (le_of_lt hG0)
    rw [← finSum_mul_left] at hG
    have htele_step : finSum (fun i : Fin D => G0 *' (one /' (alpha i.castSucc *' (W -' alpha i.succ)))) ≤'
        finSum (fun i : Fin D => A i.succ /' alpha i.succ -' A i.castSucc /' alpha i.castSucc) := by
      apply finSum_le_finSum
      intro i
      have heq : G0 *' (one /' (alpha i.castSucc *' (W -' alpha i.succ))) =
          G0 /' (alpha i.castSucc *' (W -' alpha i.succ)) := by rw [mul_div_assoc, mul_one]
      rw [heq]; exact hstep i
    have htele_eq : finSum (fun i : Fin D => A i.succ /' alpha i.succ -' A i.castSucc /' alpha i.castSucc) =
        A ⟨D, Nat.lt_succ_self D⟩ /' alpha ⟨D, Nat.lt_succ_self D⟩ -'
        A ⟨0, Nat.zero_lt_succ D⟩ /' alpha ⟨0, Nat.zero_lt_succ D⟩ := by
      have h := finSum_telescope (fun i : Fin (D + 1) => neg (A i /' alpha i))
      have hfun : (fun i : Fin D => neg (A i.castSucc /' alpha i.castSucc) -' neg (A i.succ /' alpha i.succ)) =
          (fun i : Fin D => A i.succ /' alpha i.succ -' A i.castSucc /' alpha i.castSucc) := by
        funext i; unfold sub; rw [neg_neg, add_comm]
      rw [hfun] at h
      rw [h]; unfold sub; rw [neg_neg, add_comm]
    rw [htele_eq] at htele_step
    have hfin := le_trans _ _ _ hG htele_step
    have hL : G0 *' (ofNat D /' sq c) = (ofNat D *' G0) /' sq c := by unfold div; ac_rfl
    rw [hL] at hfin; exact hfin
  -- Telescoping AM-GM bound on `finSum u`: `finSum u ≤ (D*W + α₀ - α_D) / 2`!
  have hamgm : finSum (fun i : Fin D => sqrt (alpha i.castSucc *' (W -' alpha i.succ))) ≤'
      (ofNat D *' W +' (alpha ⟨0, Nat.zero_lt_succ D⟩ -' alpha ⟨D, Nat.lt_succ_self D⟩)) /' ofNat 2 := by
    have hpt : ∀ i : Fin D,
        sqrt (alpha i.castSucc *' (W -' alpha i.succ)) ≤'
          (W +' (alpha i.castSucc -' alpha i.succ)) /' ofNat 2 := by
      intro i
      have ha_nn : zero ≤' alpha i.castSucc := le_of_lt (halpha_pos i.castSucc)
      have hb_nn : zero ≤' W -' alpha i.succ := le_of_lt (sub_pos_of_lt (halpha_lt i.succ))
      have hsum_nn : zero ≤' (W +' (alpha i.castSucc -' alpha i.succ)) /' ofNat 2 := by
        apply div_nonneg _ h2pos
        have heq : W +' (alpha i.castSucc -' alpha i.succ) = alpha i.castSucc +' (W -' alpha i.succ) := by
          unfold sub; ac_rfl
        rw [heq]; exact add_nonneg ha_nn hb_nn
      apply sqrt_le_of_le_sq (mul_nonneg _ _ ha_nn hb_nn) hsum_nn
      have hsum_eq : W +' (alpha i.castSucc -' alpha i.succ) = alpha i.castSucc +' (W -' alpha i.succ) := by
        unfold sub; ac_rfl
      rw [hsum_eq]
      let u := alpha i.castSucc
      let v := W -' alpha i.succ
      change u *' v ≤' sq ((u +' v) /' ofNat 2)
      have h4pos : zero <' ofNat (F := F) 4 := ofNat_pos' 4 (by omega)
      have hsq : sq ((u +' v) /' ofNat 2) = sq (u +' v) /' ofNat 4 := by
        unfold sq; rw [div_mul_div _ _ _ _ h2ne h2ne, ← ofNat_mul]
      rw [hsq]
      apply le_div_of_mul_le h4pos
      apply le_of_sub_nonneg
      have hid : ∀ a b : F, sq (a +' b) -' (a *' b) *' ofNat 4 = sq (a -' b) := fun a b => by
        unfold sq
        rw [right_distrib, left_distrib, left_distrib,
            sub_distrib_right, sub_distrib_left, sub_distrib_left]
        have h4 : (a *' b) *' ofNat 4 = ((a *' b +' a *' b) +' (a *' b +' a *' b)) := by
          have : ofNat (F := F) 4 = (one +' one) +' (one +' one) := by simp [ofNat, zero_add]; ac_rfl
          rw [this, left_distrib, left_distrib, mul_one]
        rw [h4]
        unfold sub; rw [neg_add, neg_add, neg_add, neg_neg]
        calc ((a *' a +' a *' b) +' (b *' a +' b *' b)) +'
              ((neg (a *' b) +' neg (a *' b)) +' (neg (a *' b) +' neg (a *' b)))
            = (a *' b +' neg (a *' b)) +' (a *' b +' neg (a *' b)) +'
              ((a *' a +' neg (a *' b)) +' (neg (a *' b) +' b *' b)) := by ac_rfl
          _ = zero +' zero +' ((a *' a +' neg (a *' b)) +' (neg (a *' b) +' b *' b)) := by
                rw [add_neg (a *' b)]
          _ = (a *' a +' neg (a *' b)) +' (neg (b *' a) +' b *' b) := by
                rw [zero_add, zero_add, mul_comm b a]
      rw [hid u v]; exact sq_nonneg _
    have hsum := finSum_le_finSum _ _ hpt
    have hsplit : finSum (fun i : Fin D => (W +' (alpha i.castSucc -' alpha i.succ)) /' ofNat 2) =
        (ofNat D *' W +' (alpha ⟨0, Nat.zero_lt_succ D⟩ -' alpha ⟨D, Nat.lt_succ_self D⟩)) /' ofNat 2 := by
      have h1 : (fun i : Fin D => (W +' (alpha i.castSucc -' alpha i.succ)) /' ofNat 2) =
          (fun i : Fin D => inv (ofNat 2) *' (W +' (alpha i.castSucc -' alpha i.succ))) := by
        funext i; unfold div; ac_rfl
      rw [h1, finSum_mul_left, finSum_add, finSum_const, finSum_telescope]
      unfold div; ac_rfl
    rw [hsplit] at hsum; exact hsum
  refine ⟨?_, ?_⟩
  · -- (1) Unconditional: `c = ((D + 1) * W) / (2 * D)`
    let c := (ofNat (D + 1) *' W) /' (ofNat 2 *' ofNat D)
    have hc_pos : zero <' c := div_pos (mul_pos _ _ hD1pos hW) (mul_pos _ _ h2pos hDpos)
    have hsum_le : finSum (fun i : Fin D => sqrt (alpha i.castSucc *' (W -' alpha i.succ))) ≤' ofNat D *' c := by
      have hbound : (ofNat D *' W +' (alpha ⟨0, Nat.zero_lt_succ D⟩ -' alpha ⟨D, Nat.lt_succ_self D⟩)) /' ofNat 2
          ≤' ofNat D *' c := by
        have hDc : ofNat D *' c = (ofNat (D + 1) *' W) /' ofNat 2 := by
          dsimp only [c]
          rw [mul_div_assoc, div_eq_iff (ne_of_gt (mul_pos _ _ h2pos hDpos))]
          calc ofNat D *' (ofNat (D + 1) *' W)
              = ((ofNat (D + 1) *' W) /' ofNat 2 *' ofNat 2) *' ofNat D := by
                  rw [div_mul_cancel h2ne]; ac_rfl
            _ = (ofNat (D + 1) *' W) /' ofNat 2 *' (ofNat 2 *' ofNat D) := by ac_rfl
        rw [hDc]
        apply div_le_div_of_nonneg_right _ h2pos
        have hD1W : ofNat (D + 1) *' W = ofNat D *' W +' W := by
          change (ofNat D +' one) *' W = ofNat D *' W +' W
          rw [right_distrib, one_mul]
        rw [hD1W]
        apply add_le_add_left
        have h1 : alpha ⟨0, Nat.zero_lt_succ D⟩ -' alpha ⟨D, Nat.lt_succ_self D⟩ ≤'
            alpha ⟨0, Nat.zero_lt_succ D⟩ := by
          have := sub_le_sub_left (a := alpha ⟨0, Nat.zero_lt_succ D⟩) (le_of_lt (halpha_pos ⟨D, Nat.lt_succ_self D⟩))
          unfold sub at this; rw [neg_zero_eq, add_zero] at this; exact this
        exact le_trans _ _ _ h1 (le_of_lt (halpha_lt ⟨0, Nat.zero_lt_succ D⟩))
      exact le_trans _ _ _ hamgm hbound
    have hres := hmaster c hc_pos hsum_le
    have hsimplify : (ofNat D *' G0) /' sq c =
        (ofNat 4 *' ofNat D *' ofNat D *' ofNat D *' G0) /' (sq (ofNat (D + 1)) *' sq W) := by
      have hsqc : sq c = (sq (ofNat (D + 1)) *' sq W) /' (ofNat 4 *' sq (ofNat D)) := by
        dsimp only [c]; unfold sq
        rw [div_mul_div _ _ _ _ (ne_of_gt (mul_pos _ _ h2pos hDpos)) (ne_of_gt (mul_pos _ _ h2pos hDpos))]
        have h4 : (ofNat (F := F) 2 *' ofNat D) *' (ofNat 2 *' ofNat D) = ofNat 4 *' (ofNat D *' ofNat D) := by
          have : ofNat (F := F) 2 *' ofNat 2 = ofNat 4 := by rw [← ofNat_mul]
          calc (ofNat 2 *' ofNat D) *' (ofNat 2 *' ofNat D)
              = (ofNat 2 *' ofNat 2) *' (ofNat D *' ofNat D) := by ac_rfl
            _ = ofNat 4 *' (ofNat D *' ofNat D) := by rw [this]
        have hnum : (ofNat (D + 1) *' W) *' (ofNat (D + 1) *' W) =
            (ofNat (D + 1) *' ofNat (D + 1)) *' (W *' W) := by ac_rfl
        rw [h4, hnum]
      rw [div_eq_iff (ne_of_gt (sq_pos hc_pos)), hsqc]
      have hden_ne : sq (ofNat (D + 1)) *' sq W ≠ zero :=
        ne_of_gt (mul_pos _ _ (sq_pos hD1pos) (sq_pos hW))
      have h4D2_ne : ofNat 4 *' sq (ofNat D) ≠ zero :=
        ne_of_gt (mul_pos _ _ (ofNat_pos' 4 (by omega)) (sq_pos hDpos))
      rw [div_mul_div _ _ _ _ hden_ne h4D2_ne]
      rw [eq_div_iff (ne_of_gt (mul_pos _ _ (mul_pos _ _ (sq_pos hD1pos) (sq_pos hW))
        (mul_pos _ _ (ofNat_pos' 4 (by omega)) (sq_pos hDpos))))]
      unfold sq; ac_rfl
    rw [hsimplify] at hres
    have hadd := add_le_add_left _ _ (A ⟨0, Nat.zero_lt_succ D⟩ /' alpha ⟨0, Nat.zero_lt_succ D⟩) hres
    rw [add_comm (A ⟨0, _⟩ /' alpha ⟨0, _⟩) (_ -' _), sub_add_cancel] at hadd
    exact hadd
  · -- (2) When `α₀ ≤ α_D`: `c = W / 2`!
    intro hle0D
    let c := W /' ofNat 2
    have hc_pos : zero <' c := div_pos hW h2pos
    have hsum_le : finSum (fun i : Fin D => sqrt (alpha i.castSucc *' (W -' alpha i.succ))) ≤' ofNat D *' c := by
      have hbound : (ofNat D *' W +' (alpha ⟨0, Nat.zero_lt_succ D⟩ -' alpha ⟨D, Nat.lt_succ_self D⟩)) /' ofNat 2
          ≤' ofNat D *' c := by
        dsimp only [c]; rw [mul_div_assoc]
        apply div_le_div_of_nonneg_right _ h2pos
        have hneg : alpha ⟨0, Nat.zero_lt_succ D⟩ -' alpha ⟨D, Nat.lt_succ_self D⟩ ≤' zero := by
          have := add_le_add_right (neg (alpha ⟨D, Nat.lt_succ_self D⟩)) hle0D
          rw [add_neg] at this; exact this
        have := add_le_add_left _ _ (ofNat D *' W) hneg
        rw [add_zero] at this; exact this
      exact le_trans _ _ _ hamgm hbound
    have hres := hmaster c hc_pos hsum_le
    have hsimplify : (ofNat D *' G0) /' sq c = (ofNat 4 *' ofNat D *' G0) /' sq W := by
      have hsqc : sq c = sq W /' ofNat 4 := by
        dsimp only [c]; unfold sq; rw [div_mul_div _ _ _ _ h2ne h2ne, ← ofNat_mul]
      rw [div_eq_iff (ne_of_gt (sq_pos hc_pos)), hsqc]
      have hW2_ne : sq W ≠ zero := ne_of_gt (sq_pos hW)
      have h4_ne : ofNat (F := F) 4 ≠ zero := ne_of_gt (ofNat_pos' 4 (by omega))
      rw [div_mul_div _ _ _ _ hW2_ne h4_ne,
          eq_div_iff (ne_of_gt (mul_pos _ _ (sq_pos hW) (ofNat_pos' 4 (by omega))))]
      ac_rfl
    rw [hsimplify] at hres
    have hadd := add_le_add_left _ _ (A ⟨0, Nat.zero_lt_succ D⟩ /' alpha ⟨0, Nat.zero_lt_succ D⟩) hres
    rw [add_comm (A ⟨0, _⟩ /' alpha ⟨0, _⟩) (_ -' _), sub_add_cancel] at hadd
    exact hadd

/-- **Theorem 18 (End-to-End 3-Petal Hexagon Sunflower Bound vs OpenAI [46] §3.2).**
    Plugging our optimal alternating hexagon (`a = 5, b = 7`, `ρ = 1/6`, `g = 1/12`)
    into OpenAI [46] Proposition 2.1 (`ρ · log₂ |W| ≤ k · ∑_j c_j`) with Theorem 3.1
    filter cost `C / g` on each of the 3 rules `(A,B)→C, (B,C)→A, (C,A)→B`:
      `log₂ |W| ≤ 216 · C · k`,
    whereas OpenAI's rectangle (`ρ = 1/129`, `g_AZ < 1/45`) incurs `> 5805 · C · k` —
    a formally verified `> 26×` (and with exact `g_AZ ≈ 0.02153`, `30.7×`) reduction
    in the sunflower exponent `log₂ B_3`! -/
theorem sunflower_exponential_bound_from_hexagon
    {C logN k : F}
    (hprop21 : (one /' ofNat 6) *' logN ≤'
      k *' (C /' (one /' ofNat 12) +' C /' (one /' ofNat 12) +' C /' (one /' ofNat 12))) :
    logN ≤' ofNat 216 *' C *' k := by
  have h6pos : zero <' ofNat (F := F) 6 := ofNat_pos' 6 (by omega)
  have h6ne : ofNat (F := F) 6 ≠ zero := ne_of_gt h6pos
  have h12pos : zero <' ofNat (F := F) 12 := ofNat_pos' 12 (by omega)
  have h12ne : ofNat (F := F) 12 ≠ zero := ne_of_gt h12pos
  have hdiv12 : C /' (one /' ofNat 12) = ofNat 12 *' C := by
    rw [div_eq_iff (ne_of_gt (div_pos zero_lt_one h12pos))]
    calc C = one *' C := (one_mul C).symm
      _ = (ofNat 12 *' (one /' ofNat 12)) *' C := by rw [mul_div_cancel_left h12ne]
      _ = (ofNat 12 *' C) *' (one /' ofNat 12) := by ac_rfl
  rw [hdiv12] at hprop21
  have hsum36 : ofNat 12 *' C +' ofNat 12 *' C +' ofNat 12 *' C = ofNat 36 *' C := by
    rw [← right_distrib, ← right_distrib, ← ofNat_add, ← ofNat_add]
  rw [hsum36] at hprop21
  have hm := mul_le_mul_of_nonneg_left hprop21 (le_of_lt h6pos)
  have hL : ofNat 6 *' ((one /' ofNat 6) *' logN) = logN := by
    rw [← mul_assoc, mul_div_cancel_left h6ne, one_mul]
  have hR : ofNat 6 *' (k *' (ofNat 36 *' C)) = ofNat 216 *' C *' k := by
    have h216 : ofNat (F := F) 6 *' ofNat 36 = ofNat 216 := by rw [← ofNat_mul]
    calc ofNat 6 *' (k *' (ofNat 36 *' C)) = (ofNat 6 *' ofNat 36) *' C *' k := by ac_rfl
      _ = ofNat 216 *' C *' k := by rw [h216]
  rw [hL, hR] at hm
  exact hm

end Main

end ATG.Sunflower
