/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Tactic.Ring

/-!
# A group built from four marked lines and a path

Take a plane and four one-dimensional spaces over `ZMod 3`. The alternating products
record the determinant on the plane, one linear form per vertex, and the three edges
of the path. Independent signs on the five spaces act on the resulting group.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.SignPath

/-- The field of integers modulo three. -/
abbrev F := ZMod 3

/-- The four vertices of the path, numbered from `0` to `3`. -/
abbrev I := Fin 4

/-- A choice of a unit of `F` for the plane (`none`) and for each vertex (`some i`). -/
abbrev D := Option I → Fˣ

/-- Two plane coordinates and one coordinate for each of the four vertices, all in `F`. -/
abbrev V := F × F × (I → F)

/-- One determinant coordinate, four vertex coordinates, and three edge coordinates over `F`. -/
abbrev W := F × (I → F) × (Fin 3 → F)

/-- The forms at the two leftmost vertices coincide. -/
def form (i : I) (a b : F) : F := if i = 2 then b else if i = 3 then a + b else a

/-- Alternating product with one coordinate per plane, vertex, and edge. -/
def cross (v u : V) : W :=
  (v.1 * u.2.1 - u.1 * v.2.1,
   fun i ↦ form i v.1 v.2.1 * u.2.2 i - form i u.1 u.2.1 * v.2.2 i,
   fun j ↦ v.2.2 j.castSucc * u.2.2 j.succ - u.2.2 j.castSucc * v.2.2 j.succ)

/-- The same sign acts on both plane coordinates. -/
def act (d : D) (v : V) : V :=
  (d none * v.1, d none * v.2.1, fun i ↦ d (some i) * v.2.2 i)

/-- Signs act on a product through the two factors. -/
def twist (d : D) (w : W) : W :=
  (w.1, fun i ↦ (d none : F) * d (some i) * w.2.1 i,
   fun j ↦ (d (some j.castSucc) : F) * d (some j.succ) * w.2.2 j)

/-- Each unit of `ZMod 3` squares to one by `pow_card_eq_one'`, since there are two units. -/
lemma sign_sq (s : Fˣ) : (s : F) ^ 2 = 1 := by
  have h := pow_card_eq_one' (x := s)
  rw [Nat.card_units, Nat.card_zmod] at h
  change s ^ 2 = 1 at h
  simpa using congrArg Units.val h

/-- By `sq_eq_one_iff`, every unit of `ZMod 3` is either one or minus one. -/
lemma sign_cases (s : Fˣ) : (s : F) = 1 ∨ (s : F) = -1 :=
  sq_eq_one_iff.mp (sign_sq s)

private lemma form_add (i : I) (a b c d : F) :
    form i (a + c) (b + d) = form i a b + form i c d := by
  unfold form
  split_ifs <;> ring

private lemma form_mul (i : I) (a b c : F) : form i (c * a) (c * b) = c * form i a b := by
  unfold form
  split_ifs <;> ring

private lemma cross_add_left (u v w : V) : cross (u + v) w = cross u w + cross v w := by
  ext <;> simp [cross, form_add] <;> ring

private lemma cross_add_right (u v w : V) : cross u (v + w) = cross u v + cross u w := by
  ext <;> simp [cross, form_add] <;> ring

/-- The alternating product vanishes when its second vector is zero. -/
@[simp] lemma cross_zero (v : V) : cross v 0 = 0 := by
  ext <;> simp [cross, form]

/-- The alternating product vanishes when its first vector is zero. -/
@[simp] lemma zero_cross (v : V) : cross 0 v = 0 := by
  ext <;> simp [cross, form]

/-- The alternating product of a vector with itself is zero. -/
@[simp] lemma cross_self (v : V) : cross v v = 0 := by
  ext <;> simp [cross]

private lemma cross_act (d : D) (v u : V) : cross (act d v) (act d u) = twist d (cross v u) := by
  ext <;> simp [cross, act, twist, form_mul] <;> ring_nf
  simp [sign_sq]

/-- The identity sign assignment fixes every vector in `V`. -/
@[simp] lemma act_one (v : V) : act 1 v = v := by ext <;> simp [act]

/-- Every sign assignment fixes the zero vector in `V`. -/
@[simp] lemma act_zero (d : D) : act d 0 = 0 := by ext <;> simp [act]

/-- The identity sign assignment fixes every vector in `W`. -/
@[simp] lemma twist_one (w : W) : twist 1 w = w := by ext <;> simp [twist]

/-- Every sign assignment fixes the zero vector in `W`. -/
@[simp] lemma twist_zero (d : D) : twist d 0 = 0 := by ext <;> simp [twist]

private lemma act_mul (d e : D) (v : V) : act (d * e) v = act d (act e v) := by
  ext <;> simp [act, mul_assoc]

private lemma twist_mul (d e : D) (w : W) : twist (d * e) w = twist d (twist e w) := by
  ext <;> simp [twist] <;> ring

private lemma act_add (d : D) (v u : V) : act d (v + u) = act d v + act d u := by
  ext <;> simp [act, mul_add]

private lemma twist_add (d : D) (w r : W) : twist d (w + r) = twist d w + twist d r := by
  ext <;> simp [twist, mul_add]

/-- The signed group in coordinates. The last coordinate is central in the odd-order part. -/
@[ext] structure G where
  s : D
  v : V
  w : W

private def coordinates : G ≃ D × V × W where
  toFun x := (x.s, x.v, x.w)
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The set of triples of signs, vectors in `V`, and vectors in `W` is finite. -/
instance instFiniteG : Finite G := Finite.of_equiv _ coordinates.symm

/-- There are `2 ^ 5` sign assignments, one binary choice for each of the five positions. -/
lemma card_signs : Nat.card D = 2 ^ 5 := by
  have h : Nat.card (Option I) = 5 := by rw [Nat.card_eq_fintype_card]; decide
  rw [Nat.card_fun, h, Nat.card_units, Nat.card_zmod]

/-- The signed group `G` has `2 ^ 5 * 3 ^ 14` elements. -/
lemma card_group : Nat.card G = 2 ^ 5 * 3 ^ 14 := by
  rw [Nat.card_congr coordinates, Nat.card_prod, card_signs]
  simp only [V, W, I, F, Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  rfl

/-- Multiply the signs and add the vector coordinates after acting on the right operand
by the left signs. Add the alternating product of the left and transformed right `V` vectors
to the `W` coordinate. -/
instance instMulG : Mul G :=
  ⟨fun x y ↦ ⟨x.s * y.s, x.v + act x.s y.v, x.w + twist x.s y.w + cross x.v (act x.s y.v)⟩⟩

/-- The identity has all signs equal to one and both vector coordinates zero. -/
instance instOneG : One G := ⟨⟨1, 0, 0⟩⟩

/-- Invert the signs and act by these inverse signs on the negated `V` and `W` coordinates. -/
instance instInvG : Inv G := ⟨fun x ↦ ⟨x.s⁻¹, act x.s⁻¹ (-x.v), twist x.s⁻¹ (-x.w)⟩⟩

/-- The signs of a product are the pointwise products of the two sign assignments. -/
@[simp] lemma mul_s (x y : G) : (x * y).s = x.s * y.s := rfl

/-- The `V` coordinate of `x * y` adds `x.v` to `y.v` acted on by the signs of `x`. -/
@[simp] lemma mul_v (x y : G) : (x * y).v = x.v + act x.s y.v := rfl

/-- The `W` coordinate of `x * y` is the sum of `x.w`, the twist of `y.w` by `x.s`,
and the alternating product of `x.v` with `act x.s y.v`. -/
@[simp] lemma mul_w (x y : G) :
    (x * y).w = x.w + twist x.s y.w + cross x.v (act x.s y.v) := rfl

@[simp] private lemma one_s : (1 : G).s = 1 := rfl
@[simp] private lemma one_v : (1 : G).v = 0 := rfl
@[simp] private lemma one_w : (1 : G).w = 0 := rfl

/-- The sign assignment of the inverse is the pointwise inverse of the original signs. -/
@[simp] lemma inv_s (x : G) : x⁻¹.s = x.s⁻¹ := rfl

/-- The `V` coordinate of the inverse is the negative of `x.v` acted on by `x.s⁻¹`. -/
@[simp] lemma inv_v (x : G) : x⁻¹.v = act x.s⁻¹ (-x.v) := rfl

/-- The `W` coordinate of the inverse is the twist of `-x.w` by `x.s⁻¹`. -/
@[simp] lemma inv_w (x : G) : x⁻¹.w = twist x.s⁻¹ (-x.w) := rfl

/-- The signed triples form a group under the multiplication with alternating term `cross`. -/
instance instGroupG : Group G := Group.ofRightAxioms
  (by
    intro x y z
    apply G.ext <;> simp only [mul_s, mul_v, mul_w, mul_assoc, act_add, twist_add, act_mul,
      twist_mul, cross_add_left, cross_add_right, cross_act, add_assoc]
    ac_rfl)
  (by intro x; apply G.ext <;> simp)
  (by
    intro x
    have h : cross x.v (-x.v) = 0 := by
      simpa using (cross_add_right x.v x.v (-x.v)).symm
    apply G.ext <;> simp [← act_mul, ← twist_mul, h])

/-- The diagonal complement. -/
def diag (d : D) : G := ⟨d, 0, 0⟩

/-- A lift from the six-dimensional space. -/
def lift (v : V) : G := ⟨1, v, 0⟩

/-- A lift from the space of alternating products. -/
def central (w : W) : G := ⟨1, 0, w⟩

/-- The diagonal embedding takes products of sign assignments to products in `G`. -/
lemma diag_mul (d e : D) : diag (d * e) = diag d * diag e := by
  apply G.ext <;> simp [diag]

/-- Conjugation by `diag d` preserves the signs and applies `act d` and `twist d`
to the `V` and `W` coordinates, respectively. -/
lemma conj_diag (d : D) (x : G) :
    MulAut.conj (diag d) x = ⟨x.s, act d x.v, twist d x.w⟩ := by
  apply G.ext <;> simp [MulAut.conj_apply, diag, mul_comm (a := d) (b := x.s)]

/-- The inverse of a lifted vector is the lift of its negative. -/
lemma lift_inv (v : V) : (lift v)⁻¹ = lift (-v) := by
  apply G.ext <;> simp [lift]

/-- The product of the lifts of `u` and `v` is the lift of their sum multiplied on the
right by `central (cross u v)`. -/
lemma lift_mul (u v : V) : lift u * lift v = lift (u + v) * central (cross u v) := by
  apply G.ext <;> simp [lift, central]

private lemma central_add (w r : W) : central (w + r) = central w * central r := by
  apply G.ext <;> simp [central]

private lemma decompose (x : G) : x = lift x.v * central x.w * diag x.s := by
  apply G.ext <;> simp [lift, central, diag]

/-- A vector in the common plane. -/
def plane (a b : F) : V := (a, b, 0)

/-- A vector supported at a single vertex. -/
def point (i : I) (c : F) : V := (0, 0, Pi.single i c)

/-- The first plane basis vector in `V`, with plane coordinates `(1, 0)`. -/
abbrev X := plane 1 0

/-- The second plane basis vector in `V`, with plane coordinates `(0, 1)`. -/
abbrev Y := plane 0 1

/-- The vector in `V` with coordinate one at vertex `i` and zero elsewhere. -/
abbrev T (i : I) := point i 1

private lemma cross_flip (u v : V) : cross v u = cross u v + cross u v := by
  have h : ∀ x y : F, y - x = x - y + (x - y) := by decide
  ext <;> exact h _ _

/-- Two elements of `G` with trivial signs commute exactly when the alternating product
of their `V` coordinates vanishes. -/
lemma commute_iff {x y : G} (hx : x.s = 1) (hy : y.s = 1) :
    Commute x y ↔ cross x.v y.v = 0 := by
  constructor
  · intro h
    have e := congrArg G.w h.eq
    simp only [mul_w, hx, hy, twist_one, act_one, add_comm y.w x.w, cross_flip x.v y.v] at e
    exact (add_left_cancel ((add_zero _).trans (add_left_cancel e))).symm
  · intro h
    change x * y = y * x
    apply G.ext <;> simp [hx, hy, cross_flip x.v y.v, h, add_comm]

/-- Two vector lifts commute exactly when the alternating product of the vectors vanishes. -/
lemma lifts_commute (u v : V) : Commute (lift u) (lift v) ↔ cross u v = 0 :=
  commute_iff rfl rfl

/-- The alternating product of `plane a b` with `point i c` has value `form i a b * c`
at vertex `i` and zero in every other coordinate. -/
lemma plane_point (a b : F) (i : I) (c : F) :
    cross (plane a b) (point i c) = (0, Pi.single i (form i a b * c), 0) := by
  ext <;> simp [cross, plane, point, Pi.single_apply]
  split <;> simp_all

private lemma edge (j : Fin 3) (c : F) :
    cross (T j.castSucc) (point j.succ c) = (0, 0, Pi.single j c) := by
  apply Prod.ext
  · simp [cross, T, point]
  apply Prod.ext
  · ext; simp [cross, T, point, form]
  funext k
  decide +revert

private lemma cross_mem (H : Subgroup G) {u v : V} (hu : lift u ∈ H) (hv : lift v ∈ H) :
    central (cross u v) ∈ H := by
  have exchange : lift u * lift v * central (cross u v) = lift v * lift u := by
    rw [lift_mul, lift_mul v, mul_assoc, ← central_add, cross_flip u v, add_comm v u]
  exact (H.mul_mem_cancel_left (H.mul_mem hu hv)).mp (exchange.symm ▸ H.mul_mem hv hu)

private lemma sum_single {n : ℕ} (P : (Fin n → F) → Prop) (h0 : P 0)
    (hadd : ∀ a b, P a → P b → P (a + b)) (h : ∀ i c, P (Pi.single i c)) (v : Fin n → F) :
    P v := by
  rw [← Finset.univ_sum_single v]
  exact Finset.sum_induction _ P hadd h0 fun i _ ↦ h i (v i)

private lemma scalars (H : Subgroup G) (f : F → V) (h0 : f 0 = 0) (hn : f (-1) = -f 1)
    (h : lift (f 1) ∈ H) (c : F) : lift (f c) ∈ H := by
  have hc : ∀ a : F, a = 0 ∨ a = 1 ∨ a = -1 := by decide
  rcases hc c with rfl | rfl | rfl
  · rw [h0]; exact H.one_mem
  · exact h
  · rw [hn, ← lift_inv]; exact H.inv_mem h

-- Three families of exchanges produce all eight central coordinates.
private lemma central_mem (H : Subgroup G) (hx : lift X ∈ H) (hy : lift Y ∈ H)
    (ht : ∀ i c, lift (point i c) ∈ H) (w : W) : central w ∈ H := by
  have det (c : F) : central (c, 0, 0) ∈ H := by
    have h := scalars H (plane 0) rfl (by ext <;> simp [plane]) hy c
    have he : cross X (plane 0 c) = (c, 0, 0) := by ext <;> simp [cross, X, plane]
    rw [← he]
    exact cross_mem H hx h
  have vertices (t : I → F) : central (0, t, 0) ∈ H := by
    refine sum_single (fun r ↦ central (0, r, 0) ∈ H) H.one_mem (fun a b ha hb ↦ ?_)
      (fun i c ↦ ?_) t
    · simpa [← central_add] using H.mul_mem ha hb
    · by_cases hi : i = 2
      · simpa [Y, plane_point, form, hi] using cross_mem H hy (ht i c)
      · simpa [X, plane_point, form, hi] using cross_mem H hx (ht i c)
  have edges (t : Fin 3 → F) : central (0, 0, t) ∈ H := by
    refine sum_single (fun r ↦ central (0, 0, r) ∈ H) H.one_mem (fun a b ha hb ↦ ?_)
      (fun j c ↦ ?_) t
    · simpa [← central_add] using H.mul_mem ha hb
    · rw [← edge]
      exact cross_mem H (ht j.castSucc 1) (ht j.succ c)
  obtain ⟨z, y, w⟩ := w
  simpa [← central_add] using H.mul_mem (det z) (H.mul_mem (vertices y) (edges w))

/-- The two plane vectors, the four vertex vectors and the diagonal signs generate the group. -/
lemma generators (H : Subgroup G) (hd : ∀ d, diag d ∈ H) (hx : lift X ∈ H) (hy : lift Y ∈ H)
    (ht : ∀ i, lift (T i) ∈ H) (x : G) : x ∈ H := by
  have ht' (i : I) := scalars H (point i) (by simp [point])
    (by simp [point, Pi.single_neg]) (ht i)
  have hc := central_mem H hx hy ht'
  have add (u v : V) (hu : lift u ∈ H) (hv : lift v ∈ H) : lift (u + v) ∈ H := by
    apply (H.mul_mem_cancel_right (hc (cross u v))).mp
    rw [← lift_mul]
    exact H.mul_mem hu hv
  have all_t (t : I → F) : lift (0, 0, t) ∈ H := by
    refine sum_single (fun r ↦ lift (0, 0, r) ∈ H) H.one_mem (fun a b ha hb ↦ ?_) ht' t
    simpa using add _ _ ha hb
  have hv : lift x.v ∈ H := by
    have ha := scalars H (fun a ↦ plane a 0) rfl (by ext <;> simp [plane]) hx x.v.1
    have hb := scalars H (plane 0) rfl (by ext <;> simp [plane]) hy x.v.2.1
    simpa [plane, show ((0, 0) : F × (I → F)) = 0 from rfl] using
      add _ _ ha (add _ _ hb (all_t x.v.2.2))
  rw [decompose x]
  exact H.mul_mem (H.mul_mem hv (hc x.w)) (hd x.s)

end MathlibExt.GroupTheory.SignPath
