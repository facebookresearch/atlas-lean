/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicStabilizer.Flower

/-!
# Relator products and distinguished letters

In the free product assume typed, cyclically closed readings, invariant values and
an action killing the normal closure. Every element of that closure can be spelled
by a loop with no distinguished turns. Use the bigon and square readings directly
for the two families of generators. Conjugate by adjoining edges to a loop and
multiply by concatenation. With the square rules, compatibility and fold condition
this gives an obstruction for a loop with one changed turn or two with distinct
values.
-/

@[expose] public noncomputable section

namespace MathlibExt.GroupTheory.PeriodicStabilizer

open MulOpposite Monoid Monoid.CoprodI

variable {G H C L : Type} [Group G] [Group H] {j : Bool → H →* G}
  {S : Bool → G → G → G → G → Prop} {i : Bool} {x y z r : G}

/-- The bigon and square products used as relators. -/
inductive Relator (j : Bool → H →* G) (S : Bool → G → G → G → G → Prop) : G → Prop
  /-- A bigon identifies the twist images. -/
  | two (i : Bool) (h : H) : Relator j S (j i h * (j (!i) h)⁻¹)
  /-- An allowed bare square reads a relator. -/
  | four {i : Bool} {x y z r : G} (sq : S i x y z r) : Relator j S (x * y * z * r)

/-- Normal closure of the two families of relators. -/
def relations (j : Bool → H →* G) (S : Bool → G → G → G → G → Prop) : Subgroup G :=
  Subgroup.normalClosure {x | Relator j S x}

/-- The twists and the first letter of each reading lie in the indicated
subgroups. Reversing the order and inverting the letters preserves the allowed
readings, switching the starting type. -/
structure Typed (U : Bool → Subgroup G) (j : Bool → H →* G)
    (S : Bool → G → G → G → G → Prop) : Prop where
  /-- Each twist lies in the indicated subgroup. -/
  twist : ∀ i h, j i h ∈ U i
  /-- The first turn belongs to the origin subgroup. -/
  first : ∀ ⦃i x y z r⦄, S i x y z r → x ∈ U i
  /-- The reverse of the four-letter word is allowed. -/
  reverse : ∀ ⦃i x y z r⦄, S i x y z r → S (!i) r⁻¹ z⁻¹ y⁻¹ x⁻¹

variable {U : Bool → Subgroup G}

/-- Reversing a typed relator yields a relator for the same data. -/
theorem Relator.inv (h : Relator j S x) (ty : Typed U j S) : Relator j S x⁻¹ := by
  cases h with
  | two i g => simpa using Relator.two (j := j) (S := S) (!i) g
  | four sq => simpa [mul_assoc] using Relator.four (j := j) (ty.reverse sq)

/-- A relator belongs to the indicated normal closure by
`Subgroup.subset_normalClosure`. -/
theorem Relator.mem (h : Relator j S x) : x ∈ relations j S :=
  Subgroup.subset_normalClosure h

variable [MulAction Gᵐᵒᵖ C] {p : C} {v : Bool → C → L}

private theorem two_loop (hx : x ∈ U i) (hy : y ∈ U (!i))
    (fix : ∀ q : C, op (x * y) • q = q) (tile : Tile j S i x [y]) :
    Loop U (Tile j S) v i p (x * y) [] := by
  let d : Turn G C := ⟨!i, p, y, y⟩
  have f (q : C) : op y • op x • q = q := by rw [← mul_smul, ← op_mul, fix]
  refine ⟨x, 1, [d], hx, (U _).one_mem, rfl, ?_, by simp [changes, d], by simp [d],
    by simp [d, f], .tile (by simpa [d])⟩
  have step := Trip.cons hy (p := op x • p) rfl (Trip.nil _ _)
  simpa [d, f] using step

private theorem four_loop (hx : x ∈ U i) (hy : y ∈ U (!i)) (hz : z ∈ U i) (hr : r ∈ U (!i))
    (fix : ∀ q : C, op (x * y * z * r) • q = q) (tile : Tile j S i x [y, z, r]) :
    Loop U (Tile j S) v i p (x * y * z * r) [] := by
  let a := op y • op x • p
  let b := op z • a
  let d : Turn G C := ⟨!i, a, y, y⟩
  let e : Turn G C := ⟨i, b, z, z⟩
  let f : Turn G C := ⟨!i, p, r, r⟩
  have h (q : C) : op r • op z • op y • op x • q = q := by simpa [mul_smul] using fix q
  have h' : op r • b = p := h p
  refine ⟨x, 1, [d, e, f], hx, (U _).one_mem, by simp, ?_, by simp [changes, d, e, f],
    by simp [d, e, f, mul_assoc], by simp [d, e, f, mul_smul, h], .tile (by simpa [d, e, f])⟩
  have last := Trip.cons hr (p := b) rfl (Trip.nil _ _)
  have last' : Trip U (!i) b [f] i p := by simpa [f, h'] using last
  simp only [d, e, inv_one, op_one, one_smul]
  apply Trip.cons hy rfl
  rw [Bool.not_not]
  exact Trip.cons hz rfl last'

private theorem loop_relator (ty : Typed U j S) (rot : Rotates S)
    (inv : Invariant U v) (fix : ∀ x ∈ relations j S, ∀ q : C, op x • q = q)
    (p : C) (i : Bool) (h : Relator j S x) :
    Loop U (Tile j S) v i p x [] := by
  have act := fix _ h.mem
  cases h with
  | two k g =>
    exact Loop.rebase inv Tile.identity
      (two_loop (ty.twist k g) ((U _).inv_mem (ty.twist (!k) g)) act (.two k g)) i
  | @four k a b c d sq =>
    have t : Tile j S k a [b, c, d] := by simpa [twist] using Tile.four (j := j) sq 1 1 1 1
    have sq' : S k c d a b := by simpa using rot (rot sq)
    exact Loop.rebase inv Tile.identity (four_loop (ty.first sq) (ty.first (rot sq))
      (ty.first sq') (ty.first (rot sq')) act t) i

section Free

variable {K : Bool → Type} [∀ i, Group (K i)] [MulAction (CoprodI K)ᵐᵒᵖ C]
  {j : Bool → H →* CoprodI K} {S : Bool → CoprodI K → CoprodI K → CoprodI K → CoprodI K → Prop}
  {A : CoprodI K → ℕ} {v : Bool → C → L} {x y : CoprodI K} {m : List L}

private theorem conjugate (inv : Invariant (factor K) v) (g : CoprodI K) (p : C)
    (h : Loop (factor K) (Tile j S) v i (op g • p) x m) :
    Loop (factor K) (Tile j S) v i p (g * x * g⁻¹) m := by
  induction g using induction_left generalizing p with
  | one => simpa using h
  | @mul k a g ih =>
    rw [op_mul, mul_smul] at h
    have h' := Loop.rebase inv Tile.identity (ih _ h) (!k)
    have mem : of a ∈ factor K k := ⟨a, rfl⟩
    simpa [mul_assoc] using Loop.rebase inv Tile.identity
      (Loop.wrap (p := p) inv (Tile.identity _) mem h') i

/-- Every element of the normal closure has a loop without changes at
every base type and color, when the action kills the closure, factor
values are invariant and the relators are typed and cyclically closed. -/
theorem loop_relations (ty : Typed (factor K) j S) (rot : Rotates S)
    (inv : Invariant (factor K) v) (fix : ∀ x ∈ relations j S, ∀ q : C, op x • q = q)
    (p : C) (i : Bool) (hx : x ∈ relations j S) :
    Loop (factor K) (Tile j S) v i p x [] := by
  let P (g) := Loop (factor K) (Tile j S) v i p g []
  suffices P x ∧ P x⁻¹ from this.1
  change x ∈ Subgroup.closure (Group.conjugatesOfSet {g | Relator j S g}) at hx
  induction hx using Subgroup.closure_induction with
  | one =>
    rw [inv_one]
    exact ⟨Loop.one (Tile.identity i) _ _ _, Loop.one (Tile.identity i) _ _ _⟩
  | mul x y _ _ a b =>
    rw [mul_inv_rev]
    exact ⟨Loop.mul inv a.1 b.1, Loop.mul inv b.2 a.2⟩
  | inv _ _ a => rw [inv_inv]; exact a.symm
  | mem x hx =>
    obtain ⟨y, hy, e⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain ⟨g, rfl⟩ := isConj_iff.mp e
    have h : Relator j S y := hy
    refine ⟨conjugate inv g p (loop_relator ty rot inv fix _ i h), ?_⟩
    rw [mul_inv_rev, inv_inv, mul_inv_rev, ← mul_assoc]
    exact conjugate inv g p (loop_relator ty rot inv fix _ i (h.inv ty))

/-- A based loop with one change, or two of distinct values, cannot spell an
element of the normal closure when the action kills the closure, values are
invariant and compatible, and the typing, square and fold conditions hold. -/
theorem Loop.outside (ty : Typed (factor K) j S) (rules : Rules j S A)
    (inv : Invariant (factor K) v) (fix : ∀ x ∈ relations j S, ∀ q : C, op x • q = q)
    (ok : Compatible j S v) (fold : FoldCondition S v)
    (h : Loop (factor K) (Tile j S) v i p x m)
    (pos : m ≠ []) (nd : m.Nodup) (len : m.length ≤ 2) :
    x ∉ relations j S := by
  intro hx
  have k := loop_relations ty rules.rot inv fix p i ((relations j S).inv_mem hx)
  have u := Loop.mul inv h k
  rw [mul_inv_cancel, List.append_nil] at u
  exact Loop.obstruction rules ok fold inv u pos nd len

/-- In an action of the free product on a nonempty color set killing the normal
closure, with the typing, square, invariance, compatibility and fold hypotheses,
the normal closure intersects each factor trivially. -/
theorem letter_eq_one (ty : Typed (factor K) j S) (rules : Rules j S A)
    (inv : Invariant (factor K) v) (fix : ∀ x ∈ relations j S, ∀ q : C, op x • q = q)
    (ok : Compatible j S v) (fold : FoldCondition S v) (p : C)
    (hx : x ∈ factor K i) (hx' : x ∈ relations j S) : x = 1 := by
  by_contra ne
  exact Loop.outside ty rules inv fix ok fold
    (Loop.pole (Tile.identity _) hx ne (fix _ hx' p) v) (by simp) (by simp) (by simp) hx'

/-- Suppose two nonidentity letters of one factor fix the base color and its
translate respectively, and the product of the first and the conjugate of the
second lies in the normal closure. If the action kills the closure, values are
invariant and compatible, and the typing, square and fold conditions hold, the
colors have the same value at this type. -/
theorem transporter (ty : Typed (factor K) j S) (rules : Rules j S A)
    (inv : Invariant (factor K) v) (fix : ∀ x ∈ relations j S, ∀ q : C, op x • q = q)
    (ok : Compatible j S v) (fold : FoldCondition S v) (g : CoprodI K)
    (hx : x ∈ factor K i) (hy : y ∈ factor K i) (nx : x ≠ 1) (ny : y ≠ 1)
    (px : op x • p = p) (py : op y • op g • p = op g • p)
    (rel : x * (g * y * g⁻¹) ∈ relations j S) : v i p = v i (op g • p) := by
  by_contra ne
  have h := Loop.pole (R := Tile j S) (Tile.identity _) hx nx px v
  have k := conjugate (j := j) (S := S) inv g p (Loop.pole (Tile.identity _) hy ny py v)
  exact Loop.outside ty rules inv fix ok fold (Loop.mul inv h k) (by simp)
    (by simp [ne]) (by simp) rel

end Free

end MathlibExt.GroupTheory.PeriodicStabilizer
