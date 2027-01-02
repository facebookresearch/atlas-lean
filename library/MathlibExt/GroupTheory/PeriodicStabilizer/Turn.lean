/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicStabilizer.Faces

/-!
# Inverse turns and folds in a minimal square diagram

The two types are denoted by `false` and `true`. The first type has corner weights
at least 26, and the second has weight 6. We specify the local algebraic
conditions on a square relation that force small unmarked vertices to contain a
pair of inverse turns. In a finite minimal offending layout with compatible action
and the fold condition, a consecutive pair of distinct darts with agreeing twists
and reverse readings lies on a single square. The intervening corner is then a
singleton.
-/

@[expose] public noncomputable section

namespace MathlibExt.GroupTheory.PeriodicStabilizer

open Equiv Equiv.Perm MulOpposite

variable {G H C L : Type*} [Group G] [Group H]

/-- A relative girth condition up to length twelve. An identity product of one to
twelve twisted letters allowed by `U` requires two consecutive inverse bare
letters with the same twist on the intervening sides. -/
def Short (j : H →* G) (U : G → Prop) : Prop :=
  ∀ (D : Type) (r : D → G) (f g : D → H) (l : List D),
    l ≠ [] → l.length ≤ 12 → (∀ d ∈ l, U (r d)) →
    (l.map fun d => (j (f d))⁻¹ * r d * j (g d)).prod = 1 →
    ∃ a b, ∃ u v : List D, l = u ++ a :: b :: v ∧ r b = (r a)⁻¹ ∧ g a = f b

/-- The second reading is the reverse of the first with the same starting corner.
Invert the first letter and read the inverses of the other three in reverse order.
-/
def Reverses (x y z u x' y' z' u' : G) : Prop :=
  x' = x⁻¹ ∧ y' = u⁻¹ ∧ z' = z⁻¹ ∧ u' = y⁻¹

/-- Local hypotheses on the twist maps, square readings and first-type
weights needed in the angle count. -/
structure Rules (j : Bool → H →* G) (S : Bool → G → G → G → G → Prop)
    (A : G → ℕ) : Prop where
  /-- Each twist map is injective. -/
  inj : ∀ i, Function.Injective (j i)
  /-- The bare readings are closed under rotation. -/
  rot : Rotates S
  /-- First-type turns have weight at least 26. -/
  lower : ∀ ⦃x y z u⦄, S false x y z u → 26 ≤ A x
  /-- The first-type turns of each square have combined weight 65. -/
  sum : ∀ ⦃x y z u⦄, S false x y z u → A x + A z = 65
  /-- A twisted first-type turn is never the identity. -/
  nonzero : ∀ ⦃x y z u⦄, S false x y z u → ∀ a b, twist j false a x b ≠ 1
  /-- Opposite first-type turns in one square cannot be inverses. -/
  opposite : ∀ ⦃x y z u⦄, S false x y z u → z ≠ x⁻¹
  /-- If two twisted first-type turns multiply to one, they already
  supply 78 units or the readings reverse with matching twists. -/
  pair : ∀ ⦃x y z u x' y' z' u'⦄, S false x y z u → S false x' y' z' u' →
    ∀ a b c d, twist j false a x b * twist j false c x' d = 1 →
      78 ≤ A x + A x' ∨ (b = c ∧ Reverses x y z u x' y' z' u')
  /-- At second-type corners the inverse letter forces the entire reverse reading. -/
  inverse : ∀ ⦃x y z u x' y' z' u'⦄, S true x y z u → S true x' y' z' u' →
    x' = x⁻¹ → Reverses x y z u x' y' z' u'
  /-- The second-type letters have relative girth greater than twelve. -/
  short : Short (j true) (fun x => ∃ y z u, S true x y z u)

/-- A corner of the second type receives weight six. The other type has
the weight assigned to the bare letter by `A`. -/
def angle (A : G → ℕ) (i : Bool) (x : G) := if i then 6 else A x

variable [MulAction Gᵐᵒᵖ C]

/-- At a fold with inverse second-type letters either all values agree
globally or the intervening bare letter fixes no color. -/
def FoldCondition (S : Bool → G → G → G → G → Prop) (v : Bool → C → L) : Prop :=
  (∀ i q k p, v i q = v k p) ∨
  ∀ ⦃x y z u⦄, S true x y z u → z = x⁻¹ → ∀ q : C, op y • q ≠ q

variable {D : Type} {j : Bool → H →* G} {S : Bool → G → G → G → G → Prop} {A : G → ℕ}
  {s : Finset D} {F J : Perm D} {t : D → Bool} {v : Bool → C → L} {p : D → C}
  {w r : D → G} {g : D → H} {a b : D}

/-- A minimal offending diagram with chosen squares, local algebraic rules, a
compatible action and the condition on fixed colors at a fold. -/
structure Layout (j : Bool → H →* G) (S : Bool → G → G → G → G → Prop) (A : G → ℕ)
    (v : Bool → C → L) (s : Finset D) (F J : Perm D) (t : D → Bool)
    (p : D → C) (w r : D → G) (g : D → H) : Prop
    extends Minimal (Tile j S) v s F J t p w, Squares j S s F t w r g where
  /-- The local algebraic hypotheses hold. -/
  rules : Rules j S A
  /-- The action respects the two maps and the square letters. -/
  compat : Compatible j S v
  /-- The fixed-color alternative holds. -/
  fold : FoldCondition S v

namespace Layout

variable (h : Layout j S A v s F J t p w r g)

include h

/-- In a layout a selected dart returns to itself after four face steps. -/
theorem four (ha : a ∈ s) : F (F (F (F a))) = a :=
  (h.cycle a ha).route.2.2.2

/-- In a layout, rotating a selected square gives a bare reading starting at its
second dart. -/
theorem next (ha : a ∈ s) :
    S (!(t a)) (r (F a)) (r (F (F a))) (r (F (F (F a)))) (r a) :=
  h.rules.rot (h.bare a ha)

/-- Read a selected turn in a layout from its two adjacent side twists. -/
theorem at_corner (ha : a ∈ s) :
    w a = twist j (t a) (g (F.symm a)) (r a) (g a) := by
  simpa using h.label (F.symm a) ((h.face _).mp (by simpa))

/-- In a layout the partner step followed by the face step preserves the origin
type of a selected dart. -/
theorem same_type (ha : a ∈ s) : t ((F * J) a) = t a := by
  rw [Perm.mul_apply, Bool.eq_not_of_ne (h.faceType _ ((h.partner _).mpr ha)),
    Bool.eq_not_of_ne (h.partnerType _ ha), Bool.not_not]

/-- In a finite layout consecutive turns of a selected vertex have opposite bare
readings with equal intervening twists only on a single face. -/
theorem same_square [Finite D] (ha : a ∈ s) (hj : J a = b) (eq : g a = g b)
    (rev : Reverses (r a) (r (F a)) (r (F (F a))) (r (F (F (F a))))
      (r (F b)) (r (F (F b))) (r (F (F (F b)))) (r b)) : F.SameCycle a b := by
  have hb : b ∈ s := hj ▸ (h.partner _).mpr ha
  have ca := (h.face _).mpr ha
  have cb := (h.face _).mpr hb
  have da := (h.face _).mpr ca
  have db := (h.face _).mpr cb
  have ta := Bool.eq_not_of_ne (h.faceType a ha)
  have tb : t b = !(t a) := hj ▸ Bool.eq_not_of_ne (h.partnerType a ha)
  have last (x) (hx : x ∈ s) : w x = twist j (t x) (g (F (F (F x)))) (r x) (g x) := by
    rw [h.at_corner hx, F.symm_apply_eq.mpr (h.four hx).symm]
  obtain ⟨e₁, e₂, e₃, e₄⟩ := rev
  apply h.same_face ha hj (h.cycle a ha) (h.cycle b hb)
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, last a ha,
    last b hb, h.label a ha, h.label b hb, h.label _ ca, h.label _ cb, h.label _ da, h.label _ db,
    Bool.eq_not_of_ne (h.faceType _ ca), Bool.eq_not_of_ne (h.faceType _ cb),
    Bool.eq_not_of_ne (h.faceType _ da), Bool.eq_not_of_ne (h.faceType _ db),
    Bool.eq_not_of_ne (h.faceType _ hb), ta, tb, Bool.not_not, e₁, e₂, e₃, e₄, eq]
  exact h.compat.cancel h.rules.rot (h.bare a ha) _ _ _ _ _ _ _

/-- In a finite layout consecutive distinct darts of one selected vertex with
reverse readings and matching twists enclose a single corner on the same face. -/
theorem adjacent [Finite D] (ha : a ∈ s) (hj : J a = b) (ne : a ≠ F b)
    (eq : g a = g b) (rev : Reverses (r a) (r (F a)) (r (F (F a))) (r (F (F (F a))))
      (r (F b)) (r (F (F b))) (r (F (F (F b)))) (r b)) : F a = b := by
  have mem := (h.cycle a ha).mem_iff.mpr (h.same_square ha hj eq rev)
  have tb : t b ≠ t a := hj ▸ h.partnerType a ha
  have tc : t (F (F a)) = t a := by
    rw [Bool.eq_not_of_ne (h.faceType _ ((h.face _).mpr ha)),
      Bool.eq_not_of_ne (h.faceType a ha), Bool.not_not]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact (tb rfl).elim
  · rfl
  · exact (tb tc).elim
  exact (ne (h.four ha).symm).elim

/-- In a finite layout, at a selected balanced two-dart vertex of the first type,
the two corner weights sum to at least 78. -/
theorem pair_bound [Finite D] (ha : a ∈ s) (ta : t a = false)
    (c : Circuit (F * J) a [b]) (bal : Balanced (F * J) w a) : 78 ≤ A (r a) + A (r b) := by
  have step : F (J a) = b := c.route.1
  have hb : b ∈ s := step ▸ (h.face _).mpr ((h.partner _).mpr ha)
  have tb : t b = false := step ▸ (h.same_type ha).trans ta
  have sa := h.bare a ha
  have sb := h.bare b hb
  have prod := c.product bal
  rw [ta] at sa
  rw [tb] at sb
  rw [List.map_singleton, List.prod_singleton, h.at_corner ha, ← step, h.label _
    ((h.partner _).mpr ha), step, ta, tb] at prod
  rcases h.rules.pair sa sb _ _ _ _ prod with bound | ⟨eq, rev⟩
  · exact bound
  have ne : a ≠ F (J a) := fun e =>
    c.nodup.notMem (List.mem_singleton.mpr (e.trans step))
  rw [← step, h.four ((h.partner _).mpr ha)] at rev
  have eq' := h.adjacent ha rfl ne eq rev
  exact (h.rules.opposite sa (by rw [eq']; exact rev.1)).elim

/-- In a finite layout a pair of consecutive distinct selected darts of the second
type with opposite bare letters and equal twists forces a marked singleton at the
intervening first-type corner. The value rule is then constant. -/
theorem fold_mark [Finite D] (ha : a ∈ s) (ta : t a = true)
    (ne : a ≠ (F * J) a) (eq : g a = g (J a)) (inv : r ((F * J) a) = (r a)⁻¹) :
    (F * J) (F a) = F a ∧ marked (F * J) w (F a) ∧ ∀ i q k z, v i q = v k z := by
  have hb := (h.partner _).mpr ha
  have sa := h.bare a ha
  have sb := h.bare (F (J a)) ((h.face _).mpr hb)
  rw [ta] at sa
  rw [show t (F (J a)) = true from (h.same_type ha).trans ta, h.four hb] at sb
  have rev := h.rules.inverse sa sb inv
  have e := h.adjacent ha rfl ne eq rev
  have fixed : (F * J) (F a) = F a := by rw [Perm.mul_apply, e, h.paired a ha, e]
  have flip : t (F a) = false := by rw [Bool.eq_not_of_ne (h.faceType a ha), ta]; rfl
  have sq := h.bare (F a) ((h.face _).mpr ha)
  rw [flip] at sq
  have label : w (F a) = twist j false (g a) (r (F a)) (g a) := by
    rw [h.label a ha, flip, show g (F a) = g a by rw [e, eq]]
  refine ⟨fixed, fun b => h.rules.nonzero sq _ _
    (label.symm.trans ((balanced_fixed fixed).mp b)), ?_⟩
  rcases h.fold with all | hf
  · exact all
  have col := h.step a ha
  have pe : p (F a) = p a := by rw [e, h.matchColor a ha]
  rw [label, pe, twist, op_mul, op_mul, op_inv, mul_smul, mul_smul] at col
  have inv' : r (F (F a)) = (r a)⁻¹ := by rw [e]; exact inv
  exact (hf sa inv' ((op (j false (g a)))⁻¹ • p a)
    (by rw [eq_inv_smul_iff]; exact col)).elim

end Layout

end MathlibExt.GroupTheory.PeriodicStabilizer
