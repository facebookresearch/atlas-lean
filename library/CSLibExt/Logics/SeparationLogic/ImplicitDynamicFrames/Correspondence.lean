/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.SeparationLogic.ImplicitDynamicFrames.Assertions

/-!
# Correspondence on positive fractional assertions

Neither the syntax of equality nor the expressions in points-to can read a field. A field
observation in this fragment always comes with a positive share in the points-to clause.

## References

* [M. J. Parkinson and A. J. Summers, *The Relationship Between Separation Logic and Implicit
  Dynamic Frames* (ECOOP 2011, Definitions 1–3 and 6–9, Theorem 1)][parkinson2011relationship]
  (not read; unverified).
-/

@[expose] public section

namespace Cslib.ImplicitDynamicFrames

/-- Positive assertions are built from equality of heap-independent expressions and
fractional points-to by separating conjunction, ordinary conjunction and disjunction. -/
inductive Assertion (X F : Type*) where
  | eq (e v : Expr X)
  | pointsTo (e : Expr X) (f : F) (q : Share) (v : Expr X)
  | star (a b : Assertion X F)
  | conj (a b : Assertion X F)
  | disj (a b : Assertion X F)

namespace Assertion

variable {X O F : Type*}

/-- On a total heap, equality requires a common defined value. Points-to requires an object
address, at least the specified share at its field and a right-hand expression evaluating to
the heap value there. Star splits the mask additively, keeping the heap and environment fixed.
Conjunction requires both operands and disjunction at least one, in the original state.

Source: [M. J. Parkinson and A. J. Summers, *The Relationship Between Separation Logic and
Implicit Dynamic Frames* (ECOOP 2011, Definitions 6–9)][parkinson2011relationship]
(not read; unverified). -/
def HoldsTotal : Assertion X F → Pred X O F
  | .eq e v => fun _ _ σ => ∃ w, e.eval σ = some w ∧ v.eval σ = some w
  | .pointsTo e f q v => ImplicitDynamicFrames.pointsTo e f q v
  | .star a b => ImplicitDynamicFrames.star (HoldsTotal a) (HoldsTotal b)
  | .conj a b => fun H m σ => HoldsTotal a H m σ ∧ HoldsTotal b H m σ
  | .disj a b => fun H m σ => HoldsTotal a H m σ ∨ HoldsTotal b H m σ

/-- On a partial heap, equality requires a common defined value. Points-to requires an object
address and a present field entry with at least the specified share and the value of the
right-hand expression. Star splits the heap by adding shares with agreement on overlaps,
keeping the environment fixed. Conjunction requires both operands and disjunction at least
one, in the original state.

Source: [M. J. Parkinson and A. J. Summers, *The Relationship Between Separation Logic and
Implicit Dynamic Frames* (ECOOP 2011, Definitions 1–3)][parkinson2011relationship]
(not read; unverified). -/
def HoldsPartial : Assertion X F → FracHeap O F → Env X O → Prop
  | .eq e v => fun _ σ => ∃ w, e.eval σ = some w ∧ v.eval σ = some w
  | .pointsTo e f q v => fun h σ =>
    ∃ i w r, e.eval σ = some (.obj i) ∧ h (i, f) = some (w, r) ∧ q.val ≤ r.val ∧ v.eval σ = some w
  | .star a b => fun h σ =>
    ∃ x y, FracHeap.Join x y h ∧ HoldsPartial a x σ ∧ HoldsPartial b y σ
  | .conj a b => fun h σ => HoldsPartial a h σ ∧ HoldsPartial b h σ
  | .disj a b => fun h σ => HoldsPartial a h σ ∨ HoldsPartial b h σ

/-- Every positive fractional assertion holds at a total heap and mask exactly when it holds
at their restriction, with the same environment. The extension from defined expressions and
object-valued addresses to arbitrary environments is derived here: an undefined operand or
a non-object address makes the affected atom false on both sides. The mask may have infinite
support.

Source: [M. J. Parkinson and A. J. Summers, *The Relationship Between Separation Logic and
Implicit Dynamic Frames* (ECOOP 2011, Theorem 1)][parkinson2011relationship]
(not read; unverified). -/
theorem correspondence (a : Assertion X F) (H : Heap O F) (m : Mask O F) (σ : Env X O) :
    a.HoldsTotal H m σ ↔ a.HoldsPartial (restrict H m) σ := by
  induction a generalizing m with
  | eq => rfl
  | pointsTo e f q v =>
    constructor
    · rintro ⟨i, hi, hq, hv⟩
      have hp := q.property.1.trans_le hq
      refine ⟨i, H (i, f), ⟨_, hp, (m (i, f)).property.2⟩, hi, ?_, hq, hv⟩
      simp [restrict, hp]
    · rintro ⟨i, w, r, hi, hr, hq, hv⟩
      unfold restrict at hr
      split at hr
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
        exact ⟨i, hi, hq, hv⟩
      · contradiction
  | star a b ha hb =>
    constructor
    · rintro ⟨x, y, hxy, hx, hy⟩
      exact ⟨_, _, (restrict_join_iff H x y m).mpr hxy, (ha x).mp hx, (hb y).mp hy⟩
    · rintro ⟨x, y, hxy, hx, hy⟩
      obtain ⟨hm, hx', hy'⟩ := (join_restrict_iff x y H m).mp hxy
      refine ⟨x.mask, y.mask, hm, (ha _).mpr ?_, (hb _).mpr ?_⟩
      · rwa [hx']
      · rwa [hy']
  | conj a b ha hb => exact and_congr (ha m) (hb m)
  | disj a b ha hb => exact or_congr (ha m) (hb m)

/-- The total interpretation of every positive fractional assertion is self-framing. -/
theorem selfFraming (a : Assertion X F) : SelfFraming (a.HoldsTotal (O := O)) := by
  intro H m σ K h hk
  rw [correspondence, ← (restrict_eq_iff H K m).mpr hk]
  exact (correspondence a H m σ).mp h

end Assertion

end Cslib.ImplicitDynamicFrames
