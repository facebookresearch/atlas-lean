/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.SeparationLogic.ImplicitDynamicFrames.PermissionMasks

/-!
# Self-framing and fractional points-to

A total heap supports a field observation even in a state with no permissions. Separating that
observation from a positive access requirement makes the resulting assertion self-framing.

## References

* [M. J. Parkinson and A. J. Summers, *The Relationship Between Separation Logic and Implicit
  Dynamic Frames* (ECOOP 2011, Definitions 5–10 and Proposition 3)][parkinson2011relationship]
  (not read; unverified).
-/

@[expose] public section

namespace Cslib.ImplicitDynamicFrames

/-- Environments assign values to a possibly proper subset of the variables `X`. -/
abbrev Env (X O : Type*) := X → Option (Value O)

/-- Heap-independent expressions are variables, integer literals and null. -/
inductive Expr (X : Type*) where
  | var (x : X)
  | int (n : ℤ)
  | null

/-- A semantic assertion tests a total heap, a permission mask and an environment. -/
abbrev Pred (X O F : Type*) := Heap O F → Mask O F → Env X O → Prop

variable {X O F : Type*}

/-- Evaluation looks variables up in `σ` (possibly returning `none`) and returns the
corresponding value for each integer literal and for null. -/
def Expr.eval (σ : Env X O) : Expr X → Option (Value O)
  | .var x => σ x
  | .int n => some (.int n)
  | .null => some .null

/-- An assertion is self-framing if, whenever it holds, replacing the heap by any heap that
agrees on the positive support of the current mask preserves it at that mask and environment.

Source: [M. J. Parkinson and A. J. Summers, *The Relationship Between Separation Logic and
Implicit Dynamic Frames* (ECOOP 2011, Definitions 8 and 10)][parkinson2011relationship]
(not read; unverified). -/
def SelfFraming (P : Pred X O F) : Prop :=
  ∀ H m σ K, P H m σ → Agree H K m → P K m σ

/-- A self-framing assertion has the same truth value in heaps that agree on the given mask,
with the same environment. -/
theorem SelfFraming.congr {P : Pred X O F} (hp : SelfFraming P) {H K : Heap O F}
    {m : Mask O F} (h : Agree H K m) (σ : Env X O) : P H m σ ↔ P K m σ :=
  ⟨fun p => hp H m σ K p h, fun p => hp K m σ H p (fun l hl => (h l hl).symm)⟩

/-- Separating conjunction splits the mask as a sum of two masks satisfying the respective
assertions with the same total heap and environment. -/
def star (P Q : Pred X O F) : Pred X O F := fun H m σ =>
  ∃ a b, Mask.Join a b m ∧ P H a σ ∧ Q H b σ

/-- Accessibility requires `e` to denote an object and at least share `q` at its field `f`,
without a constraint on the heap value. -/
def acc (e : Expr X) (f : F) (q : Share) : Pred X O F := fun _ m σ =>
  ∃ i, e.eval σ = some (.obj i) ∧ q.val ≤ (m (i, f)).val

/-- A field equality requires `e` to denote an object and `v` to evaluate to the value of
that object's field `f` in the total heap. It does not check permission. -/
def fieldEq (e : Expr X) (f : F) (v : Expr X) : Pred X O F := fun H _ σ =>
  ∃ i, e.eval σ = some (.obj i) ∧ v.eval σ = some (H (i, f))

/-- Intuitionistic points-to requires an object denoted by `e`, at least share `q` at its
field `f`, and the value of `v` there. It imposes no condition at other locations. -/
def pointsTo (e : Expr X) (f : F) (q : Share) (v : Expr X) : Pred X O F := fun H m σ =>
  ∃ i, e.eval σ = some (.obj i) ∧ q.val ≤ (m (i, f)).val ∧ v.eval σ = some (H (i, f))

/-- For heap-independent `e` and `v` and positive share `q`, points-to is equivalent to
separating accessibility from the field equality in the same total heap. The extension to
arbitrary environments is derived here, with failed evaluation or a non-object address
interpreted as failure of the corresponding atom.

Source: [M. J. Parkinson and A. J. Summers, *The Relationship Between Separation Logic and
Implicit Dynamic Frames* (ECOOP 2011, Proposition 3)][parkinson2011relationship]
(not read; unverified). -/
theorem pointsTo_iff_star (e : Expr X) (f : F) (q : Share) (v : Expr X)
    (H : Heap O F) (m : Mask O F) (σ : Env X O) :
    pointsTo e f q v H m σ ↔ star (acc e f q) (fieldEq e f v) H m σ := by
  constructor
  · rintro ⟨i, he, hq, hv⟩
    exact ⟨m, Mask.empty, fun l => add_zero _, ⟨i, he, hq⟩, i, he, hv⟩
  · rintro ⟨a, b, hab, ⟨i, hi, hq⟩, j, hj, hv⟩
    obtain rfl := Value.obj.inj (Option.some.inj (hi.symm.trans hj))
    exact ⟨i, hi, hq.trans (hab.le_left _), hv⟩

/-- Points-to with a positive share is self-framing: agreement on the satisfying mask
preserves the value of the addressed field. -/
theorem pointsTo_selfFraming (e : Expr X) (f : F) (q : Share) (v : Expr X) :
    SelfFraming (pointsTo (O := O) e f q v) := by
  rintro H m σ K ⟨i, hi, hq, hv⟩ h
  exact ⟨i, hi, hq, hv.trans (congrArg some (h _ (q.property.1.trans_le hq)))⟩

end Cslib.ImplicitDynamicFrames
