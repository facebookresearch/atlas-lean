/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw

/-!
# Polynomial checks of bounded formulas

Express tests as predicates and use the Boolean operations of
`PolyRaw`. A bounded universal test counts the entries failing it
by emitting a singleton for each such entry.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open Cslib.Complexity.PolynomialEncoding

variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B]

/-- A predicate whose Boolean value is computable in raw polynomial time. -/
def RawTest (P : A → Prop) := PolyRaw (fun a => @decide (P a) (Classical.propDecidable _))

namespace RawTest

variable {P Q : A → Prop} {l : A → List B} {R : A → B → Prop}

/-- Transfer a raw polynomial test along pointwise equivalence using `PolyRaw.congr`. -/
theorem congr (hp : RawTest P) (h : ∀ a, P a ↔ Q a) : RawTest Q :=
  PolyRaw.congr hp fun a => Bool.eq_iff_iff.mpr (by simp [h a])

/-- Negate a raw polynomial test using `PolyRaw.boolOp`. -/
theorem neg (hp : RawTest P) : RawTest (fun a => ¬ P a) :=
  (PolyRaw.boolOp (fun b _ => !b) hp hp).congr fun _ => by simp

/-- Conjoin two raw polynomial tests using `PolyRaw.boolOp`. -/
theorem both (hp : RawTest P) (hq : RawTest Q) : RawTest (fun a => P a ∧ Q a) :=
  (PolyRaw.boolOp Bool.and hp hq).congr fun _ => Bool.eq_iff_iff.mpr (by simp)

/-- Disjoin two raw polynomial tests using `PolyRaw.boolOp`. -/
theorem either (hp : RawTest P) (hq : RawTest Q) : RawTest (fun a => P a ∨ Q a) :=
  (PolyRaw.boolOp Bool.or hp hq).congr fun _ => Bool.eq_iff_iff.mpr (by simp)

/-- Implication between raw polynomial tests. -/
theorem imp (hp : RawTest P) (hq : RawTest Q) : RawTest (fun a => P a → Q a) :=
  (hp.neg.either hq).congr fun _ => or_iff_not_imp_left.trans (by simp)

/-- Select between two raw polynomial maps by a decidable raw polynomial test using
`PolyRaw.ite`. -/
theorem branch [DecidablePred P] (hp : RawTest P) {f g : A → B}
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw (fun a => if P a then f a else g a) :=
  (PolyRaw.ite hp hf hg).congr fun _ => by simp

/-- Test a predicate at every member of a raw polynomial list, given
a raw polynomial test on the input paired with a member. -/
theorem all (hl : PolyRaw l) (hr : RawTest (fun x : A × B => R x.1 x.2)) :
    RawTest (fun a => ∀ b ∈ l a, R a b) := by
  classical
  have hs := hl.listFlatMap (f := fun a b => if R a b then [] else [true])
    (hr.branch PolyRaw.nil (PolyRaw.const [true]))
  refine ((hs.comp PolyRaw.length).pair (PolyRaw.const 0) |>.comp PolyRaw.natEq).congr ?_
  intro a
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, List.length_eq_zero_iff, List.flatMap_eq_nil_iff]
  simp

/-- Test existence in a raw polynomial list, given a raw polynomial
test on the input paired with a member. -/
theorem some (hl : PolyRaw l) (hr : RawTest (fun x : A × B => R x.1 x.2)) :
    RawTest (fun a => ∃ b ∈ l a, R a b) :=
  (all (R := fun a b => ¬ R a b) hl hr.neg).neg.congr fun _ => by simp

end RawTest

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
