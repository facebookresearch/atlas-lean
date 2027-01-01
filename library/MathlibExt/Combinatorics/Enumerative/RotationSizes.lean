/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.CombinatorialClass
public import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
public import Mathlib.Data.List.Cycle
import MathlibExt.Combinatorics.Enumerative.WeightedLists
import Mathlib.Logic.Equiv.List

/-! # Cycles of objects of a combinatorial class -/

@[expose] public section

open MetaMathlibExt Set

namespace RotationSizes

variable (X : CombinatorialClass) (hp : ∀ x, 0 < X.size x)

/-- **Cycle construction for unlabelled classes.** For a class $X$ with positive object
sizes, take the nonempty lists of objects of $X$ up to cyclic rotation. Repetitions are
allowed. Reflections impose no further identifications. Each cycle has the sum of the
sizes of the entries of any representative, counted with multiplicity.

`Cycle` is the quotient by `List.IsRotated`. Removing `Cycle.nil` excludes exactly the
empty list by `Cycle.coe_eq_nil`. The finite layers come from
`WeightedLists.finite_lists_of_total_eq`.

Source: [Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics* (1st ed., §I.2.1,
p. 26; Theorem I.1, p. 27 (positive-size domain))][flajolet2009analytic]
(not read; unverified). -/
def cycles : CombinatorialClass where
  Obj := {c : Cycle X.Obj // c ≠ Cycle.nil}
  countable_obj := by
    have := X.countable_obj
    have : Countable (Cycle X.Obj) := by
      unfold Cycle
      infer_instance
    infer_instance
  size c := (c.val.toMultiset.map X.size).sum
  finite_layer n := by
    have hf := (WeightedLists.finite_lists_of_total_eq X hp n).image Cycle.ofList
    change {c : {s : Cycle X.Obj // s ≠ Cycle.nil} | (c.val.toMultiset.map X.size).sum = n}.Finite
    refine hf.of_injOn (f := Subtype.val) ?_ Subtype.val_injective.injOn
    rintro ⟨c, hc⟩ h
    obtain ⟨l, rfl⟩ := Quotient.mk_surjective c
    exact ⟨l, h, rfl⟩

/-- For positive object sizes every cycle has a nonempty representative. By
`Cycle.coe_eq_coe` and `List.IsRotated.perm`, two representatives give the same cycle
exactly when their lengths agree and a rotation takes one to the other. Surjectivity uses
`Quotient.mk_surjective`. The size is the sum of the mapped sizes by `Cycle.coe_toMultiset`,
`Multiset.map_coe` and `Multiset.sum_coe`. -/
lemma rules :
    let mk : {l : List X.Obj // l ≠ []} → {c : Cycle X.Obj // c ≠ Cycle.nil} :=
      fun l ↦ ⟨l.val, mt (Cycle.coe_eq_nil l.val).mp l.property⟩
    (∀ a b, mk a = mk b ↔ a.val.length = b.val.length ∧ ∃ j, a.val.rotate j = b.val) ∧
    (∀ l, (cycles X hp).size (mk l) = (l.val.map X.size).sum) ∧
    Function.Surjective mk := by
  intro mk
  refine ⟨?_, fun _ ↦ rfl, ?_⟩
  · intro a b
    rw [Subtype.ext_iff]
    change (a.val : Cycle X.Obj) = (b.val : Cycle X.Obj) ↔ _
    rw [Cycle.coe_eq_coe]
    exact ⟨fun h ↦ ⟨h.perm.length_eq, h⟩, fun h ↦ h.2⟩
  · rintro ⟨c, hc⟩
    obtain ⟨l, rfl⟩ := Quotient.mk_surjective c
    exact ⟨⟨l, mt (Cycle.coe_eq_nil l).mpr hc⟩, rfl⟩

end RotationSizes
