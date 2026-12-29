/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Foundations.RelationAlgebra.AtomStructure

/-!
# The point algebra

## i. Overview

This module constructs the point algebra as the complex relation algebra of a three-atom
`Cslib.RelationAlgebra.AtomStructure` on `Ordering`, with identity atom `.eq` ($1'$), converse
`Ordering.swap` (fixing $1'$ and swapping `.lt` and `.gt`), and the standard composition table on
atoms.

## ii. Main definitions

* `Cslib.RelationAlgebra.pointAlgebra`: the point algebra atom structure together with its
  identity set, converse, and subset-multiplication formula.

## iii. Implementation notes

The composition table is presented directly on `Ordering × Ordering × Ordering` via its cycle
relation. The `AtomStructure` axioms (associativity, right identity, and the left cycle law) are
verified by finite case analysis over the three-element type `Ordering` (derived here).

## iv. References

* [R. Hirsch, M. Jackson and T. Kowalski, *Algebraic foundations for qualitative calculi and
  networks* (arXiv:1606.09140v3, §1, Fig. 1, pp. 1–2; §1.3, p. 6; §3, Def. 4 and the table
  convention, pp. 9–10)][hirsch2019qualitative] (not read; unverified).
-/

@[expose] public section

namespace Cslib.RelationAlgebra

/-- **The point algebra.** For the atom structure `A` specified here, `ComplexAlgebra A`
consists of all subsets of the three symbols $1', <, >$
(`Ordering.eq`, `Ordering.lt`, `Ordering.gt`), with each atom identified with its singleton.
Join, meet and complement are union, intersection and complement in the full set $1$;
$0$ is the empty set. The identity for composition is $1'$. Converse fixes $1'$ and
exchanges $<$ and $>$, acting on subsets by direct image.

On atoms, $1'$ is a two-sided identity, $< ; <$ is $<$, $> ; >$ is $>$, and both mixed
products of $<$ and $>$ are $1$. In particular the only cycle beginning with $>, >$
is $(>, >, >)$. The product of two subsets is the union of the products of their atoms.
The existence proof verifying the `AtomStructure` axioms is derived here.

Source: [R. Hirsch, M. Jackson and T. Kowalski, *Algebraic foundations for qualitative
calculi and networks* (arXiv:1606.09140v3, §1, Fig. 1, pp. 1–2; §1.3, p. 6;
§3, Def. 4 and the table convention, pp. 9–10)][hirsch2019qualitative] (not read; unverified). -/
def pointAlgebra :
    { A : AtomStructure Ordering //
      A.id = {.eq} ∧ A.conv = Ordering.swap ∧
      ∀ x y : ComplexAlgebra A, (x * y).carrier =
        ⋃ a ∈ x.carrier, ⋃ b ∈ y.carrier,
          match a, b with
          | .eq, b => {b}
          | a, .eq => {a}
          | .lt, .lt => {.lt}
          | .gt, .gt => {.gt}
          | .lt, .gt | .gt, .lt => Set.univ } :=
  ⟨{ conv := Ordering.swap
     id := {.eq}
     cycles := { c |
       c.2.2 ∈ match c.1, c.2.1 with
         | .eq, b => {b}
         | a, .eq => {a}
         | .lt, .lt => {Ordering.lt}
         | .gt, .gt => {Ordering.gt}
         | .lt, .gt | .gt, .lt => Set.univ }
     assoc := fun {r q p s t} h1 h2 => by
       cases r <;> cases s <;> cases t <;> cases q <;> cases p <;>
         simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_univ] at h1 h2 ⊢
       all_goals (try contradiction)
       all_goals
         first
         | (refine ⟨.eq, ?_, ?_⟩ <;> first | rfl | trivial)
         | (refine ⟨.lt, ?_, ?_⟩ <;> first | rfl | trivial)
         | (refine ⟨.gt, ?_, ?_⟩ <;> first | rfl | trivial)
     id_cycle_right := fun {s r p} hs h => by
       subst hs
       cases r <;> simp_all
     exists_id_cycle_right := fun r =>
       ⟨.eq, rfl, by cases r <;> simp⟩
     cycle_left := fun {r s t} h => by
       cases r <;> cases s <;> cases t <;> simp_all },
   rfl, rfl, fun x y => by
     ext t
     simp only [ComplexAlgebra.mem_mul, ComplexAlgebra.mem_carrier, Set.mem_ofPred_eq,
       Set.mem_iUnion]
     constructor
     · rintro ⟨a, ha, b, hb, ht⟩
       exact ⟨a, ha, b, hb, by cases a <;> cases b <;> exact ht⟩
     · rintro ⟨a, ha, b, hb, ht⟩
       exact ⟨a, ha, b, hb, by cases a <;> cases b <;> exact ht⟩⟩

end Cslib.RelationAlgebra
