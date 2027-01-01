/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.BagRelationalAlgebra
public import CSLibExt.Databases.ZRelation
public import Mathlib.Data.Finsupp.Order

/-!
# Bag difference and duplicate elimination

Both operations retain the finite schema and act on multiplicities of exact-schema
tuples. The attribute and value types may be infinite.
-/

@[expose] public section

namespace Cslib.Databases.BagRelation

variable {A D : Type*} {U : Finset A} (r s : BagRelation D U)

/-- **Bag difference.** For two bags on the same finite schema, subtract the count of
each tuple in the second bag from its count in the first, stopping at zero.

Source: [F. Geerts and A. Poggi, *On database query languages for $K$-relations*
(author manuscript, §3.1.1, Definition 1 and Example 3, pp. 5–6, and §3.1.2,
p. 7)][geerts2010krelations] (not read; unverified).

Source: [M. Console, P. Guagliardo and L. Libkin, *Fragments of Bag Relational Algebra:
Expressiveness and Certain Answers* (§2, p. 8:5)][console2019fragments] (not read; unverified).

Source: [E. V. Kostylev, *IN3020&4020: Database Systems (2026), Part 1: Query Processing,
Lectures 7.2, 8: Relational Algebra for SQL* (slides 15 and 21)][kostylev2026in3020]
(not read; unverified). -/
noncomputable def difference : BagRelation D U := r - s

/-- **Duplicate elimination.** Keep one copy of each tuple with positive multiplicity
and leave every absent tuple at zero.

Source: [F. Geerts and A. Poggi, *On database query languages for $K$-relations*
(author manuscript, §3.2.1, Example 5 and constant annotations,
pp. 7–8)][geerts2010krelations] (not read; unverified).

Source: [M. Console, P. Guagliardo and L. Libkin, *Fragments of Bag Relational Algebra:
Expressiveness and Certain Answers* (§2, p. 8:5)][console2019fragments] (not read; unverified).

Source: [E. V. Kostylev, *IN3020&4020: Database Systems (2026), Part 1: Query Processing,
Lectures 7.2, 8: Relational Algebra for SQL* (slides 15 and 21)][kostylev2026in3020]
(not read; unverified). -/
noncomputable def distinct : BagRelation D U :=
  r.mapRange (fun n => min n 1) (by simp)

/-- Bag difference agrees with subtracting the integer annotations of the two embedded
bags and replacing negative counts by zero. -/
theorem difference_eq_toNat_sub :
    difference r s = Finsupp.mapRange Int.toNat (by simp)
      (r.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero -
        s.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero) := by
  ext t
  simp only [difference, Finsupp.tsub_apply, Finsupp.mapRange_apply, Finsupp.sub_apply]
  omega

/-- Embedding the bag into integer relations commutes with duplicate elimination:
`ZRelation.distinct` assigns exactly the casts of the resulting zero-one counts. -/
theorem mapRange_intCast_distinct :
    (distinct r).mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero =
      ZRelation.distinct (r.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero) := by
  ext t
  change (↑(min (r t) 1) : ℤ) = if 0 < (r t : ℤ) then 1 else 0
  split <;> omega

/-- By `Finsupp.tsub_apply`, each count in a bag difference is the natural-number
difference of the two input counts. -/
@[simp] theorem difference_apply (t : Tuple.Over D U) :
    difference r s t = r t - s t := Finsupp.tsub_apply r s t

/-- By `Finsupp.mapRange_apply`, duplicate elimination caps each count at one. -/
@[simp] theorem distinct_apply (t : Tuple.Over D U) :
    distinct r t = min (r t) 1 := Finsupp.mapRange_apply

/-- A tuple survives subtraction precisely when its left count exceeds its right count.
Duplicate elimination keeps exactly one copy whenever the original count is positive. -/
theorem difference_distinct_cases (t : Tuple.Over D U) :
    difference r s t = (if s t < r t then r t - s t else 0) ∧
    distinct r t = (if 1 ≤ r t then 1 else 0) := by
  rw [difference_apply, distinct_apply]
  constructor <;> split <;> omega

/-- The support of a difference is contained in the first bag's support, by
`Finsupp.support_tsub`. A tuple common to both bags can remain. -/
theorem support_difference : (difference r s).support ⊆ r.support :=
  Finsupp.support_tsub

/-- Duplicate elimination preserves the support by `Finsupp.support_mapRange_eq`,
since the capped count vanishes only when the original count vanishes. -/
@[simp] theorem support_distinct : (distinct r).support = r.support :=
  Finsupp.support_mapRange_eq (f := fun n : ℕ => min n 1) (by simp) r (by intro n hn; omega)

/-- Eliminating duplicates twice leaves exactly the same bag as doing so once. -/
@[simp] theorem distinct_distinct : distinct (distinct r) = distinct r := by
  ext t
  simp only [distinct_apply, min_assoc, min_self]

open Classical in
/-- For set relations embedded by `ofFinset`, bag difference agrees with set difference. -/
theorem difference_ofFinset (R S : Finset (Tuple A D)) (hR : IsOver U R) (hS : IsOver U S) :
    difference (ofFinset R hR) (ofFinset S hS) =
      ofFinset (R \ S) (fun t ht => hR t (Finset.mem_sdiff.mp ht).1) := by
  ext t
  have hdiff : IsOver U (R \ S) := fun t ht => hR t (Finset.mem_sdiff.mp ht).1
  refine Eq.trans ?_ (ofFinset_apply _ hdiff t).symm
  simp only [difference_apply, ofFinset_apply]
  by_cases hr : t.val ∈ R <;> by_cases hs : t.val ∈ S <;> simp [hr, hs]

/-- Eliminating duplicates gives the set embedding of the original support, with
the tuple domain proofs forgotten when forming the set relation. -/
theorem distinct_eq_ofFinset_support :
    distinct r = ofFinset (r.support.map ⟨Subtype.val, Subtype.coe_injective⟩) (by
      intro t ht
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp ht
      exact u.property) := by
  classical
  ext t
  rw [distinct_apply, ofFinset_apply]
  have hm : t.val ∈ r.support.map ⟨Subtype.val, Subtype.coe_injective⟩ ↔ t ∈ r.support := by
    exact Finset.mem_map' _
  simp only [hm, Finsupp.mem_support_iff]
  split <;> omega

end Cslib.Databases.BagRelation
