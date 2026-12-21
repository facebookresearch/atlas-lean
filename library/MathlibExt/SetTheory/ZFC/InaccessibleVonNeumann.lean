/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.ZFC.VonNeumann

@[expose] public section

/-!
# The cumulative hierarchy at an inaccessible cardinal

At a strongly inaccessible cardinal `κ`, the set `V_ κ.ord` has full second-order ZFC
closure: separation and replacement range over arbitrary predicates and functions, and the
power set is the ambient one. This file gives those closure conditions directly. It does not
formalize the first-order satisfaction relation or derive its relativized axioms.

Every member of the hierarchy has cardinality less than `κ`. Regularity therefore bounds the
ranks of the values of a function from any member into the hierarchy. Its range belongs to the
hierarchy, giving replacement. The same argument collects the ordered pairs of a choice
function. The other clauses follow from transitivity and rank bounds for the basic set
operations.

Source: J. D. Monk, *Notes on Set Theory*, Theorems 14.14–14.16 (July 22, 2024),
<https://euclid.colorado.edu/~monkd/full.pdf>.
-/

namespace ZFSet

open Cardinal Ordinal

universe u

variable {κ : Cardinal.{u}} {a : ZFSet.{u}}

/-- Every member of the hierarchy at a strongly inaccessible cardinal `κ` has cardinality
less than `κ`. -/
theorem card_lt_of_mem_vonNeumann_ord_of_isInaccessible (hκ : κ.IsInaccessible)
    (ha : a ∈ vonNeumann κ.ord) : a.card < κ := by
  have hr : a.rank < κ.ord := mem_vonNeumann.mp ha
  calc
    a.card ≤ (vonNeumann a.rank).card := card_mono (subset_vonNeumann_self a)
    _ = preBeth a.rank := card_vonNeumann _
    _ < preBeth κ.ord := preBeth_lt_preBeth.mpr hr
    _ = κ := hκ.preBeth_ord

/-- At a strongly inaccessible cardinal `κ`, the range of a function from a member of
`V_ κ.ord` into `V_ κ.ord` belongs to `V_ κ.ord`. The domain is the subtype of elements
of the set `a`. -/
theorem range_mem_vonNeumann_ord_of_isInaccessible (hκ : κ.IsInaccessible)
    (ha : a ∈ vonNeumann κ.ord) (f : a → ZFSet.{u})
    (hf : ∀ i, f i ∈ vonNeumann κ.ord) : range f ∈ vonNeumann κ.ord := by
  have hsmall : lift.{u} #a < (Ordinal.lift.{u+1} κ.ord).cof := by
    rw [← Ordinal.lift_cof, hκ.isRegular.cof_ord, Cardinal.lift_id'.{u,u+1}, cardinalMk_coe_sort]
    exact lift_lt.mpr (card_lt_of_mem_vonNeumann_ord_of_isInaccessible hκ ha)
  rw [mem_vonNeumann, rank_range]
  simpa only [Order.succ_eq_add_one] using
    (Ordinal.lift_iSup_add_one_lt_of_lt_cof hsmall fun i => mem_vonNeumann.mp (hf i))

/-- Full second-order ZFC closure for a transitive set `M`. The power-set clause uses the
ambient `powerset`, not a power set computed inside `M`. Separation ranges over all
predicates on sets, and replacement over all functions from a member of `M` into `M`.

The clauses require transitivity and extensionality for membership restricted to `M`;
closure under the empty set, unordered pairing, union and the ambient power set; an
infinity witness in `M` containing `∅` and closed under `y ↦ y ∪ {y}`; and a
membership-minimal element of each nonempty member of `M`. They also require the subsets
and ranges from separation and replacement to belong to `M`. Finally, for each member
of `M` consisting of nonempty sets, a choice graph in `M` contains exactly one Kuratowski
pair for each input set, pairing it with a selected element and containing no other pairs. -/
structure IsSecondOrderZFCModel (M : ZFSet.{u}) : Prop where
  transitive : M.IsTransitive
  extensionality : ∀ x ∈ M, ∀ y ∈ M, (∀ z ∈ M, z ∈ x ↔ z ∈ y) → x = y
  empty : ∅ ∈ M
  pairing : ∀ x ∈ M, ∀ y ∈ M, {x, y} ∈ M
  union : ∀ x ∈ M, ⋃₀ x ∈ M
  power : ∀ x ∈ M, powerset x ∈ M
  infinity : ∃ x ∈ M, ∅ ∈ x ∧ ∀ y ∈ x, insert y y ∈ x
  foundation : ∀ x ∈ M, (∃ y, y ∈ x) → ∃ y ∈ x, ∀ z ∈ y, z ∉ x
  separation : ∀ x ∈ M, ∀ p : ZFSet.{u} → Prop, ZFSet.sep p x ∈ M
  replacement : ∀ x ∈ M, ∀ f : x → ZFSet.{u}, (∀ i, f i ∈ M) → range f ∈ M
  choice : ∀ x ∈ M, (∀ y ∈ x, ∃ z, z ∈ y) → ∃ g ∈ M,
    (∀ y ∈ x, ∃! z, z ∈ y ∧ pair y z ∈ g) ∧
    ∀ p ∈ g, ∃ y ∈ x, ∃ z ∈ y, p = pair y z

/-- For every strongly inaccessible cardinal `κ`, `V_ κ.ord` has full second-order ZFC
closure. Regularity bounds the ranks of the values collected by replacement and of the
ordered pairs coding the choice function. -/
theorem isSecondOrderZFCModel_vonNeumann_ord (hκ : κ.IsInaccessible) :
    IsSecondOrderZFCModel (vonNeumann κ.ord) := by
  classical
  let M := vonNeumann κ.ord
  have ht : M.IsTransitive := isTransitive_vonNeumann _
  have hlim := Cardinal.isSuccLimit_ord hκ.aleph0_lt.le
  have hω : ω < κ.ord := by
    rw [Cardinal.lt_ord, Ordinal.card_omega0]
    exact hκ.aleph0_lt
  have he : (∅ : ZFSet.{u}) ∈ M := by
    change (∅ : ZFSet.{u}) ∈ vonNeumann κ.ord
    rw [mem_vonNeumann, rank_empty]
    exact omega0_pos.trans hω
  have hp : ∀ x ∈ M, ∀ y ∈ M, {x, y} ∈ M := by
    intro x hx y hy
    change ({x, y} : ZFSet.{u}) ∈ vonNeumann κ.ord
    rw [mem_vonNeumann, rank_pair, max_lt_iff]
    exact ⟨hlim.succ_lt (mem_vonNeumann.mp hx), hlim.succ_lt (mem_vonNeumann.mp hy)⟩
  change IsSecondOrderZFCModel M
  refine ⟨ht, ?_, he, hp, ?_, ?_, ?_, ?_, ?_,
    fun x hx f hf => range_mem_vonNeumann_ord_of_isInaccessible hκ hx f hf, ?_⟩
  · intro x hx y hy h
    ext z
    exact ⟨fun hz => (h z (ht.mem_trans hz hx)).mp hz, fun hz => (h z (ht.mem_trans hz hy)).mpr hz⟩
  · intro x hx
    exact mem_vonNeumann.mpr ((rank_sUnion_le x).trans_lt (mem_vonNeumann.mp hx))
  · intro x hx
    apply mem_vonNeumann.mpr
    rw [rank_powerset]
    exact hlim.succ_lt (mem_vonNeumann.mp hx)
  · refine ⟨(Ordinal.omega0 : Ordinal.{u}).toZFSet, mem_vonNeumann.mpr ?_, ?_, ?_⟩
    · rwa [Ordinal.rank_toZFSet]
    · rw [← Ordinal.toZFSet_zero, Ordinal.toZFSet_mem_toZFSet_iff]
      exact omega0_pos
    · intro y hy
      obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
      rw [← Ordinal.toZFSet_add_one, Ordinal.toZFSet_mem_toZFSet_iff, ← Order.succ_eq_add_one]
      exact Ordinal.isSuccLimit_omega0.succ_lt ho
  · intro x _ hx
    obtain ⟨y, hy, hymin⟩ := ZFSet.mem_wf.has_min {t : ZFSet.{u} | t ∈ x} hx
    exact ⟨y, hy, fun z hz hzx => hymin z hzx hz⟩
  · intro x hx p
    exact mem_vonNeumann_of_subset sep_subset hx
  · intro x hx hn
    let select : x → ZFSet.{u} := fun y => (hn y.val y.property).choose
    have hs (y : x) : select y ∈ y.val := (hn y.val y.property).choose_spec
    let f : x → ZFSet.{u} := fun y => pair y.val (select y)
    have hf (y : x) : f y ∈ M := by
      have hy := ht.mem_trans y.property hx
      have hz := ht.mem_trans (hs y) hy
      have hsingle : ({y.val} : ZFSet.{u}) ∈ M := by simpa using hp y.val hy y.val hy
      exact hp {y.val} hsingle {y.val, select y} (hp _ hy _ hz)
    refine ⟨range f, range_mem_vonNeumann_ord_of_isInaccessible hκ hx f hf, ?_, ?_⟩
    · intro y hy
      let j : x := ⟨y, hy⟩
      refine ⟨select j, ⟨hs j, mem_range.mpr ⟨j, rfl⟩⟩, ?_⟩
      intro z hz
      obtain ⟨k, hk⟩ := mem_range.mp hz.2
      have h := pair_inj.mp hk
      have hj : k = j := Subtype.ext h.1
      exact h.2.symm.trans (congrArg select hj)
    · intro p hp
      obtain ⟨j, rfl⟩ := mem_range.mp hp
      exact ⟨j.val, j.property, select j, hs j, rfl⟩

end ZFSet

end
