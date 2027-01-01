/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.UpwardFaces.Sectors
import Mathlib.Data.Finset.Max

/-!
# Excluding directed circuits

Along a directed circuit every sector would have weight one. Its total surplus would
vanish, contradicting the count of either side.
-/

@[expose] public section

namespace SimpleGraph.UpwardFaces

open Region Finset

variable {V : Type*} [Fintype V] [LinearOrder V] {F : V → V → V → Prop} {D : V → V → Prop}
    {o p r : V} {d : V → V → ℤ}

/-- An angular system on a finite spherical triangular map excludes circuits following an
asymmetric relation on the edges if each polarity change costs at least one unit. -/
theorem Switches.no_circuit (W : Switches F D d o p r) (S : Sphere F)
    (asymm : ∀ ⦃x y⦄, Edge F x y → D x y → ¬D y x) {c : V → V → Prop} (C : Circuit F c)
    (h : ∀ ⦃x y⦄, c x y → D x y) : False := by
  classical
  obtain ⟨q, A⟩ := C.cut S
  have eq := A.total W.toWeights
  have zero : ∑ t ∈ border F q, (1 - weight F d q t.1) = 0 := by
    refine sum_eq_zero fun t ht => ?_
    have e := (A.side _ _).mp (mem_filter.mp ht).2
    obtain ⟨i, g⟩ := (C.around e).1
    have n := asymm (C.edge g) (h g)
    rw [A.mixed W e g (fun he => n (he.mp (h e))), sub_self]
  rw [zero] at eq
  split at eq <;> omega

/-- In a finite spherical triangular map with nonnegative angular weights and a unit
required for each change of polarity, every nonempty vertex set contains a vertex with
no outgoing edge in that set, provided opposite darts cannot both be outgoing. -/
theorem Switches.sink (W : Switches F D d o p r) (S : Sphere F)
    (asymm : ∀ ⦃x y⦄, Edge F x y → D x y → ¬D y x) (s : Finset V) (ne : s.Nonempty) :
    ∃ x ∈ s, ∀ y ∈ s, Edge F x y → ¬D x y := by
  classical
  by_contra! bad
  let P (t : Finset V) := t.Nonempty ∧ ∀ x ∈ t, ∃ y ∈ t, Edge F x y ∧ D x y
  let A := s.powerset.filter P
  have mem : s ∈ A := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl s), ne, bad⟩
  obtain ⟨t, ht, min⟩ := exists_min_image A card ⟨s, mem⟩
  obtain ⟨sub, nt, succ⟩ := mem_filter.mp ht
  let f (i : V) := if hi : i ∈ t then (succ i hi).choose else i
  have step (i : V) (hi : i ∈ t) : f i ∈ t ∧ Edge F i (f i) ∧ D i (f i) := by
    simpa only [f, dite_eq_left hi] using (succ i hi).choose_spec
  have small (u : Finset V) (nu : u.Nonempty) (su : u ⊆ t) (cls : ∀ i ∈ u, f i ∈ u) : u = t := by
    apply eq_of_subset_of_card_le su
    apply min
    exact mem_filter.mpr ⟨mem_powerset.mpr (su.trans (mem_powerset.mp sub)), nu,
      fun i h => ⟨f i, cls i h, (step i (su h)).2⟩⟩
  have st : t.image f ⊆ t := image_subset_iff.mpr (fun i hi => (step i hi).1)
  have eq := small (t.image f) (nt.image f) st (fun i hi => mem_image_of_mem f (st hi))
  have inj : Set.InjOn f ↑t := card_image_iff.mp (congrArg card eq)
  let c (i j : V) := i ∈ t ∧ f i = j
  obtain ⟨i, hi⟩ := nt
  have edge {i j : V} (h : c i j) : Edge F i j ∧ D i j := h.2 ▸ (step i h.1).2
  refine W.no_circuit S (c := c) asymm ⟨⟨i, f i, hi, rfl⟩, fun _ _ e => (edge e).1,
    fun _ _ e g => asymm (edge e).1 (edge e).2 (edge g).2,
    fun _ _ _ e g => e.2.symm.trans g.2,
    fun _ _ _ e g => inj e.1 g.1 (e.2.trans g.2.symm), ?_, ?_⟩ (fun _ _ e => (edge e).2)
  · intro i j h
    have hf : i ∈ t.image f := eq.symm ▸ h.1
    obtain ⟨k, hk, he⟩ := mem_image.mp hf
    exact ⟨⟨k, hk, he⟩, ⟨f j, h.2 ▸ (step i h.1).1, rfl⟩⟩
  · intro p hp a b x y ab xy
    have same (i j : V) (hi : i ∈ t) (hj : j ∈ t) (pi : p i) : p j := by
      have eq' := small (t.filter p) ⟨i, mem_filter.mpr ⟨hi, pi⟩⟩ (filter_subset _ _) (by
        intro z hz
        obtain ⟨m, h⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨(step z m).1, (hp z (f z) ⟨m, rfl⟩).mp h⟩)
      exact (mem_filter.mp (show j ∈ t.filter p by rwa [eq'])).2
    exact ⟨same a x ab.1 xy.1, same x a xy.1 ab.1⟩

/-- In a finite spherical triangular map with nonnegative angular weights charging at
least one unit per polarity change, the outgoing darts are acyclic if no two opposite
darts are both outgoing. -/
theorem Switches.acyclic (W : Switches F D d o p r) (S : Sphere F)
    (asymm : ∀ ⦃x y⦄, Edge F x y → D x y → ¬D y x) (u : V) :
    ¬Relation.TransGen (fun x y => Edge F x y ∧ D x y) u u := by
  classical
  intro loop
  let E (x y : V) := Edge F x y ∧ D x y
  let A := univ.filter (fun i => Relation.ReflTransGen E i u)
  have hu : u ∈ A := mem_filter.mpr ⟨mem_univ _, .refl⟩
  obtain ⟨x, hx, n⟩ := W.sink S asymm A ⟨u, hu⟩
  have h := (mem_filter.mp hx).2
  have cycle : Relation.TransGen E x u := Relation.TransGen.trans_right h loop
  obtain ⟨y, e, path⟩ := Relation.TransGen.head'_iff.mp cycle
  exact n y (mem_filter.mpr ⟨mem_univ _, path⟩) e.1 e.2

end SimpleGraph.UpwardFaces
