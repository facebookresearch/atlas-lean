/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.ScottishBook163.Interval
public import Mathlib.Topology.MetricSpace.PiNat

/-!
# Finite rank of clopen events

Every clopen event in Talagrand's product is determined by some finite prefix. For each `n`
there are only finitely many events of rank at most `n`, and the whole clopen algebra is
countable.

## References

* [M. Talagrand, *Maharam's problem* (§2, coordinate algebras and atoms)][talagrand2006maharam]
-/

@[expose] public section

open Set Finset

namespace MathlibExt.MeasureTheory.Talagrand

/-- Every clopen event is determined by some finite prefix. -/
theorem exists_rank (X : Event) : ∃ n, AtRank n X := by
  let G := {p : Point × ℕ // PiNat.cylinder p.1 p.2 ⊆ (X : Set Point)}
  let U (p : G) := PiNat.cylinder p.val.1 p.val.2
  have hcover : (X : Set Point) ⊆ ⋃ p, U p := by
    intro x hx
    obtain ⟨_, ⟨y, n, rfl⟩, hy, hsub⟩ :=
      (PiNat.isTopologicalBasis_cylinders fun n ↦ Fin (2 ^ n)).exists_subset_of_mem_open hx X.isOpen
    exact Set.mem_iUnion.mpr ⟨⟨(y, n), hsub⟩, hy⟩
  obtain ⟨S, hS⟩ := X.isClosed.isCompact.elim_finite_subcover U
    (fun p ↦ PiNat.isOpen_cylinder _ _ _) hcover
  let n := S.sup fun p ↦ p.val.2
  have hstep {x y : Point} (hxy : Agree n x y) (hx : x ∈ X) : y ∈ X := by
    obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp (hS hx)
    apply p.property
    intro i hi
    have hp' : p.val.2 ≤ n := Finset.le_sup (f := fun q : G ↦ q.val.2) hp
    exact (hxy i (hi.le.trans hp')).symm.trans (PiNat.mem_cylinder_iff.mp hxp i hi)
  exact ⟨n, fun _ _ h ↦ ⟨hstep h, hstep (fun i hi ↦ (h i hi).symm)⟩⟩

/-- The events measurable at a fixed rank form a finite set. -/
theorem finite_atRank (n : ℕ) : {X : Event | AtRank n X}.Finite := by
  let code (X : Event) := restrictPrefix n '' (X : Set Point)
  apply Set.Finite.of_injOn (f := code) (t := Set.univ) (fun _ _ ↦ Set.mem_univ _) _ Set.finite_univ
  intro X hX Y hY h
  have step (a b : Event) (hb : AtRank n b) (he : code a = code b) : a ≤ b := by
    intro x hx
    have hm : restrictPrefix n x ∈ code b := he ▸ Set.mem_image_of_mem _ hx
    obtain ⟨y, hy, hag⟩ := hm
    exact (hb y x (prefix_eq_iff.mp hag)).mp hy
  exact le_antisymm (step X Y hY h) (step Y X hX h.symm)

/-- Countability of the clopen algebra follows from its decomposition by rank. -/
theorem countable_event : Countable Event := by
  apply Set.countable_univ_iff.mp
  exact (Set.countable_iUnion fun n ↦ (finite_atRank n).countable).mono
    (fun x _ ↦ Set.mem_iUnion.mpr (exists_rank x))

end MathlibExt.MeasureTheory.Talagrand
