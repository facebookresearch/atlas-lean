/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
public import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Tactic

/-!
# Commensurability and compact upper-half-plane quotients

## References

* J. S. Milne, *Modular Functions and Modular Forms*, §2, Exercise 2.8.
-/
open Set Filter Topology
open scoped MatrixGroups UpperHalfPlane
namespace Subgroup
private abbrev G :=
  SL(2, ℝ)

private def covers (H : Subgroup G) (K : Set ℍ) :=
  ∀ x : ℍ, ∃ h : H, ∃ y ∈ K, (h.val • y) = x

private lemma compactLift (H : Subgroup G) :
    CompactSpace (Quotient (MulAction.orbitRel H ℍ)) ↔
      ∃ K : Set ℍ, IsCompact K ∧ covers H K := by
  classical
  let q := Quotient.mk (MulAction.orbitRel H ℍ)
  have qs : Function.Surjective q := Quotient.mk_surjective
  have qo : IsOpenMap q := MulAction.isOpenQuotientMap_quotientMk.isOpenMap
  have qc : Continuous q := continuous_quot_mk
  constructor
  · intro compact; choose V hv nh using (exists_compact_mem_nhds (X := ℍ))
    let U (x : ℍ) := q '' interior (V x)
    have ho (x : ℍ) : IsOpen (U x) := qo _ isOpen_interior
    have cov : univ ⊆ ⋃ x, U x := by
      intro a _; obtain ⟨x, rfl⟩ := qs a
      exact mem_iUnion.mpr ⟨x, ⟨x, mem_interior_iff_mem_nhds.mpr (nh x), rfl⟩⟩
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U ho cov
    refine ⟨⋃ x ∈ t, V x, t.finite_toSet.isCompact_biUnion (fun i _ => hv i), ?_⟩
    intro x; obtain ⟨i, hi⟩ := mem_iUnion.mp (ht (mem_univ (q x)))
    obtain ⟨hit, y, hy, eq⟩ := mem_iUnion.mp hi; obtain ⟨h, he⟩ := Quotient.exact eq.symm
    exact ⟨h, y, mem_iUnion₂.mpr ⟨i, hit, interior_subset hy⟩, he⟩
  · rintro ⟨K, hK, cover⟩; apply isCompact_univ_iff.mp
    have eq : q '' K = univ := by
      apply eq_univ_of_forall; intro a
      obtain ⟨x, rfl⟩ := qs a; obtain ⟨h, y, hy, e⟩ := cover x
      exact
        ⟨y, hy,
          (Quotient.sound (s := MulAction.orbitRel H ℍ) (a := x) (b := y) ⟨h, e⟩).symm⟩
    rw [← eq]; exact hK.image qc

private lemma liftTranslates {H J : Subgroup G} (_sub : J ≤ H)
    (idx : (J.subgroupOf H).FiniteIndex) (K : Set ℍ) (hK : IsCompact K)
    (co : covers H K) :
    ∃ t : Finset H,
      t.card ≤ (J.subgroupOf H).index ∧
        let V := ⋃ h ∈ t, (fun z : ℍ => (h : G) • z) '' K
        IsCompact V ∧ covers J V := by
  classical
  let S := J.subgroupOf H; let T := H ⧸ S
  let fintypeFuchsianCosets : Fintype T := Fintype.ofFinite T; let rep (x : T) := x.out⁻¹
  let t := Finset.univ.image rep; refine ⟨t, ?_, ?_, ?_⟩
  · have bound := Finset.card_image_le (f := rep) (s := Finset.univ)
    simpa [t, S, Subgroup.index_eq_card, Nat.card_eq_fintype_card] using bound
  · exact
      t.finite_toSet.isCompact_biUnion fun h _ => hK.image (continuous_const_smul (h : G))
  · intro x; obtain ⟨g, y, hy, eq⟩ := co x; let u : T := (g⁻¹ : H); let h := rep u
    have hm : g * h⁻¹ ∈ S := by
      have e : ((g⁻¹ : H) : T) = ((u.out : H) : T) := (QuotientGroup.out_eq' u).symm
      simpa [h, rep] using (QuotientGroup.eq.mp e)
    have ht : h ∈ t := Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩
    refine
      ⟨⟨((g * h⁻¹ : H) : G), hm⟩, (h : G) • y, mem_iUnion₂.mpr ⟨h, ht, y, hy, rfl⟩, ?_⟩
    change (((g * h⁻¹ : H) : G)) • ((h : G) • y) = x; rw [← mul_smul, ← Subgroup.coe_mul]
    simpa using eq

private lemma monoCov {H J : Subgroup G} (sub : J ≤ H) {K : Set ℍ} (co : covers J K) :
    covers H K := by
  intro x; obtain ⟨h, y, hy, e⟩ := co x
  exact ⟨⟨h, sub h.property⟩, y, hy, e⟩

private lemma forward {H H' : Subgroup G} (co : H.Commensurable H')
    (c : CompactSpace (Quotient (MulAction.orbitRel H ℍ))) :
    CompactSpace (Quotient (MulAction.orbitRel H' ℍ)) := by
  let J := H ⊓ H'
  have idx : (J.subgroupOf H).FiniteIndex := by
    apply finiteIndex_iff.mpr
    change (H ⊓ H').relIndex H ≠ 0; rw [inf_relIndex_left]; exact co.2.relIndex_ne_zero
  obtain ⟨K, hK, cover⟩ := (compactLift H).mp c
  obtain ⟨t, _, hV, cV⟩ := liftTranslates (J := J) inf_le_left idx K hK cover
  exact (compactLift H').mpr ⟨_, hV, monoCov (J := J) inf_le_right cV⟩

/-- **Discreteness and compact quotients for commensurable modular groups.**
Two commensurable subgroups of the real special linear group are discrete together, and
their upper-half-plane orbit spaces are compact together. Given a compact set meeting every
orbit of the first group, at most the index of the intersection in that group many
translates suffice to meet all the orbits of the intersection.

Source: posed as an exercise in J. S. Milne, [*Modular Functions and Modular
Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf), v1.31, §2, Exercise 2.8(b,c), p.
29. The bound on the number of translates is made explicit here.
-/
public theorem commensurable_fuchsian_subgroups_preserve_discreteness_and_cocompactness
    {H H' : Subgroup (SL(2, ℝ))} (co : H.Commensurable H') :
    (DiscreteTopology H ↔ DiscreteTopology H') ∧
      (CompactSpace (Quotient (MulAction.orbitRel H ℍ)) ↔
          CompactSpace (Quotient (MulAction.orbitRel H' ℍ))) ∧
        ∀ K : Set ℍ,
          IsCompact K →
            (∀ x : ℍ, ∃ h : H, ∃ y ∈ K, (h.val • y) = x) →
              ∃ t : Finset H,
                t.card ≤ (H ⊓ H').relIndex H ∧
                  let V := ⋃ h ∈ t, (fun z : ℍ => h.val • z) '' K
                  IsCompact V ∧
                    ∀ x : ℍ,
                      ∃ h : (H ⊓ H' : Subgroup (SL(2, ℝ))), ∃ y ∈ V, h.val • y = x := by
  refine ⟨co.discreteTopology_iff, ⟨forward co, forward co.symm⟩, ?_⟩; intro K hK c
  apply liftTranslates inf_le_left _ K hK c; apply finiteIndex_iff.mpr
  change (H ⊓ H').relIndex H ≠ 0; rw [inf_relIndex_left]; exact co.2.relIndex_ne_zero


end Subgroup
