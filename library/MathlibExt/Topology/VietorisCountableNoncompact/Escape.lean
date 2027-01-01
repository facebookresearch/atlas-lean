/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.VietorisSigmaCompactNoncompactSubgroupsKourovka8Problem63
public import Mathlib.Topology.Algebra.Group.Pointwise
public import Mathlib.Topology.Compactness.LocallyFinite
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Compact families of noncompact subgroups

On each such family the subgroups contained in a given closed subgroup form a relatively
open set. The upper Vietoris tests here must allow complements of noncompact closed sets.
-/

open Set Filter Topology Pointwise
open MathlibExt.Topology.VietorisSigmaCompactNoncompactSubgroupsKourovka8Problem63Wanted

namespace VietorisSubgroups

attribute [local instance] vietorisTopology

variable {G : Type} [TopologicalSpace G] [Group G]

/-- Closed subgroups with the carrier used by `vietorisTopology`. -/
public abbrev Space (G : Type) [TopologicalSpace G] [Group G] :=
  {H : Subgroup G // IsClosed (H : Set G)}

/-- The upper Vietoris test for an open set. -/
public theorem isOpen_upper {U : Set G} (h : IsOpen U) :
    IsOpen {H : Space G | (H.1 : Set G) ⊆ U} :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨U, h, rfl⟩)

/-- The lower Vietoris test for an open set. -/
public theorem isOpen_hit {U : Set G} (h : IsOpen U) :
    IsOpen {H : Space G | ((H.1 : Set G) ∩ U).Nonempty} :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨U, h, rfl⟩)

/-- Containment in a closed set is closed for the Vietoris topology. -/
public theorem isClosed_upper {F : Set G} (h : IsClosed F) :
    IsClosed {H : Space G | (H.1 : Set G) ⊆ F} := by
  convert (isOpen_hit h.isOpen_compl).isClosed_compl using 1
  ext H
  simp [Set.subset_def, Set.Nonempty]

/-- Noncompact closed subgroups form a closed set. -/
public theorem isClosed_noncompact (G : Type) [TopologicalSpace G] [Group G]
    [LocallyCompactSpace G] : IsClosed {H : Space G | ¬ IsCompact (H.1 : Set G)} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro H hH
  obtain ⟨C, hC, hHC, -⟩ := exists_compact_between (not_not.mp hH) isOpen_univ
    (subset_univ (H.1 : Set G))
  exact mem_of_superset ((isOpen_upper isOpen_interior).mem_nhds hHC)
    fun K hK hn ↦ hn (hC.of_isClosed_subset K.2 (Subset.trans hK interior_subset))

variable [IsTopologicalGroup G]

private theorem escape {H K : Subgroup G} (hc : IsClosed (K : Set G))
    (hn : ¬ IsCompact (K : Set G)) (h : ¬ K ≤ H) {C : Set G} (hC : IsCompact C) :
    ∃ x ∈ K, x ∉ H ∧ x ∉ C := by
  obtain ⟨a, ha, haH⟩ := Set.not_subset.mp (show ¬ (K : Set G) ⊆ H from h)
  by_contra! hall
  apply hn
  refine (hC.union (hC.image (continuous_const.mul continuous_id :
    Continuous (fun y : G ↦ a⁻¹ * y)))).of_isClosed_subset hc ?_
  intro x hx
  by_cases hxH : x ∈ H
  · exact Or.inr ⟨a * x, hall _ (K.mul_mem ha hx)
      (fun hax ↦ haH (by simpa using H.mul_mem hax (H.inv_mem hxH))), inv_mul_cancel_left a x⟩
  · exact Or.inl (hall x hx hxH)

private theorem closed_range {V : Set G} (hV : V ∈ 𝓝 (1 : G)) {x : ℕ → G}
    (hx : ∀ i j, i < j → x j ∉ ({x i} : Set G) * V * V⁻¹) [T1Space G] :
    IsClosed (range x) := by
  rw [range_eq_iUnion]
  suffices hf : LocallyFinite (fun i ↦ ({x i} : Set G)) from
    hf.isClosed_iUnion fun _ ↦ isClosed_singleton
  intro y
  let W := {z : G | z⁻¹ * y ∈ V}
  have hW : W ∈ 𝓝 y := by
    have hc : Continuous (fun z : G ↦ z⁻¹ * y) := by fun_prop
    exact hc.continuousAt.preimage_mem_nhds (by simpa using hV)
  refine ⟨W, hW, Set.Subsingleton.finite ?_⟩
  have aux (i j : ℕ) (hi : (({x i} : Set G) ∩ W).Nonempty)
      (hj : (({x j} : Set G) ∩ W).Nonempty) (hij : i < j) : False := by
    obtain ⟨_, rfl : _ = x i, hi⟩ := hi
    obtain ⟨_, rfl : _ = x j, hj⟩ := hj
    apply hx i j hij
    exact ⟨y, ⟨x i, rfl, (x i)⁻¹ * y, hi, mul_inv_cancel_left _ _⟩,
      ((x j)⁻¹ * y)⁻¹, inv_mem_inv.mpr hj, by simp⟩
  intro i hi j hj
  exact le_antisymm (le_of_not_gt (aux j i hj hi)) (le_of_not_gt (aux i j hi hj))

/-- In a compact family of noncompact closed subgroups, containment in `H` can be tested
by avoiding a single compact set disjoint from `H`. -/
public theorem exists_compact_separator [LocallyCompactSpace G] [T2Space G]
    {E : Set (Space G)} (hE : IsCompact E)
    (hn : ∀ K ∈ E, ¬ IsCompact (K.1 : Set G)) (H : Space G) :
    ∃ C : Set G, IsCompact C ∧ (H.1 : Set G) ⊆ Cᶜ ∧
      ∀ K ∈ E, (K.1 : Set G) ⊆ Cᶜ → K.1 ≤ H.1 := by
  classical
  obtain ⟨V, hV, hV1⟩ := exists_compact_mem_nhds (1 : G)
  by_contra! h
  let P := fun p : Space G × G × Set G ↦ p.1 ∈ E ∧ p.2.1 ∈ p.1.1 ∧
    IsCompact p.2.2 ∧ (H.1 : Set G) ⊆ p.2.2ᶜ ∧ p.2.1 ∈ interior p.2.2
  let R := fun p q : Space G × G × Set G ↦
    (q.1.1 : Set G) ⊆ p.2.2ᶜ ∧ q.2.1 ∉ ({p.2.1} : Set G) * V * V⁻¹
  obtain ⟨p, hp, hr⟩ := exists_seq_of_forall_finset_exists P R fun s hs ↦ by
    have hc : IsCompact (⋃ p ∈ s, p.2.2) :=
      s.finite_toSet.isCompact_biUnion fun p hps ↦ (hs p hps).2.2.1
    obtain ⟨K, hK, hav, hKH⟩ := h _ hc fun a ha hmem ↦ by
      obtain ⟨p, hps, hap⟩ := mem_iUnion₂.mp hmem
      exact (hs p hps).2.2.2.1 ha hap
    have hd : IsCompact (⋃ p ∈ s, ({p.2.1} : Set G) * V * V⁻¹) :=
      s.finite_toSet.isCompact_biUnion fun _ _ ↦ (isCompact_singleton.mul hV).mul hV.inv
    obtain ⟨x, hx, hxH, hxd⟩ := escape K.2 (hn K hK) hKH hd
    obtain ⟨C, hC, hxi, hCH⟩ := exists_compact_between (isCompact_singleton (x := x))
      H.2.isOpen_compl (singleton_subset_iff.mpr hxH)
    refine ⟨(K, x, C), ⟨hK, hx, hC, fun a ha haC ↦ hCH haC ha, hxi rfl⟩, ?_⟩
    exact fun q hq ↦ ⟨fun _ ha hb ↦ hav ha (mem_iUnion₂.mpr ⟨q, hq, hb⟩),
      fun hb ↦ hxd (mem_iUnion₂.mpr ⟨q, hq, hb⟩)⟩
  obtain ⟨J, -, hJ⟩ := hE.exists_clusterPt (f := map (fun i ↦ (p i).1) atTop)
    (tendsto_principal.mpr (Eventually.of_forall fun i ↦ (hp i).1))
  have hj : MapClusterPt J atTop (fun i ↦ (p i).1) := hJ
  have hc := closed_range hV1 (x := fun i ↦ (p i).2.1) fun i j hij ↦ (hr i j hij).2
  have hav : (J.1 : Set G) ⊆ (range fun i ↦ (p i).2.1)ᶜ := by
    rintro _ ha ⟨i, rfl⟩
    have hf := hj.frequently ((isOpen_hit isOpen_interior).mem_nhds
      (show J ∈ {K : Space G | ((K.1 : Set G) ∩ interior (p i).2.2).Nonempty} from
        ⟨_, ha, (hp i).2.2.2.2⟩))
    obtain ⟨j, hij, a, haj, hai⟩ := frequently_atTop'.mp hf i
    exact (hr i j hij).1 haj (interior_subset hai)
  obtain ⟨i, hi⟩ := (hj.frequently ((isOpen_upper hc.isOpen_compl).mem_nhds hav)).exists
  exact hi (hp i).2.1 (mem_range_self i)

end VietorisSubgroups
