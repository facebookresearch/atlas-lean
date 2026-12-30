/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.IsUniformGroup.Defs
public import Mathlib.Topology.UniformSpace.Cauchy
import MathlibExt.Topology.CoarserCompleteness.BoundedQuotients
import MathlibExt.Topology.CoarserCompleteness.Sparse
import MathlibExt.Topology.CoarserCompleteness.CompactCore
import MathlibExt.Topology.CoarserCompleteness.Characters
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Completeness in coarser group topologies implies compactness

The sparse sequence argument forces a finite cover for a positive multiple at every scale.
If the group is not compact, a closed subgroup then has a compact core and a countably
infinite discrete quotient. Continuous characters separate its points. Making the subgroup
precompact while retaining these characters would give a countably infinite compact Hausdorff
group, contradicting the Baire theorem.
-/

open Set Filter Topology
open scoped Pointwise

namespace CoarserCompleteness

private abbrev T := AddCircle (1 : ℝ)

private lemma open_character {H : Type*} [AddCommGroup H] [TopologicalSpace H]
    [IsTopologicalAddGroup H] {W : AddSubgroup H} (ho : IsOpen (W : Set H))
    {x : H} (hx : x ∉ W) : ∃ χ : H →ₜ+ T, χ x ≠ 0 ∧ ∀ w ∈ W, χ w = 0 := by
  have : DiscreteTopology (H ⧸ W) := QuotientAddGroup.discreteTopology ho
  obtain ⟨f, hf⟩ := algebraic_character (mt (QuotientAddGroup.eq_zero_iff (N := W) x).mp hx)
  have cf : Continuous f := continuous_of_discreteTopology
  have cq : Continuous (QuotientAddGroup.mk' W) := QuotientAddGroup.continuous_mk
  refine ⟨⟨f.comp (QuotientAddGroup.mk' W), cf.comp cq⟩, hf, fun w hw => ?_⟩
  change f (w : H ⧸ W) = 0
  rw [(QuotientAddGroup.eq_zero_iff _).mpr hw, map_zero]

private lemma separate {H : Type*} [AddCommGroup H] [TopologicalSpace H]
    [IsTopologicalAddGroup H] [T2Space H] (K : AddSubgroup H) [CompactSpace K]
    (base : ∀ O : Set H, IsOpen O → (K : Set H) ⊆ O →
      ∃ W : AddSubgroup H, IsOpen (W : Set H) ∧ K ≤ W ∧ (W : Set H) ⊆ O)
    (x : H) (hx : x ≠ 0) : ∃ χ : H →ₜ+ T, χ x ≠ 0 := by
  by_cases h : x ∈ K
  · obtain ⟨f, hf⟩ := compact_character (show (⟨x, h⟩ : K) ≠ 0 from
      fun e => hx (congrArg Subtype.val e))
    obtain ⟨g, hg⟩ := extend_character K base f
    exact ⟨g, fun e => hf ((hg ⟨x, h⟩).symm.trans e)⟩
  · obtain ⟨W, ho, _, sub⟩ := base {x}ᶜ isClosed_singleton.isOpen_compl
      (by rintro _ hy rfl; exact h hy)
    obtain ⟨χ, hc, _⟩ := open_character ho (show x ∉ W from fun e => sub e rfl)
    exact ⟨χ, hc⟩

private lemma no_countable_quotient {H : Type*} [AddCommGroup H] [TopologicalSpace H]
    [IsTopologicalAddGroup H] [CompactSpace H] (W : AddSubgroup H) [Countable (H ⧸ W)]
    [Infinite (H ⧸ W)] (sep : ∀ x ∉ W, ∃ χ : H →ₜ+ T, χ x ≠ 0 ∧ ∀ w ∈ W, χ w = 0) : False := by
  have cl : IsClosed (W : Set H) := by
    apply isClosed_of_closure_subset
    intro x hx
    by_contra hn
    obtain ⟨χ, hc, hχ⟩ := sep x hn
    exact hc (closure_minimal (show (W : Set H) ⊆ χ ⁻¹' {0} from fun w hw => hχ w hw)
      (isClosed_singleton.preimage (map_continuous χ)) hx)
  obtain ⟨x, y, hy⟩ := nonempty_interior_of_iUnion_of_closed (X := H ⧸ W)
    (f := fun x => {x}) (fun _ => isClosed_singleton) (by ext; simp)
  have he : y = x := interior_subset hy
  subst y
  have hopen : IsOpen ({x} : Set (H ⧸ W)) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ rfl
    exact mem_interior_iff_mem_nhds.mp hy
  have : DiscreteTopology (H ⧸ W) := discreteTopology_iff_isOpen_singleton_zero.mpr (by
    convert hopen.preimage (continuous_id.add (continuous_const (y := x))) using 1
    ext a
    simp)
  have : Finite (H ⧸ W) := finite_of_compact_of_discrete
  exact not_finite (H ⧸ W)

private lemma covered_preimage {H A : Type*} [AddCommGroup H] [AddCommGroup A]
    [UniformSpace A] [IsUniformAddGroup A] [CompactSpace A] (f : H →+ A)
    (V : Set A) (hv : V ∈ 𝓝 0) : Covered univ (f ⁻¹' V) := by
  let _ : UniformSpace H := UniformSpace.comap f inferInstance
  have : IsUniformAddGroup H := IsUniformAddGroup.comap f
  have h : IsUniformInducing f := ⟨rfl⟩
  have tb : TotallyBounded (univ : Set H) := (totallyBounded_image_iff h).mp
    (isCompact_univ.totallyBounded.subset (subset_univ _))
  exact totallyBounded_iff_covered.mp tb _ (h.isInducing.continuous.tendsto 0
    (show V ∈ 𝓝 (f 0) by rwa [map_zero]))

variable {G : Type*} [AddCommGroup G] [τ : TopologicalSpace G] [IsTopologicalAddGroup G]

private lemma compact_characters (H : AddSubgroup G) (hc : IsClosed (H : Set G))
    (complete : ∀ (σ : TopologicalSpace G) (h : @IsTopologicalAddGroup G σ _), τ ≤ σ →
      @T2Space G σ → @CompleteSpace G (@IsTopologicalAddGroup.rightUniformSpace G _ σ h))
    (sep : ∀ x : H, x ≠ 0 → ∃ χ : H →ₜ+ T, χ x ≠ 0)
    (W : AddSubgroup H) (hw : IsOpen (W : Set H)) [Countable (H ⧸ W)] [Infinite (H ⧸ W)] :
    False := by
  -- The evaluation map uses the original topology on H. Pull its zero neighborhoods back
  -- to H, then add original zero neighborhoods of G in `coarsen` below.
  let I := H →ₜ+ T
  let A := I → T
  let f : H →+ A := AddMonoidHom.pi fun χ : I => χ.toAddMonoidHom
  have cf : Continuous f := continuous_pi fun χ => map_continuous χ
  let J := {V : Set A // V ∈ 𝓝 0}
  let all : J := ⟨univ, univ_mem⟩
  have : Nonempty J := ⟨all⟩
  let D (j : J) : Set G := H.subtype '' (f ⁻¹' j.val)
  have dz (j : J) : (0 : G) ∈ D j :=
    ⟨0, by simpa using mem_of_mem_nhds j.property, map_zero H.subtype⟩
  have inter (i j : J) : ∃ k, D k ⊆ D i ∩ D j := by
    refine ⟨⟨i.val ∩ j.val, inter_mem i.property j.property⟩, ?_⟩
    rintro _ ⟨y, ⟨hi, hj⟩, rfl⟩
    exact ⟨⟨y, hi, rfl⟩, ⟨y, hj, rfl⟩⟩
  have add (i : J) : ∃ j, D j + D j ⊆ D i := by
    obtain ⟨V, hv, _, _, h⟩ := exists_closed_nhds_zero_neg_eq_add_subset i.property
    refine ⟨⟨V, hv⟩, ?_⟩
    rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x+y, show f (x+y) ∈ i.val by rw [map_add]; exact h (add_mem_add hx hy), map_add _ _ _⟩
  have neg (i : J) : ∃ j, ∀ x ∈ D j, -x ∈ D i := by
    refine ⟨⟨-i.val, neg_mem_nhds_zero A i.property⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, show f (-x) ∈ i.val by rw [map_neg]; exact mem_neg.mp hx, map_neg _ _⟩
  have memH (y : G) (hy : ∀ U ∈ 𝓝 (0 : G), y ∈ U + (H : Set G)) : y ∈ H := by
    apply hc.closure_subset_iff.mpr Subset.rfl
    apply mem_closure_iff_nhds_zero.mpr
    intro U hu
    obtain ⟨u, h, z, hz, e⟩ := Set.mem_add.mp (hy (-U) (neg_mem_nhds_zero _ hu))
    exact ⟨z, hz, by rw [← e, sub_add_cancel_right]; exact mem_neg.mp h⟩
  have control (V : Set A) (hv : V ∈ 𝓝 0) : ∃ U ∈ 𝓝 (0 : G), ∃ j : J,
      ∀ y : H, (y : G) ∈ U + D j → f y ∈ V := by
    obtain ⟨B, hb, _, _, hsum⟩ := exists_closed_nhds_zero_neg_eq_add_subset hv
    have h : f ⁻¹' B ∈ 𝓝 (0 : H) := cf.tendsto 0 (by rwa [map_zero])
    rw [nhds_subtype_eq_comap, mem_comap] at h
    obtain ⟨U, hu, hU⟩ := h
    refine ⟨U, hu, ⟨B, hb⟩, fun y hy => ?_⟩
    obtain ⟨u, h1, _, ⟨z, hz, rfl⟩, e⟩ := Set.mem_add.mp hy
    have d : f (y - z) ∈ B := hU (show (y : G) - z ∈ U by
      change u + (z : G) = y at e
      rw [← e, add_sub_cancel_right]
      exact h1)
    have h2 := hsum (add_mem_add d (show f z ∈ B from hz))
    rwa [map_sub, sub_add_cancel] at h2
  have disjoint (y : G) (hy : ∀ U ∈ 𝓝 (0 : G), ∀ j, y ∈ U + D j) : y = 0 := by
    have my := memH y fun U hu => (add_subset_add Subset.rfl (show D all ⊆ (H : Set G) from
      by rintro _ ⟨z, _, rfl⟩; exact z.property)) (hy U hu all)
    let z : H := ⟨y, my⟩
    by_contra ne
    obtain ⟨χ, hn⟩ := sep z (fun e => ne (congrArg Subtype.val e))
    have nz : (0 : A) ∈ ({f z} : Set A)ᶜ := by
      change (0 : A) ≠ f z
      exact fun e => hn (congrFun e.symm χ)
    obtain ⟨U, hu, j, h⟩ := control _ (isClosed_singleton.isOpen_compl.mem_nhds nz)
    exact h z (hy U hu j) rfl
  have inU (U : Set G) (hu : U ∈ 𝓝 0) : 0 ∈ U := mem_of_mem_nhds hu
  have orig (x : H) (hx : x ∉ W) : ∃ χ : I, χ x ≠ 0 ∧ ∀ w ∈ W, χ w = 0 := open_character hw hx
  obtain ⟨σ, hg, le, t2, basis⟩ := coarsen D dz inter add neg disjoint
  -- From here on G carries the new right uniformity, and H the induced topology.
  let _ : UniformSpace G := IsTopologicalAddGroup.rightUniformSpace G
  have : IsUniformAddGroup G := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace G := complete σ hg le t2
  have closed : IsClosed (H : Set G) := by
    apply isClosed_of_closure_subset
    intro y hy
    apply memH
    intro U hu
    have h : U + D all ∈ 𝓝 (0 : G) := (basis _).mpr ⟨U, hu, all, Subset.rfl⟩
    obtain ⟨w, hw, he⟩ := mem_closure_iff_nhds_zero.mp hy _ (neg_mem_nhds_zero G h)
    have hd := mem_neg.mp he
    rw [neg_sub] at hd
    obtain ⟨u, h1, _, ⟨z, _, rfl⟩, e⟩ := Set.mem_add.mp hd
    refine Set.mem_add.mpr ⟨u, h1, z + w, H.add_mem z.property hw, ?_⟩
    rw [← add_assoc, show u + (z : G) = y - w from e, sub_add_cancel]
  have tb : TotallyBounded (H : Set G) := by
    apply totallyBounded_iff_covered.mpr
    intro B hb
    obtain ⟨U, hu, j, h⟩ := (basis B).mp hb
    obtain ⟨F, hf, hF⟩ := covered_preimage f j.val j.property
    refine ⟨H.subtype '' F, hf.image _, fun y hy => ?_⟩
    obtain ⟨z, hz, w, hw, he⟩ := Set.mem_add.mp (hF (mem_univ (⟨y, hy⟩ : H)))
    exact Set.mem_add.mpr ⟨z, ⟨z, hz, rfl⟩, w,
      h (subset_add_right _ (inU U hu) ⟨w, hw, rfl⟩), congrArg Subtype.val he⟩
  have : CompactSpace H := isCompact_iff_compactSpace.mp
    (isCompact_iff_totallyBounded_isComplete.mpr ⟨tb, closed.isComplete⟩)
  have cont : Continuous f := by
    apply continuous_of_continuousAt_zero f
    rw [ContinuousAt, map_zero, nhds_subtype_eq_comap]
    intro V hv
    obtain ⟨U, hu, j, h⟩ := control V hv
    exact mem_comap.mpr ⟨_, (basis _).mpr ⟨U, hu, j, Subset.rfl⟩, fun y hy => h y hy⟩
  apply no_countable_quotient W
  intro x hx
  obtain ⟨χ, hn, hW⟩ := orig x hx
  exact ⟨⟨AddMonoidHom.mk' (fun y => f y χ) (fun a b => congrFun (map_add f a b) χ),
    (continuous_apply χ).comp cont⟩, hn, hW⟩

private theorem compact_of_complete [T2Space G]
    (complete : ∀ (σ : TopologicalSpace G) (h : @IsTopologicalAddGroup G σ _), τ ≤ σ →
      @T2Space G σ → @CompleteSpace G (@IsTopologicalAddGroup.rightUniformSpace G _ σ h)) :
    CompactSpace G := by
  let _ : UniformSpace G := IsTopologicalAddGroup.rightUniformSpace G
  have : IsUniformAddGroup G := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace G := complete τ inferInstance le_rfl inferInstance
  have covers := covered_multiple complete
  by_cases tb : TotallyBounded (univ : Set G)
  · exact isCompact_univ_iff.mp
      (isCompact_iff_totallyBounded_isComplete.mpr ⟨tb, isClosed_univ.isComplete⟩)
  obtain ⟨H, hc, ⟨W, hw, hq, hi⟩, K, hk, base⟩ := closed_subgroup_with_core covers tb
  exact False.elim (compact_characters H hc complete (separate K base) W hw)

end CoarserCompleteness

@[expose] public section

namespace MathlibExt.Topology.CoarserTopologiesCompleteCompactKourovka16Problem42Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 16.42 (E. G.
Zelenyuk). UnsolvedMath record UM-00701234 (`KOU-16.42`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

Group topologies are Hausdorff, as in the resolution ("complete in each weaker Hausdorff group
topology"); for a non-Hausdorff `τ` no coarser topology is Hausdorff. A coarser topology `τ' ⊆ τ` is
`τ ≤ τ'` in Mathlib's order on topologies, and completeness refers to the group uniformity (the
right uniformity, equal to the left one for abelian groups).
-/

/-- Kourovka 16.42 (E. G. Zelenyuk): a Hausdorff abelian topological group `(G, τ)` is compact if
every Hausdorff group topology `τ' ⊆ τ` on `G` is complete. Coarser topologies are `τ ≤ τ'` in
Mathlib's order on topologies; completeness refers to the uniformity of the group topology (the
right uniformity, which equals the left one since `G` is abelian). -/
def completeCoarserTopologiesImpliesCompact : Prop :=
  ∀ (G : Type) [CommGroup G] (τ : TopologicalSpace G), @IsTopologicalGroup G τ _ → @T2Space G τ →
    (∀ (τ' : TopologicalSpace G) (h : @IsTopologicalGroup G τ' _), τ ≤ τ' → @T2Space G τ' →
      @CompleteSpace G (@IsTopologicalGroup.rightUniformSpace G _ τ' h)) →
    @CompactSpace G τ

/--
Resolved true: Banakh (Corollary 1.3) proves that an abelian topological group is compact if and
only if it is complete in each weaker Hausdorff group topology; the Kourovka Archive answers 16.42
"Yes, it is". Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The
Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 16.42
(E. G. Zelenyuk); resolution: T. Banakh, A quantitative generalization of Prodanov-Stoyanov Theorem
on minimal Abelian topological groups, Topology Appl. 271 (2020), Article 106983, arXiv:1706.05411,
Corollary 1.3 (an Abelian topological group X is compact if and only if X is complete in each weaker
Hausdorff group topology); Kourovka Archive, Problem 16.42 (Yes, it is),
https://arxiv.org/abs/1706.05411.
-/
public theorem completeCoarserTopologiesImpliesCompact_holds :
    completeCoarserTopologiesImpliesCompact := by
  intro G group τ hg ht complete
  have : T2Space (Additive G) := ht
  apply CoarserCompleteness.compact_of_complete (G := Additive G) (τ := τ)
  intro σ h le t2
  let _ : TopologicalSpace G := σ
  let _ : TopologicalSpace (Additive G) := σ
  have h' : @IsTopologicalGroup G σ _ :=
    @IsTopologicalGroup.mk G σ _ ⟨@ContinuousAdd.continuous_add (Additive G) σ _
      h.toContinuousAdd⟩ ⟨@ContinuousNeg.continuous_neg (Additive G) σ _ h.toContinuousNeg⟩
  exact complete σ h' le t2

end MathlibExt.Topology.CoarserTopologiesCompleteCompactKourovka16Problem42Wanted
