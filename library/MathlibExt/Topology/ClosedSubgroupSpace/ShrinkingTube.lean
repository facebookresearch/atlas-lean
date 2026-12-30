/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.ClosedSubgroupSpace.CompactSlabs
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Separating a family of closed subgroups by an upper Vietoris neighborhood

Suppose a sequentially closed family contains no subgroup of `H`. On each compact set,
sequential compactness gives a two-sided neighborhood of `H` containing no member of the
family in that set. A single open neighborhood suffices globally: shrink the neighborhoods
along a compact exhaustion and use multiplication by an element far from the identity to
control the whole subgroup.
-/

open Filter Set TopologicalSpace Topology
open scoped Pointwise
open MathlibExt.Topology.VietorisSigmaCompactNoncompactSubgroupsKourovka8Problem63Wanted
  (vietorisTopology)

namespace ClosedSubgroupSpace

attribute [local instance] vietorisTopology

variable {G : Type} [Group G]

/-- The two-sided thickening `V H V⁻¹`, written in terms of membership in `H`. -/
private def tube (H : Subgroup G) (V : Set G) : Set G :=
  {x | ∃ a ∈ V, ∃ b ∈ V, a⁻¹ * (x * b) ∈ H}

private lemma mem_tube {V : Set G} {H : Subgroup G} {x : G} (h1 : 1 ∈ V)
    (hx : x ∈ V * (H : Set G)) : x ∈ tube H V := by
  obtain ⟨a, ha, u, hu, rfl⟩ := Set.mem_mul.mp hx
  exact ⟨a, ha, 1, h1, by simpa using hu⟩

/-- Outside `C`, one-sided control suffices if the subgroup escapes `C ∪ C⁻¹ C`. -/
private lemma subset_tube_of_escape {C V : Set G} {H K : Subgroup G} (h1 : 1 ∈ V)
    (hfar : ∀ z ∈ K, z ∉ C → z ∈ V * (H : Set G)) (hK : ¬(K : Set G) ⊆ C ∪ C⁻¹ * C) :
    (K : Set G) ⊆ tube H V := by
  obtain ⟨y, hy, hyC⟩ := not_subset.mp hK
  intro x hx
  by_cases hxC : x ∈ C
  · have hxy : x * y ∉ C := by
      intro h
      exact hyC (.inr (Set.mem_mul.mpr ⟨x⁻¹, inv_mem_inv.mpr hxC, x * y, h,
        inv_mul_cancel_left x y⟩))
    obtain ⟨a, ha, u, hu, hau⟩ := Set.mem_mul.mp (hfar _ (K.mul_mem hx hy) hxy)
    obtain ⟨b, hb, v, hv, hbv⟩ := Set.mem_mul.mp (hfar y hy fun h ↦ hyC (.inl h))
    refine ⟨a, ha, b, hb, ?_⟩
    have he : a⁻¹ * (x * b) * v = u := by
      rw [mul_assoc, mul_assoc, hbv, ← hau, inv_mul_cancel_left]
    rw [← mul_inv_cancel_right (a⁻¹ * (x * b)) v, he]
    exact H.mul_mem hu (H.inv_mem hv)
  · exact mem_tube h1 (hfar x hx hxC)

variable [TopologicalSpace G] [IsTopologicalGroup G]

local notation "ClosedSubs" => {H : Subgroup G // IsClosed (H : Set G)}

private lemma subset_of_tendsto {H L : ClosedSubs} {K : ℕ → ClosedSubs}
    (ht : Tendsto K atTop (𝓝 L)) (hK : ∀ U ∈ 𝓝 (1 : G),
      ∀ᶠ n in atTop, ((K n).1 : Set G) ⊆ tube H.1 U) : L.1 ≤ H.1 := by
  intro x hx
  by_contra h
  let f : G × G × G → G := fun p ↦ p.1⁻¹ * (p.2.1 * p.2.2)
  have hf : Continuous f := continuous_fst.inv.mul
    ((continuous_fst.comp continuous_snd).mul (continuous_snd.comp continuous_snd))
  have ho := H.2.isOpen_compl.preimage hf
  have hm : (1, x, 1) ∈ f ⁻¹' (H.1 : Set G)ᶜ := by simpa [f] using h
  obtain ⟨A, hA, P, hP, hAP⟩ := mem_nhds_prod_iff.mp (ho.mem_nhds hm)
  obtain ⟨W, hW, B, hB, hWB⟩ := mem_nhds_prod_iff.mp hP
  obtain ⟨O, hOW, hO, hxO⟩ := mem_nhds_iff.mp hW
  have hhit : IsOpen {S : ClosedSubs | ((S.1 : Set G) ∩ O).Nonempty} :=
    isOpen_generateFrom_of_mem (.inr ⟨O, hO, rfl⟩)
  obtain ⟨n, hn, z, hz, hzO⟩ := ((hK _ (inter_mem hA hB)).and
    (ht.eventually (hhit.mem_nhds ⟨x, hx, hxO⟩))).exists
  obtain ⟨a, ha, b, hb, hab⟩ := hn hz
  exact hAP (a := (a, z, b)) ⟨ha.1, hWB ⟨hOW hzO, hb.2⟩⟩ hab

variable [T2Space G] [SecondCountableTopology G]

private lemma exists_tube_of_isCompact {H : ClosedSubs} {B : Set ClosedSubs}
    (hB : IsSeqClosed B) (hsep : ∀ K ∈ B, ¬K.1 ≤ H.1) {C : Set G} (hC : IsCompact C)
    {U : ℕ → Set G} (hU : (𝓝 1).HasAntitoneBasis U) (i : ℕ) :
    ∃ j ≥ i, ∀ K ∈ B, (K.1 : Set G) ⊆ tube H.1 (U j) → ¬(K.1 : Set G) ⊆ C := by
  by_contra! h
  choose K hKB hKt hKC using fun n ↦ h (i + n) (Nat.le_add_right i n)
  obtain ⟨L, -, φ, hφ, ht⟩ := isSeqCompact_subgroups_subset hC (x := K) hKC
  apply hsep L (hB (fun n ↦ hKB (φ n)) ht)
  apply subset_of_tendsto ht
  intro V hV
  obtain ⟨m, hm⟩ := hU.mem_iff.mp hV
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop m)] with n hn
  have hs := (hU.antitone (hn.trans (Nat.le_add_left (φ n) i))).trans hm
  intro x hx
  obtain ⟨a, ha, b, hb, hab⟩ := hKt (φ n) hx
  exact ⟨a, hs ha, b, hs hb, hab⟩

/-- Let `H` be a closed subgroup of a second-countable locally compact Hausdorff group.
If a family of closed subgroups is sequentially closed in the Vietoris topology and contains
no subgroup of `H`, some open set containing `H` contains no member of the family. -/
public theorem exists_open_superset_avoiding [LocallyCompactSpace G] {H : ClosedSubs}
    {B : Set ClosedSubs} (hB : IsSeqClosed B) (hsep : ∀ K ∈ B, ¬K.1 ≤ H.1) :
    ∃ O : Set G, IsOpen O ∧ (H.1 : Set G) ⊆ O ∧ ∀ K ∈ B, ¬(K.1 : Set G) ⊆ O := by
  obtain ⟨U, ho, hU⟩ := (nhds_basis_opens (1 : G)).exists_antitone_subbasis
  let C := CompactExhaustion.choice G
  choose j hj havoid using fun n ↦ exists_tube_of_isCompact hB hsep
    ((C.isCompact n).union ((C.isCompact n).inv.mul (C.isCompact n))) hU n
  let V := fun n ↦ U (j n)
  let O := ⋃ m : ℕ, interior (C m) ∩ ⋂ i ∈ Finset.range (m + 1), V i * (H.1 : Set G)
  refine ⟨O, isOpen_iUnion fun m ↦ isOpen_interior.inter
    (isOpen_biInter_finset fun i _ ↦ (ho (j i)).2.mul_right), ?_, ?_⟩
  · intro x hx
    obtain ⟨m, hm⟩ := C.exists_mem_nhds x
    exact mem_iUnion.mpr ⟨m, mem_interior_iff_mem_nhds.mpr hm,
      mem_iInter₂.mpr fun i _ ↦ Set.subset_mul_right _ (ho (j i)).1 hx⟩
  intro K hKB hKO
  have hKt (n : ℕ) : (K.1 : Set G) ⊆ tube H.1 (V n) := by
    induction n with
    | zero =>
      intro x hx
      obtain ⟨m, -, hm⟩ := mem_iUnion.mp (hKO hx)
      exact mem_tube (ho (j 0)).1 (mem_iInter₂.mp hm 0 (Finset.mem_range.mpr (Nat.succ_pos _)))
    | succ n ih =>
      apply subset_tube_of_escape (ho (j (n + 1))).1 _ (havoid n K hKB ih)
      intro x hx hxC
      obtain ⟨m, hxm, hm⟩ := mem_iUnion.mp (hKO hx)
      have hnm : n < m := lt_of_not_ge fun h ↦ hxC (C.subset h (interior_subset hxm))
      exact mem_iInter₂.mp hm (n + 1) (Finset.mem_range.mpr (Nat.succ_lt_succ hnm))
  apply hsep K hKB
  apply subset_of_tendsto (K := fun _ ↦ K) tendsto_const_nhds
  intro W hW
  obtain ⟨n, hn⟩ := hU.mem_iff.mp hW
  have hs := (hU.antitone (hj n)).trans hn
  refine Eventually.of_forall fun _ x hx ↦ ?_
  obtain ⟨a, ha, b, hb, hab⟩ := hKt n hx
  exact ⟨a, hs ha, b, hs hb, hab⟩

end ClosedSubgroupSpace
