/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.SelfAdjointProjections
public import MathlibExt.RepresentationTheory.InvariantSesqForm
public import Mathlib.RepresentationTheory.Stabilizer
public import Mathlib.LinearAlgebra.DFinsupp

/-!
# Fixed vectors of commuting subgroups

Let `ρ` be a representation of a finite group `G` on a complex vector space `V`, of any
dimension. Let `H i`, `K i` be subgroups of subgroups `L i` (for `i` in a finite set `s`)
such that elements of `L i` and `L j` commute when `i ≠ j`. Write `H` for the join of the
`H i`. A vector that is fixed by `H` and is a sum of vectors fixed by the `K i` is a sum of
vectors fixed by the subgroups `H ⊔ K i` (`invariants_iSup_inf_iSup_invariants_le`):

`V^H ⊓ ⨆ i ∈ s, V^(K i) ≤ ⨆ i ∈ s, V^(H ⊔ K i)`.

For an irreducible representation of a product group with product subgroups this is
Corato Zanarella, *Atkin-Lehner Theory*, Theorem 4.6, which Carlton's proof of the
Atkin-Lehner lemma uses (arXiv:math/9903131, Theorem 1).

The proof here is by self-adjoint projections, not tensor products. The vector and its
summands lie in the span of their `G`-orbits, a finite-dimensional `G`-stable subspace, so
we may assume that `V` is finite-dimensional. There an anisotropic `G`-invariant
sesquilinear form exists (`exists_invariant_sesqForm`). The averages `p i` over `H i` and
`q i` over `K i` are self-adjoint idempotents for it, with ranges the invariants. The
averages for different indices commute, because their subgroups do. The projection lemma
`iInf_range_inf_iSup_range_le_of_anisotropic_of_isIdempotentElem_of_isAdjointPair_of_commute`
(in `LinearMap`) then gives the inclusion, since the vectors fixed by all `H i` are those fixed
by `H`.
-/

@[expose] public section

namespace Representation

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

-- A vector is invariant under a subgroup iff the subgroup fixes it.
private theorem mem_invariants_comp_subtype_iff (ρ : Representation ℂ G V) (S : Subgroup G)
    (v : V) : v ∈ invariants (ρ.comp S.subtype) ↔ S ≤ ρ.stabilizer v :=
  ⟨fun hv g hg => mem_stabilizer.2 (hv ⟨g, hg⟩), fun hv g => mem_stabilizer.1 (hv g.2)⟩

-- The invariants of a join of subgroups are the common invariants.
private theorem invariants_comp_biSup_subtype (ρ : Representation ℂ G V) {ι : Type*}
    (s : Finset ι) (H : ι → Subgroup G) :
    invariants (ρ.comp (⨆ i ∈ s, H i).subtype) =
      ⨅ i ∈ s, invariants (ρ.comp (H i).subtype) := by
  ext v
  simp only [Submodule.mem_iInf, mem_invariants_comp_subtype_iff]
  exact iSup₂_le_iff

private theorem invariants_comp_sup_subtype (ρ : Representation ℂ G V) (S T : Subgroup G) :
    invariants (ρ.comp (S ⊔ T).subtype) =
      invariants (ρ.comp S.subtype) ⊓ invariants (ρ.comp T.subtype) := by
  ext v
  simp only [Submodule.mem_inf, mem_invariants_comp_subtype_iff]
  exact sup_le_iff

-- The average over a finite group, as an operator.
private theorem averageMap_eq_smul_sum {H : Type*} [Group H] [Fintype H]
    [Invertible (Fintype.card H : ℂ)] (σ : Representation ℂ H V) :
    σ.averageMap = ⅟(Fintype.card H : ℂ) • ∑ g, σ g := by
  ext v
  simp [averageMap, GroupAlgebra.average, map_sum]

private theorem range_averageMap {H : Type*} [Group H] [Fintype H]
    [Invertible (Fintype.card H : ℂ)] (σ : Representation ℂ H V) :
    LinearMap.range σ.averageMap = σ.invariants := by
  ext v
  exact ⟨fun ⟨w, hw⟩ => hw ▸ σ.averageMap_invariant w, fun hv => ⟨v, σ.averageMap_id v hv⟩⟩

-- The averages over two elementwise commuting subgroups commute.
private theorem commute_averageMap_comp_subtype (ρ : Representation ℂ G V) {S T : Subgroup G}
    [Fintype S] [Fintype T] [Invertible (Fintype.card S : ℂ)] [Invertible (Fintype.card T : ℂ)]
    (h : ∀ x ∈ S, ∀ y ∈ T, Commute x y) :
    Commute (averageMap (ρ.comp S.subtype)) (averageMap (ρ.comp T.subtype)) := by
  rw [averageMap_eq_smul_sum, averageMap_eq_smul_sum]
  refine ((Commute.sum_left _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ => ?_).smul_left
    _).smul_right _
  exact (h a a.2 b b.2).map ρ

-- The statement in finite dimension, from the projection lemma for self-adjoint
-- idempotents applied to the averages over the `H i` and the `K i`.
open LinearMap
  (iInf_range_inf_iSup_range_le_of_anisotropic_of_isIdempotentElem_of_isAdjointPair_of_commute) in
private theorem invariants_iSup_inf_iSup_invariants_le_of_finiteDimensional [Finite G]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) {ι : Type*} (s : Finset ι)
    (H K L : ι → Subgroup G) (hHL : ∀ i, H i ≤ L i) (hKL : ∀ i, K i ≤ L i)
    (hL : ∀ i j, i ≠ j → ∀ x ∈ L i, ∀ y ∈ L j, Commute x y) :
    invariants (ρ.comp (⨆ i ∈ s, H i).subtype) ⊓
        (⨆ i ∈ s, invariants (ρ.comp (K i).subtype)) ≤
      ⨆ i ∈ s, invariants (ρ.comp ((⨆ j ∈ s, H j) ⊔ K i).subtype) := by
  classical
  have := Fintype.ofFinite G
  let _ : ∀ S : Subgroup G, Invertible (Fintype.card S : ℂ) := fun S =>
    invertibleOfNonzero (by simp)
  obtain ⟨B, hB, hBinv⟩ := exists_invariant_sesqForm ρ
  have hcomm : ∀ (A C : ι → Subgroup G), (∀ i, A i ≤ L i) → (∀ i, C i ≤ L i) →
      ∀ i j, i ≠ j → Commute (averageMap (ρ.comp (A i).subtype))
        (averageMap (ρ.comp (C j).subtype)) := fun A C hA hC i j hij =>
    commute_averageMap_comp_subtype ρ fun x hx y hy => hL i j hij x (hA i hx) y (hC j hy)
  have hself : ∀ (A : ι → Subgroup G), (∀ i, A i ≤ L i) →
      ∀ i j, Commute (averageMap (ρ.comp (A i).subtype)) (averageMap (ρ.comp (A j).subtype)) :=
    fun A hA i j => by
      by_cases hij : i = j
      · subst hij; exact Commute.refl _
      · exact hcomm A A hA hA i j hij
  have key :=
    iInf_range_inf_iSup_range_le_of_anisotropic_of_isIdempotentElem_of_isAdjointPair_of_commute
    (p := fun i => averageMap (ρ.comp (H i).subtype))
    (q := fun i => averageMap (ρ.comp (K i).subtype)) hB s
    (fun i => (isProj_averageMap _).isIdempotentElem)
    (fun i => (isProj_averageMap _).isIdempotentElem)
    (fun i => isAdjointPair_averageMap_comp_subtype ρ (H i) B hBinv)
    (fun i => isAdjointPair_averageMap_comp_subtype ρ (K i) B hBinv)
    (hself H hHL) (hself K hKL) (hcomm H K hHL hKL)
  simp only [range_averageMap] at key
  rw [invariants_comp_biSup_subtype]
  refine key.trans (iSup₂_mono fun i _ => ?_)
  rw [invariants_comp_sup_subtype, invariants_comp_biSup_subtype, inf_comm]

-- Fixed vectors of commuting subgroups, for any complex representation of a finite group:
-- `V^H ⊓ ⨆ i ∈ s, V^(K i) ≤ ⨆ i ∈ s, V^(H ⊔ K i)` with `H = ⨆ i ∈ s, H i`.
theorem invariants_iSup_inf_iSup_invariants_le [Finite G] (ρ : Representation ℂ G V)
    {ι : Type*} (s : Finset ι) (H K L : ι → Subgroup G) (hHL : ∀ i, H i ≤ L i)
    (hKL : ∀ i, K i ≤ L i) (hL : ∀ i j, i ≠ j → ∀ x ∈ L i, ∀ y ∈ L j, Commute x y) :
    invariants (ρ.comp (⨆ i ∈ s, H i).subtype) ⊓
        (⨆ i ∈ s, invariants (ρ.comp (K i).subtype)) ≤
      ⨆ i ∈ s, invariants (ρ.comp ((⨆ j ∈ s, H j) ⊔ K i).subtype) := by
  classical
  rintro v ⟨hvH, hvK⟩
  obtain ⟨w, hw⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ v).1 hvK
  -- The span of the `G`-orbits of the summands is finite-dimensional and `G`-stable.
  let W := Submodule.span ℂ (Set.range fun x : G × s => ρ x.1 (w x.2 : V))
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hW : ∀ g, W ≤ W.comap (ρ g) := fun g => by
    rw [← Submodule.map_le_iff_le_comap, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨⟨h, i⟩, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨(g * h, i), by simp [map_mul]⟩
  have hwW : ∀ i ∈ s, (w i : V) ∈ W := fun i hi =>
    Submodule.subset_span ⟨(1, ⟨i, hi⟩), by simp⟩
  have hvW : v ∈ W := hw ▸ Submodule.sum_mem _ hwW
  let ρW := ρ.subrepresentation W hW
  let w' : ι → W := fun i => if hi : i ∈ s then ⟨w i, hwW i hi⟩ else 0
  have hsum : ∑ i ∈ s, w' i = ⟨v, hvW⟩ := by
    refine Subtype.ext ?_
    rw [Submodule.coe_sum]
    change ∑ i ∈ s, (w' i : V) = v
    rw [← hw]
    exact Finset.sum_congr rfl fun i hi => by simp [w', hi]
  have hv' : (⟨v, hvW⟩ : W) ∈ invariants (ρW.comp (⨆ i ∈ s, H i).subtype) ⊓
      ⨆ i ∈ s, invariants (ρW.comp (K i).subtype) := by
    refine ⟨fun g => Subtype.ext (hvH g), hsum ▸ Submodule.sum_mem_biSup fun i hi => ?_⟩
    simp only [w', hi, ↓reduceDIte]
    exact fun k => Subtype.ext ((w i).2 k)
  have hcore :=
    invariants_iSup_inf_iSup_invariants_le_of_finiteDimensional ρW s H K L hHL hKL hL hv'
  -- Back from `W` to `V`.
  have hle : (⨆ i ∈ s, invariants (ρW.comp ((⨆ j ∈ s, H j) ⊔ K i).subtype)) ≤
      (⨆ i ∈ s, invariants (ρ.comp ((⨆ j ∈ s, H j) ⊔ K i).subtype)).comap W.subtype :=
    iSup₂_le fun i hi x hx =>
      le_biSup (fun i => invariants (ρ.comp ((⨆ j ∈ s, H j) ⊔ K i).subtype)) hi
        (fun g => congrArg Subtype.val (hx g))
  exact hle hcore

end Representation
