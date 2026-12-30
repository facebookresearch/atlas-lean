/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.SimplicialComplex.FacetChart
public import MathlibExt.AlgebraicTopology.SingularHomology.SphereLocal

/-!
# Euler characteristic of a finite geometric simplicial complex

Let `K` be a geometric simplicial complex with finitely many faces in a Hausdorff topological
vector space over `ℝ`. With coefficients in `ℤ/2`:

* `Geometry.SimplicialComplex.zmodTwo_singularEulerChar_space`: **Euler–Poincaré formula.**
  `K.space` has finite singular homology and
  $\chi(K) = \sum_t (-1)^{\#t - 1} = -\sum_t (-1)^{\#t}$, the sums running over the faces of `K`.
* `Geometry.SimplicialComplex.zmodTwo_relativeSingularEulerChar_compl_centroid`: for a face `s`
  with barycenter `p`, $\chi(K, K \setminus \{p\}) = -\sum_{t \supseteq s} (-1)^{\#t}$.

The Euler–Poincaré formula is proved by induction on the number of faces. Removing the
barycenter `p` of a facet `σ` leaves a space homotopy equivalent to the subcomplex of the other
faces (`Geometry.SimplicialComplex.awayFromHomotopyEquiv`), and the open simplex of `σ` is a
Euclidean chart of dimension `#σ - 1` at `p`
(`Geometry.SimplicialComplex.exists_isOpen_homeomorph_of_mem_facets`), so that
$\chi(K, K \setminus \{p\}) = (-1)^{\#\sigma - 1}$; additivity of the Euler characteristic along
the pair `(K, K \ {p})` gives the step.
-/

@[expose] public section

open Finset Set AlgebraicTopology

namespace Geometry.SimplicialComplex

section Facets

variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  {K : SimplicialComplex 𝕜 E} {s : Finset E}

/-- In a geometric simplicial complex with finitely many faces, every face is contained in a
facet. -/
theorem exists_mem_facets_superset (hK : K.faces.Finite) (hs : s ∈ K.faces) :
    ∃ σ ∈ K.facets, s ⊆ σ := by
  obtain ⟨σ, hσ⟩ := (hK.subset (show {t | t ∈ K.faces ∧ s ⊆ t} ⊆ K.faces from
    fun _ ht => ht.1)).exists_maximal ⟨s, hs, subset_rfl⟩
  refine ⟨σ, mem_facets.2 ⟨hσ.1.1, fun t ht hσt => ?_⟩, hσ.1.2⟩
  exact hσt.antisymm (hσ.2 ⟨ht, hσ.1.2.trans hσt⟩ hσt)

end Facets

variable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] [T2Space E] {K : SimplicialComplex ℝ E} {s : Finset E}

/-- For `p ∈ S`, the complement of the point `⟨p, hp⟩` in the subspace `S` is homeomorphic to
`S \ {p}`. -/
private def complSingletonHomeomorph {S : Set E} {p : E} (hp : p ∈ S) :
    ↥(({⟨p, hp⟩} : Set S)ᶜ) ≃ₜ ↥(S \ {p}) where
  toFun x := ⟨x.1.1, x.1.2, fun h => x.2 (Subtype.ext h)⟩
  invFun x := ⟨⟨x.1, x.2.1⟩, fun h => x.2.2 (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- For an abelian group `G`, a face `s` of a complex `K` with finitely many faces, and the
barycenter `p` of `s`, the complement of `p` in `K.space` has finite singular homology with
coefficients in `G` exactly when the underlying space of `K.awayFrom s` does, and the two have
the same Euler characteristic. -/
theorem singularEulerChar_compl_centroid (G : AddCommGrpCat.{0}) (hK : K.faces.Finite)
    (hs : s ∈ K.faces) :
    (HasFiniteSingularHomology G
        (TopCat.of ↥(({⟨s.centroid ℝ id, centroid_mem_space hs⟩} : Set K.space)ᶜ)) ↔
      HasFiniteSingularHomology G (TopCat.of (K.awayFrom s).space)) ∧
    singularEulerChar G
        (TopCat.of ↥(({⟨s.centroid ℝ id, centroid_mem_space hs⟩} : Set K.space)ᶜ)) =
      singularEulerChar G (TopCat.of (K.awayFrom s).space) := by
  have h := complSingletonHomeomorph (centroid_mem_space hs)
  have e := awayFromHomotopyEquiv hK hs
  exact ⟨(hasFiniteSingularHomology_iff_of_homeomorph _ h).trans
      (hasFiniteSingularHomology_iff_of_homotopyEquiv _ e),
    (singularEulerChar_eq_of_homeomorph _ h).trans (singularEulerChar_eq_of_homotopyEquiv _ e)⟩

/-- **Euler–Poincaré formula for finite simplicial complexes, mod two.** Let `K` be a
geometric simplicial complex with finitely many faces in a Hausdorff topological vector space
over `ℝ`. Then `K.space` has finite singular homology with coefficients in `ℤ/2`, and its Euler
characteristic is $\chi(K) = \sum_{t} (-1)^{\#t - 1} = -\sum_t (-1)^{\#t}$, the sums running
over the faces $t$ of `K`. -/
theorem zmodTwo_singularEulerChar_space (hK : K.faces.Finite) :
    HasFiniteSingularHomology (AddCommGrpCat.of (ZMod 2)) (TopCat.of K.space) ∧
      singularEulerChar (AddCommGrpCat.of (ZMod 2)) (TopCat.of K.space) =
        -∑ t ∈ hK.toFinset, (-1 : ℤ) ^ t.card := by
  classical
  suffices h : ∀ (n : ℕ) (K : SimplicialComplex ℝ E) (hK : K.faces.Finite),
      hK.toFinset.card = n →
      HasFiniteSingularHomology (AddCommGrpCat.of (ZMod 2)) (TopCat.of K.space) ∧
        singularEulerChar (AddCommGrpCat.of (ZMod 2)) (TopCat.of K.space) =
          -∑ t ∈ hK.toFinset, (-1 : ℤ) ^ t.card from h _ K hK rfl
  intro n
  induction n with
  | zero =>
    intro K hK hn
    have h0 := Finset.card_eq_zero.1 hn
    have : IsEmpty (TopCat.of K.space) := ⟨fun x => by
      obtain ⟨t, ht, -⟩ := mem_space_iff.1 x.2
      have : t ∈ hK.toFinset := hK.mem_toFinset.2 ht
      rw [h0] at this
      exact Finset.notMem_empty t this⟩
    obtain ⟨h1, h2⟩ := hasFiniteSingularHomology_of_isEmpty (AddCommGrpCat.of (ZMod 2))
      (TopCat.of K.space)
    exact ⟨h1, by rw [h2, h0, Finset.sum_empty, neg_zero]⟩
  | succ n ih =>
    intro K hK hn
    obtain ⟨s, hs⟩ := Finset.card_pos.1 (by omega : 0 < hK.toFinset.card)
    obtain ⟨σ, hσ, -⟩ := exists_mem_facets_superset hK (hK.mem_toFinset.1 hs)
    have hσf := facets_subset hσ
    have hK' : (K.awayFrom σ).faces.Finite := hK.subset fun t ht => ht.1
    have herase : hK'.toFinset = hK.toFinset.erase σ := by
      ext t
      simp [faces_awayFrom_of_mem_facets hσ, and_comm]
    have hmem : σ ∈ hK.toFinset := hK.mem_toFinset.2 hσf
    obtain ⟨hfin', hχ'⟩ := ih (K.awayFrom σ) hK'
      (by rw [herase, Finset.card_erase_of_mem hmem, hn, Nat.add_sub_cancel])
    obtain ⟨hiff, hχA⟩ := singularEulerChar_compl_centroid (AddCommGrpCat.of (ZMod 2)) hK hσf
    have hc : HasEuclideanChartAt (σ.card - 1)
        (⟨σ.centroid ℝ id, centroid_mem_space hσf⟩ : K.space) := by
      obtain ⟨U, V, hU, hV, hxU, he⟩ := exists_isOpen_homeomorph_of_mem_facets hK hσ
      exact ⟨U, V, hU, hxU, hV, he⟩
    obtain ⟨hlocf, hloc⟩ := zmodTwo_localEulerChar_of_hasEuclideanChartAt
      (X := TopCat.of K.space) hc isClosed_singleton
    obtain ⟨hfin, hχ⟩ := singularEulerChar_eq_add_of_subset (AddCommGrpCat.of (ZMod 2))
      (X := TopCat.of K.space) _ (hiff.2 hfin') hlocf
    refine ⟨hfin, ?_⟩
    have hpow : (-1 : ℤ) ^ (σ.card - 1) = -(-1) ^ σ.card := by
      obtain ⟨k, hk⟩ : ∃ k, σ.card = k + 1 :=
        ⟨σ.card - 1, (Nat.sub_add_cancel (Finset.card_pos.2 (K.nonempty_of_mem_faces hσf))).symm⟩
      rw [hk, Nat.add_sub_cancel, pow_succ]
      ring
    rw [hχ, hχA, hχ', hloc, hpow, herase, ← Finset.sum_erase_add _ _ hmem]
    ring

/-- **Local Euler characteristic at a barycenter, mod two.** Let `K` be a geometric simplicial
complex with finitely many faces in a Hausdorff topological vector space over `ℝ`, let `s` be a
face of `K` and `p` its barycenter. Then the pair `(K.space, K.space \ {p})` has finite relative
singular homology with coefficients in `ℤ/2` and
$\chi(K, K \setminus \{p\}) = -\sum_{t \supseteq s} (-1)^{\#t}$, the sum running over the faces
$t$ of `K` containing `s`. -/
theorem zmodTwo_relativeSingularEulerChar_compl_centroid [DecidableEq E] (hK : K.faces.Finite)
    (hs : s ∈ K.faces) :
    HasFiniteRelativeSingularHomology (AddCommGrpCat.of (ZMod 2))
        (TopPair.ofSubset (({⟨s.centroid ℝ id, centroid_mem_space hs⟩} : Set K.space)ᶜ :
          Set (TopCat.of K.space))) ∧
      relativeSingularEulerChar (AddCommGrpCat.of (ZMod 2))
        (TopPair.ofSubset (({⟨s.centroid ℝ id, centroid_mem_space hs⟩} : Set K.space)ᶜ :
          Set (TopCat.of K.space))) =
        -∑ t ∈ hK.toFinset with s ⊆ t, (-1 : ℤ) ^ t.card := by
  have hK' : (K.awayFrom s).faces.Finite := hK.subset fun t ht => ht.1
  have hfilter : hK'.toFinset = hK.toFinset.filter fun t => ¬s ⊆ t := by
    ext t
    simp [mem_faces_awayFrom]
  obtain ⟨hfin', hχ'⟩ := zmodTwo_singularEulerChar_space hK'
  obtain ⟨hfin, hχ⟩ := zmodTwo_singularEulerChar_space hK
  obtain ⟨hiff, hχA⟩ := singularEulerChar_compl_centroid (AddCommGrpCat.of (ZMod 2)) hK hs
  obtain ⟨hrel, hadd⟩ := hasFiniteRelativeSingularHomology_of_subset_and_eq_add
    (AddCommGrpCat.of (ZMod 2))
    (X := TopCat.of K.space) _ hfin (hiff.2 hfin')
  refine ⟨hrel, ?_⟩
  rw [hχ, hχA, hχ', hfilter, ← Finset.sum_filter_add_sum_filter_not hK.toFinset (s ⊆ ·)] at hadd
  linarith

end Geometry.SimplicialComplex
