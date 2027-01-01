/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.WeightedSimplicialFaceLaws
import Mathlib.Tactic.NormNum

/-!
# Tests of weighted simplicial face laws

The two edges of a path share exactly one vertex. Sampling a top edge before choosing a
vertex distinguishes the middle vertex even when the two edges have equal probabilities.
For top cardinality zero, the family `{∅}` has one top face and its rank law is the same
point mass. The void family `∅` has no weighting at any top cardinality.
-/

open MathlibExt.Combinatorics MathlibExt.Combinatorics.RationalSimplicialHomologyShared
open scoped ENNReal

namespace WeightedSimplicialFaceLawsTest

private def path := ({0, 1} : Finset ℕ).powerset ∪ ({1, 2} : Finset ℕ).powerset
private def leftEdge : facesOfCard path 2 := ⟨{0, 1}, by decide⟩
private def rightEdge : facesOfCard path 2 := ⟨{1, 2}, by decide⟩
private def a : facesOfCard path 1 := ⟨{0}, by decide⟩
private def b : facesOfCard path 1 := ⟨{1}, by decide⟩
private def c : facesOfCard path 1 := ⟨{2}, by decide⟩

private theorem topUniv : (Finset.univ : Finset (facesOfCard path 2)) = {leftEdge, rightEdge} :=
  by decide

private theorem pathComplex : IsSimplicialComplex path := by
  intro σ hσ τ hτ
  rcases Finset.mem_union.mp hσ with h | h
  · exact Finset.mem_union_left _ (Finset.mem_powerset.mpr (hτ.trans (Finset.mem_powerset.mp h)))
  · exact Finset.mem_union_right _ (Finset.mem_powerset.mpr (hτ.trans (Finset.mem_powerset.mp h)))

private theorem pathPure (τ : Finset ℕ) (hτ : τ ∈ path) :
    ∃ σ : facesOfCard path 2, τ ⊆ σ.val := by
  rcases Finset.mem_union.mp hτ with h | h
  · exact ⟨leftEdge, Finset.mem_powerset.mp h⟩
  · exact ⟨rightEdge, Finset.mem_powerset.mp h⟩

private noncomputable def w (σ : facesOfCard path 2) : ℝ := if σ = leftEdge then 1 / 4 else 3 / 4

private noncomputable def weighted : PureWeightedComplex path 1 where
  simplicial := pathComplex
  covers := pathPure
  topLaw := PMF.ofFintype (fun σ => ENNReal.ofReal (w σ)) (by
    rw [topUniv, Finset.sum_pair (by decide : leftEdge ≠ rightEdge)]
    rw [← ENNReal.ofReal_add (by norm_num [w]) (by norm_num [w, show rightEdge ≠ leftEdge by decide])]
    norm_num [w, show rightEdge ≠ leftEdge by decide])
  top_pos σ := by
    simp only [PMF.ofFintype_apply, ENNReal.ofReal_pos, w]
    split <;> norm_num

private noncomputable def fair : PureWeightedComplex path 1 :=
  PureWeightedComplex.uniform pathComplex pathPure ⟨leftEdge.val, leftEdge.property⟩

private theorem vertexMasses (X : PureWeightedComplex path 1) :
    ((X.faceLaw (by decide : 1 ≤ 2) a).toReal,
      (X.faceLaw (by decide : 1 ≤ 2) b).toReal, (X.faceLaw (by decide : 1 ≤ 2) c).toReal) =
    ((X.topLaw leftEdge).toReal / 2,
      ((X.topLaw leftEdge).toReal + (X.topLaw rightEdge).toReal) / 2,
      (X.topLaw rightEdge).toReal / 2) := by
  have two (f : facesOfCard path (1 + 1) → ℝ) : ∑ σ, f σ = f leftEdge + f rightEdge := by
    rw [topUniv, Finset.sum_pair (by decide : leftEdge ≠ rightEdge)]
  simp only [X.faceLaw_toReal, Finset.sum_filter, two]
  norm_num [show a.val ⊆ leftEdge.val by decide, show ¬a.val ⊆ rightEdge.val by decide,
    show b.val ⊆ leftEdge.val by decide, show b.val ⊆ rightEdge.val by decide,
    show ¬c.val ⊆ leftEdge.val by decide, show c.val ⊆ rightEdge.val by decide, Nat.choose]

-- A nonuniform top law: the two coface contributions both reach the middle vertex.
example : ((weighted.faceLaw (by decide : 1 ≤ 2) a).toReal,
    (weighted.faceLaw (by decide : 1 ≤ 2) b).toReal, (weighted.faceLaw (by decide : 1 ≤ 2) c).toReal) =
    (1 / 8, 1 / 2, 3 / 8) := by
  rw [vertexMasses]
  norm_num [weighted, w, show rightEdge ≠ leftEdge by decide]

-- Uniform top edges do not make all three singleton outcomes equiprobable.
example : ((fair.faceLaw (by decide : 1 ≤ 2) a).toReal,
    (fair.faceLaw (by decide : 1 ≤ 2) b).toReal, (fair.faceLaw (by decide : 1 ≤ 2) c).toReal) =
    (1 / 4, 1 / 2, 1 / 4) := by
  rw [vertexMasses]
  norm_num [fair, PureWeightedComplex.uniform, PureWeightedComplexOfRank.uniform,
    show Fintype.card ↥(facesOfCard path 2) = 2 by decide]

-- The augmented bottom rank has one outcome; the top rank retains the unequal edge masses.
example : weighted.faceLaw (by decide : 0 ≤ 2) ⟨∅, by decide⟩ = 1 := by
  rw [weighted.faceLaw_zero, PMF.pure_apply]
  exact ite_eq_left (Subtype.ext rfl)

example : (weighted.faceLaw (by decide : 2 ≤ 2) rightEdge).toReal = 3 / 4 := by
  rw [weighted.faceLaw_top]
  norm_num [weighted, w, show rightEdge ≠ leftEdge by decide]

-- In the family whose sole face is empty, that face itself is the top draw.
private def emptyOnly : Finset (Finset ℕ) := {∅}
private def rootFace : facesOfCard emptyOnly 0 := ⟨∅, by decide⟩

private noncomputable def augmented : PureWeightedComplexOfRank emptyOnly 0 :=
  PureWeightedComplexOfRank.uniform (by
    intro σ hσ τ hτ
    have hs : σ = ∅ := Finset.mem_singleton.mp hσ
    exact Finset.mem_singleton.mpr (Finset.subset_empty.mp (hs ▸ hτ))) (by
    intro τ hτ
    exact ⟨rootFace, (Finset.mem_singleton.mp hτ) ▸ Finset.Subset.rfl⟩)
    ⟨∅, rootFace.property⟩

example : augmented.topLaw = PMF.pure rootFace := by
  calc augmented.topLaw = augmented.faceLaw (le_refl 0) := augmented.faceLaw_top.symm
    _ = PMF.pure rootFace := augmented.faceLaw_zero

example : augmented.faceLaw (le_refl 0) = PMF.pure rootFace := augmented.faceLaw_zero

example : augmented.topLaw rootFace = 1 ∧ augmented.faceLaw (le_refl 0) rootFace = 1 := by
  have ht : augmented.topLaw = PMF.pure rootFace := augmented.faceLaw_top.symm.trans
    augmented.faceLaw_zero
  rw [ht, augmented.faceLaw_zero]
  exact ⟨PMF.pure_apply_self _, PMF.pure_apply_self _⟩

-- Downward closure and the covering condition hold vacuously for the void family,
-- but a PMF on any of its (empty) ranks is impossible.
example (r : ℕ) : ¬ Nonempty (PureWeightedComplexOfRank ∅ r) := by
  rintro ⟨X⟩
  obtain ⟨σ, _⟩ := X.topLaw.support_nonempty
  simpa [facesOfCard] using σ.property

-- Conditioning on {3} keeps two of three triangles. Its graph is the path 0–1–2.
private def triangles := ({0, 1, 3} : Finset ℕ).powerset ∪ ({1, 2, 3} : Finset ℕ).powerset ∪
  ({0, 1, 2} : Finset ℕ).powerset

private def apex : facesOfCard triangles 1 := ⟨{3}, by decide⟩
private abbrev L := link triangles apex.val
private def u : facesOfCard L 1 := ⟨{0}, by decide⟩
private def v : facesOfCard L 1 := ⟨{1}, by decide⟩
private def z : facesOfCard L 1 := ⟨{2}, by decide⟩
private def uv : facesOfCard L 2 := ⟨{0, 1}, by decide⟩
private def vz : facesOfCard L 2 := ⟨{1, 2}, by decide⟩

variable (X : PureWeightedComplex triangles 2)

example : (X.link apex (by decide)).complex.topLaw uv =
    X.topLaw ⟨{0, 1, 3}, by decide⟩ /
      (X.topLaw ⟨{0, 1, 3}, by decide⟩ + X.topLaw ⟨{1, 2, 3}, by decide⟩) := by
  let f := fun s => X.topLaw (PureWeightedComplex.linkAmbientFacet apex (by decide : 1 < 2) s)
  change f uv * (∑' s : facesOfCard L 2, f s)⁻¹ = _
  rw [tsum_fintype, show (Finset.univ : Finset (facesOfCard L 2)) = {uv, vz} by decide,
    Finset.sum_pair (by decide : uv ≠ vz), div_eq_mul_inv]
  rfl

example : (X.link apex (by decide)).graph u v = (X.link apex (by decide)).complex.topLaw uv := by
  change (X.link apex (by decide)).complex.faceLaw (le_refl 2) uv = _
  rw [PureWeightedComplexOfRank.faceLaw_top]

example : (X.link apex (by decide)).graph u z = 0 := by rfl

-- At the middle vertex the relative weights of the two edges determine the walk.
example : let Z := X.link apex (by decide)
    Z.walk v u = Z.graph v u / (Z.graph v u + Z.graph v z) := by
  let Z := X.link apex (by decide)
  change Z.graph v u * (∑' t, Z.graph v t)⁻¹ = _
  rw [tsum_fintype, show (Finset.univ : Finset (facesOfCard L 1)) = {u, v, z} by decide,
    Finset.sum_insert (by decide : u ∉ ({v, z} : Finset _)), Finset.sum_pair (by decide : v ≠ z),
    show Z.graph v v = 0 by rfl, zero_add, div_eq_mul_inv]

-- The endpoint has only one neighbour, even for a nonuniform weighting.
example : (X.link apex (by decide)).operator u v = 1 := by
  let Z := X.link apex (by decide)
  have h := (Z.walk u).tsum_coe
  rw [tsum_fintype] at h
  have huu : Z.walk u u = 0 := by
    change Z.graph u u * (∑' t, Z.graph u t)⁻¹ = 0
    rw [show Z.graph u u = 0 by rfl, zero_mul]
  have huz : Z.walk u z = 0 := by
    change Z.graph u z * (∑' t, Z.graph u t)⁻¹ = 0
    rw [show Z.graph u z = 0 by rfl, zero_mul]
  rw [show (Finset.univ : Finset (facesOfCard L 1)) = {u, v, z} by decide,
    Finset.sum_insert (by decide : u ∉ ({v, z} : Finset _)), Finset.sum_pair (by decide : v ≠ z),
    huu, huz, zero_add, add_zero] at h
  change (Z.walk u v).toReal = 1
  rw [h, ENNReal.toReal_one]

example : (weighted.link weighted.emptyFace (by decide)).complex ≍ weighted :=
  weighted.link_empty (by decide)

end WeightedSimplicialFaceLawsTest
