/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.Geometry.Euclidean.Incenter.Touchpoint
public import Mathlib.Geometry.Euclidean.Sphere.Basic

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import MathlibExt.Geometry.ExcircleTangentLengths
import MathlibExt.Geometry.Euclidean.IncircleTangentLengths

/-!
# The diameter of the incircle through a touch point

In a nondegenerate triangle $ABC$ in a two-dimensional real Euclidean affine space, let the
incircle touch $BC$ at $D$ and let $E$ be the point of the incircle diametrically opposite $D$. The
line $AE$ meets the line $BC$ in a single point, the point $F$ where the excircle opposite $A$
touches $BC$, and $|BD| = |CF|$.

## Main results

* `Affine.Triangle.incircle_diameter_through_touchpoint`: the statement above, together with
  $E \ne A$.

## Implementation notes

Method: the homothety at $A$ that maps the incenter to the excenter opposite $A$.
-/

public section

namespace Affine.Triangle

open EuclideanGeometry

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- **The diameter of the incircle through a touch point.** Let $A$, $B$, $C$ be affinely
independent points of a two-dimensional real Euclidean affine space, so that $ABC$ is a
nondegenerate triangle, and write $|XY|$ for the distance between points $X$ and $Y$. Let the
incircle touch $BC$ at $D$, and let $E$ be the point of the incircle diametrically opposite $D$.
Then $E \ne A$, the line $AE$ meets the line $BC$ in a single point $F$, the point where the
excircle opposite $A$ touches $BC$, and $|BD| = |CF|$.

Source: [Y. Zhao, *Lemmas in Euclidean Geometry* (Lemma 2, diameter of the
incircle)][zhao2007lemmas] (not read; unverified). -/
theorem incircle_diameter_through_touchpoint [Fact (Module.finrank ℝ V = 2)] (t : Triangle ℝ P)
    {E : P} (hE : t.insphere.IsDiameter (t.touchpoint ∅ 0) E) :
    let A := t.points 0
    let B := t.points 1
    let C := t.points 2
    let D := t.touchpoint ∅ 0
    let F := t.touchpoint {0} 0
    E ≠ A ∧ (line[ℝ, A, E] : Set P) ∩ line[ℝ, B, C] = {F} ∧ dist B D = dist C F := by
  intro A B C D F
  set L := affineSpan ℝ (Set.range (t.faceOpposite 0).points) with hL
  have hLBC : L = line[ℝ, B, C] := by
    rw [hL, Simplex.range_faceOpposite_points]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨j, hj, rfl⟩
      fin_cases j
      · exact absurd rfl hj
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨1, by decide, rfl⟩
      · exact ⟨2, by decide, rfl⟩
  set w := t.excenterWeights ∅ with hw
  have hw1 : ∑ i, w i = 1 := t.excenterExists_empty.sum_excenterWeights_eq_one
  set I := t.incenter with hIdef
  have hI : I = Finset.univ.affineCombination ℝ t.points w := t.incenter_eq_affineCombination
  set π := (t.faceOpposite 0).orthogonalProjectionSpan with hπ
  set A' : P := (π A : P) with hA'
  set h := ‖A -ᵥ A'‖ with hhdef
  have hr : t.inradius = w 0 * h := by
    have h1 := t.signedInfDist_incenter 0
    rw [← hIdef, hI, t.signedInfDist_affineCombination 0 hw1] at h1
    exact h1.symm
  have hw0 : w 0 < 2⁻¹ := t.excenterWeights_empty_lt_inv_two 0
  set k := (1 - 2 * w 0)⁻¹ with hkdef
  have hk : k * (1 - 2 * w 0) = 1 := inv_mul_cancel₀ (by linarith)
  -- The homothety at `A` with ratio `k` maps the incenter to the excenter opposite `A`.
  have hIa : t.excenter {0} = AffineMap.lineMap A I k := by
    have hmem : AffineMap.lineMap A I k ∈ affineSpan ℝ (Set.range t.points) :=
      AffineMap.lineMap_mem k (mem_affineSpan ℝ (Set.mem_range_self 0))
        t.incenter_mem_affineSpan_range
    refine ((t.exists_forall_signedInfDist_eq_iff_excenterExists_and_eq_excenter hmem
      (signs := {0})).1 ⟨k * t.inradius, fun i => ?_⟩).2.symm
    rw [← ContinuousAffineMap.coe_toAffineMap, AffineMap.apply_lineMap,
      ContinuousAffineMap.coe_toAffineMap, AffineMap.lineMap_apply_ring']
    have hsI : t.signedInfDist i I = t.inradius := t.signedInfDist_incenter i
    by_cases hi : i = 0
    · subst hi
      have hsA : t.signedInfDist 0 A = h := t.signedInfDist_apply_self 0
      rw [hsA, hsI, hr]
      simp only [Finset.mem_singleton, ite_true]
      linear_combination (-h) * hk
    · have hsA : t.signedInfDist i A = 0 := t.signedInfDist_apply_of_ne (Ne.symm hi)
      rw [hsA, hsI]
      simp [hi]
  -- The component of a point orthogonal to the line `BC`.
  let ψ : P →ᵃ[ℝ] V := AffineMap.id ℝ P -ᵥ L.subtype.comp π.toAffineMap
  have hψ : ∀ x, ψ x = x -ᵥ (π x : P) := fun x => rfl
  have hψL : ∀ j : Fin 3, j ≠ 0 → ψ (t.points j) = 0 := by
    intro j hj
    rw [hψ, vsub_eq_zero_iff_eq, eq_comm]
    exact orthogonalProjection_eq_self_iff.2 (t.points_mem_affineSpan_faceOpposite.2 hj)
  have hKey : I -ᵥ D = w 0 • (A -ᵥ A') := by
    have h1 : ψ I = ∑ j, w j • ψ (t.points j) := by
      rw [hI, Finset.map_affineCombination _ _ _ hw1,
        Finset.affineCombination_eq_linear_combination _ _ _ hw1]
      rfl
    rw [Fin.sum_univ_three, hψL 1 (by decide), hψL 2 (by decide), smul_zero, smul_zero,
      add_zero, add_zero] at h1
    exact h1
  have hF : F = AffineMap.lineMap A' D k := by
    have : F = (L.subtype.comp π.toAffineMap) (t.excenter {0}) := rfl
    rw [this, hIa, AffineMap.apply_lineMap]
    rfl
  have hEdef : E = (I -ᵥ D) +ᵥ I := by
    have := hE.pointReflection_center_left
    rw [Simplex.insphere_center, Equiv.pointReflection_apply] at this
    exact this.symm
  have hFE : F = AffineMap.lineMap A E k := by
    apply vsub_left_cancel (p := A)
    rw [hF, AffineMap.lineMap_vsub_left, AffineMap.lineMap_apply, vadd_vsub_assoc, hEdef,
      vadd_vsub_assoc, ← vsub_add_vsub_cancel D A A', ← vsub_add_vsub_cancel D I A,
      ← neg_vsub_eq_vsub_rev I D, ← neg_vsub_eq_vsub_rev A A', hKey]
    linear_combination (norm := module) hk • (A -ᵥ A')
  have hAL : A ∉ L := fun hA => (t.points_mem_affineSpan_faceOpposite.1 hA) rfl
  have hFL : F ∈ L := t.touchpoint_mem_affineSpan {0} 0
  have hEA : E ≠ A := by
    intro hEA
    apply hAL
    have : F = A := by rw [hFE, hEA, AffineMap.lineMap_same_apply]
    rw [← this]
    exact hFL
  have hFAE : F ∈ line[ℝ, A, E] := hFE ▸ AffineMap.lineMap_mem_affineSpan_pair k A E
  refine ⟨hEA, ?_, ?_⟩
  · ext X
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hX1, hX2⟩
      by_contra hXF
      apply hAL
      have hcol := collinear_insert_insert_of_mem_affineSpan_pair hX1 hFAE
      have hA : A ∈ line[ℝ, X, F] :=
        hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hXF
      rw [hLBC]
      exact affineSpan_pair_le_of_mem_of_mem hX2 (hLBC ▸ hFL) hA
    · rintro rfl
      exact ⟨hFAE, hLBC ▸ hFL⟩
  · have h1 := t.incircle_tangent_lengths
    have h2 := t.excircle_tangent_lengths 0
    simp only [zero_add] at h1 h2
    exact h1.2.2.2.1.trans h2.2.2.1.symm

end Affine.Triangle
