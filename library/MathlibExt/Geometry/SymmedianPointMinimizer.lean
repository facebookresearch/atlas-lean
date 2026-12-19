/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Geometry.Euclidean.SignedDist
import Mathlib.Geometry.Euclidean.Volume.Triangle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Geometry.Euclidean.SymmedianPoint


/-!
# The symmedian point as a strict global minimizer

`MathlibExt.Geometry.SymmedianPointMinimizerWanted.symmedianPointMinimizer_wanted`
proves that a nondegenerate triangle in a two-dimensional real Euclidean affine space has a
unique strict minimizer of the sum of squared distances to its three infinite side lines,
and that this point lies on all three symmedians.

The private lemmas
`MathlibExt.Geometry.SymmedianPointMinimizerWanted.distance_square`,
`MathlibExt.Geometry.SymmedianPointMinimizerWanted.quadratic_minimum`,
`MathlibExt.Geometry.SymmedianPointMinimizerWanted.face_sets`, and
`MathlibExt.Geometry.SymmedianPointMinimizerWanted.global_minimum`
express squared distances using signed barycentric distances and prove strict minimization
by expanding a positive weighted sum of squares. The symmedian properties come from
`EuclideanGeometry.symmedian_point`.

## Main results

* `MathlibExt.Geometry.SymmedianPointMinimizerWanted.symmedianPointMinimizer_wanted`

## References

Sources: Roger A. Johnson, *Modern Geometry* (1929), §349, pp. 216–217,
https://archive.org/details/bwb_P9-AFM-481; Wikipedia, *Lemoine point*,
https://en.wikipedia.org/w/index.php?title=Lemoine_point&oldid=1300801495.
-/

@[expose] public section

namespace MathlibExt.Geometry.SymmedianPointMinimizerWanted

open scoped RealInnerProductSpace

private lemma distance_square {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    (s : Affine.Triangle ℝ P) (w : Fin 3 → ℝ) (hw : ∑ i, w i = 1) (i : Fin 3) :
    Metric.infDist (Finset.univ.affineCombination ℝ s.points w)
      (affineSpan ℝ (s.points '' {i}ᶜ) : Set P) ^ 2 = (w i * s.height i) ^ 2 := by
  have hspan := affineCombination_mem_affineSpan_of_nonempty hw s.points
  have hdist := s.abs_signedInfDist_eq_dist_of_mem_affineSpan_range i hspan
  have hproj := EuclideanGeometry.dist_orthogonalProjection_eq_infDist
    (affineSpan ℝ (Set.range (s.faceOpposite i).points))
    (Finset.univ.affineCombination ℝ s.points w)
  simp only [Affine.Simplex.orthogonalProjectionSpan, s.range_faceOpposite_points] at hdist
  simp only [s.range_faceOpposite_points] at hproj
  rw [← hproj, ← hdist, sq_abs]
  congr 1
  simpa [Affine.Simplex.height, Affine.Simplex.altitudeFoot, dist_eq_norm_vsub] using
    s.signedInfDist_affineCombination i hw

private lemma quadratic_minimum {ι : Type*} [Fintype ι]
    (h u w : ι → ℝ) (hp : ∀ i, 0 < h i)
    (hu : ∑ i, u i = 1) (hw : ∑ i, w i = 1)
    (c : ℝ) (hc : ∀ i, u i * h i ^ 2 = c) (hne : w ≠ u) :
    ∑ i, (u i * h i) ^ 2 < ∑ i, (w i * h i) ^ 2 := by
  classical
  have hsum : ∑ i, (w i - u i) = 0 := by rw [Finset.sum_sub_distrib, hw, hu]; ring
  have hid : ∑ i, (w i * h i) ^ 2 =
      (∑ i, (u i * h i) ^ 2) + ∑ i, ((w i - u i) * h i) ^ 2 := by
    have hexp : ∀ i, (w i * h i) ^ 2 = (u i * h i) ^ 2 +
        ((w i - u i) * h i) ^ 2 + 2 * c * (w i - u i) := by
      intro i
      rw [← hc i]
      ring
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
    ring
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ u i := Function.ne_iff.mp hne
  have hpos : 0 < ∑ i, ((w i - u i) * h i) ^ 2 := by
    apply Finset.sum_pos'
    · intro j _
      exact sq_nonneg _
    · exact ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero
        (mul_ne_zero (sub_ne_zero.mpr hi) (ne_of_gt (hp i)))⟩
  linarith

private lemma face_sets {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    (s : Affine.Triangle ℝ P) (i : Fin 3) :
    s.points '' {i}ᶜ = {s.points (i + 1), s.points (i + 2)} := by
  ext x
  constructor
  · rintro ⟨j, hj, rfl⟩
    fin_cases i <;> fin_cases j <;> simp_all
  · rintro (rfl | rfl)
    · exact ⟨i + 1, by fin_cases i <;> decide, rfl⟩
    · exact ⟨i + 2, by fin_cases i <;> decide, rfl⟩

private lemma global_minimum {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    (hdim : Module.finrank ℝ V = 2) (A B C K : P)
    (hABC : AffineIndependent ℝ ![A, B, C])
    (hK : K = ((dist A C ^ 2 / (dist C B ^ 2 + dist A C ^ 2 + dist B A ^ 2)) •
      (B -ᵥ A) + (dist B A ^ 2 / (dist C B ^ 2 + dist A C ^ 2 + dist B A ^ 2)) •
      (C -ᵥ A)) +ᵥ A) :
    let f : P → ℝ := fun X ↦
      Metric.infDist X (affineSpan ℝ ({B, C} : Set P) : Set P) ^ 2 +
      Metric.infDist X (affineSpan ℝ ({C, A} : Set P) : Set P) ^ 2 +
      Metric.infDist X (affineSpan ℝ ({A, B} : Set P) : Set P) ^ 2
    ∀ X, X ≠ K → f K < f X := by
  classical
  let : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos (by omega)
  let s : Affine.Triangle ℝ P := ⟨![A, B, C], hABC⟩
  let a := dist C B
  let b := dist A C
  let c := dist B A
  let S := a ^ 2 + b ^ 2 + c ^ 2
  let u : Fin 3 → ℝ := ![a ^ 2 / S, b ^ 2 / S, c ^ 2 / S]
  have ha : 0 < a := by
    simpa [a] using
      dist_pos.mpr (hABC.injective.ne (by decide : (2 : Fin 3) ≠ 1))
  have hS : S ≠ 0 := ne_of_gt (by dsimp [S]; positivity)
  have hu : ∑ i, u i = 1 := by
    simp only [Fin.sum_univ_three]
    change a ^ 2 / S + b ^ 2 / S + c ^ 2 / S = 1
    field_simp
    rfl
  have hcomb : Finset.univ.affineCombination ℝ s.points u = K := by
    rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one
      Finset.univ u s.points hu A,
      Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
    simpa [s, u, a, b, c, S] using hK.symm
  have harea : ∀ i, s.height i *
      (![a, b, c] : Fin 3 → ℝ) i = 2 * s.volume := by
    intro i
    have h0 := s.volume_eq_height_mul (by decide : (0 : Fin 3) ≠ 1)
      (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)
    have h1 := s.volume_eq_height_mul (by decide : (1 : Fin 3) ≠ 2)
      (by decide : (1 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 0)
    have h2 := s.volume_eq_height_mul (by decide : (2 : Fin 3) ≠ 0)
      (by decide : (2 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 1)
    change s.volume = 2⁻¹ * s.height 0 * dist B C at h0
    change s.volume = 2⁻¹ * s.height 1 * dist C A at h1
    change s.volume = 2⁻¹ * s.height 2 * dist A B at h2
    rw [dist_comm B C] at h0
    rw [dist_comm C A] at h1
    rw [dist_comm A B] at h2
    fin_cases i <;> dsimp [a, b, c] <;> linarith
  have hc : ∀ i, u i * s.height i ^ 2 = (2 * s.volume) ^ 2 / S := by
    intro i
    have hi := harea i
    have hui : u i = (![a, b, c] : Fin 3 → ℝ) i ^ 2 / S := by
      fin_cases i <;> rfl
    rw [hui, div_mul_eq_mul_div, mul_comm (_ ^ 2), ← mul_pow, hi]
  have hf : ∀ w : Fin 3 → ℝ, (∑ i, w i = 1) →
      (Metric.infDist (Finset.univ.affineCombination ℝ s.points w)
          (affineSpan ℝ ({B, C} : Set P) : Set P) ^ 2 +
        Metric.infDist (Finset.univ.affineCombination ℝ s.points w)
          (affineSpan ℝ ({C, A} : Set P) : Set P) ^ 2 +
        Metric.infDist (Finset.univ.affineCombination ℝ s.points w)
          (affineSpan ℝ ({A, B} : Set P) : Set P) ^ 2) =
        ∑ i, (w i * s.height i) ^ 2 := by
    intro w hw
    have h0 := distance_square s w hw 0
    have h1 := distance_square s w hw 1
    have h2 := distance_square s w hw 2
    rw [face_sets] at h0 h1 h2
    change Metric.infDist _ (affineSpan ℝ ({B, C} : Set P) : Set P) ^ 2 = _ at h0
    change Metric.infDist _ (affineSpan ℝ ({C, A} : Set P) : Set P) ^ 2 = _ at h1
    change Metric.infDist _ (affineSpan ℝ ({A, B} : Set P) : Set P) ^ 2 = _ at h2
    rw [h0, h1, h2, Fin.sum_univ_three]
  dsimp only
  intro X hX
  have hspan : X ∈ affineSpan ℝ (Set.range s.points) := by
    rw [s.affineSpan_eq_top hdim]
    trivial
  obtain ⟨w, hw, hwX⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hspan
  have hne : w ≠ u := by
    intro heq
    apply hX
    rw [hwX, heq, hcomb]
  rw [← hcomb, hwX, hf u hu, hf w hw]
  exact quadratic_minimum s.height u w s.height_pos hu hw _ hc hne

/-- **The symmedian point minimizes the sum of squared distances to the side lines.** In a
two-dimensional real Euclidean affine space, let `A, B, C` be affinely independent, so `ABC`
is a nondegenerate triangle. For a point `X`, let `f X` be the sum of the squared distances
from `X` to the three side lines `BC`, `CA`, `AB`, where distance is `Metric.infDist` to the
affine span of the two vertices. Then `f` has exactly one minimizer `K` over the whole plane:
`f K < f X` for every `X ≠ K`. Moreover `K` lies on each of the three symmedians: at a vertex
`X` with other vertices `Y, Z`, the displacement `K -ᵥ X` is a real multiple of the reflection
of `(Y -ᵥ X) + (Z -ᵥ X)` (twice the median displacement) in the line spanned by the sum of the
two unit side directions at `X`. The minimizer is the symmedian point.

Sources: Roger A. Johnson, *Modern Geometry* (1929), §349, pp. 216–217,
https://archive.org/details/bwb_P9-AFM-481; Wikipedia, *Lemoine point*,
https://en.wikipedia.org/w/index.php?title=Lemoine_point&oldid=1300801495. -/
public theorem symmedianPointMinimizer_wanted
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P]
    (hdim : Module.finrank ℝ V = 2) (A B C : P)
    (hABC : AffineIndependent ℝ ![A, B, C]) :
    let f : P → ℝ := fun X ↦
      (Metric.infDist X (affineSpan ℝ ({B, C} : Set P) : Set P)) ^ 2 +
      (Metric.infDist X (affineSpan ℝ ({C, A} : Set P) : Set P)) ^ 2 +
      (Metric.infDist X (affineSpan ℝ ({A, B} : Set P) : Set P)) ^ 2
    let onSymmedian : P → P → P → P → Prop := fun K X Y Z ↦
      ∃ t : ℝ, K -ᵥ X = t • (Submodule.reflection
        (ℝ ∙ (NormedSpace.normalize (Y -ᵥ X) + NormedSpace.normalize (Z -ᵥ X))))
        ((Y -ᵥ X) + (Z -ᵥ X))
    ∃ K : P, (∀ X, X ≠ K → f K < f X) ∧
      onSymmedian K A B C ∧ onSymmedian K B C A ∧ onSymmedian K C A B
    := by
  obtain ⟨K, hK, _, _, _, hA, hB, hC⟩ :=
    EuclideanGeometry.symmedian_point hdim A B C hABC
  exact ⟨K, global_minimum hdim A B C K hABC hK, hA, hB, hC⟩

end MathlibExt.Geometry.SymmedianPointMinimizerWanted
