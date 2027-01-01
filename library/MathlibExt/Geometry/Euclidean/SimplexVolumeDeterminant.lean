/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import MathlibExt.MeasureTheory.Measure.CoordinateCrossPolytope
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The determinant formula for the volume of a coordinate simplex

The standard simplex in the nonnegative orthant has volume `1 / n!`. Its coordinate reflections
partition the cross-polytope up to null intersections on coordinate hyperplanes. A linear map
taking the coordinate vectors to the edges out of the first vertex scales this volume by the
absolute determinant, and translation does not change it. This gives the formula even for a
singular edge matrix.

## References

* [I. Pak, *Lectures on Discrete and Polyhedral Geometry* (20 April 2010, §41.6, proof of
  Theorem 34.5, p. 364)][pak2010geometry], for the determinant in homogeneous coordinates.
-/

open MeasureTheory Set Matrix
open scoped ENNReal

namespace MeasureTheory

private def coordinateSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

private def coordinateVertices (n : ℕ) : Fin (n + 1) → (Fin n → ℝ) :=
  Fin.cons 0 fun i => Pi.single i 1

private theorem measurableSet_coordinateSimplex (n : ℕ) : MeasurableSet (coordinateSimplex n) := by
  have h (i : Fin n) : MeasurableSet {x : Fin n → ℝ | 0 ≤ x i} :=
    measurableSet_le measurable_const (measurable_pi_apply i)
  rw [show coordinateSimplex n = (⋂ i, {x : Fin n → ℝ | 0 ≤ x i}) ∩
      {x : Fin n → ℝ | ∑ i, x i ≤ 1} by ext x; simp [coordinateSimplex]]
  exact (MeasurableSet.iInter h).inter (measurableSet_le (by fun_prop) measurable_const)

private theorem coordinateSimplex_eq_convexHull (n : ℕ) :
    coordinateSimplex n = convexHull ℝ (Set.range (coordinateVertices n)) := by
  classical
  apply Subset.antisymm
  · intro x hx
    change (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 at hx
    let w : Fin (n + 1) → ℝ := Fin.cons (1 - ∑ i, x i) x
    have hw : ∑ i, w i = 1 := by simp [w, Fin.sum_univ_succ]
    have hn : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))), 0 ≤ w i := by
      intro i _
      refine Fin.cases ?_ (fun j => ?_) i
      · exact sub_nonneg.mpr hx.2
      · exact hx.1 j
    have ha := affineCombination_mem_convexHull (v := coordinateVertices n) hn hw
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw, Fin.sum_univ_succ] at ha
    have he : w 0 • coordinateVertices n 0 + ∑ i : Fin n, w i.succ •
        coordinateVertices n i.succ = x := by
      ext j
      simp [coordinateVertices, w, Finset.sum_apply, Pi.single_apply]
    rwa [he] at ha
  · apply convexHull_min
    · rintro _ ⟨i, rfl⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [coordinateVertices, coordinateSimplex]
      · exact ⟨fun k => by simp [coordinateVertices, Pi.single_apply]; split <;> norm_num,
          by simp [coordinateVertices, Pi.single_apply]⟩
    · intro x hx y hy a b ha hb hab
      change (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 at hx
      change (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1 at hy
      refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
      change ∑ i, (a * x i + b * y i) ≤ 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hab]
      exact add_le_add (by simpa using mul_le_mul_of_nonneg_left hx.2 ha)
        (by simpa using mul_le_mul_of_nonneg_left hy.2 hb)

private def coordinateSign {n : ℕ} (s : Fin n → Bool) (i : Fin n) : ℝ :=
  if s i then -1 else 1

private def reflectCoordinates {n : ℕ} (s : Fin n → Bool) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  (Matrix.diagonal (coordinateSign s)).toLin'

private theorem reflectCoordinates_apply {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℝ) (i : Fin n) :
    reflectCoordinates s x i = coordinateSign s i * x i := by
  simp [reflectCoordinates, Matrix.toLin'_apply, Matrix.mulVec_diagonal]

private theorem reflectCoordinates_involutive {n : ℕ} (s : Fin n → Bool) :
    Function.Involutive (reflectCoordinates s) := by
  intro x
  ext i
  rw [reflectCoordinates_apply, reflectCoordinates_apply]
  cases h : s i <;> simp [coordinateSign, h]

private theorem measure_reflected_simplex {n : ℕ} (s : Fin n → Bool) :
    volume (reflectCoordinates s '' coordinateSimplex n) = volume (coordinateSimplex n) := by
  have h (i : Fin n) : |coordinateSign s i| = 1 := by
    cases hs : s i <;> norm_num [coordinateSign, hs]
  rw [Measure.addHaar_image_linearMap, reflectCoordinates, LinearMap.det_toLin',
    Matrix.det_diagonal, Finset.abs_prod]
  simp [h]

private theorem volume_reflected_inter_eq_zero {n : ℕ} {s t : Fin n → Bool} (hst : s ≠ t) :
    volume ((reflectCoordinates s '' coordinateSimplex n) ∩
      (reflectCoordinates t '' coordinateSimplex n)) = 0 := by
  have he : ∃ i, s i ≠ t i := by
    by_contra! h
    exact hst (funext h)
  obtain ⟨i, hi⟩ := he
  let F : (Fin n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
  have hProper : F.ker ≠ ⊤ := by
    intro h
    have hmem : (fun _ : Fin n => (1 : ℝ)) ∈ F.ker := h.symm ▸ Submodule.mem_top
    have heq := LinearMap.mem_ker.mp hmem
    norm_num [F] at heq
  apply le_antisymm _ bot_le
  calc
    _ ≤ volume (F.ker : Set (Fin n → ℝ)) := by
      apply measure_mono
      rintro _ ⟨⟨x, hx, rfl⟩, ⟨y, hy, hxy⟩⟩
      change reflectCoordinates s x i = 0
      have hv := congrFun hxy i
      have hx0 : 0 ≤ x i := hx.1 i
      have hy0 : 0 ≤ y i := hy.1 i
      simp only [reflectCoordinates_apply] at hv ⊢
      cases hs : s i <;> cases ht : t i <;> simp [coordinateSign, hs, ht] at hi hv ⊢ <;> linarith
    _ = 0 := Measure.addHaar_submodule volume F.ker hProper

private theorem iUnion_reflected_simplex (n : ℕ) :
    (⋃ s : Fin n → Bool, reflectCoordinates s '' coordinateSimplex n) =
      {x : Fin n → ℝ | ∑ i, |x i| ≤ 1} := by
  classical
  ext x
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨s, a, ha, rfl⟩
    change (∑ i, |reflectCoordinates s a i|) ≤ 1
    have h (i : Fin n) : |reflectCoordinates s a i| = a i := by
      cases hs : s i <;> simp [reflectCoordinates_apply, coordinateSign, hs, abs_of_nonneg (ha.1 i)]
    simpa only [h] using ha.2
  · intro hx
    refine ⟨fun i => decide (x i < 0), fun i => |x i|, ⟨fun i => abs_nonneg _, hx⟩, ?_⟩
    ext i
    by_cases h : x i < 0
    · simp [reflectCoordinates_apply, coordinateSign, h, abs_of_neg h]
    · simp [reflectCoordinates_apply, coordinateSign, h, abs_of_nonneg (le_of_not_gt h)]

private theorem volume_coordinateSimplex {n : ℕ} (hn : 0 < n) :
    volume (coordinateSimplex n) = (n.factorial : ℝ≥0∞)⁻¹ := by
  classical
  have hCross : volume {x : Fin n → ℝ | ∑ i, |x i| ≤ 1} =
      (2 : ℝ≥0∞) ^ n / (n.factorial : ℝ≥0∞) := by
    let S := {x : Fin n → ℝ | ∑ i, |x i| ≤ 1}
    have hS : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
    have hp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).measure_preimage
      hS.nullMeasurableSet
    change volume {x : EuclideanSpace ℝ (Fin n) | ∑ i, |x i| ≤ 1} = volume S at hp
    exact hp.symm.trans (MetaMathlibExt.volume_coordinateCrossPolytope n hn)
  rw [← iUnion_reflected_simplex n, measure_iUnion₀] at hCross
  · simp only [tsum_fintype, measure_reflected_simplex, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat, div_eq_mul_inv] at hCross
    have h0 : (2 : ℝ≥0∞) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
    have ht : (2 : ℝ≥0∞) ^ n ≠ ∞ := ENNReal.pow_ne_top (by simp)
    exact (ENNReal.mul_right_inj h0 ht).mp hCross
  · exact fun s t hst => volume_reflected_inter_eq_zero hst
  · intro s
    have hEq : reflectCoordinates s '' coordinateSimplex n =
        reflectCoordinates s ⁻¹' coordinateSimplex n := by
      have h := reflectCoordinates_involutive s
      ext a
      constructor
      · rintro ⟨x, hx, rfl⟩
        change reflectCoordinates s (reflectCoordinates s x) ∈ coordinateSimplex n
        rwa [h x]
      · intro ha
        exact ⟨reflectCoordinates s a, ha, h a⟩
    rw [hEq]
    exact ((measurableSet_coordinateSimplex n).preimage
      ((reflectCoordinates s).continuous_of_finiteDimensional.measurable)).nullMeasurableSet

/-- The Lebesgue volume of the convex hull of `n + 1` points in positive-dimensional real
coordinate `n`-space is the absolute determinant of the matrix of edge columns out of vertex
zero, divided by `n!`. The formula includes affinely dependent vertices; no invertibility
hypothesis is needed. -/
public theorem volume_convexHull_fin_succ_eq_det {n : ℕ} (hn : 0 < n)
    (p : Fin (n + 1) → (Fin n → ℝ)) :
    volume (convexHull ℝ (Set.range p)) =
      ENNReal.ofReal |(Matrix.of fun i j : Fin n => p j.succ i - p 0 i).det| /
        (n.factorial : ℝ≥0∞) := by
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => p j.succ i - p 0 i
  let f := A.toLin'
  let F : (Fin n → ℝ) →ᵃ[ℝ] (Fin n → ℝ) :=
    AffineMap.const ℝ (Fin n → ℝ) (p 0) +ᵥ f.toAffineMap
  have hF (x : Fin n → ℝ) : F x = p 0 + f x := rfl
  have hpts (i : Fin (n + 1)) : F (coordinateVertices n i) = p i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [hF, coordinateVertices]
    · rw [hF]
      change p 0 + A.toLin' (Pi.single j 1) = p j.succ
      rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]
      ext k
      simp [A]
  have hr : F '' Set.range (coordinateVertices n) = Set.range p := by
    rw [← Set.range_comp, show F ∘ coordinateVertices n = p from funext hpts]
  have hi : F '' coordinateSimplex n =
      (fun x => p 0 + x) '' (f '' coordinateSimplex n) := by
    rw [Set.image_image, show (fun x => p 0 + f x) = F from funext fun x => (hF x).symm]
  have ht (s : Set (Fin n → ℝ)) : volume ((fun x => p 0 + x) '' s) = volume s := by
    have he : (fun x => p 0 + x) '' s = (fun x => -p 0 + x) ⁻¹' s := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa [← add_assoc] using hy
      · intro hx
        exact ⟨-p 0 + x, hx, by simp [← add_assoc]⟩
    rw [he, measure_preimage_add]
  rw [← hr, ← F.image_convexHull, ← coordinateSimplex_eq_convexHull, hi, ht,
    Measure.addHaar_image_linearMap, volume_coordinateSimplex hn]
  change ENNReal.ofReal |LinearMap.det A.toLin'| * (n.factorial : ℝ≥0∞)⁻¹ = _
  rw [LinearMap.det_toLin', div_eq_mul_inv]

/-- The convex hull of `n + 1` points in positive-dimensional real coordinate `n`-space has
zero Lebesgue volume exactly when the points are affinely dependent. -/
public theorem volume_convexHull_fin_succ_eq_zero_iff {n : ℕ} (hn : 0 < n)
    (p : Fin (n + 1) → (Fin n → ℝ)) :
    volume (convexHull ℝ (Set.range p)) = 0 ↔ ¬ AffineIndependent ℝ p := by
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => p j.succ i - p 0 i
  let e : Fin n ≃ {j : Fin (n + 1) // j ≠ 0} :=
    { toFun := fun j => ⟨j.succ, Fin.succ_ne_zero j⟩
      invFun := fun j => j.val.pred j.property
      left_inv := fun j => by simp
      right_inv := fun j => Subtype.ext (Fin.succ_pred j.val j.property) }
  have hInd : AffineIndependent ℝ p ↔ A.det ≠ 0 := calc
    AffineIndependent ℝ p ↔ LinearIndependent ℝ (fun j : {j : Fin (n + 1) // j ≠ 0} =>
        p j.val -ᵥ p 0) := affineIndependent_iff_linearIndependent_vsub ℝ p 0
    _ ↔ LinearIndependent ℝ A.col := (linearIndependent_equiv' e rfl).symm
    _ ↔ A.det ≠ 0 := Matrix.linearIndependent_col_iff_isUnit.trans
      ((Matrix.isUnit_iff_isUnit_det A).trans isUnit_iff_ne_zero)
  rw [volume_convexHull_fin_succ_eq_det hn]
  change ENNReal.ofReal |A.det| / (n.factorial : ℝ≥0∞) = 0 ↔ ¬ AffineIndependent ℝ p
  have hfac : (n.factorial : ℝ≥0∞)⁻¹ ≠ 0 := by simp
  rw [div_eq_mul_inv, mul_eq_zero, or_iff_left hfac, ENNReal.ofReal_eq_zero, hInd]
  exact ⟨fun h => not_not_intro (abs_eq_zero.mp (le_antisymm h (abs_nonneg _))),
    fun h => by simp [not_not.mp h]⟩

/-- **Volume of a simplex as a determinant.** Let $n \ge 1$ and let
$p_0, p_1, \dots, p_n \in \mathbb{R}^n$ be any $n + 1$ points. Then the Lebesgue measure of their
convex hull is
$\operatorname{vol}(\operatorname{conv}\{p_0, \dots, p_n\}) =
\frac{1}{n!} \lvert \det [p_1 - p_0, \dots, p_n - p_0] \rvert$, where the matrix has the column
vectors $p_i - p_0$. Both sides vanish exactly when the points are affinely dependent, so the
formula needs no nondegeneracy hypothesis.

This combines `volume_convexHull_fin_succ_eq_det` and `volume_convexHull_fin_succ_eq_zero_iff`.

Sources:
- [Wikipedia, *Simplex* (revision 1386848390, 21 November 2026,
  section "Volume")][wikipedia2026simplex] gives the edge determinant formula for a simplex
  and the volume $1/n!$ of a simplex along a coordinate path in the unit cube.
- [I. Pak, *Lectures on Discrete and Polyhedral Geometry* (20 April 2010, §41.6, proof of
  Theorem 34.5, p. 364)][pak2010geometry] uses homogeneous vertex coordinates. Here the formula
  uses the absolute determinant. The degenerate case and both vanishing criteria are proved here. -/
public theorem volume_convexHull_fin_succ_eq_det_and_eq_zero_iff {n : ℕ} (hn : 0 < n)
    (p : Fin (n + 1) → (Fin n → ℝ)) :
    volume (convexHull ℝ (Set.range p)) =
        ENNReal.ofReal |(Matrix.of fun i j : Fin n => p j.succ i - p 0 i).det| /
          (n.factorial : ℝ≥0∞) ∧
      (volume (convexHull ℝ (Set.range p)) = 0 ↔ ¬ AffineIndependent ℝ p) ∧
      (ENNReal.ofReal |(Matrix.of fun i j : Fin n => p j.succ i - p 0 i).det| /
          (n.factorial : ℝ≥0∞) = 0 ↔ ¬ AffineIndependent ℝ p) := by
  refine ⟨volume_convexHull_fin_succ_eq_det hn p, volume_convexHull_fin_succ_eq_zero_iff hn p, ?_⟩
  rw [← volume_convexHull_fin_succ_eq_det hn p]
  exact volume_convexHull_fin_succ_eq_zero_iff hn p

end MeasureTheory
