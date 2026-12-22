/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.TrigonometricCeva
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.MidpointZero

/-!
# Tests for the trigonometric form of Ceva's theorem

The right triangle with vertices `(0, 0)`, `(1, 0)` and `(0, 1)` in the Euclidean plane,
with median cevians meeting at the centroid `(1/3, 1/3)`, exercises the angle ranges and
sine positivity, the forward direction of the concurrence criterion, the sine-quotient
form, membership of cevian segments in the closed triangle, pairwise meeting of cevians
and nonparallelism of the cevian lines of
`MathlibExt.Geometry.TrigonometricCevaWanted.trigonometric_ceva`. A second configuration,
with the cevian from `(1, 0)` moved off the midpoint, is shown to be non-concurrent, so
the concurrence criterion yields differing sine products, exercising its backward
direction.
-/

@[expose] public section

set_option autoImplicit false

open scoped Affine BigOperators EuclideanGeometry

open MathlibExt.Geometry.TrigonometricCevaWanted

namespace MathlibExtTest.Geometry.TrigonometricCeva

/-- The ambient Euclidean plane. -/
abbrev E : Type := EuclideanSpace ℝ (Fin 2)

/-- First vertex `(0, 0)` of the test triangle. -/
def PA : E := 0

/-- Second vertex `(1, 0)` of the test triangle. -/
noncomputable def PB : E := EuclideanSpace.single 0 1

/-- Third vertex `(0, 1)` of the test triangle. -/
noncomputable def PC : E := EuclideanSpace.single 1 1

/-- Midpoint of the side opposite `PA`. -/
noncomputable def PD : E := midpoint ℝ PB PC

/-- Midpoint of the side opposite `PB`. -/
noncomputable def PE : E := midpoint ℝ PC PA

/-- Midpoint of the side opposite `PC`. -/
noncomputable def PF : E := midpoint ℝ PA PB

/-- The centroid `(1/3, 1/3)`, the common point of the three medians. -/
noncomputable def PQ : E := EuclideanSpace.single 0 (1 / 3) + EuclideanSpace.single 1 (1 / 3)

/-- The test points are affinely independent. -/
theorem hAffTest : AffineIndependent ℝ ![PA, PB, PC] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0]
  rw [Fintype.linearIndependent_iff]
  intro g hsum
  have hU : (Finset.univ : Finset { x // x ≠ (0 : Fin 3) })
      = {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
  rw [hU, Finset.sum_insert (by decide), Finset.sum_singleton] at hsum
  have h0 := congrArg (fun w : E => w 0) hsum
  have h1 := congrArg (fun w : E => w 1) hsum
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, vsub_eq_sub,
    PiLp.sub_apply, smul_eq_mul] at h0 h1
  have g1 : g ⟨1, by decide⟩ = 0 := by simpa [PA, PB, PC] using h0
  have g2 : g ⟨2, by decide⟩ = 0 := by simpa [PA, PB, PC] using h1
  intro i
  have hi : i ∈ ({⟨1, by decide⟩, ⟨2, by decide⟩} : Finset { x // x ≠ (0 : Fin 3) }) := by
    rw [← hU]
    exact Finset.mem_univ i
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact g1
  · exact g2

/-- The test triangle. -/
noncomputable def tri : Affine.Triangle ℝ E := ⟨![PA, PB, PC], hAffTest⟩

/-- The median cevian endpoints. -/
noncomputable def cev : Fin 3 → E := ![PD, PE, PF]

/-- Off-midpoint cevian endpoint on the side from `PC` to `PA`. -/
noncomputable def PEoff : E := AffineMap.lineMap PC PA (1 / 3 : ℝ)

/-- Cevian endpoints with the cevian from `PB` moved off the midpoint. -/
noncomputable def cevOff : Fin 3 → E := ![PD, PEoff, PF]

private theorem hdimTest : Module.finrank ℝ E = 2 := finrank_euclideanSpace_fin

private theorem hdTri : ∀ i, Sbtw ℝ (tri.points (i + 1)) (cev i) (tri.points (i + 2)) := by
  have hBC : PB ≠ PC := by
    intro h
    have h0 := congrArg (fun w : E => w 0) h
    simp [PB, PC] at h0
  have hCA : PC ≠ PA := by
    intro h
    have h1 := congrArg (fun w : E => w 1) h
    simp [PC, PA] at h1
  have hAB : PA ≠ PB := by
    intro h
    have h0 := congrArg (fun w : E => w 0) h
    simp [PA, PB] at h0
  have m0 : Sbtw ℝ PB PD PC := sbtw_midpoint_of_ne ℝ hBC
  have m1 : Sbtw ℝ PC PE PA := sbtw_midpoint_of_ne ℝ hCA
  have m2 : Sbtw ℝ PA PF PB := sbtw_midpoint_of_ne ℝ hAB
  intro i
  fin_cases i
  · change Sbtw ℝ PB PD PC
    exact m0
  · change Sbtw ℝ PC PE PA
    exact m1
  · change Sbtw ℝ PA PF PB
    exact m2

private theorem hdOff : ∀ i, Sbtw ℝ (tri.points (i + 1)) (cevOff i) (tri.points (i + 2)) := by
  have hCA : PC ≠ PA := by
    intro h
    have h1 := congrArg (fun w : E => w 1) h
    simp [PC, PA] at h1
  have m1 : Sbtw ℝ PC PEoff PA := by
    show Sbtw ℝ PC (AffineMap.lineMap PC PA (1 / 3 : ℝ)) PA
    rw [sbtw_lineMap_iff, Set.mem_Ioo]
    exact ⟨hCA, by norm_num, by norm_num⟩
  intro i
  fin_cases i
  · exact hdTri 0
  · change Sbtw ℝ PC PEoff PA
    exact m1
  · exact hdTri 2

private theorem hQ0 : AffineMap.lineMap PA PD (2 / 3 : ℝ) = PQ := by
  simp only [PD, ← lineMap_one_half]
  ext i
  fin_cases i <;>
    simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.sub_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PA, PB, PC, PQ] <;>
    ring

private theorem hQ1 : AffineMap.lineMap PB PE (2 / 3 : ℝ) = PQ := by
  simp only [PE, ← lineMap_one_half]
  ext i
  fin_cases i <;>
    simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.sub_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PA, PB, PC, PQ] <;>
    ring

private theorem hQ2 : AffineMap.lineMap PC PF (2 / 3 : ℝ) = PQ := by
  simp only [PF, ← lineMap_one_half]
  ext i
  fin_cases i <;>
    simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.sub_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PA, PB, PC, PQ] <;>
    ring

private theorem hwTri : ∀ i, Wbtw ℝ (tri.points i) PQ (cev i) := by
  have w0 : Wbtw ℝ PA PQ PD := by
    rw [← hQ0]
    exact wbtw_lineMap_iff.mpr (Or.inr ⟨by norm_num, by norm_num⟩)
  have w1 : Wbtw ℝ PB PQ PE := by
    rw [← hQ1]
    exact wbtw_lineMap_iff.mpr (Or.inr ⟨by norm_num, by norm_num⟩)
  have w2 : Wbtw ℝ PC PQ PF := by
    rw [← hQ2]
    exact wbtw_lineMap_iff.mpr (Or.inr ⟨by norm_num, by norm_num⟩)
  intro i
  fin_cases i
  · change Wbtw ℝ PA PQ PD
    exact w0
  · change Wbtw ℝ PB PQ PE
    exact w1
  · change Wbtw ℝ PC PQ PF
    exact w2

private theorem hNoConcur : ¬∃ q, ∀ i, Wbtw ℝ (tri.points i) q (cevOff i) := by
  rintro ⟨q, hq⟩
  have h0 : Wbtw ℝ PA q PD := hq 0
  have h1 : Wbtw ℝ PB q PEoff := hq 1
  have h2 : Wbtw ℝ PC q PF := hq 2
  obtain ⟨t, ht, rfl⟩ := h0
  obtain ⟨s, hs, hqs⟩ := h2
  have c0 := congrArg (fun w : E => w 0) hqs
  have c1 := congrArg (fun w : E => w 1) hqs
  simp [PD, PF, ← lineMap_one_half, AffineMap.lineMap_apply, vsub_eq_sub,
    vadd_eq_add, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    PA, PB, PC] at c0 c1
  have ht2 : t = 2 / 3 := by linarith
  have hqPQ : AffineMap.lineMap PA PD t = PQ := by
    rw [ht2]
    exact hQ0
  rw [hqPQ] at h1
  obtain ⟨u, hu, hqu⟩ := h1
  have d0 := congrArg (fun w : E => w 0) hqu
  have d1 := congrArg (fun w : E => w 1) hqu
  simp [PEoff, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
    PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    PA, PB, PC, PQ] at d0 d1
  linarith

/-- All six vertex angles lie in `(0, π)` and have positive sines. -/
example (i : Fin 3) :
    (∠ (tri.points (i + 2)) (tri.points i) (cev i)) ∈ Set.Ioo 0 Real.pi ∧
      (∠ (tri.points (i + 1)) (tri.points i) (cev i)) ∈ Set.Ioo 0 Real.pi ∧
      0 < Real.sin (∠ (tri.points (i + 2)) (tri.points i) (cev i)) ∧
      0 < Real.sin (∠ (tri.points (i + 1)) (tri.points i) (cev i)) := by
  obtain ⟨hRange, -, -, -, -, -⟩ := trigonometric_ceva hdimTest tri cev hdTri
  exact hRange i

/-- The medians concur, so the two sine products agree. -/
example : (∏ i : Fin 3, Real.sin (∠ (tri.points (i + 2)) (tri.points i) (cev i)))
    = ∏ i : Fin 3, Real.sin (∠ (tri.points (i + 1)) (tri.points i) (cev i)) := by
  obtain ⟨-, hIff, -, -, -, -⟩ := trigonometric_ceva hdimTest tri cev hdTri
  exact hIff.mp ⟨PQ, hwTri⟩

/-- The perturbed cevians do not concur, so the two sine products differ. -/
example : (∏ i : Fin 3, Real.sin (∠ (tri.points (i + 2)) (tri.points i) (cevOff i)))
    ≠ ∏ i : Fin 3, Real.sin (∠ (tri.points (i + 1)) (tri.points i) (cevOff i)) := by
  obtain ⟨-, hIff, -, -, -, -⟩ := trigonometric_ceva hdimTest tri cevOff hdOff
  exact fun hEq => hNoConcur (hIff.mpr hEq)

/-- The sine identity in quotient form. -/
example : (∏ i : Fin 3, Real.sin (∠ (tri.points (i + 2)) (tri.points i) (cev i))
      / Real.sin (∠ (tri.points (i + 1)) (tri.points i) (cev i))) = 1 := by
  obtain ⟨-, hIff, hQuot, -, -, -⟩ := trigonometric_ceva hdimTest tri cev hdTri
  exact hQuot.mp (hIff.mp ⟨PQ, hwTri⟩)

/-- The common point lies in the closed triangle. -/
example : ∃ q ∈ tri.closedInterior, ∀ i, Wbtw ℝ (tri.points i) q (cev i) := by
  obtain ⟨-, -, -, hClosed, -, -⟩ := trigonometric_ceva hdimTest tri cev hdTri
  exact ⟨PQ, hClosed 0 PQ (hwTri 0), hwTri⟩

/-- Any two medians meet within their segments. -/
example : (∃ q, Wbtw ℝ PA q PD ∧ Wbtw ℝ PB q PE) ∧
    (∃ q, Wbtw ℝ PA q PD ∧ Wbtw ℝ PC q PF) ∧
    (∃ q, Wbtw ℝ PB q PE ∧ Wbtw ℝ PC q PF) := by
  obtain ⟨-, -, -, -, hPair, -⟩ := trigonometric_ceva hdimTest tri cev hdTri
  have h01 : (0 : Fin (2 + 1)) ≠ 1 := by decide
  have h02 : (0 : Fin (2 + 1)) ≠ 2 := by decide
  have h12 : (1 : Fin (2 + 1)) ≠ 2 := by decide
  change (∃ q, Wbtw ℝ (tri.points (0 : Fin (2 + 1))) q (cev (0 : Fin (2 + 1))) ∧
      Wbtw ℝ (tri.points (1 : Fin (2 + 1))) q (cev (1 : Fin (2 + 1)))) ∧
    (∃ q, Wbtw ℝ (tri.points (0 : Fin (2 + 1))) q (cev (0 : Fin (2 + 1))) ∧
      Wbtw ℝ (tri.points (2 : Fin (2 + 1))) q (cev (2 : Fin (2 + 1)))) ∧
    (∃ q, Wbtw ℝ (tri.points (1 : Fin (2 + 1))) q (cev (1 : Fin (2 + 1))) ∧
      Wbtw ℝ (tri.points (2 : Fin (2 + 1))) q (cev (2 : Fin (2 + 1))))
  exact ⟨hPair h01, hPair h02, hPair h12⟩

/-- No two median lines are parallel. -/
example : (¬ (line[ℝ, PA, PD]).Parallel (line[ℝ, PB, PE])) ∧
    (¬ (line[ℝ, PA, PD]).Parallel (line[ℝ, PC, PF])) ∧
    (¬ (line[ℝ, PB, PE]).Parallel (line[ℝ, PC, PF])) := by
  obtain ⟨-, -, -, -, -, hPar⟩ := trigonometric_ceva hdimTest tri cev hdTri
  have h01 : (0 : Fin (2 + 1)) ≠ 1 := by decide
  have h02 : (0 : Fin (2 + 1)) ≠ 2 := by decide
  have h12 : (1 : Fin (2 + 1)) ≠ 2 := by decide
  exact ⟨hPar h01, hPar h02, hPar h12⟩

end MathlibExtTest.Geometry.TrigonometricCeva
