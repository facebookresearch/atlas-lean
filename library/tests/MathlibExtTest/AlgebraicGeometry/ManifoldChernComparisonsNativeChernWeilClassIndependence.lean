/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ManifoldChernComparisonsNativeChernWeilClassIndependence

/-! # Tests for the independence of Chern--Weil classes from the connection -/

open MathlibExt.AlgebraicGeometry.HarmonicChernWeilFormulas
open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MathlibExt.AlgebraicGeometry.ManifoldDifferentialForms
open MathlibExt.AlgebraicGeometry.SmoothHarmonicBundleGeometry
open scoped Manifold ContDiff Matrix.Norms.Elementwise

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MathlibExtTest.AlgebraicGeometry.ManifoldChernComparisonsNativeChernWeilClassIndependence

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]

/-- The trivial bundle of rank `r`. -/
def trivialBundle (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    (r : ℕ) : SmoothComplexBundle n M r where
  count := 1
  core := trivialVectorBundleCore ℂ M (FiberCoordinates r) (Fin 1)
  smooth _ _ := contMDiffOn_const

/-- The zero connection on the trivial bundle. -/
def zeroConnection (r : ℕ) : SmoothConnection (trivialBundle n M r) where
  matrix _ _ := 0
  smooth i a := by
    refine (contDiffOn_const (c := (0 : Coordinates n →L[ℝ] Matrices r))).congr fun z hz ↦ ?_
    rw [chartConnectionMatrix, dite_eq_left hz]
    rfl
  transition i j x _ u := by
    have h : mfderivWithin 𝓘(ℝ, Coordinates n) 𝓘(ℝ, Matrices r)
        (transitionMatrix (trivialBundle n M r) i j)
        ((trivialBundle n M r).core.baseSet i ∩ (trivialBundle n M r).core.baseSet j) x = 0 :=
      mfderivWithin_const (c := transitionMatrix (trivialBundle n M r) i j x)
    rw [h]
    generalize transitionMatrix (trivialBundle n M r) i j x = g
    exact (by simp : (0 : Matrices r) = g⁻¹ * 0 * g + g⁻¹ * 0)

theorem isFlat_zeroConnection (r : ℕ) : IsFlat (trivialBundle n M r) (zeroConnection r) := by
  intro i x _ u v
  have h (w : Coordinates n) : (fun y ↦ chartOneFormValue (trivialBundle n M r)
      (zeroConnection r).value i x y w) = fun _ ↦ 0 := by
    funext y
    unfold chartOneFormValue
    split_ifs <;> rfl
  have h' (w : Coordinates n) :
      SmoothConnection.value _ (zeroConnection (n := n) (M := M) r) i x w = 0 := rfl
  simp [curvatureValue, exteriorOneForm, h, h']

variable [IsManifold 𝓘(ℝ, Coordinates n) ∞ M] [ExteriorTheory ℝ (Coordinates n) M]

/-- On a bundle with a flat connection, every connection has zero Chern--Weil classes. -/
theorem chernWeilClass_eq_zero_of_isFlat {r : ℕ} {B : SmoothComplexBundle n M r}
    {D : SmoothConnection B} (hD : IsFlat B D) (C : SmoothConnection B) (q : ℕ)
    (P : ChernWeilFormSource B C q) : chernWeilClass B P = 0 := by
  let Q : ChernWeilFormSource B D q := ⟨0, fun i x hx v ↦ by
    rw [chernWeilValue_of_flat B D (q + 1) q.succ_pos i x (hD i x hx)]
    rfl⟩
  exact (native_chernWeil_class_independence B C D q P Q).trans (map_zero _)

/-- Every connection on a trivial bundle has zero Chern--Weil classes. -/
example {r : ℕ} (C : SmoothConnection (trivialBundle n M r)) (q : ℕ)
    (P : ChernWeilFormSource (trivialBundle n M r) C q) :
    chernWeilClass (trivialBundle n M r) P = 0 :=
  chernWeilClass_eq_zero_of_isFlat (isFlat_zeroConnection r) C q P

end MathlibExtTest.AlgebraicGeometry.ManifoldChernComparisonsNativeChernWeilClassIndependence
