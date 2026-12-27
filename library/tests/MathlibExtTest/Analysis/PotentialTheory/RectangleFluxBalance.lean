/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PotentialTheory.RectangleFluxBalance

/-!
# Tests for the flux balance of a harmonic function on a rectangle

The tests apply `rectangle_flux_balance` to the zero function and to $x^2 - y^2$.

* On $(0, 1) \times (0, 2)$, the harmonic polynomial $x^2 - y^2$ has pair fluxes $4$ and $-4$,
  so its pairs do not balance separately, while their sum is $0$.
* The zero function is harmonic, and its pair fluxes vanish.
* For $u = x^2 - y^2$ on $(0, 1) \times (0, 1)$, some multiple of $x^2 - y^2$ can be subtracted to
  make both pair fluxes vanish.
-/

namespace MathlibExtTest.Analysis.PotentialTheory.RectangleFluxBalance

open MathlibExt.Analysis.PotentialTheory
open MathlibExt.Analysis.AMR22Problem3027Wanted (IsHarmonicOn)

/-- The zero function is harmonic on every rectangle. -/
theorem isHarmonicOn_zero (a b : ℝ) :
    IsHarmonicOn {p : EuclideanSpace ℝ (Fin 2) | 0 < p 0 ∧ p 0 < a ∧ 0 < p 1 ∧ p 1 < b}
      (fun _ => (0 : ℝ)) :=
  ⟨contDiffOn_const, fun p _ => by simp⟩

/-- The polynomial $x^2 - y^2$ is `C²` on the whole plane. -/
theorem contDiffOn_sq_sub_sq :
    ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) => p 0 ^ 2 - p 1 ^ 2) Set.univ :=
  (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).sub
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)).contDiffOn

/-- On $(0, 1) \times (0, 2)$ the pair fluxes of $x^2 - y^2$ are $4$ and $-4$. -/
example :
    (∫ y in (0 : ℝ)..2,
      (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) => p 0 ^ 2 - p 1 ^ 2) !₂[1, y]
          (EuclideanSpace.single 0 1) -
        fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) => p 0 ^ 2 - p 1 ^ 2) !₂[0, y]
          (EuclideanSpace.single 0 1))) = 4 ∧
    (∫ x in (0 : ℝ)..1,
      (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) => p 0 ^ 2 - p 1 ^ 2) !₂[x, 2]
          (EuclideanSpace.single 1 1) -
        fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) => p 0 ^ 2 - p 1 ^ 2) !₂[x, 0]
          (EuclideanSpace.single 1 1))) = -4 := by
  obtain ⟨-, -, hX, hY, -⟩ := rectangle_flux_balance (a := 1) (b := 2) one_pos two_pos
    isOpen_univ (Set.subset_univ _) contDiffOn_const (isHarmonicOn_zero 1 2)
  exact ⟨hX.trans (by norm_num), hY.trans (by norm_num)⟩

/-- For $u = x^2 - y^2$ on $(0, 1) \times (0, 2)$, whose pairs do not balance separately, the two
pair fluxes add up to zero. -/
example :
    (∫ y in (0 : ℝ)..2,
      (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) => p 0 ^ 2 - p 1 ^ 2) !₂[1, y]
          (EuclideanSpace.single 0 1) -
        fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) => p 0 ^ 2 - p 1 ^ 2) !₂[0, y]
          (EuclideanSpace.single 0 1))) +
    (∫ x in (0 : ℝ)..1,
      (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) => p 0 ^ 2 - p 1 ^ 2) !₂[x, 2]
          (EuclideanSpace.single 1 1) -
        fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) => p 0 ^ 2 - p 1 ^ 2) !₂[x, 0]
          (EuclideanSpace.single 1 1))) = 0 := by
  obtain ⟨-, hq, -⟩ := rectangle_flux_balance (a := 1) (b := 2) one_pos two_pos
    isOpen_univ (Set.subset_univ _) contDiffOn_const (isHarmonicOn_zero 1 2)
  exact (rectangle_flux_balance (a := 1) (b := 2) one_pos two_pos isOpen_univ
    (Set.subset_univ _) contDiffOn_sq_sub_sq hq).1

/-- The zero function has vanishing pair fluxes. -/
example (a b : ℝ) :
    (∫ y in (0 : ℝ)..b,
      (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) => (0 : ℝ)) !₂[a, y]
          (EuclideanSpace.single 0 1) -
        fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) => (0 : ℝ)) !₂[0, y]
          (EuclideanSpace.single 0 1))) = 0 := by
  simp

/-- For $u = x^2 - y^2$ on $(0, 1) \times (0, 1)$, subtracting a multiple of $x^2 - y^2$ gives a
harmonic function whose first pair flux vanishes. -/
example : ∃ c : ℝ,
    IsHarmonicOn {p : EuclideanSpace ℝ (Fin 2) | 0 < p 0 ∧ p 0 < 1 ∧ 0 < p 1 ∧ p 1 < 1}
      (fun p => (p 0 ^ 2 - p 1 ^ 2) - c * (p 0 ^ 2 - p 1 ^ 2)) ∧
    (∫ y in (0 : ℝ)..1,
      (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) => (p 0 ^ 2 - p 1 ^ 2) - c * (p 0 ^ 2 - p 1 ^ 2))
          !₂[1, y] (EuclideanSpace.single 0 1) -
        fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) => (p 0 ^ 2 - p 1 ^ 2) - c * (p 0 ^ 2 - p 1 ^ 2))
          !₂[0, y] (EuclideanSpace.single 0 1))) = 0 := by
  obtain ⟨-, hq, -⟩ := rectangle_flux_balance (a := 1) (b := 1) one_pos one_pos
    isOpen_univ (Set.subset_univ _) contDiffOn_const (isHarmonicOn_zero 1 1)
  obtain ⟨-, -, -, -, c, hc, hX, -⟩ := rectangle_flux_balance (a := 1) (b := 1) one_pos one_pos
    isOpen_univ (Set.subset_univ _) contDiffOn_sq_sub_sq hq
  exact ⟨c, hc, hX⟩

end MathlibExtTest.Analysis.PotentialTheory.RectangleFluxBalance
