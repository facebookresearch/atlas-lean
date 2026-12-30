/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.RealImaginaryPart
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-!
# Commuting with a normal operator and with its exponential

Let `N` be a normal bounded operator on a complex Hilbert space whose imaginary part has spectrum in
`(-π, π)`. Then an operator `A` commutes with `exp N` if and only if it commutes with `N`. The case
where the imaginary part has spectrum in `(0, π)` is the special case `(0, π) ⊆ (-π, π)`.

## Main declarations

* `ContinuousLinearMap.commute_exp_iff_of_spectrum_im_subset`
-/

@[expose] public section

open NormedSpace
open scoped ComplexStarModule

namespace ContinuousLinearMap

/-- For a normal operator `N` whose imaginary part has spectrum in `(-π, π)`, `A` commutes with
`exp N` if and only if `A` commutes with `N`. In particular, this holds when the imaginary part of
`N` has spectrum in `(0, π)`. -/
theorem commute_exp_iff_of_spectrum_im_subset {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H]
    [CompleteSpace H] (A N : H →L[ℂ] H) (hN : IsStarNormal N)
    (hσ : spectrum ℝ (ℑ N : H →L[ℂ] H) ⊆ Set.Ioo (-Real.pi) Real.pi) :
    A * exp N = exp N * A ↔ A * N = N * A := by
  constructor
  · intro hA
    have hStrip : ∀ z ∈ spectrum ℂ N, z.im ∈ Set.Ioo (-Real.pi) Real.pi := by
      intro z hz
      have hzim : z.im ∈ spectrum ℝ (ℑ N : H →L[ℂ] H) := by
        rw [spectrum_imaginaryPart' N hN]
        exact ⟨z, hz, rfl⟩
      exact hσ hzim
    have hlogCont : ContinuousOn Complex.log (Complex.exp '' spectrum ℂ N) := by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := hw
      exact continuousAt_clog
        (Complex.expOpenPartialHomeomorph.map_source (hStrip z hz)) |>.continuousWithinAt
    have hRecover : cfc Complex.log (exp N) = N := by
      rw [← CFC.complex_exp_eq_normedSpace_exp hN,
        ← cfc_comp' Complex.log Complex.exp N hlogCont]
      calc
        cfc (fun z => Complex.log (Complex.exp z)) N = cfc id N := by
          apply cfc_congr
          intro z hz
          exact Complex.log_exp (hStrip z hz).1 (hStrip z hz).2.le
        _ = N := cfc_id' ℂ N hN
    have hExpN : IsStarNormal (exp N) := by
      rw [← CFC.complex_exp_eq_normedSpace_exp hN]
      exact cfc_predicate Complex.exp N
    have hComm : Commute A (exp N) := hA
    have hStarComm : Commute (star (exp N)) A :=
      hExpN.commute_star_left hComm.symm
    have hLogComm : Commute (cfc Complex.log (exp N)) A :=
      hComm.symm.cfc hStarComm Complex.log
    rw [hRecover] at hLogComm
    exact hLogComm.symm.eq
  · intro hA
    exact Commute.exp_right hA

end ContinuousLinearMap
