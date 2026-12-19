/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.SpectralInterpolation

/-!
# Boundary checks for periodic spectral interpolation

On a two-point grid the symmetric derivative is identically zero: only the constant mode
survives the Nyquist cut. On four points, the retained Nyquist coefficient includes both
negative and positive representatives of its residue class.
-/

open WantedExt.Analysis.SpectralInterpolationWanted

example : Fact (0 < 2 * Real.pi) := inferInstance

example : discreteCoeff 4 (ContinuousMap.const _ (1 : ℂ)) 0 = 1 := by
  norm_num [discreteCoeff, MathlibExt.Analysis.Fourier.SpectralConventions.normalizedDft,
    ZMod.dft_apply, samples, ZMod.card]

example (u : C(AddCircle (2 * Real.pi), ℂ)) (x : AddCircle (2 * Real.pi)) :
    symmetricDeriv 2 1 u x = 0 := by
  norm_num [symmetricDeriv]

example (u : C(AddCircle (2 * Real.pi), ℂ)) (hs : Summable (fun k : ℤ => ‖fourierCoeff (⇑u) k‖))
    (hp : ∀ x : AddCircle (2 * Real.pi),
      HasSum (fun k : ℤ => fourierCoeff (⇑u) k • fourier k x) (u x)) :
    discreteCoeff 4 u (-2) = fourierCoeff (⇑u) (-2) +
      ∑' m : {m : ℤ // m ≠ 0}, fourierCoeff (⇑u) (-2 + (m : ℤ) * 4) := by
  exact (spectralInterpolationAliasingIdentity (N := 4) (M := 2) rfl (by decide) u hs hp).1
    (-2) (by decide)
