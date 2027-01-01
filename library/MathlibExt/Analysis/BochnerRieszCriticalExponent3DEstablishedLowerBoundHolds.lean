/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.BochnerRieszCriticalExponent3DDefs

@[expose] public section

/-!
# Optimization Problem 77a: the lower bound for the 3D critical Bochner--Riesz exponent

This file proves
`MathlibExt.Analysis.BochnerRieszCriticalExponent3DWanted.establishedLowerBound_holds`:
the infimum `C77` of the admissible thresholds is at least `3`, because every admissible
threshold is at least `3` by definition.

Source: `optimizationproblems/constants/77a.md` at commit
`2c1968cd520b60f1cf3cf50749f7285e800e4e15`, SHA-256
`4d3b9040c85617f26f07d0b08b68a1d82afc5c936922328f166a6282c72bcf55`.

Mathlib's Fourier pair uses `exp (2 * π * I * ·)`, with a negative sign in
the forward transform and a positive sign in the inverse. The operator below
uses that paired normalization. It is dilation-equivalent to the source's
displayed `exp (I * x · ξ)` convention, so the `Lᵖ` boundedness range and
critical exponent are unchanged.
-/

open scoped ENNReal NNReal
open MeasureTheory

namespace MathlibExt.Analysis.BochnerRieszCriticalExponent3DWanted

/--
The lower bound `3 ≤ C77` (`establishedLowerBound`).

Optimization Problems record 77a lists `3` as the lower bound, immediate from the definition of
`C₇₇` as an infimum over thresholds `Γ ≥ 3`, and conjectured to be sharp.

Source: Optimization Problems record 77a (`optimizationproblems/constants/77a.md` at commit
`2c1968cd520b60f1cf3cf50749f7285e800e4e15`), table of lower bounds, citing S. Wu, On the
Bochner–Riesz operator in ℝ³, J. Anal. Math. 149 (2023), no. 2, 677–718,
https://doi.org/10.1007/s11854-022-0263-y (arXiv:2008.13043v2, Conjecture 1.1).
-/
public theorem establishedLowerBound_holds : establishedLowerBound :=
  le_sInf fun _ h ↦ h.1

end MathlibExt.Analysis.BochnerRieszCriticalExponent3DWanted
