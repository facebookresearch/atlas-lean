/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.AbsoluteTrace
public import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.ClassicalUpperBound
public import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025LowerBound
public import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.SchurLowerBound

@[expose] public section

namespace MathlibExt.NumberTheory.SchurSiegelSmyth

/-!
# Catalogue bounds for the Schur--Siegel--Smyth trace constant

The frozen catalogue bounds for constant C86a as proof requests against
`schurSiegelSmythConstant`, the extended-real supremum of the admissible
finite-exception lower bounds on absolute traces of totally positive
algebraic integers.

The proved modules give the lower bound `1.80203` and the classical upper bound `2`.
The remaining requests concern Smith's strict upper bound and the upper bound from
explicit limiting measures. The decimal bounds denote exact rationals.
-/

/-- **Smith's upper bound for the Schur–Siegel–Smyth trace constant.** The
Schur–Siegel–Smyth trace constant $C_{86}$, an extended real number, satisfies
$C_{86} < 1.89831$.

Source: Smith (2024), strict upper bound `C₈₆ < 1.89831` (the form of
Smith's theorem recorded in the neighbouring
`AlgebraicIntegersWanted` file as `lambda_SSS < 1.89831`), disproving
the conjectured value `2`: infinitely many totally positive algebraic
integers have absolute trace below `1.89831`. -/
theorem_wanted smith2024UpperBound_wanted :
    schurSiegelSmythConstant < ((189831 / 100000 : ℝ) : EReal)

/-- **Sardari–Orloski upper bound for the Schur–Siegel–Smyth constant.** The Schur–Siegel–Smyth
trace constant $C_{86}$, an extended real number, satisfies $C_{86} \le 1.8216$.

Source: Sardari--Orloski (2024), best known upper bound
`C₈₆ ≤ 1.8216` from explicit limiting measures. -/
theorem_wanted sardariOrloski2024UpperBound_wanted :
    schurSiegelSmythConstant ≤ ((18216 / 10000 : ℝ) : EReal)

end MathlibExt.NumberTheory.SchurSiegelSmyth
