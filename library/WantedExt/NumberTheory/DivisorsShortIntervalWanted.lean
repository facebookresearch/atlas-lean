/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.ModEq
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import MathlibExt.Algebra.BigOperators.PrefixSumReordering
public import MathlibExt.NumberTheory.CohenLcmGcd
public import MathlibExt.NumberTheory.DivisorsShortInterval
public import MathlibExt.NumberTheory.DivisorsShortIntervalCardUnsolvableSqAddPrimePow
public import MathlibExt.NumberTheory.DivisorsShortIntervalExistsShortIntervalDivisorCountLeLetendre
public import MathlibExt.NumberTheory.DivisorsShortIntervalExistsShortIntervalDivisorCountLeOfWindowThetaSq
public import MathlibExt.NumberTheory.DivisorsShortIntervalPrimePowLargeSieve
public import MathlibExt.NumberTheory.DivisorsShortIntervalExistsShortIntervalDivisorCountSqrtWindowLe

namespace MetaMathlibExt

@[expose] public section

/-! Definitions follow the arXiv version of the paper (arXiv:2503.12146v1), which states
`D_n`, Conjecture 2, `V(n)` and `ξ(θ, η)` explicitly. Implied constants of `≪` and `≫` are
absolute: every dependence on `θ`, `η` and `ε` is displayed in the paper's bounds. Theorem 1 and
Corollary 1 are proved in
`MathlibExt.NumberTheory.DivisorsShortIntervalExistsShortIntervalDivisorCountLeLetendre`;
Corollary 1 appears only in the journal version (INTEGERS 26 (2026), A115, PDF).
Proposition 5, also only in the journal version, is proved in
`MathlibExt.NumberTheory.DivisorsShortIntervalExistsShortIntervalDivisorCountSqrtWindowLe`. -/


end

end MetaMathlibExt
