/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.PDE.ZeroBoundarySobolev

/-! # Agreement with the first-order Hilbert-space definition -/

@[expose] public section

namespace MathlibExt.Analysis.PDE.ZeroBoundarySobolev

open MathlibExt.Analysis.PDE.EllipticRegularityWanted (MemH10On)
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open scoped ENNReal

/-- For every open `U ⊆ ℝⁿ`, a representative belongs to `W^{1,2}_0(U)` in the sum Sobolev
norm exactly when it belongs to `H¹₀(U)` in the sense of `MemH10On` (approximation in `L²(U)`
of the function and each first weak partial derivative). Evans uses `H¹₀(U)` as notation for
`W^{1,2}_0(U)` in his norm; comparison with `MemH10On` uses equivalence of that norm with
the sum norm.

Source: [L. C. Evans, *Partial Differential Equations* (§5.2.2, p. 259)][evans2010pde]
(for the notation). -/
theorem_wanted memSobolevZeroOn_one_two_iff {n : ℕ} (U : TopologicalSpace.Opens (E n))
    (u : E n → ℝ) :
    MemSobolevZeroOn 1 2 U le_rfl (by norm_num) (by simp) u ↔ MemH10On U u

end MathlibExt.Analysis.PDE.ZeroBoundarySobolev
