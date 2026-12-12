/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.ModularForms.DedekindEta
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import MathlibExt.NumberTheory.QuadraticForms.EpsteinZeta

/-! # Kronecker's first limit formula -/

namespace MetaMathlibExt

open Filter
open scoped Topology

/-- For `z = x + iy` in the upper half-plane, use `epsteinZeta z hz`, the continuation of the
series for `binaryQuadForm z (m, n) = |m + n z|² / y` over all nonzero integer pairs.
`hasSum_epsteinZeta` identifies the sum on `Re s > 1`, `analyticAt_epsteinZeta` proves
analyticity away from `1`, and `tendsto_sub_one_mul_epsteinZeta` gives residue `π` at `1`.

The remaining claims here are uniform convergence on each half-plane `Re s ≥ 1 + ε` for
`ε > 0`, and the finite part at `1`. After subtracting `π / (s - 1)`, the punctured limit is
`2π (γ - log 2 - log (√y * |η(z)|²))`. The logarithms are real, and `γ` is the
Euler–Mascheroni constant.

See C. L. Siegel, [*Lectures on advanced analytic number theory*](https://www.math.tifr.res.in/~publ/ln/tifr23.pdf)
([copy](https://www-users.cse.umn.edu/~garrett/m/mfms/notes_2013-14/Siegel_AdvAnNoTh.pdf)),
Chapter 1, §1, Theorem 1, p. 13, and the uniform convergence discussion on p. 21.
The modular transformation of the eta function is a separate consequence. -/
public theorem_wanted kronecker_first_limit_formula (z : ℂ) (hz : 0 < z.im) :
    let Lattice := {p : ℤ × ℤ // p ≠ (0, 0)}
    let term (p : Lattice) (s : ℂ) : ℂ := ((binaryQuadForm z p.val : ℝ) : ℂ) ^ (-s)
    let constant : ℝ := 2 * Real.pi * (Real.eulerMascheroniConstant - Real.log 2 -
      Real.log (Real.sqrt z.im * ‖ModularForm.eta z‖ ^ 2))
    (∀ ε : ℝ, 0 < ε → TendstoUniformlyOn
      (fun (K : Finset Lattice) s => K.sum (fun p => term p s)) (epsteinZeta z hz) atTop
      {s : ℂ | 1 + ε ≤ s.re}) ∧
    Tendsto (fun s => epsteinZeta z hz s - (Real.pi : ℂ) / (s - 1))
      (𝓝[≠] (1 : ℂ)) (𝓝 (constant : ℂ))

end MetaMathlibExt
