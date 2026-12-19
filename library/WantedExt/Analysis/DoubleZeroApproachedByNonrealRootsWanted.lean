/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.PNat.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import MathlibExt.Analysis.TuranThreeValueBoundedDistribution

namespace WantedExt.Analysis.DoubleZeroApproachedByNonrealRootsWanted

/-- **A double zero approached by nonreal roots.** For every positive integer $n$, let
$P_n(z) = z^2 + 1/n$. On $\mathbb R$ these polynomials have no zeros and converge uniformly
to $x \mapsto x^2$, which has a double zero at the origin. On $\mathbb C$ they converge
uniformly to $z \mapsto z^2$, whose zero at the origin also has multiplicity two. The
complex zeros of $P_n$, counted with multiplicity, are exactly $i/\sqrt n$ and
$-i/\sqrt n$; they are distinct, nonreal, and each has multiplicity one. For every
$\varepsilon > 0$, both zeros lie in the open disc $|z| < \varepsilon$ for all sufficiently
large $n$, and their multiplicities add up to the multiplicity of the limit at the origin.

Source: Jiří Lebl, *Guide to Cultivating Complex Analysis: Working the Complex Field*,
v1.10 (November 5, 2026), §5.4, Example 5.4.8, printed p. 143,
https://www.jirka.org/ca/ca.pdf#page=143, which gives the example and the two zeros
$\pm i/\sqrt n$, following Theorem 5.4.6, p. 142,
https://www.jirka.org/ca/ca.pdf#page=142; the simple multiplicities of these zeros and the
sum of multiplicities are this formalization's computation, not stated in the source. -/
theorem_wanted double_zero_approached_by_nonreal_roots :
    let P : ℕ+ → Polynomial ℂ :=
      fun n => Polynomial.X ^ 2 + Polynomial.C (1 / ((n : ℕ) : ℂ))
    let Q : ℕ+ → Polynomial ℝ :=
      fun n => Polynomial.X ^ 2 + Polynomial.C (1 / ((n : ℕ) : ℝ))
    let r : ℕ+ → ℂ := fun n => Complex.I / (Real.sqrt ((n : ℕ) : ℝ) : ℂ)
    let m := MathlibExt.Analysis.TuranThreeValueBoundedDistributionWanted.rootMult
    (∀ (n : ℕ+) (x : ℝ), (Q n).eval x ≠ 0) ∧
    TendstoUniformly (fun n x => (Q n).eval x) (fun x : ℝ => x ^ 2) Filter.atTop ∧
    (Polynomial.X ^ 2 : Polynomial ℝ).rootMultiplicity 0 = 2 ∧
    TendstoUniformly (fun n z => (P n).eval z) (fun z : ℂ => z ^ 2) Filter.atTop ∧
    m (fun z : ℂ => z ^ 2) 0 0 = 2 ∧
    (∀ n : ℕ+,
      (P n).roots = {r n, -r n} ∧
      r n ≠ -r n ∧
      (r n).im ≠ 0 ∧ (-r n).im ≠ 0 ∧
      m (P n).eval 0 (r n) = 1 ∧ m (P n).eval 0 (-r n) = 1) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ+ in Filter.atTop,
      r n ∈ Metric.ball (0 : ℂ) ε ∧ -r n ∈ Metric.ball (0 : ℂ) ε ∧
      m (P n).eval 0 (r n) + m (P n).eval 0 (-r n) = m (fun z : ℂ => z ^ 2) 0 0)

end WantedExt.Analysis.DoubleZeroApproachedByNonrealRootsWanted
