/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import MathlibExt.Analysis.Complex.InjectiveDiskMapExtremalDeriv
public import MathlibExt.Analysis.Complex.SeveralVariables.CauchyGreenParam
public import MathlibExt.Geometry.Euclidean.HypersurfaceCurvature

/-! # A smooth CR function on the circle without uniform polynomial approximation -/

open Filter Polynomial
open scoped ContDiff
open MathlibExt.Analysis.Complex.InjectiveDiskMapExtremalDerivWanted

namespace Complex

/-- **Failure of uniform polynomial approximation for smooth CR data on the unit circle.**
The boundary $M$ of the open unit disc in $\mathbb C$ is a compact real hypersurface with smooth
local defining function $\rho(z)=|z|^2-1$ at each point. The restriction of
$f(z)=\operatorname{Re}z$ to $M$ is smooth and CR. Write
$\bar\partial_v g(z)=(Dg(z)v+iDg(z)(iv))/2$ for the antiholomorphic derivative in direction
$v\in\mathbb C$, with $D$ the real derivative. At every $z\in M$, any tangent direction of type
$(0,1)$, i.e. one with $\bar\partial_v\rho(z)=0$, satisfies $v=0$ and $\bar\partial_v f(z)=0$.
No sequence of complex polynomials in $z$ converges uniformly to $f$ on $M$.

Source: [Jiří Lebl, *Tasty Bits of Several Complex Variables* (v4.5, December 9, 2026, §3.3,
Example 3.3.2, pp. 117–118)][lebl2026scv] (not read; unverified). -/
public theorem_wanted re_cr_not_uniformLimit_polynomials_on_unitCircle :
    let M := frontier unitDisk
    let ρ : ℂ → ℝ := fun z ↦ ‖z‖ ^ 2 - 1
    let f : ℂ → ℂ := fun z ↦ z.re
    IsCompact M ∧
      (∀ z ∈ M, EuclideanGeometry.IsLocalDefiningFunction M ρ z ∧ ContDiffAt ℝ ∞ ρ z ∧
        ContDiffAt ℝ ∞ f z ∧ ∀ v : ℂ, barDerivAlong (fun w ↦ (ρ w : ℂ)) v z = 0 →
          v = 0 ∧ barDerivAlong f v z = 0) ∧
      ¬ ∃ p : ℕ → ℂ[X], TendstoUniformlyOn (fun n z ↦ (p n).eval z) f atTop M

end Complex
