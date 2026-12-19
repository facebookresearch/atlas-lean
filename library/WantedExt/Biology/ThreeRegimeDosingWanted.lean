/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.ThreeRegimeDosing
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.LocalExtr

/-! # Three-regime dosing with Michaelis–Menten pharmacodynamics -/

@[expose] public section

namespace WantedExt.Biology.ThreeRegimeDosingWanted

open Domains.Biology.CancerGenomics.ThreeRegimeDosing

/-- Pointwise Hamiltonian minimization for chemotherapy and immunotherapy with
Michaelis–Menten saturation. The model has tumor burden `x`, immune density `y`,
antigen `z`, and dynamics
`x' = ξ*x*(1-x/x∞) - θ*x*y - α*x*u/(1+u)`,
`y' = a*(1-b*x)*y*z + γ - δ*y - κ*y*u/(1+u) + ν*y*v/(1+v)`, and
`z' = σ*x + ψ*x*u/(1+u) - μ*z`.
The running cost is `ℓ(x,y,z) + A*u + B*v`. Consequently,
`C = ℓ(x,y,z) + lamX*(ξ*x*(1-x/x∞)-θ*x*y) +
lamY*(a*(1-b*x)*y*z+γ-δ*y) + lamZ*(σ*x-μ*z)` is independent of the controls,
and the switching potentials are the expressions below.

For a channel with exposure weight `a > 0` and bound `m ≥ 0`, the minimizing
admissible dose is zero for `φ ≥ -a`, `-1 + sqrt(-φ/a)` for
`-a*(1+m)^2 < φ < -a`, and `m` for `φ ≤ -a*(1+m)^2`.
The interior dose is stationary, has strictly positive second derivative,
and is the unique local minimizer on the admissible interval.
The first and second derivatives are `a + φ/(1+w)^2` and `-2*φ/(1+w)^3`.
Each Hamiltonian slice differs from its channel objective by a constant,
so these derivatives are also the corresponding control partial derivatives.
Nonnegative bounds ensure nonempty admissible intervals; zero bounds are allowed.
No sign restriction is imposed on the switching potentials. The claim concerns
minimization at a fixed time, not optimality of an entire treatment schedule.

Sources: Bereket Sitotaw Kidane, Md Samiul Haque Motayed, and Shuo Wang,
"Optimal chemo–immunotherapy scheduling: A hybrid QPSO–SQP approach with
Michaelis–Menten pharmacodynamics", Discrete and Continuous Dynamical Systems - B
38 (2026), 280–302, https://doi.org/10.3934/dcdsb.2026072;
arXiv:2609.11213, https://doi.org/10.48550/arXiv.2609.11213,
Section 2 (model), Section 3, Proposition 1, Appendix A (adjoints), and
Appendix B (interior arcs). Locators refer to the arXiv version. -/
public theorem_wanted three_regime_pointwise_minimizers
    (C A B α κ ψ ν x y lamX lamY lamZ uMax vMax : ℝ)
    (hA : 0 < A) (hB : 0 < B) (huMax : 0 ≤ uMax) (hvMax : 0 ≤ vMax) :
    let Φu := -α * x * lamX - κ * y * lamY + ψ * x * lamZ
    let Φv := ν * y * lamY
    let uStar := Real.saturatingArgmin A Φu uMax
    let vStar := Real.saturatingArgmin B Φv vMax
    ChannelMinimizerSpec A Φu uMax ∧
    ChannelMinimizerSpec B Φv vMax ∧
    (uStar, vStar) ∈ (Set.Icc 0 uMax) ×ˢ (Set.Icc 0 vMax) ∧
    IsMinOn (hamiltonian C A B Φu Φv)
      ((Set.Icc 0 uMax) ×ˢ (Set.Icc 0 vMax)) (uStar, vStar)

end WantedExt.Biology.ThreeRegimeDosingWanted
