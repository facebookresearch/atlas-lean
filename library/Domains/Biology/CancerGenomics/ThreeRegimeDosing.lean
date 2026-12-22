/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.LocalExtr
public import MathlibExt.Analysis.Calculus.SaturatingArgmin

/-!
# Pointwise dosing with Michaelis–Menten pharmacodynamics

Kidane, Motayed and Wang (2026) treat a tumor–immune model under chemotherapy `u` and
immunotherapy `v` acting through the saturating maps `u/(1+u)` and `v/(1+v)`, with linear
exposure penalties. At a fixed time, the Hamiltonian depends on each dose only through the
channel objective `a w + φ w/(1+w)` of that dose. This file defines the channel objective,
the three-regime dose, the properties of a minimizing dose, and the Hamiltonian in the doses.

## References

* B. S. Kidane, M. S. H. Motayed and S. Wang, "Optimal chemo–immunotherapy scheduling: A
  hybrid QPSO–SQP approach with Michaelis–Menten pharmacodynamics", Discrete and Continuous
  Dynamical Systems - B 38 (2026), 280–302, https://doi.org/10.3934/dcdsb.2026072;
  arXiv:2609.11213, Section 3, Proposition 1.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.ThreeRegimeDosing

/-- **Channel objective.** The part of the Hamiltonian that depends on the dose `w` of one
treatment channel with exposure weight `a` and switching potential `φ`:
`a w + φ w / (1 + w)`, with the convention `x / 0 = 0`.

Source: Kidane, Motayed and Wang (2026), "Optimal chemo–immunotherapy scheduling",
Discrete and Continuous Dynamical Systems - B 38, 280–302; arXiv:2609.11213, Section 3. -/
noncomputable def channelObjective (a φ w : ℝ) : ℝ :=
  a * w + φ * w / (1 + w)

/-- **Three-regime dose.** A deprecated alias of `Real.saturatingArgmin`, which has the same
definition: for exposure weight `a`, switching potential `φ` and dose bound `m`, the dose `0` if
`φ ≥ -a`; otherwise `m` if `φ ≤ -a (1 + m)²`; otherwise `-1 + √(-φ / a)`. Use
`Real.saturatingArgmin` instead.

Source: Kidane, Motayed and Wang (2026), "Optimal chemo–immunotherapy scheduling",
Discrete and Continuous Dynamical Systems - B 38, 280–302; arXiv:2609.11213, Proposition 1. -/
@[deprecated Real.saturatingArgmin (since := "2026-12-07")]
alias optimalDose := Real.saturatingArgmin

/-- **Channel minimizer properties.** For exposure weight `a`, switching potential `φ` and
dose bound `m`, with `w = Real.saturatingArgmin a φ m` and `f = channelObjective a φ`, the
conjunction of: `w ∈ [0, m]`; `w` minimizes `f` on `[0, m]`; `w = 0` if `φ ≥ -a`; if
`-a (1 + m)² < φ < -a`, then `w = -1 + √(-φ / a)`, `w ∈ (0, m)`, `f` has derivative `0` at
`w`, the second derivative of `f` at `w` is positive, `w` is a local minimizer of `f` on
`[0, m]`, and every local minimizer of `f` on `[0, m]` equals `w`; `w = m` if
`φ ≤ -a (1 + m)²`; and, at every `q ∈ [0, m]`, `f` has derivative `a + φ / (1 + q)²` and
the derivative of `f` has derivative `-2 φ / (1 + q)³`.

Source: Kidane, Motayed and Wang (2026), "Optimal chemo–immunotherapy scheduling",
Discrete and Continuous Dynamical Systems - B 38, 280–302; arXiv:2609.11213, Proposition 1
and its proof. -/
def ChannelMinimizerSpec (a φ m : ℝ) : Prop :=
  let w := Real.saturatingArgmin a φ m
  w ∈ Set.Icc 0 m ∧
  IsMinOn (channelObjective a φ) (Set.Icc 0 m) w ∧
  (-a ≤ φ → w = 0) ∧
  (-a * (1 + m) ^ 2 < φ ∧ φ < -a →
    w = -1 + Real.sqrt (-φ / a) ∧
    w ∈ Set.Ioo 0 m ∧
    HasDerivAt (channelObjective a φ) 0 w ∧
    0 < deriv (deriv (channelObjective a φ)) w ∧
    IsLocalMinOn (channelObjective a φ) (Set.Icc 0 m) w ∧
    ∀ q ∈ Set.Icc 0 m,
      IsLocalMinOn (channelObjective a φ) (Set.Icc 0 m) q → q = w) ∧
  (φ ≤ -a * (1 + m) ^ 2 → w = m) ∧
  (∀ q ∈ Set.Icc 0 m,
    HasDerivAt (channelObjective a φ) (a + φ / (1 + q) ^ 2) q ∧
    HasDerivAt (deriv (channelObjective a φ)) (-2 * φ / (1 + q) ^ 3) q)

/-- **Hamiltonian in the doses.** At a fixed state and costate, the Hamiltonian as a function
of the doses `(u, v)`: `C + (A u + Φu u / (1 + u)) + (B v + Φv v / (1 + v))`, where `C`
collects the terms that do not depend on the doses, `A` and `B` are the exposure weights and
`Φu` and `Φv` the switching potentials.

Source: Kidane, Motayed and Wang (2026), "Optimal chemo–immunotherapy scheduling",
Discrete and Continuous Dynamical Systems - B 38, 280–302; arXiv:2609.11213, Section 3. -/
noncomputable def hamiltonian (C A B Φu Φv : ℝ) (dose : ℝ × ℝ) : ℝ :=
  C + channelObjective A Φu dose.1 + channelObjective B Φv dose.2

end Domains.Biology.CancerGenomics.ThreeRegimeDosing
