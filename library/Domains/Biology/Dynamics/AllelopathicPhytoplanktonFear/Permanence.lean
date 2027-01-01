/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.AllelopathicPhytoplanktonFear

/-!
# Permanence of the allelopathic phytoplankton model with fear

`positivity_boundedness_permanence` concerns the model of
`Domains.Biology.Dynamics.AllelopathicPhytoplanktonFear` when both species are present at the start.
From every such state a solution starts that is defined for all `t ≥ 0`, and all these solutions
stay positive and bounded. If moreover the fear level `k` is below `1 / a - 1` and the competition
coefficient `c` is below `1`, the system is permanent: both species persist.

The theorem is deduced from the first item of `dynamics_stability_saddleNode`, the theorem on the
whole model.

## References

* S. Chen, F. Chen, V. Srivastava and R. D. Parshad, *Dynamical analysis of an allelopathic
  phytoplankton model with fear effect*, Qualitative Theory of Dynamical Systems 23 (2024), 189;
  numbering as in arXiv:2309.08383 (2023), version 1.
-/

public section

open MathlibExt.Analysis.ODE (IsForwardSolution)

namespace Domains.Biology.Dynamics.AllelopathicPhytoplanktonFear

/-- **Positivity, boundedness and permanence of the allelopathic phytoplankton model.** Let
`a, b, c, k, m > 0`, and consider `x' = b x (1 - x - c y)`,
`y' = y (1 / (1 + k x) - y - a x - m x y)` (`field`, with `1 / 0` read as `0`) and its forward
solutions `γ` (`IsForwardSolution (field a b c k m) γ`: two-sided derivative
`field a b c k m (γ t)` at every `t ≥ 0`), with `x(t) = γ t 0` and `y(t) = γ t 1`.

* From every state with `x, y > 0` a forward solution starts.
* Every forward solution with `x(0), y(0) > 0` stays positive and bounded: `0 < x(t)`, `0 < y(t)`,
  `x(t) ≤ max (x(0), 1)` and `y(t) ≤ max (y(0), 1)` for all `t ≥ 0`.
* If `k < k* = 1 / a - 1` and `c < 1`, the system is permanent (`IsPermanent`): there are constants
  `m₀, M₀ > 0` such that, for every forward solution with `x(0), y(0) > 0` and every `ε > 0`,
  eventually `m₀ - ε ≤ x(t), y(t) ≤ M₀ + ε`.

Source: S. Chen, F. Chen, V. Srivastava and R. D. Parshad, *Dynamical analysis of an allelopathic
phytoplankton model with fear effect*, Qualitative Theory of Dynamical Systems 23 (2024), 189,
Theorem 1 (positivity), Theorem 2 (boundedness) and Theorem 3 (permanence), for system (6), in the
numbering of arXiv:2309.08383 (2023), version 1. Derived here, not stated in the source: the
existence of forward solutions and the bounds `max (x(0), 1)` and `max (y(0), 1)`. -/
theorem positivity_boundedness_permanence {a b c k m : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hk : 0 < k) (hm : 0 < m) :
    (∀ z₀ : Fin 2 → ℝ, 0 < z₀ 0 → 0 < z₀ 1 →
      ∃ γ, IsForwardSolution (field a b c k m) γ ∧ γ 0 = z₀) ∧
    (∀ γ, IsForwardSolution (field a b c k m) γ → 0 < γ 0 0 → 0 < γ 0 1 → ∀ t, 0 ≤ t →
      0 < γ t 0 ∧ 0 < γ t 1 ∧ γ t 0 ≤ max (γ 0 0) 1 ∧ γ t 1 ≤ max (γ 0 1) 1) ∧
    (k < 1 / a - 1 → c < 1 → IsPermanent a b c k m) := by
  obtain ⟨hexists, hbounds, hperm⟩ :=
    dynamics_stability_saddleNode.1 a b c k m ha hb hc hk hm
  exact ⟨fun z₀ hx hy => hexists z₀ (Fin.forall_fin_two.2 ⟨hx.le, hy.le⟩),
    fun γ hγ hx hy => (hbounds γ hγ hx hy).1, hperm⟩

end Domains.Biology.Dynamics.AllelopathicPhytoplanktonFear
