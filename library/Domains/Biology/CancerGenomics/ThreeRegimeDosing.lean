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
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FunProp

/-!
# Pointwise dosing with Michaelis–Menten pharmacodynamics

Kidane, Motayed and Wang (2026) treat a tumor–immune model under chemotherapy `u` and
immunotherapy `v` acting through the saturating maps `u/(1+u)` and `v/(1+v)`, with linear
exposure penalties. At a fixed time, the Hamiltonian depends on each dose only through the
channel objective `a w + φ w/(1+w)` of that dose. Minimizing the two channel objectives separately
gives a joint minimizer on the admissible dose rectangle.

## References

* [B. S. Kidane, M. S. H. Motayed and S. Wang, *Optimal chemo–immunotherapy scheduling: A hybrid
  QPSO–SQP approach with Michaelis–Menten pharmacodynamics* (pp. 280–302)][kidane2026optimal].
* [B. S. Kidane, M. S. H. Motayed and S. Wang, *Optimal chemo-immunotherapy scheduling: A hybrid
  QPSO-SQP approach with Michaelis-Menten pharmacodynamics* (arXiv v1, §3.1,
  Proposition 1)][kidane2026optimalv1].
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

end

namespace WantedExt.Biology.ThreeRegimeDosingWanted

open Domains.Biology.CancerGenomics.ThreeRegimeDosing

-- The denominator is nonzero at every admissible dose, so the second derivative formula
-- for the saturating objective is an actual derivative of its first derivative there.
private theorem hasDerivAt_deriv_saturating (a φ : ℝ) {q : ℝ} (hq : 1 + q ≠ 0) :
    HasDerivAt (deriv fun w : ℝ ↦ a * w + φ * (w / (1 + w))) (-2 * φ / (1 + q) ^ 3) q := by
  have h : ContDiffAt ℝ 2 (fun w : ℝ ↦ a * w + φ * (w / (1 + w))) q := by fun_prop
  rw [← Real.deriv_deriv_saturating a φ hq]
  exact (h.derivWithin (m := 1) le_rfl).differentiableAt_one.hasDerivAt

-- Put the channel objective in the form used by the scalar minimization lemmas.
private theorem channelMinimizerSpec {a m : ℝ} (φ : ℝ) (ha : 0 < a) (hm : 0 ≤ m) :
    ChannelMinimizerSpec a φ m := by
  have hobj : channelObjective a φ = fun w ↦ a * w + φ * (w / (1 + w)) :=
    funext fun w ↦ by simp only [channelObjective, mul_div_assoc]
  rw [ChannelMinimizerSpec, hobj]
  have hw := Real.saturatingArgmin_mem_Icc (b := φ) ha hm
  have hmin := (Real.isMinOn_saturating_iff (b := φ) ha hm hw).2 rfl
  refine ⟨hw, hmin, Real.saturatingArgmin_of_neg_le, ?_, Real.saturatingArgmin_of_le ha hm, ?_⟩
  · rintro ⟨hlo, hhi⟩
    obtain ⟨heq, hmem, hstat, hpos⟩ := Real.saturatingArgmin_interior ha hm hlo hhi
    have hd := Real.hasDerivAt_saturating a φ (add_pos_of_pos_of_nonneg one_pos hw.1).ne'
    exact ⟨heq, hmem, hstat ▸ hd.differentiableAt.hasDerivAt,
      hpos _ (neg_one_lt_zero.trans hmem.1), hmin.isLocalMinOn,
      fun _ hq ↦ (Real.isLocalMinOn_saturating_iff ha hm hq).1⟩
  · intro q hq
    have hden := (add_pos_of_pos_of_nonneg one_pos hq.1).ne'
    exact ⟨Real.hasDerivAt_saturating a φ hden, hasDerivAt_deriv_saturating a φ hden⟩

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
public theorem three_regime_pointwise_minimizers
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
      ((Set.Icc 0 uMax) ×ˢ (Set.Icc 0 vMax)) (uStar, vStar) := by
  intro Φu Φv uStar vStar
  have hu := channelMinimizerSpec Φu hA huMax
  have hv := channelMinimizerSpec Φv hB hvMax
  refine ⟨hu, hv, ⟨hu.1, hv.1⟩, isMinOn_iff.2 fun dose hdose ↦ ?_⟩
  exact add_le_add (add_le_add le_rfl (isMinOn_iff.1 hu.2.1 dose.1 hdose.1))
    (isMinOn_iff.1 hv.2.1 dose.2 hdose.2)

end WantedExt.Biology.ThreeRegimeDosingWanted
