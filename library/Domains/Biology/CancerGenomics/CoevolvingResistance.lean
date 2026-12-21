/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Topology.Compactness.Compact
public import MathlibExt.Analysis.Control.ReachableSets

/-!
# Cancer therapy models with co-evolving resistance

Thomsen and Dubbeldam's class of models of a tumour under chemotherapy: the tumour size `n` and
the mean drug-resistance trait `u` of its cells evolve under a time-varying drug dose `α(t)`,

  `u̇ = ε k(n) ∂ᵤ(b(u, α) - c(u) n)`,   `ṅ = n (b(u, α) - c(u) n)`,

where `b(u, a) = b₀(u) - a b₁(u)` is the per-capita growth rate at dose `a` (log-kill), `c` the
competition coefficient, `k` the evolutionary rate function and `ε` a small evolutionary rate.
Writing `x = (u, n)`, this module defines

* `Model`, its four functions `b₀`, `b₁`, `c` and `k`, and `Model.Hypotheses`, the smoothness and
  positivity conditions and the hypotheses H1–H4 of the source;
* `Model.growth` (`b`), `Model.landscape` (`h(u, a) = b(u, a) / c(u)`) and
  `Model.selectionGradient` (`∂ᵤ(b(u, a) - c(u) n)`);
* `Model.field`, the vector field `f(x, a)` of the full system, and `Model.reducedField`, the field
  `f̃(x, a)` of the reduced system, which under H1 is the full field divided by `k(n)` off the
  cemetery line `E = {n = 0}` (`cemetery`):
  `u̇ = ε ∂ᵤ(b(u, a) - c(u) n)`, `ṅ = (b(u, a) - c(u) n) / k̃(n)` with `k̃(n) = k(n) / n` under H1
  (`Model.kTilde`, extended by `k̃(0) = k'(0)`); under `Model.Hypotheses`, `E` is not a line of
  equilibria of the reduced fields;
* `Model.criticalDose` (`a⋆(u)`), given by its formula, and `Model.criticalLevel`
  (`h⋆(u) = h(u, a⋆(u))`): under `Model.Hypotheses`, `a⋆(u)` is the dose at which `u` is a
  critical point of `h(·, a)`, and, for `ε ≠ 0`, the equilibria of the reduced fields are the
  points `Model.equilibrium u = (u, h⋆(u))` at the dose `a⋆(u)`;
* `Model.feasibleTraits aMin aMax`, the traits `u` with `a⋆(u) ∈ [aMin, aMax]`, and
  `Model.IsHyperbolicRange aMin aMax`, the source's hyperbolic input range;
* `Model.curableSet`, the states of `X = ℝ × [0, ∞)` from which the reduced system can reach the
  cemetery line under some piecewise-constant dose schedule with values in `[aMin, aMax]`.

Reachable sets, controllable sets, orbits and stable and unstable sets of the fields `f(·, a)` and
`f̃(·, a)` are those of `MathlibExt.Analysis.Control`.

## Conventions

* The full system lives on `X = ℝ × [0, ∞)`, the reduced one on `ℝ²`; states are pairs `(u, n)`,
  so `x.1` is the trait and `x.2` the tumour size. The fields are defined on all of `ℝ²`, with `k`
  extended to `n < 0` arbitrarily, as in the source.
* Doses are real numbers; the input range `A = [a₋, a₊]` of the source is `Icc aMin aMax`.
* `a⋆` is given by its formula
  `a⋆(u) = (b₀'(u) c(u) - b₀(u) c'(u)) / (b₁'(u) c(u) - b₁(u) c'(u))`, which Lean evaluates for
  any model (as `0` where the denominator vanishes). Under `Model.Hypotheses` the denominator is
  negative (by H2, H3 and `c > 0`), `a⋆(u)` is the unique solution `a` of `∂ᵤ h(u, a) = 0`, and,
  for `ε ≠ 0`, `f̃((u, n), a) = 0` exactly when `a = a⋆(u)` and `n = h⋆(u)`. So the equilibria of
  the reduced fields form the graph `P = {((u, h⋆(u)), a⋆(u))}` and the feasible equilibria
  `P_A = {(x, a) ∈ P | a ∈ A}` are the image of `feasibleTraits aMin aMax` under the continuous map
  `u ↦ ((u, h⋆(u)), a⋆(u))`, a homeomorphism onto its image (its inverse is the first coordinate).
  The connected components of `P_A` are thus the images of those of `feasibleTraits aMin aMax`, and
  their endpoints the images of the endpoints.
* Under `Model.Hypotheses` and for `ε > 0`, the equilibrium `(u, h⋆(u))` of `f̃(·, a⋆(u))` is a
  stable node when `a⋆'(u) > 0` and a saddle when `a⋆'(u) < 0`, and is non-hyperbolic when
  `a⋆'(u) = 0`, since the linearisation of `f̃` there has eigenvalues `-c(u) / k̃(h⋆(u)) < 0` and
  `ε λ₂(u) a⋆'(u)` with `λ₂(u) < 0` (Lemma 2 of the source).
* Reachable sets, orbits and stable and unstable sets are taken over all solutions, as in
  `MathlibExt.Analysis.Control`. Under `Model.Hypotheses` solutions are unique: the full fields
  are `C¹`, `k̃` is continuous and positive, and the reduced fields are `C¹` off the cemetery
  line, while through it the change of variable `z = ∫₀ⁿ k̃` turns them into the `C¹` fields
  `u̇ = ε ∂ᵤ(b(u, a) - c(u) N(z))`, `ż = b(u, a) - c(u) N(z)`, with `N` the inverse of
  `n ↦ ∫₀ⁿ k̃`. So these sets are the source's flow-based objects.

## References

* F. J. Thomsen and J. L. A. Dubbeldam, "Controllability in a class of cancer therapy models with
  co-evolving resistance", *Discrete Contin. Dyn. Syst. Ser. B* 32 (2026), 40–64,
  <https://doi.org/10.3934/dcdsb.2025121>, Section 2 (the model (1) and the hypotheses H1–H4)
  and Section 3 (the cemetery state (5), the reduced system (6), the curable states (8) and the
  equilibria (9)). Lemmas, definitions and theorems are numbered as in the preprint,
  arXiv:2503.07533v1, where Lemma 2 classifies the equilibria and Definition 2 defines a
  hyperbolic input range; the published article numbers them within sections.
-/

open Set Filter Topology
open scoped ContDiff

@[expose] public section

namespace Domains.Biology.CancerGenomics.CoevolvingResistance

/-- **Cancer model with co-evolving resistance.** The four functions of Thomsen and Dubbeldam's
model: the intrinsic growth rate `b₀(u)` and the drug efficacy `b₁(u)` at resistance trait `u`,
which give the growth rate `b(u, a) = b₀(u) - a b₁(u)` at dose `a`, the competition coefficient
`c(u)`, and the evolutionary rate function `k(n)` of the tumour size `n`. Their conditions are
`Model.Hypotheses`. -/
structure Model where
  /-- Intrinsic growth rate `b₀(u)` at trait `u`. -/
  b₀ : ℝ → ℝ
  /-- Drug efficacy `b₁(u)` at trait `u`. -/
  b₁ : ℝ → ℝ
  /-- Competition coefficient `c(u)` at trait `u`. -/
  c : ℝ → ℝ
  /-- Evolutionary rate function `k(n)` at tumour size `n`. -/
  k : ℝ → ℝ

/-- **Cemetery state.** The line `E = {(u, 0) | u ∈ ℝ}` of states with no tumour cells, a line of
equilibria of the full system (by H1, `k(0) = 0`) and the cure set. -/
def cemetery : Set (ℝ × ℝ) := {x | x.2 = 0}

namespace Model

variable (M : Model)

/-- **Growth rate.** The per-capita growth rate `b(u, a) = b₀(u) - a b₁(u)` at trait `u` and dose
`a` (H2, the log-kill hypothesis). -/
def growth (u a : ℝ) : ℝ := M.b₀ u - a * M.b₁ u

/-- **Fitness landscape.** `h(u, a) = b(u, a) / c(u)`, the carrying capacity at trait `u` and dose
`a`, whose maxima in `u` the trait chases. -/
noncomputable def landscape (u a : ℝ) : ℝ := M.growth u a / M.c u

/-- **Selection gradient.** `∂ᵤ(b(u, a) - c(u) n)`, the derivative in the trait of the per-capita
growth rate `b(u, a) - c(u) n` at the state `x = (u, n)` and dose `a`. -/
noncomputable def selectionGradient (a : ℝ) (x : ℝ × ℝ) : ℝ :=
  deriv (fun v => M.growth v a - M.c v * x.2) x.1

/-- **Vector field of the full system.** At the state `x = (u, n)` and dose `a`,
`f(x, a) = (ε k(n) ∂ᵤ(b(u, a) - c(u) n), n (b(u, a) - c(u) n))`, the right-hand side of the system
(1) of Thomsen and Dubbeldam with evolutionary rate `ε`. -/
noncomputable def field (ε a : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (ε * M.k x.2 * M.selectionGradient a x, x.2 * (M.growth x.1 a - M.c x.1 * x.2))

/-- **Reduced rate function.** The slope of `k` from `0` (`dslope`):
`k̃(n) = (k(n) - k(0)) / n` for `n ≠ 0`, and `k̃(0) = k'(0)`. Under H1 (`k(0) = 0`) it is
`k(n) / n` for `n ≠ 0`, and under `Model.Hypotheses` it is continuous and positive. -/
noncomputable def kTilde : ℝ → ℝ := dslope M.k 0

/-- **Vector field of the reduced system.** At the state `x = (u, n)` and dose `a`,
`f̃(x, a) = (ε ∂ᵤ(b(u, a) - c(u) n), (b(u, a) - c(u) n) / k̃(n))`, the system (6) of Thomsen and
Dubbeldam. Under H1, the full field is `k(n) f̃` off the cemetery line. Under `Model.Hypotheses`,
the line no longer consists of equilibria of `f̃`, and `k(n) > 0` for `n > 0`, so in `n > 0` the
two systems have the same trajectories up to a change of time that keeps its direction (up to a
first hit of the cemetery line, Lemma 1 of the source); below the line, where `k(n) < 0`, it
reverses it. -/
noncomputable def reducedField (ε a : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (ε * M.selectionGradient a x, (M.growth x.1 a - M.c x.1 * x.2) / M.kTilde x.2)

/-- **Critical dose.** `a⋆(u) = (b₀'(u) c(u) - b₀(u) c'(u)) / (b₁'(u) c(u) - b₁(u) c'(u))` (`0`
where the denominator vanishes, by Lean's convention). Under `Model.Hypotheses` the denominator is
negative (by H2, H3 and `c > 0`), and `a⋆(u)` is the dose at which `u` is a critical point of the
landscape `h(·, a)`: `∂ᵤ h(u, a) = 0` exactly when `a = a⋆(u)`. -/
noncomputable def criticalDose (u : ℝ) : ℝ :=
  (deriv M.b₀ u * M.c u - M.b₀ u * deriv M.c u) / (deriv M.b₁ u * M.c u - M.b₁ u * deriv M.c u)

/-- **Equilibrium level.** `h⋆(u) = h(u, a⋆(u))`. Under `Model.Hypotheses` it is the tumour size
of the equilibrium with trait `u` (`Model.equilibrium`). -/
noncomputable def criticalLevel (u : ℝ) : ℝ := M.landscape u (M.criticalDose u)

/-- **Equilibrium with trait `u`.** The state `(u, h⋆(u))`. Under `Model.Hypotheses` it is an
equilibrium of the reduced field `f̃(·, a⋆(u))`, and, for `ε ≠ 0`, every equilibrium of a reduced
field `f̃(·, a)` is of this form with `a⋆(u) = a`. -/
noncomputable def equilibrium (u : ℝ) : ℝ × ℝ := (u, M.criticalLevel u)

/-- **Hypotheses of the model.** The conditions of Thomsen and Dubbeldam (Section 2) on the
model's functions:

* `b₀`, `b₁` and `c` are smooth, `c` is positive, and `k` is `C¹`;
* H1: `k⁻¹(0) = {0}` and `k'(0) > 0` (the trait evolves only while cells are present);
* H2: `b₁(u) > 0` and `b₁'(u) < 0` (log-kill, with an efficacy that decreases with resistance;
  the affine form `b(u, a) = b₀(u) - a b₁(u)` is `Model.growth`);
* H3: `c'(u) / c(u) > b₁'(u) / b₁(u)` for all `u` (fitness maxima shift toward higher resistance
  as the dose increases);
* H4: for every dose `a`, the landscape `h(·, a)` has finitely many critical points (so each is
  isolated), and for every dose `a ≥ 0`, `h(u, a) → -∞` as `|u| → ∞`. -/
structure Hypotheses : Prop where
  /-- `b₀` is smooth. -/
  contDiff_b₀ : ContDiff ℝ ∞ M.b₀
  /-- `b₁` is smooth. -/
  contDiff_b₁ : ContDiff ℝ ∞ M.b₁
  /-- `c` is smooth. -/
  contDiff_c : ContDiff ℝ ∞ M.c
  /-- `c` is positive. -/
  c_pos : ∀ u, 0 < M.c u
  /-- `k` is `C¹`. -/
  contDiff_k : ContDiff ℝ 1 M.k
  /-- H1: `k` vanishes exactly at `0`. -/
  k_preimage_zero : M.k ⁻¹' {0} = {0}
  /-- H1: `k'(0) > 0`. -/
  deriv_k_zero_pos : 0 < deriv M.k 0
  /-- H2: the drug efficacy is positive. -/
  b₁_pos : ∀ u, 0 < M.b₁ u
  /-- H2: the drug efficacy decreases with resistance. -/
  deriv_b₁_neg : ∀ u, deriv M.b₁ u < 0
  /-- H3: `c'(u) / c(u) > b₁'(u) / b₁(u)`. -/
  deriv_b₁_div_lt : ∀ u, deriv M.b₁ u / M.b₁ u < deriv M.c u / M.c u
  /-- H4: the landscape `h(·, a)` has finitely many critical points, for every dose `a`. -/
  finite_critical : ∀ a : ℝ, {u | deriv (fun v => M.landscape v a) u = 0}.Finite
  /-- H4: the landscape `h(·, a)` tends to `-∞` as `|u| → ∞`, for every dose `a ≥ 0`. -/
  tendsto_landscape : ∀ a : ℝ, 0 ≤ a → Tendsto (fun u => M.landscape u a) (cocompact ℝ) atBot

/-- **Feasible traits.** The traits `u` with `a⋆(u) ∈ [aMin, aMax]`. Under `Model.Hypotheses`
these are the traits whose equilibrium `(u, h⋆(u))` belongs to a dose of the input range
`[aMin, aMax]`, and, for `ε ≠ 0`, their image under `u ↦ ((u, h⋆(u)), a⋆(u))` is the set `P_A` of
all feasible equilibria of the reduced fields, whose connected components are the images of
those of this set. -/
noncomputable def feasibleTraits (aMin aMax : ℝ) : Set ℝ := M.criticalDose ⁻¹' Icc aMin aMax

/-- **Hyperbolic input range.** `a⋆'(u) ≠ 0` whenever `a⋆(u) = aMin` or `a⋆(u) = aMax`. The input
range `[aMin, aMax]` is hyperbolic (Definition 2 of Thomsen and Dubbeldam) if every equilibrium of
the extreme reduced fields `f̃(·, aMin)` and `f̃(·, aMax)` is hyperbolic. Under `Model.Hypotheses`
and for `ε > 0`, the equilibria of `f̃(·, a)` are the points `(u, h⋆(u))` with `a⋆(u) = a`, and
such a point is hyperbolic exactly when `a⋆'(u) ≠ 0` (Lemma 2), whatever `ε > 0`; so for such a
model this condition says that the range is hyperbolic. -/
def IsHyperbolicRange (aMin aMax : ℝ) : Prop :=
  ∀ u, (M.criticalDose u = aMin ∨ M.criticalDose u = aMax) → deriv M.criticalDose u ≠ 0

/-- **Curable states.** The states `x` of the state space `X = ℝ × [0, ∞)` of the full system from
which the reduced system reaches the cemetery line under some piecewise-constant dose schedule
with values in `[aMin, aMax]`: `S = {x ∈ X | Γ̃(x) ∩ E ≠ ∅}` (equation (8) of Thomsen and
Dubbeldam), where `Γ̃(x)` is the reachable set of the reduced fields `f̃(·, a)`,
`a ∈ [aMin, aMax]`, which run on all of `ℝ²`. -/
noncomputable def curableSet (ε aMin aMax : ℝ) : Set (ℝ × ℝ) :=
  {x | 0 ≤ x.2 ∧ (MathlibExt.Analysis.Control.reachableSet (M.reducedField ε) (Icc aMin aMax) x ∩
    cemetery).Nonempty}

end Model

end Domains.Biology.CancerGenomics.CoevolvingResistance
