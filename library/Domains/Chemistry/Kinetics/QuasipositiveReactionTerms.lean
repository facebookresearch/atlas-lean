/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Notation.Pi.Defs
public import Mathlib.Basic.Real.Basic

/-!
# Quasipositive reaction terms

The order on concentration vectors is pointwise, so `0 ≤ u` describes the closed nonnegative
orthant. The reaction map itself is defined on the whole space.
-/

@[expose] public section

namespace Domains.Chemistry.Kinetics.ReactionDiffusion

/-- **Quasipositive reaction terms.** For $m \ge 1$ species, a reaction map
$f : \mathbb{R}^m \to \mathbb{R}^m$ is quasipositive if, at every state $u$ with all
concentrations nonnegative, each species $i$ with $u_i = 0$ has $f_i(u) \ge 0$.
For one species this reduces to $f_1(0) \ge 0$. The restriction $m \ge 1$ excludes the
empty system, for which the condition would be vacuous.

Source:
- [J. Morgan and B. Q. Tang, *Boundedness for reaction-diffusion systems with Lyapunov functions
  and intermediate sum conditions*
  (§1, assumption (A2), p. 3106) (not read; unverified)][morgan2020boundedness].
- [K. Fellner, E. Latos and B. Q. Tang, *Global regularity and convergence to equilibrium of
  reaction-diffusion systems with nonlinear diffusion*
  (§1, condition (P), p. 958) (not read; unverified)][fellner2020globalregularity]. -/
def IsQuasipositive {m : ℕ} [_hm : NeZero m] (f : (Fin m → ℝ) → Fin m → ℝ) : Prop :=
  ∀ u : Fin m → ℝ, 0 ≤ u → ∀ i, u i = 0 → 0 ≤ f u i

end Domains.Chemistry.Kinetics.ReactionDiffusion
