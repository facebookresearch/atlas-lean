/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Defs.Unbundled

@[expose] public section

namespace WantedExt.Biology.FeatureBasedNeuronFittingWanted

/-- **Pareto dominance.** For $M$ objectives $f_1, \dots, f_M$ assigning a real-valued error to
each parameter set, $x_1$ dominates $x_2$ when $f_j(x_1) \le f_j(x_2)$ for every $j$ and
$f_k(x_1) < f_k(x_2)$ for at least one $k$. -/
def Dominates {X : Type*} {M : ℕ} (f : Fin M → X → ℝ) (x₁ x₂ : X) : Prop :=
  (∀ j, f j x₁ ≤ f j x₂) ∧ ∃ k, f k x₁ < f k x₂

/-- **Pareto dominance of neuron-model fits is a strict partial order.** For $M$ objectives
$f_1, \dots, f_M$ assigning a real-valued error to each parameter set, Pareto dominance (every
error no larger, and at least one error strictly smaller) is irreflexive, so no parameter set
dominates itself, and transitive: if $x_1$ dominates $x_2$ and $x_2$ dominates $x_3$ then $x_1$
dominates $x_3$.

Source: S. Druckmann, Y. Banitt, A. Gidon, F. Schürmann, H. Markram, I. Segev, "A novel
multiple objective optimization framework for constraining conductance-based neuron models by
experimental data", Frontiers in Neuroscience 1 (2007), Methods (Eqs. 1–2, "Feature-based error
functions"), https://doi.org/10.3389/neuro.01.1.1.001.2007. -/
public theorem_wanted paretoDominance_strictPartialOrder :
    ∀ {X : Type*} {M : ℕ} (f : Fin M → X → ℝ),
      Std.Irrefl (Dominates f) ∧ IsTrans X (Dominates f)

end WantedExt.Biology.FeatureBasedNeuronFittingWanted
