/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.NeuralNetworks.BarronSpace
public import Mathlib.MeasureTheory.VectorMeasure.Integral

/-! # Discriminatory and sigmoidal activation functions

A function `σ : ℝ → ℝ` is sigmoidal when `σ t → 1` as `t → +∞` and `σ t → 0` as `t → -∞`. It is
discriminatory on the unit cube `I_n = [0, 1]^n` when every finite signed Borel measure `μ` on
`I_n` such that each ridge function `x ↦ σ (yᵀx + θ)` is integrable with respect to the total
variation of `μ` and has `μ`-integral zero is the zero measure. Its finite single-hidden-layer
superpositions on `I_n` are the functions `x ↦ ∑ j, α j * σ (y j ᵀx + θ j)` with at least one
term.

## Main definitions

* `IsSigmoidal`, `IsDiscriminatory` and `singleHiddenLayerSuperpositions`: the three notions, in
  every dimension `n`, `n = 0` included (`I_0` is a single point).
* `discriminatorySigmoidalDefs`: for `1 ≤ n`, the three notions bundled as a
  `DiscriminatorySigmoidalData n`, with the equivalences that characterize them.

## Implementation notes

`discriminatorySigmoidalDefs` keeps the name, statement, binder names and docstring of the
placeholder it realizes, so that its page keeps its link. `ridgeFunction` and
`DiscriminatorySigmoidalData` move here unchanged, so their pages keep their links too; the three
fields of `DiscriminatorySigmoidalData` carry no docstrings, as before.
`discriminatorySigmoidalDefs` keeps the hypothesis `1 ≤ n` of the statement of its page; its value
does not use it.
-/

@[expose] public section

namespace Cslib.MachineLearning.Cybenko

open MeasureTheory Filter Topology

/-- Ridge function `x ↦ σ (yᵀx + θ)` on the unit cube, where `yᵀx = ∑ i, y i * x i`.

Source: G. Cybenko, *Approximation by superpositions of a sigmoidal function*,
Mathematics of Control, Signals, and Systems 2(4) (1989), Section 2,
`https://doi.org/10.1007/BF02551274`. -/
public def ridgeFunction (σ : ℝ → ℝ) (n : ℕ) (y : Fin n → ℝ) (θ : ℝ) :
    ↥(CSLibExt.MachineLearning.NeuralNetworks.unitCube n) → ℝ :=
  fun x => σ ((∑ i, y i * (x : Fin n → ℝ) i) + θ)

/-- Bundle of the three Section 2 notions: the sigmoidal predicate, the
discriminatory predicate on `I_n`, and finite single-hidden-layer
superpositions. Specified by `discriminatorySigmoidalDefs`. -/
public structure DiscriminatorySigmoidalData (n : ℕ) where
  IsSigmoidal : (ℝ → ℝ) → Prop
  IsDiscriminatory : (ℝ → ℝ) → Prop
  singleHiddenLayerSuperpositions :
    (ℝ → ℝ) → Set (↥(CSLibExt.MachineLearning.NeuralNetworks.unitCube n) → ℝ)

attribute [nolint docBlame] DiscriminatorySigmoidalData.IsSigmoidal
  DiscriminatorySigmoidalData.IsDiscriminatory
  DiscriminatorySigmoidalData.singleHiddenLayerSuperpositions

/-- **Sigmoidal function.** A function $\sigma : \mathbb{R} \to \mathbb{R}$ is sigmoidal when
$\sigma(t) \to 1$ as $t \to +\infty$ and $\sigma(t) \to 0$ as $t \to -\infty$.

Source: derived here. -/
def IsSigmoidal (σ : ℝ → ℝ) : Prop :=
  Tendsto σ atTop (𝓝 1) ∧ Tendsto σ atBot (𝓝 0)

/-- **Discriminatory function on the unit cube.** Let $n$ be a natural number and let
$I_n = [0, 1]^n \subseteq \mathbb{R}^n$ be the unit cube, with its Borel $\sigma$-algebra
($I_0$ is a single point). A function $\sigma : \mathbb{R} \to \mathbb{R}$ is discriminatory on
$I_n$ when every finite signed Borel measure $\mu$ on $I_n$ with the following property is the
zero measure: for all $y \in \mathbb{R}^n$ and $\theta \in \mathbb{R}$, the ridge function
$x \mapsto \sigma(y^\top x + \theta)$ is integrable with respect to the total variation $|\mu|$
of $\mu$, and $\int_{I_n} \sigma(y^\top x + \theta) \, d\mu(x) = 0$. Here
$y^\top x = \sum_{i=1}^{n} y_i x_i$.

Source: derived here. -/
def IsDiscriminatory (n : ℕ) (σ : ℝ → ℝ) : Prop :=
  ∀ μ : SignedMeasure ↥(CSLibExt.MachineLearning.NeuralNetworks.unitCube n),
    (∀ y : Fin n → ℝ, ∀ θ : ℝ, μ.Integrable (ridgeFunction σ n y θ)) →
    (∀ y : Fin n → ℝ, ∀ θ : ℝ, ∫ᵛ x, ridgeFunction σ n y θ x ∂<•μ = 0) →
    μ = 0

/-- **Finite single-hidden-layer superpositions.** Let $n$ be a natural number, let
$I_n = [0, 1]^n \subseteq \mathbb{R}^n$ be the unit cube ($I_0$ is a single point) and let
$\sigma : \mathbb{R} \to \mathbb{R}$. This is the set of the functions $G : I_n \to \mathbb{R}$
for which there are an integer $N \ge 1$, real numbers $\alpha_1, \dots, \alpha_N$ and
$\theta_1, \dots, \theta_N$, and vectors $y_1, \dots, y_N \in \mathbb{R}^n$ such that
$G(x) = \sum_{j=1}^{N} \alpha_j \, \sigma(y_j^\top x + \theta_j)$ for every $x \in I_n$, where
$y^\top x = \sum_{i=1}^{n} y_i x_i$.

Source: derived here. -/
def singleHiddenLayerSuperpositions (n : ℕ) (σ : ℝ → ℝ) :
    Set (↥(CSLibExt.MachineLearning.NeuralNetworks.unitCube n) → ℝ) :=
  {G | ∃ (N : ℕ) (_ : 1 ≤ N) (α θ : Fin N → ℝ) (y : Fin N → Fin n → ℝ),
    ∀ x, G x = ∑ j, α j * ridgeFunction σ n (y j) (θ j) x}

-- `hn` keeps the hypothesis `1 ≤ n` of the page's statement, which the value does not use: it
-- bundles `IsSigmoidal`, `IsDiscriminatory n` and `singleHiddenLayerSuperpositions n`, which are
-- defined for every `n`.
set_option linter.unusedVariables false in
/-- **Sigmoidal, discriminatory, and single-hidden-layer superposition
definitions.** `IsSigmoidal σ` holds iff `σ t → 1` as `t → +∞` and `σ t → 0`
as `t → -∞`. `IsDiscriminatory σ` holds iff every finite signed regular Borel
measure `μ` on `I_n` for which all ridge integrals exist, and which annihilates
every ridge function, is the zero measure. `M(I_n)` is rendered as
`SignedMeasure` on the cube: finiteness is automatic since signed measures are
real-valued, regularity is automatic on the compact cube, and the integrability
hypothesis discharges "for which the integrals exist" (hence almost-everywhere
strong measurability with respect to the total variation of μ).
`singleHiddenLayerSuperpositions σ` is the set of all `G : I_n → ℝ` of the form
`G x = ∑ j, α j * σ (y j ᵀx + θ j)` with `N ≥ 1`. Standing hypothesis `1 ≤ n`
from the page.

Source: G. Cybenko, *Approximation by superpositions of a sigmoidal function*,
Mathematics of Control, Signals, and Systems 2(4) (1989), Section 2,
`https://doi.org/10.1007/BF02551274`. -/
@[nolint unusedArguments]
public def discriminatorySigmoidalDefs (n : ℕ) (hn : 1 ≤ n) :
    { D : DiscriminatorySigmoidalData n //
      (∀ σ : ℝ → ℝ, D.IsSigmoidal σ ↔
        (Tendsto σ atTop (𝓝 1) ∧ Tendsto σ atBot (𝓝 0))) ∧
      (∀ σ : ℝ → ℝ, D.IsDiscriminatory σ ↔
        ∀ μ : SignedMeasure ↥(CSLibExt.MachineLearning.NeuralNetworks.unitCube n),
          (∀ y : Fin n → ℝ, ∀ θ : ℝ, μ.Integrable (ridgeFunction σ n y θ)) →
          (∀ y : Fin n → ℝ, ∀ θ : ℝ,
            ∫ᵛ x, ridgeFunction σ n y θ x ∂<•μ = 0) →
          μ = 0) ∧
      (∀ (σ : ℝ → ℝ) (G : ↥(CSLibExt.MachineLearning.NeuralNetworks.unitCube n) → ℝ),
        G ∈ D.singleHiddenLayerSuperpositions σ ↔
          ∃ (N : ℕ) (_ : 1 ≤ N) (α θ : Fin N → ℝ) (y : Fin N → Fin n → ℝ),
            ∀ x, G x = ∑ j, α j * ridgeFunction σ n (y j) (θ j) x) } :=
  ⟨⟨IsSigmoidal, IsDiscriminatory n, singleHiddenLayerSuperpositions n⟩,
    fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩

end Cslib.MachineLearning.Cybenko
