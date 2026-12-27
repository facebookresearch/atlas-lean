/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.NeuralNetworks.DiscriminatorySigmoidal

/-! # Cybenko's universal approximation theorem (wanted statement)

For `1 ≤ n`, on the unit cube `I_n = [0, 1]^n`: every continuous discriminatory activation gives
finite single-hidden-layer superpositions that approximate every continuous function on `I_n`
uniformly; every bounded measurable sigmoidal activation is discriminatory; and so every continuous
sigmoidal activation has the same approximation property. The sigmoidal and discriminatory
predicates and the superpositions are those that `discriminatorySigmoidalDefs n hn` bundles.

## References

* [G. Cybenko, *Approximation by superpositions of a sigmoidal function*][cybenko1989approximation]
  (not read; unverified)
-/

namespace Cslib.MachineLearning.Cybenko

/-- **Cybenko's universal approximation theorem.** Let $n \ge 1$ be an integer, let
$I_n = [0, 1]^n \subseteq \mathbb{R}^n$ be the unit cube with its Borel $\sigma$-algebra, and write
$y^\top x = \sum_{i=1}^{n} y_i x_i$. A function $\sigma : \mathbb{R} \to \mathbb{R}$ is sigmoidal
when $\sigma(t) \to 1$ as $t \to +\infty$ and $\sigma(t) \to 0$ as $t \to -\infty$. It is
discriminatory on $I_n$ when every finite signed Borel measure $\mu$ on $I_n$ with the following
property is the zero measure: for all $y \in \mathbb{R}^n$ and $\theta \in \mathbb{R}$, the ridge
function $x \mapsto \sigma(y^\top x + \theta)$ is integrable with respect to the total variation
$|\mu|$ of $\mu$, and $\int_{I_n} \sigma(y^\top x + \theta) \, d\mu(x) = 0$. A finite
single-hidden-layer superposition of $\sigma$ is a function $G : I_n \to \mathbb{R}$ for which there
are an integer $N \ge 1$, real numbers $\alpha_1, \dots, \alpha_N$ and $\theta_1, \dots, \theta_N$,
and vectors $y_1, \dots, y_N \in \mathbb{R}^n$ such that
$G(x) = \sum_{j=1}^{N} \alpha_j \, \sigma(y_j^\top x + \theta_j)$ for every $x \in I_n$. Then:

1. **Discriminatory criterion.** If $\sigma$ is continuous and discriminatory on $I_n$, then for
   every continuous function $f : I_n \to \mathbb{R}$ and every $\varepsilon > 0$ there is a finite
   single-hidden-layer superposition $G$ of $\sigma$ with $|f(x) - G(x)| < \varepsilon$ for every
   $x \in I_n$. In other words, these superpositions are dense in $C(I_n)$ for the uniform norm
   $\|g\|_\infty = \sup_{x \in I_n} |g(x)|$.
2. **Sigmoidal activations.** Every sigmoidal function $\sigma$ that is Borel measurable and
   bounded (there is a real $C$ with $|\sigma(t)| \le C$ for every real $t$) is discriminatory on
   $I_n$.
3. **Continuous sigmoidal activations.** If $\sigma$ is continuous and sigmoidal, then for every
   continuous function $f : I_n \to \mathbb{R}$ and every $\varepsilon > 0$ there is a finite
   single-hidden-layer superposition $G$ of $\sigma$ with $|f(x) - G(x)| < \varepsilon$ for every
   $x \in I_n$.

Source: [G. Cybenko, *Approximation by superpositions of a sigmoidal function*, Mathematics of
Control, Signals, and Systems 2(4) (1989), 303–314 (Lemma 1, Theorem 1 and
Theorem 2)][cybenko1989approximation] (not read; unverified). -/
theorem_wanted cybenko_universal_approximation (n : ℕ) (hn : 1 ≤ n) :
    let D := (discriminatorySigmoidalDefs n hn).1
    (∀ σ : ℝ → ℝ, Continuous σ → D.IsDiscriminatory σ →
      ∀ (f : C(↥(CSLibExt.MachineLearning.NeuralNetworks.unitCube n), ℝ)) (ε : ℝ), 0 < ε →
        ∃ G ∈ D.singleHiddenLayerSuperpositions σ, ∀ x, |f x - G x| < ε) ∧
    (∀ σ : ℝ → ℝ, Measurable σ → (∃ C : ℝ, ∀ t, |σ t| ≤ C) → D.IsSigmoidal σ →
      D.IsDiscriminatory σ) ∧
    (∀ σ : ℝ → ℝ, Continuous σ → D.IsSigmoidal σ →
      ∀ (f : C(↥(CSLibExt.MachineLearning.NeuralNetworks.unitCube n), ℝ)) (ε : ℝ), 0 < ε →
        ∃ G ∈ D.singleHiddenLayerSuperpositions σ, ∀ x, |f x - G x| < ε)

end Cslib.MachineLearning.Cybenko
