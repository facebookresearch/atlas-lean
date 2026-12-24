/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Phylogenetics.BranchLengthTree
public import Domains.Biology.Phylogenetics.IndependentContrasts
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Felsenstein's phylogenetically independent contrasts

A continuous character evolves along the branches of a rooted binary tree with positive branch
lengths by independent Brownian motions with rate $\sigma^2$, starting from a value $\mu$ at the
root. Felsenstein's pruning algorithm computes from the leaf values one standardized contrast per
internal node. This module states, as a target, that these contrasts are independent normal
variables with mean $0$ and variance $\sigma^2$.

The law of the leaf values and the pruning recursion are defined in
`Domains.Biology.Phylogenetics.IndependentContrasts`.

## Main statements

* `map_contrasts_leafLaw`: the contrasts are independent normal variables with mean $0$ and
  variance $\sigma^2$.

## References

* J. Felsenstein, *Phylogenies and the comparative method*, Amer. Nat. 125 (1985), 1–15,
  https://doi.org/10.1086/284325.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace WantedExt.Biology.PhylogeneticComparativeMethodsWanted

open Cslib.Bioinformatics.Phylogenetics (BranchLengthTree)
open Domains.Biology.Phylogenetics.IndependentContrasts

variable {Lf : Type*}

/-- **Felsenstein's phylogenetically independent contrasts, as a statement to prove.** Let $T$ be
a rooted binary tree with $n$ leaves and with every branch of positive length, and number the
leaves from left to right: at every internal node, the leaves below its left child come before
those below its right child. Let $\sigma^2 \ge 0$ and $\mu \in \mathbb R$.

Let the leaf values $X \in \mathbb R^n$ have the law of Brownian motion on $T$ with rate
$\sigma^2$ started at $\mu$: $X = (\mu + Y_1, \dots, \mu + Y_n)$, where the law $P_T$ of
$Y = (Y_1, \dots, Y_n)$ is defined recursively. When $T$ is a single leaf, $P_T$ is the point
mass at $0$. When the root of $T$ has a left subtree $T_1$ on a branch of length $a$ and a right
subtree $T_2$ on a branch of length $b$, $P_T$ is the joint law of the values $Z_1 + Y'_i$ at the
leaves of $T_1$ followed by the values $Z_2 + Y''_j$ at the leaves of $T_2$, where $Z_1$, $Y'$,
$Z_2$ and $Y''$ are independent, $Z_1$ and $Z_2$ are normal with mean $0$ and variances
$\sigma^2 a$ and $\sigma^2 b$, and $Y'$ and $Y''$ have the laws $P_{T_1}$ and $P_{T_2}$. A normal
law with variance $0$ is the point mass at its mean.

Felsenstein's pruning algorithm assigns to every subtree $S$ of $T$, made of a node and all the
nodes below it, a lengthening $\delta(S)$ of the branch above it and an estimate $\hat X(S)$ of
the value at its root. When $S$ is the leaf $i$, $\delta(S) = 0$ and $\hat X(S) = X_i$. When the
root of $S$ has a left subtree $S_1$ on a branch of length $c$ and a right subtree $S_2$ on a
branch of length $d$, put $v_1 = c + \delta(S_1)$ and $v_2 = d + \delta(S_2)$; then

$$\delta(S) = \frac{v_1 v_2}{v_1 + v_2}, \qquad
\hat X(S) = \frac{v_2 \hat X(S_1) + v_1 \hat X(S_2)}{v_1 + v_2},$$

and the standardized contrast of the root of $S$ is

$$C(S) = \frac{\hat X(S_1) - \hat X(S_2)}{\sqrt{v_1 + v_2}}.$$

Then the contrasts $C(S)$ of the internal nodes of $T$, listed in postorder (at every internal
node, those below its left child, then those below its right child, then its own), are
independent normal random variables with mean $0$ and variance $\sigma^2$: their joint law is the
product, over the internal nodes of $T$, of the normal law with mean $0$ and variance $\sigma^2$.

Source: J. Felsenstein, *Phylogenies and the comparative method*, Amer. Nat. 125 (1985), 1–15,
https://doi.org/10.1086/284325, credited for $\sigma^2 > 0$ only. On p. 8 the character undergoes
Brownian motion independently along each lineage, its change over a time $v$ being normal with
mean $0$ and variance proportional to $v$. Steps (1)–(4) and equation (3) on p. 10 give the
pruning algorithm, and Table 1 on p. 11 writes its weighted average in the form used above. The
paper states that on a tree of any shape the algorithm yields $n - 1$ contrasts, each with
expectation $0$ and variance proportional to $v_1 + v_2$, and that dividing every contrast by the
square root of that variance, which Table 1 on p. 11 writes as $v_1 + v_2$, gives them all one
common variance (p. 10). It states that these contrasts are independent (p. 10, at the start of
the section on difficulties; the caption of Fig. 9 on p. 11; the summary on pp. 14–15). For the
symmetric tree of Fig. 8 it states that the contrasts are independent and normal with mean $0$
(pp. 8–9), and the variances it gives for them on p. 8 are the rate times the sums $v_1 + v_2$
of the algorithm. The case $\sigma^2 = 0$, in which all the normal laws above are point masses,
is not credited to the source. -/
theorem_wanted map_contrasts_leafLaw (T : BranchLengthTree Lf) (hT : T.LengthsPos)
    (σ2 : ℝ≥0) (μ : ℝ) :
    let leafLaw : Measure (Fin (leafCount T) → ℝ) :=
      (centeredLeafLaw σ2 T).map fun x i => μ + x i
    leafLaw.map (contrasts T) =
      Measure.pi fun _ : Fin (internalCount T) => gaussianReal 0 σ2

end WantedExt.Biology.PhylogeneticComparativeMethodsWanted
