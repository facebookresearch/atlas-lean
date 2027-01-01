/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.GTRMixture
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# Large-tree identifiability of phylogenetic mixtures

One family of typical sets serves for identification, separation and reconstruction. All
limits are uniform over the indicated objects at each size, without requiring a choice of
probability measure or model at sizes where the parameter space is empty.
-/

public section

namespace Domains.Biology.Phylogenetics.GTRMixture

open Cslib.Turing (RandomTapeTM)
open Filter MeasureTheory
open MathlibExt.Biology.Phylogenetics.GTRIdentifiability (IsGTRParam)
open MathlibExt.Probability.FiniteStatisticalDistance (mixtureMass)
open MathlibExt.Probability.MarkovMixing (tvDist)

/-- **Large-tree identifiability of phylogenetic mixtures.** Fix $\Theta\ge 2$, real bounds
$0<f\le g$ and $b>0$, and a known GTR generator on $r\ge 2$ states with positive stationary
frequencies $\pi$ summing to one and symmetric exchangeabilities $s$ positive off the diagonal.
For each $n$, consider mixtures of $\Theta$ unrooted binary trees on the same $n$ labelled
leaves with branch lengths in $[f,g]$ and mixing probabilities at least $b$. Each site chooses
a fresh component and evolves from stationarity along its branches with this generator.

There are Borel sets $A_n$ of such mixtures, in the coordinates of mixing weights and leaf
distances, with probability tending to one under every sequence of laws invariant under
separate permutations of the leaves in each component. On these same sets:

1. At every size, equality of the one-site leaf laws implies equality of the collections of
   labelled topologies up to component permutation and label-preserving tree isomorphisms.
2. For two equally weighted components, the total variation distance between their individual
   one-site leaf laws tends to one uniformly over these mixtures in $A_n$.
3. For some polynomial site count $k=p(n)$, one probabilistic polynomial-time machine recovers
   all topologies up to order with probability tending to one uniformly on $A_n$, over the
   independent sites and the machine's coins. The machine may depend on the fixed parameters,
   including the known generator, but not on $n$ or the unknown mixture. Its input gives $n,k$
   in unary and each state as $r$ indicator bits; its output consists of quartet tables.

The mass bound ranges only over sizes admitting such laws; in particular there are no mixtures
if $\Theta b>1$.

Source: [E. Mossel and S. Roch, *Phylogenetic mixtures: Concentration of measure in the
large-tree limit*, arXiv (2011), §2, assumption on mixtures and Theorems 1–3
(not read; unverified)][mosselRoch2011mixtures]. Published version: [E. Mossel and S. Roch,
*Phylogenetic mixtures: Concentration of measure in the large-tree limit*, The Annals of
Applied Probability 22(6) (2012), 2429–2459 (not read; unverified)][mosselRoch2012mixtures].
The machine and encoding conventions are those of this formulation. -/
theorem_wanted large_tree_identifiability (Θ r : ℕ) (f g b : ℝ)
    (π : Fin r → ℝ) (s : Matrix (Fin r) (Fin r) ℝ)
    (hΘ : 2 ≤ Θ) (hr : 2 ≤ r) (hf : 0 < f) (hfg : f ≤ g) (hb : 0 < b) (hQ : IsGTRParam π s) :
    ∃ A : (n : ℕ) → Set (Model Θ n f g b), (∀ n, MeasurableSet (A n)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ μ : Measure (Model Θ n f g b),
        IsProbabilityMeasure μ → (∀ σ, MeasurePreserving (Model.relabel σ) μ μ) →
        |μ.real (A n) - 1| < ε) ∧
      (∀ n, ∀ M ∈ A n, ∀ N ∈ A n,
        mixtureMass M.weight (M.componentMass π s) = mixtureMass N.weight (N.componentMass π s) →
        ∃ σ : Equiv.Perm (Fin Θ), ∀ i, (M.tree i).Iso (N.tree (σ i))) ∧
      (Θ = 2 → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ M ∈ A n,
        (∀ i, M.weight i = 1 / 2) → ∀ i j, i ≠ j →
        |tvDist (M.componentMass π s i) (M.componentMass π s j) - 1| < ε) ∧
      ∃ (p : Polynomial ℕ) (t q : ℕ) (D : RandomTapeTM t q) (hD : D.IsPPT),
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ M ∈ A n,
          |M.reconstructionSuccess π s (p.eval n) D hD - 1| < ε

end Domains.Biology.Phylogenetics.GTRMixture
