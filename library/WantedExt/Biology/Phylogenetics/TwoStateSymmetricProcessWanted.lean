/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.GraphicalModels.MarkovRandomField
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Bernoulli
public import MathlibExt.Combinatorics.SimpleGraph.WeightedDistance
public import WantedExt.Biology.KestenStigumMaxLikelihoodWanted
import Mathlib.Tactic.NormNum

/-!
# Moments of the two-state symmetric process on a phylogenetic tree

We record the joint law on the vertices and two arbitrary marked points. Marking an interior
point splits its edge there, preserving all path lengths. Thus the two marks may lie even on
one edge, and the conditional variance is not restricted to pairs of original vertices.
-/

public section

namespace WantedExt.Biology.Phylogenetics.TwoStateSymmetricProcess

open MeasureTheory ProbabilityTheory Cslib.MachineLearning.GraphicalModels
open WantedExt.Biology.KestenStigumMaxLikelihoodWanted (cfnFlip)
open scoped NNReal

open Classical in
/-- **Leaf covariances and conditional variances.** Take a finite unrooted tree with $N \ge 2$
bijectively labelled leaves (the vertices of degree one), no degree-two vertices and
nonnegative edge lengths, positive on pendant edges. Mark any two points $t_1,t_2$, possibly
coincident. In the marked tree $T$ only marks may have degree two, and the segments incident
to such a subdivision point have positive length. Write $\ell_{st}$ for path length in $T$.

Let $P$ be a probability law on binary vertex assignments, Markov on $T$ (separated sets are
conditionally independent given the separating vertices). The coordinates $X_t$ have
$\mathrm{Bern}(1/2)$ marginals; for every $s,t$ the probabilities that $X_s,X_t$ agree and
differ are $(1+e^{-\ell_{st}})/2$ and $(1-e^{-\ell_{st}})/2$, respectively.

Then for all leaves $u,v$, including $u=v$, the covariance of their $0,1$ values is
$e^{-\ell_{uv}}/4$. For either $b \in \{0,1\}$ the variance of $X_{t_2}$ under $P$ conditioned
on $X_{t_1}=b$ is $(1-e^{-2\ell_{t_1t_2}})/4$.

Source: [M. K. Garba, T. M. W. Nye, J. Lueg and S. F. Huckemann, *Information geometry for
phylogenetic trees* (§§2.1 and 2.3, equation (2.1) and Lemma 2.1)][garba2021information]. -/
public theorem_wanted leaf_covariance_and_conditional_variance
    {N : ℕ} (hN : 2 ≤ N) {V : Type*} [Fintype V] (T : SimpleGraph V) (hT : T.IsTree)
    (leaf : Fin N ≃ {v : V // (T.neighborSet v).ncard = 1}) (t₁ t₂ : V)
    (hmarks : ∀ v, (T.neighborSet v).ncard = 2 → v = t₁ ∨ v = t₂)
    (w : Sym2 V → ℝ≥0) (hw : ∀ u v, T.Adj u v → (T.neighborSet u).ncard ≤ 2 → 0 < w s(u, v))
    (P : Measure (V → Fin 2)) [IsProbabilityMeasure P]
    (hMarkov : GlobalMarkov T (fun x => P.real {x}))
    (hstat : ∀ t, HasLaw (fun x : V → Fin 2 => x t) (bernoulliMeasure 1 0 ⟨1 / 2, by norm_num⟩) P)
    (htrans : ∀ s t, let ℓ := (T.weightedDist w s t).toReal
      P.real {x | x t = x s} = (1 + Real.exp (-ℓ)) / 2 ∧ P.real {x | x t ≠ x s} = cfnFlip ℓ) :
    let X : V → (V → Fin 2) → ℝ := fun t x => (x t).val
    (∀ u v, cov[X (leaf u).val, X (leaf v).val; P] =
      Real.exp (-(T.weightedDist w (leaf u).val (leaf v).val).toReal) / 4) ∧
    ∀ b, Var[X t₂; P[|{x | x t₁ = b}]] =
      (1 - Real.exp (-2 * (T.weightedDist w t₁ t₂).toReal)) / 4

end WantedExt.Biology.Phylogenetics.TwoStateSymmetricProcess
