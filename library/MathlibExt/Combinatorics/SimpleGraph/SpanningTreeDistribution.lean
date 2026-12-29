/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.SpanningTreePolytope
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

import Mathlib.Algebra.BigOperators.Field

/-! # λ-uniform and maximum-entropy distributions over spanning trees

For a finite edge-indexed multigraph and real edge weights `w`, `lambdaUniform` gives each
spanning tree the product of the weights of its edges, divided by the sum of these products over
all spanning trees, and gives every other set of edges the value `0`. Its values are nonnegative
for nonnegative weights (`lambdaUniform_nonneg`), and they sum to `1` for positive weights on a
multigraph whose underlying simple graph is connected (`sum_lambdaUniform`).
`IsMaxEntropyDistribution` says that a function on the sets of edges is an optimal solution of the
program that maximizes the entropy of a distribution on the spanning trees with prescribed edge
marginals.

## References

* [A. Asadpour, M. X. Goemans, A. Mądry, S. Oveis Gharan and A. Saberi,
  *An $O(\log n/\log \log n)$-approximation Algorithm for the Asymmetric Traveling Salesman
  Problem*][asadpour2010atsp]
* [M. Singh and N. K. Vishnoi, *Entropy, Optimization and Counting*][singh2013entropy]
-/

@[expose] public section

open scoped BigOperators

namespace SimpleGraph.EdgeIndexedMultigraph

variable {V E : Type*} [Fintype V]

-- A finite multigraph whose underlying simple graph is connected has a spanning tree.
private theorem exists_isSpanningTree (G : EdgeIndexedMultigraph V E)
    (hG : G.underlying.Connected) : ∃ T : Finset E, G.IsSpanningTree (T : Set E) := by
  classical
  obtain ⟨T₀, hle, htree⟩ := hG.exists_isTree_le
  have hpick : ∀ p : T₀.edgeSet, ∃ e, G.ends e = p := by
    rintro ⟨p, hp⟩
    have hp' : p ∈ G.underlying.edgeSet := edgeSet_subset_edgeSet.2 hle hp
    rw [underlying, edgeSet_fromEdgeSet] at hp'
    exact hp'.1
  choose c hc using hpick
  have hinj : Function.Injective c := fun p q hpq =>
    Subtype.ext ((hc p).symm.trans ((congrArg G.ends hpq).trans (hc q)))
  refine ⟨Finset.univ.image c, ?_, ?_, ?_⟩
  · rintro a ha b hb hab
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ] at ha hb
    obtain ⟨p, rfl⟩ := ha
    obtain ⟨q, rfl⟩ := hb
    rw [hc, hc] at hab
    rw [Subtype.ext hab]
  · have himage : G.ends '' (Finset.univ.image c : Set E) = T₀.edgeSet := by
      ext p
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, ← Set.range_comp, Set.mem_range]
      constructor
      · rintro ⟨q, rfl⟩
        rw [Function.comp_apply, hc]
        exact q.2
      · intro hp
        exact ⟨⟨p, hp⟩, hc _⟩
    rw [himage, fromEdgeSet_edgeSet]
    exact htree
  · rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ hinj, Finset.card_univ,
      ← edgeFinset_card]
    have := htree.card_edgeFinset
    omega

variable [Fintype E]

open scoped Classical in
/-- **λ-uniform weights of the spanning trees of a multigraph.** Let $G$ be an
edge-indexed multigraph with finite vertex set $V$ and finite edge set $E$, in which parallel edges
have distinct identities. Let $\mathcal{T}$ be its set of spanning trees: the sets of $|V| - 1$
edges with pairwise distinct endpoint pairs that form a tree on $V$. Let
$\lambda \in \mathbb{R}^E$. The λ-uniform function $\mu_\lambda$ assigns to a set
$T \subseteq E$ of edges the number

$$
\mu_\lambda(T) = \frac{\prod_{e \in T} \lambda_e}
{\sum_{T' \in \mathcal{T}} \prod_{e \in T'} \lambda_e}
$$

if $T \in \mathcal{T}$, where a quotient with denominator $0$ is read as $0$, and
$\mu_\lambda(T) = 0$ if $T \notin \mathcal{T}$.

Source: introduced here, for the λ-random spanning trees of [A. Asadpour, M. X. Goemans,
A. Mądry, S. Oveis Gharan and A. Saberi, *An $O(\log n/\log \log n)$-approximation Algorithm for
the Asymmetric Traveling Salesman Problem* (§4.1, p. 4)][asadpour2010atsp], which are defined
there for a graph and weights $\lambda_e \ge 0$, and for the product distributions of [M. Singh
and N. K. Vishnoi, *Entropy, Optimization and Counting* (§2.1, p. 9; Definition 2.4,
p. 11)][singh2013entropy], which are defined there as probability distributions on a family of
$0/1$ vectors, such as the indicator vectors of the spanning trees of a graph (§3, p. 15), with
weights $\gamma_e$ (§2.1), written $e^{-\lambda_e}$ in Definition 2.4. -/
noncomputable def lambdaUniform (G : EdgeIndexedMultigraph V E) (w : E → ℝ) (T : Finset E) :
    ℝ :=
  if G.IsSpanningTree (T : Set E) then
    (∏ e ∈ T, w e) /
      ∑ T' ∈ Finset.univ.filter fun T' : Finset E => G.IsSpanningTree (T' : Set E),
        ∏ e ∈ T', w e
  else 0

open scoped Classical in
/-- **Maximum-entropy distribution over spanning trees with given marginals.** Let $G$ be an
edge-indexed multigraph with finite vertex set $V$ and finite edge set $E$, in which parallel edges
have distinct identities. Let $\mathcal{T}$ be its set of spanning trees: the sets of $|V| - 1$
edges with pairwise distinct endpoint pairs that form a tree on $V$. Let $z \in \mathbb{R}^E$. A
function $\mu$ from the sets of edges to $\mathbb{R}$ is a maximum-entropy distribution with
marginals $z$ when it is an optimal solution of the program

$$
\max \Big\{ -\sum_{T \subseteq E} \nu(T) \log \nu(T) \;:\; \nu \ge 0,
\ \nu(T) = 0 \text{ for } T \notin \mathcal{T},\ \sum_{T \subseteq E} \nu(T) = 1,
\ \sum_{T \ni e} \nu(T) = z_e \text{ for every } e \in E \Big\}
$$

over the functions $\nu$ from the sets of edges to $\mathbb{R}$, where $\log$ is the natural
logarithm and $0 \log 0 = 0$: $\mu$ satisfies the constraints, and no function $\nu$ that
satisfies them has larger objective value.

Source: introduced here, for the maximum entropy distribution of [A. Asadpour, M. X. Goemans,
A. Mądry, S. Oveis Gharan and A. Saberi, *An $O(\log n/\log \log n)$-approximation Algorithm for
the Asymmetric Traveling Salesman Problem* (§4.1, program (4.9), p. 3)][asadpour2010atsp], which
is defined there for a graph and marginals in the relative interior of its spanning tree polytope
(§4, p. 3), without the constraint $\sum_T \nu(T) = 1$, which the other constraints imply there,
and for the max-entropy program of [M. Singh and N. K. Vishnoi, *Entropy, Optimization and
Counting* (§2.3, Figure 1, p. 11)][singh2013entropy], which is stated there for marginals in the
convex hull of a family of $0/1$ vectors (§2.2, p. 9), such as the indicator vectors of the
spanning trees of a graph (§3, p. 15). -/
def IsMaxEntropyDistribution (G : EdgeIndexedMultigraph V E) (z : E → ℝ)
    (μ : Finset E → ℝ) : Prop :=
  ((∀ T : Finset E, 0 ≤ μ T) ∧ (∀ T : Finset E, ¬G.IsSpanningTree (T : Set E) → μ T = 0) ∧
      ∑ T : Finset E, μ T = 1 ∧ ∀ e : E, ∑ T ∈ Finset.univ.filter (e ∈ ·), μ T = z e) ∧
    ∀ ν : Finset E → ℝ, (∀ T : Finset E, 0 ≤ ν T) →
      (∀ T : Finset E, ¬G.IsSpanningTree (T : Set E) → ν T = 0) → ∑ T : Finset E, ν T = 1 →
      (∀ e : E, ∑ T ∈ Finset.univ.filter (e ∈ ·), ν T = z e) →
      ∑ T : Finset E, Real.negMulLog (ν T) ≤ ∑ T : Finset E, Real.negMulLog (μ T)

/-- **The λ-uniform function is nonnegative for nonnegative weights.** Let $G$ be an
edge-indexed multigraph with finite vertex set $V$ and finite edge set $E$, in which parallel edges
have distinct identities. Let $\mathcal{T}$ be its set of spanning trees: the sets of $|V| - 1$
edges with pairwise distinct endpoint pairs that form a tree on $V$. Let
$\lambda \in \mathbb{R}^E$ satisfy $\lambda_e \ge 0$ for every edge $e$. Then
$\mu_\lambda(T) \ge 0$ for every set $T \subseteq E$ of edges, where
$\mu_\lambda(T) = \prod_{e \in T} \lambda_e / \sum_{T' \in \mathcal{T}} \prod_{e \in T'} \lambda_e$
if $T \in \mathcal{T}$, with a quotient by $0$ read as $0$, and $\mu_\lambda(T) = 0$ if
$T \notin \mathcal{T}$.

Source: derived here. -/
theorem lambdaUniform_nonneg (G : EdgeIndexedMultigraph V E) {w : E → ℝ} (hw : ∀ e, 0 ≤ w e)
    (T : Finset E) : 0 ≤ G.lambdaUniform w T := by
  unfold lambdaUniform
  split_ifs
  · exact div_nonneg (Finset.prod_nonneg fun e _ => hw e)
      (Finset.sum_nonneg fun T' _ => Finset.prod_nonneg fun e _ => hw e)
  · exact le_rfl

/-- **For positive weights on a connected multigraph, the λ-uniform function sums to one.** Let
$G$ be an edge-indexed multigraph with finite vertex set $V$ and finite edge set $E$, in which
parallel edges have distinct identities, whose underlying simple graph (two vertices adjacent when
some edge joins them) is connected. Let $\mathcal{T}$ be its set of spanning trees: the sets of
$|V| - 1$ edges with pairwise distinct endpoint pairs that form a tree on $V$. Let
$\lambda \in \mathbb{R}^E$ satisfy $\lambda_e > 0$ for every edge $e$. Then
$\sum_{T \subseteq E} \mu_\lambda(T) = 1$, where
$\mu_\lambda(T) = \prod_{e \in T} \lambda_e / \sum_{T' \in \mathcal{T}} \prod_{e \in T'} \lambda_e$
if $T \in \mathcal{T}$ and $\mu_\lambda(T) = 0$ if $T \notin \mathcal{T}$.

Source: derived here. -/
theorem sum_lambdaUniform (G : EdgeIndexedMultigraph V E) (hG : G.underlying.Connected)
    {w : E → ℝ} (hw : ∀ e, 0 < w e) : ∑ T : Finset E, G.lambdaUniform w T = 1 := by
  classical
  obtain ⟨T₀, hT₀⟩ := G.exists_isSpanningTree hG
  simp only [lambdaUniform]
  rw [← Finset.sum_filter, ← Finset.sum_div]
  refine div_self (Finset.sum_pos (fun T _ => Finset.prod_pos fun e _ => hw e) ⟨T₀, ?_⟩).ne'
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hT₀⟩

end SimpleGraph.EdgeIndexedMultigraph
