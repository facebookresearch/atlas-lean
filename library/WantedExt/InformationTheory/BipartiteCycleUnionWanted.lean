/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.InformationTheory.FiniteEntropy
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite

@[expose] public section

set_option autoImplicit false

open scoped ENNReal

namespace WantedExt.InformationTheory.BipartiteCycleUnionWanted

/-- **Bipartite support graph.** The simple undirected bipartite graph on disjoint copies of
two finite alphabets whose edge between $x_1$ on the left and $x_2$ on the right is present
exactly when the joint law assigns positive probability to $(x_1,x_2)$. -/
noncomputable def bipartiteSupportGraph {α1 α2 : Type*} [Fintype α1] [Fintype α2]
    (p : PMF (α1 × α2)) : SimpleGraph (α1 ⊕ α2) :=
  SimpleGraph.fromRel (fun v w =>
    match v, w with
    | Sum.inl x1, Sum.inr x2 => p (x1, x2) ≠ 0
    | _, _ => False)

-- Decidability of adjacency, by classical logic.
private noncomputable instance decAdj {α1 α2 : Type*} [Fintype α1] [Fintype α2]
    (p : PMF (α1 × α2)) : DecidableRel (bipartiteSupportGraph p).Adj :=
  fun _ _ => Classical.propDecidable _

/-- **An entropy criterion for bipartite supports that are unions of cycles.** Let $X_1$ and
$X_2$ have a joint law, with each variable uniform on its own nonempty finite support. Form a
simple undirected bipartite graph whose parts are disjoint copies of the supports of $X_1$ and
$X_2$, with an edge between $x_1$ and $x_2$ exactly when
$\mathbb P(X_1=x_1,X_2=x_2)>0$. Write $H$ for Shannon entropy in bits. The joint law extends
to a variable $U$ taking two values of probability $1/2$ each, with
$H(X_i,U)=H(X_i)+H(U)$ for $i\in\{1,2\}$ and
$H(X_1,X_2,U)=H(X_1,U)=H(X_2,U)=H(X_1,X_2)$, if and only if the supports of $X_1$ and $X_2$
have the same size, $(X_1,X_2)$ is uniform on its joint support, and every vertex of the
bipartite graph has degree two. The two alphabets are the marginal supports, hence finite and
nonempty, and uniformity of each marginal is on its whole alphabet. An extension leaves the
given law of $(X_1,X_2)$ unchanged.

Source: C. T. Li, "The undecidability of conditional affine information inequalities and
conditional independence implication with a binary constraint", IEEE Transactions on
Information Theory 68 (2022), 7685–7701, doi:10.1109/TIT.2022.3190800;
arXiv:2104.05634v4, Section IV-A, the cycle predicate and its edge-coloring proof, p. 5. -/
theorem_wanted bipartiteCycleUnionEntropyCriterion {α1 α2 : Type*} [Fintype α1] [Fintype α2]
    [Nonempty α1] [Nonempty α2] (p : PMF (α1 × α2))
    (h1 : ∀ a b, (p.map Prod.fst) a = (p.map Prod.fst) b)
    (h2 : ∀ a b, (p.map Prod.snd) a = (p.map Prod.snd) b) :
    (∃ q : PMF ((α1 × α2) × Fin 2),
      q.map Prod.fst = p ∧
      (∀ u, (q.map Prod.snd) u = (1 / 2 : ℝ≥0∞)) ∧
      _root_.InformationTheory.shannonEntropy (q.map (fun t => (t.1.1, t.2))) =
        _root_.InformationTheory.shannonEntropy (p.map Prod.fst) +
        _root_.InformationTheory.shannonEntropy (q.map Prod.snd) ∧
      _root_.InformationTheory.shannonEntropy (q.map (fun t => (t.1.2, t.2))) =
        _root_.InformationTheory.shannonEntropy (p.map Prod.snd) +
        _root_.InformationTheory.shannonEntropy (q.map Prod.snd) ∧
      _root_.InformationTheory.shannonEntropy q =
        _root_.InformationTheory.shannonEntropy (q.map (fun t => (t.1.1, t.2))) ∧
      _root_.InformationTheory.shannonEntropy (q.map (fun t => (t.1.1, t.2))) =
        _root_.InformationTheory.shannonEntropy (q.map (fun t => (t.1.2, t.2))) ∧
      _root_.InformationTheory.shannonEntropy (q.map (fun t => (t.1.2, t.2))) =
        _root_.InformationTheory.shannonEntropy p) ↔
    (Fintype.card α1 = Fintype.card α2 ∧
      (∀ x y, p x ≠ 0 → p y ≠ 0 → p x = p y) ∧
      ∀ v, (bipartiteSupportGraph p).degree v = 2)

end WantedExt.InformationTheory.BipartiteCycleUnionWanted
