/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Sign
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import MathlibExt.Analysis.Calculus.Jacobian
public import MathlibExt.LinearAlgebra.Matrix.PMatrix

/-!
# Determinants on directed species-reaction graphs

Use the two rectangular arrays of labels rather than a square adjacency matrix. The signs of
`N` record net consumption and production. Negating the stoichiometric labels for `-J` does
not change which rate edges are used.
-/

-- The auxiliary definitions are private to this statement's module.
noncomputable section

namespace WantedExt.Biology.DirectedSpeciesReactionGraph

open Equiv MetaMathlibExt

variable {n r : ℕ}

def positiveStates (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, 0 < x i}

-- Require the partials to exist, including the ones with prescribed value zero.
def IsNAC (N : Matrix (Fin n) (Fin r) ℝ) (v : (Fin n → ℝ) → Fin r → ℝ) : Prop :=
  ∀ x ∈ positiveStates n, ∀ j i,
    HasDerivAt (fun t : ℝ => v (x + t • Pi.single i 1) j) (jacobianMatrix v x j i) 0 ∧
      if N i j < 0 then 0 < jacobianMatrix v x j i else jacobianMatrix v x j i = 0

-- A subgraph is specified up to isolated vertices by two sets of directed edges.
def SubgraphSigns (N : Matrix (Fin n) (Fin r) ℝ) (D : Matrix (Fin r) (Fin n) ℝ) : Prop :=
  ∀ (sr : Finset (Fin n × Fin r)) (rs : Finset (Fin r × Fin n)),
    (∀ e ∈ sr, N e.1 e.2 < 0) → (∀ e ∈ rs, N e.2 e.1 ≠ 0) → rs.Nonempty →
    let w := ∏ e ∈ rs, N e.2 e.1
    Real.sign ((∏ e ∈ sr, D e.2 e.1) * w) = Real.sign w

section Covers

variable {S : Type} [Fintype S]

-- A compatible family fixes the injective choice of one outgoing reaction per species.
-- Each such choice admits at least the cover that returns to the starting species.
def rateClasses (N : Matrix S (Fin r) ℝ) : Finset (S ↪ Fin r) :=
  Finset.univ.filter fun a => ∀ i, N i (a i) < 0

def rateWeight (D : Matrix (Fin r) S ℝ) (a : S ↪ Fin r) : ℝ := ∏ i, D (a i) i

-- For fixed rate edges, the return edges take reaction a(i) to species p(i). The cycles
-- of p are exactly the cycles of this cover, counting their lengths in species vertices.
def lineGraphs [DecidableEq S] (A : Matrix S (Fin r) ℝ) (a : S ↪ Fin r) : Finset (Perm S) :=
  Finset.univ.filter fun p => ∀ i, A (p i) (a i) ≠ 0

def stoichTerm [DecidableEq S] (A : Matrix S (Fin r) ℝ) (a : S ↪ Fin r) : ℝ :=
  ∑ p ∈ lineGraphs A a, ((p.sign : ℤ) : ℝ) * ∏ i, A (p i) (a i)

end Covers

-- The same sign implications are used for a determinant, a minor and a coefficient.
def ClassExpansion {ι : Type} (s : Finset ι) (c w : ι → ℝ) (z : ℝ) : Prop :=
  z = ∑ i ∈ s, c i * w i ∧ (∀ i ∈ s, 0 < w i) ∧
    ((∀ i ∈ s, 0 ≤ c i) → 0 ≤ z ∧ ((∃ i ∈ s, 0 < c i) → 0 < z)) ∧
    ((∀ i ∈ s, c i ≤ 0) → z ≤ 0 ∧ ((∃ i ∈ s, c i < 0) → z < 0))

def MinorExpansions (N : Matrix (Fin n) (Fin r) ℝ) (D : Matrix (Fin r) (Fin n) ℝ) : Prop :=
  let J := N * D
  let rows := fun s : Finset (Fin n) => N.submatrix (Subtype.val : s → Fin n) id
  let cols := fun s : Finset (Fin n) => D.submatrix id (Subtype.val : s → Fin n)
  (∀ s : Finset (Fin n), ClassExpansion (rateClasses (rows s)) (stoichTerm (rows s))
    (rateWeight (cols s)) (J.submatrix (Subtype.val : s → Fin n) Subtype.val).det) ∧
  ∀ k ≤ n, ClassExpansion ((Finset.univ.powersetCard k).sigma fun s => rateClasses (rows s))
    (fun sa => (-1 : ℝ) ^ k * stoichTerm (rows sa.1) sa.2)
    (fun sa => rateWeight (cols sa.1) sa.2) (J.charpoly.coeff (n - k))

-- A single cycle is a cover of a nonempty subset on which the permutation is transitive.
-- This includes the two-edge cycles through just one species.
structure Cycle (N : Matrix (Fin n) (Fin r) ℝ) where
  species : Finset (Fin n)
  nonempty : species.Nonempty
  via : species ↪ Fin r
  step : Perm species
  rate : via ∈ rateClasses (N.submatrix (Subtype.val : species → Fin n) id)
  stoich : step ∈ lineGraphs (N.submatrix (Subtype.val : species → Fin n) id) via
  single : step.IsCycleOn Set.univ

namespace Cycle

variable {N : Matrix (Fin n) (Fin r) ℝ} (C B : Cycle N)

def rateEdge (i : C.species) : Fin n × Fin r := (i.val, C.via i)

def stoichEdge (i : C.species) : Fin r × Fin n := (C.via i, (C.step i).val)

-- A maximal common run starts with a rate edge and ends with a rate edge. At length
-- one (k = 0) the only shared edge of the run is the initial rate edge.
def SharesSRPath : Prop :=
  ∃ (i : C.species) (k : ℕ),
    C.stoichEdge (C.step.symm i) ∉ Set.range B.stoichEdge ∧
    (∀ t ≤ k, C.rateEdge ((C.step ^ t) i) ∈ Set.range B.rateEdge) ∧
    (∀ t < k, C.stoichEdge ((C.step ^ t) i) ∈ Set.range B.stoichEdge) ∧
    C.stoichEdge ((C.step ^ k) i) ∉ Set.range B.stoichEdge

-- All three quantities below use the labels of G(-J). For the sign test we may omit the
-- strictly positive rate product. Redirection to the starting species gives the diagonal.
def stoichWeight : ℝ := ∏ i : C.species, (-N) (C.step i) (C.via i)

def signedWeight : ℝ := ((C.step.sign : ℤ) : ℝ) * C.stoichWeight

def Dominated : Prop := |C.stoichWeight| ≤ ∏ i : C.species, (-N) i (C.via i)

end Cycle

def CycleCriterion (N : Matrix (Fin n) (Fin r) ℝ) : Prop :=
  (∃ a ∈ rateClasses N, 0 < stoichTerm (-N) a) ∧
  (∀ C : Cycle N, 0 < C.signedWeight ∨ C.Dominated) ∧
  ∀ C B : Cycle N, C ≠ B → C.signedWeight < 0 → B.signedWeight < 0 → ¬ C.SharesSRPath B

/-- **Determinant expansion on the directed species-reaction graph.** Consider $n$ species
and $r$ irreversible reactions with real net stoichiometric matrix $N$. Kaltenbach states the
results for reactions in which each species occurs on at most one side. The extension to species
on both sides under the following net-coefficient condition is derived here.
On the positive orthant the partial derivatives $D_{ji}$ of the rates $v_j$ with respect to
concentrations $x_i$ exist, are positive if $N_{ij}<0$ and zero otherwise. Put $J=ND$.
The graph has rate edges $i\to j$ labelled by the nonzero $D_{ji}$ and return edges $j\to i$
labelled by the nonzero $N_{ij}$.

1. In any subgraph with a return edge the product of all labels has the sign of the product
   of the return labels alone, independently of the positive state.
2. Group vertex-disjoint cycle covers of all species by their rate edges $a$. For each class
   sum the return products with a minus sign for each cycle of even species count to obtain
   $\Lambda_a$. Then $\det J=\sum_a\Lambda_a\prod_i D_{a(i),i}$, with positive rate products.
   The same expansion holds on each principal subset. For the coefficient of $X^{n-k}$ in
   $\det(XI-J)$ use all subsets of size $k$ and terms $(-1)^k\Lambda_a$. In each expansion
   nonnegative terms give a nonnegative result, positive if one term is positive, and likewise
   with both inequalities reversed.
3. Negate only the return labels. A cycle's sign is its product sign reversed for an even
   species count. Suppose some class has positive stoichiometric term, each negative cycle's
   absolute return product is at most the return product after redirecting each reaction to
   its preceding species, and no two distinct negative cycles share a maximal directed path
   from a species to a reaction. Then $\det(-J)>0$ throughout the positive orthant. Separately,
   if $v$ is differentiable on that orthant and all principal minors of $-J$ are positive there,
   $x\mapsto Nv(x)$ is injective there and has at most one positive zero.

Source: [H.-M. Kaltenbach, *A Unified View on Bipartite Species-reaction Graphs and Their
Relation to Interaction Graphs and Qualitative Dynamics of Chemical Reaction Networks*
(arXiv:1210.0320v1, Definitions 5.1 and 6.5, Propositions 5.2 and 6.12, Theorems 6.7 and 6.13
and Corollary 6.14 for the subgraph signs, determinant expansion and cycle criterion;
§3, equation (2) for the coefficient and principal-minor
relation)][kaltenbach2020unified].

Source: [H.-M. Kaltenbach, *A Unified View on Bipartite Species-reaction Graphs and Their
Relation to Interaction Graphs and Qualitative Dynamics of Chemical Reaction Networks*
(arXiv:1210.0320v1, §3, p. 5, reporting the injectivity criterion from Banaji,
arXiv:1005.5472)][kaltenbach2020unified]. -/
public theorem_wanted determinant_expansion_and_injectivity
    (N : Matrix (Fin n) (Fin r) ℝ) (v : (Fin n → ℝ) → Fin r → ℝ) :
    IsNAC N v →
    let D := jacobianMatrix v
    let J := fun x => N * D x
    let F := fun x => N.mulVec (v x)
    (∀ x ∈ positiveStates n, SubgraphSigns N (D x)) ∧
    (∀ x ∈ positiveStates n, ClassExpansion (rateClasses N) (stoichTerm N) (rateWeight (D x))
      (J x).det ∧ MinorExpansions N (D x)) ∧
    (CycleCriterion N → ∀ x ∈ positiveStates n, 0 < (-(J x)).det) ∧
    (DifferentiableOn ℝ v (positiveStates n) → (∀ x ∈ positiveStates n, (-(J x)).IsPMatrix) →
      Set.InjOn F (positiveStates n) ∧ {x ∈ positiveStates n | F x = 0}.Subsingleton)

end WantedExt.Biology.DirectedSpeciesReactionGraph
