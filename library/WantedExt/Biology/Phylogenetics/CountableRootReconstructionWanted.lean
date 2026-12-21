/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.IndependentContrasts
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import MathlibExt.Probability.TotalVariationDistance

/-! # Root reconstruction from leaves of growing trees -/

namespace WantedExt.Biology.Phylogenetics.RootReconstruction

open Cslib.Bioinformatics.Phylogenetics (BranchLengthTree)
open Domains.Biology.Phylogenetics.IndependentContrasts (leafCount)
open MathlibExt.Probability.TotalVariationDistance (totalVariationDist)
open Filter Topology
open scoped NNReal

noncomputable section

-- A tree is drawn below a stem from the common root. A split at the start of an edge
-- represents attachment at a vertex; zero internal lengths resolve multifurcations.
private abbrev Tree := BranchLengthTree Unit

-- Insert a new right leaf, retaining the old subtree with the remaining branch length.
-- The two descent rules allow the insertion anywhere in the tree.
private inductive AddsLeaf : ℝ → Tree → ℝ → Tree → Prop where
  | split {d a b : ℝ} {t : Tree} : 0 ≤ d → 0 < a → 0 < b →
      AddsLeaf (d + a) t d (.node a t b (.leaf ()))
  | left {d a a' b : ℝ} {l l' r : Tree} : AddsLeaf a l a' l' →
      AddsLeaf d (.node a l b r) d (.node a' l' b r)
  | right {d a b b' : ℝ} {l r r' : Tree} : AddsLeaf b r b' r' →
      AddsLeaf d (.node a l b r) d (.node a l b' r')

private def height : Tree → ℝ
  | .leaf _ => 0
  | .node a l b r => max (a + height l) (b + height r)

-- Remaining distance to the cut is measured from this vertex. A split on the cut
-- counts once, as does a tip reached before the cut.
private def cutSize : Tree → ℝ → ℕ
  | .leaf _, _ => 1
  | .node a l b r, s => if s ≤ 0 then 1 else cutSize l (s - a) + cutSize r (s - b)

variable {S : Type*}

-- Conditional on the parent state, draw the two descendant vectors independently,
-- concatenating them in the left-to-right order of `leafCount`.
private def leafLaw (P : ℝ≥0 → S → PMF S) : (t : Tree) → S → PMF (Fin (leafCount t) → S)
  | .leaf _, i => PMF.pure (fun _ => i)
  | .node a l b r, i =>
      ((P a.toNNReal i).bind (leafLaw P l)).bind fun x =>
        ((P b.toNNReal i).bind (leafLaw P r)).map (Fin.append x)

private abbrev Estimator (S : Type*) (t : ℝ × Tree) := (Fin (leafCount t.2) → S) → S

private def success (π : PMF S) (P : ℝ≥0 → S → PMF S) (t : ℝ × Tree)
    (F : Estimator S t) : ℝ :=
  let joint := π.bind fun i => ((P t.1.toNNReal i).bind (leafLaw P t.2)).map (Prod.mk i)
  (joint.toOuterMeasure {x | F x.2 = x.1}).toReal

-- The empty family of pairwise distances has infimum 1 in the unit interval.
private def separation (p : S → PMF S) (A : Set S) : ℝ :=
  letI : MeasurableSpace S := ⊤
  sInf (insert 1 {d | ∃ i ∈ A, ∃ j ∈ A, i ≠ j ∧
    d = totalVariationDist (p i).toMeasure (p j).toMeasure})

open Classical in
/-- **Consistent root reconstruction.** Fan and Roch state the following criterion and error
bound. On a finite or countably infinite state space (state $i$ has number $1+\mathrm{rank}(i)$,
with no gaps), let $P$ be a stochastic transition semigroup with identity at zero, pairwise
distinct rows at every nonnegative time and a stable conservative generator $Q$: its entries
are the right derivatives at zero, with nonnegative off-diagonal entries summing in row $i$ to
$q_i=-Q_{ii}<\infty$. Draw the root from any law $\pi$ and evolve independently down daughter
branches by $P$ at their lengths.

Start with one positive leaf edge and successively attach a positive leaf edge to a non-leaf
point of the tree, preserving old distances. Zero-length internal edges in a binary drawing
represent multifurcations. Index $k$ in the formal statement denotes the $(k+1)$-leaf tree.
Assume the supremum $h^*$ of their heights is finite. Let $m_k(s)$ count
the leaves after cutting at distance $s$ from the root, including earlier tips and counting
a branch point on the cut once. The big bang condition is $m_k(s)\to\infty$ for every $s>0$.

There exist estimators from the leaf states whose probabilities of returning the root state
tend to one iff the big bang condition holds or the sets $D_i=\{j:\exists t>0, P_t(i,j)>0\}$
are pairwise disjoint over states of positive prior mass. If neither holds, one $\epsilon>0$
bounds the success probability of every estimator on every tree by $1-\epsilon$.

For $\epsilon>0$, let $n$ be the least positive integer with prior tail beyond $n$ below
$\epsilon$. Among the first $n$ states let $q^*=\max_i\max(q_i,1)$ and let $\Delta>0$ be
the minimum pairwise total variation distance (supremum over events) between distinct rows
at $h^*$, with $\Delta=1$ for a singleton. Under the big bang condition, on each tree there
is one estimator whose error for all $s>0$ is strictly less than
$\epsilon+C_0 q^*s/\Delta^2+n\exp(-C_1\Delta^2m_k(s))$, for universal positive constants.

Source: [W.-T. L. Fan and S. Roch, *Necessary and sufficient conditions for consistent root
reconstruction in Markov models on trees*, Electronic Journal of Probability 23 (2018),
arXiv:1707.05702 (Theorems 1 and 2 and Proposition 1)][fanroch2018root] (not read; unverified). -/
theorem_wanted consistent_root_reconstruction :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧
    ∀ (S : Type*) (rank : S ↪ ℕ) (π : PMF S) (P : ℝ≥0 → S → PMF S) (Q : S → S → ℝ),
      IsLowerSet (Set.range rank) →
      (∀ i, P 0 i = PMF.pure i) →
      (∀ s t i, P (s + t) i = (P s i).bind (P t)) →
      (∀ i j, HasDerivWithinAt (fun t : ℝ => (P t.toNNReal i j).toReal) (Q i j) (Set.Ici 0) 0) →
      (∀ i j, i ≠ j → 0 ≤ Q i j) →
      (∀ i, HasSum (fun j => if j = i then 0 else Q i j) (-Q i i)) →
      (∀ t, Function.Injective (P t)) →
    ∀ T : ℕ → ℝ × Tree,
      (∃ a > 0, T 0 = (a, .leaf ())) →
      (∀ k, AddsLeaf (T k).1 (T k).2 (T (k + 1)).1 (T (k + 1)).2) →
      let H := fun k => (T k).1 + height (T k).2
      BddAbove (Set.range H) →
      let m := fun k s => cutSize (T k).2 (s - (T k).1)
      let bang := ∀ s > 0, Tendsto (fun k => m k s) atTop atTop
      let D := fun i => {j | ∃ t > 0, 0 < P t i j}
      let separated := ∀ i j, i ≠ j → 0 < min (π i) (π j) → Disjoint (D i) (D j)
      let acc := fun k => success π P (T k)
      ((∃ F : (k : ℕ) → Estimator S (T k), Tendsto (fun k => acc k (F k)) atTop (𝓝 1)) ↔
        separated ∨ bang) ∧
      (¬separated → ¬bang → ∃ ε > 0, ∀ k F, acc k F ≤ 1 - ε) ∧
      ∀ ε : ℝ, 0 < ε → ∃ n : ℕ,
        IsLeast {r : ℕ | 0 < r ∧ (π.toOuterMeasure {i | r ≤ rank i}).toReal < ε} n ∧
        let A := {i | rank i < n}
        let q := sSup (insert 1 ((fun i => -Q i i) '' A))
        let Δ := separation (P (sSup (Set.range H)).toNNReal) A
        0 < Δ ∧ (bang → ∀ k, ∃ F : Estimator S (T k), ∀ s > 0,
          1 - acc k F < ε + C₀ * q * s / Δ ^ 2 + n * Real.exp (-C₁ * Δ ^ 2 * m k s))

end

end WantedExt.Biology.Phylogenetics.RootReconstruction
