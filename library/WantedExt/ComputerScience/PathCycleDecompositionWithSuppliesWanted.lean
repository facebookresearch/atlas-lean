/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Algebra.Group.Indicator
public import MathlibExt.Combinatorics.Graph.ArcNetworkWalk
public import MathlibExt.Combinatorics.HamidouneReverseConnectivity
public import MathlibExt.Combinatorics.SimpleGraph.Dichromatic
public import MathlibExt.GraphTheory.ThomassePathConjecture

@[expose] public section

namespace WantedExt.ComputerScience.PathCycleDecompositionWithSuppliesWanted

open MathlibExt.Combinatorics.Graph.ArcNetwork
open MathlibExt.Combinatorics.HamidouneReverseConnectivityAIMCombinatoricsProblem191Wanted
open MathlibExt.GraphTheory.ThomassePathConjectureAIMCombinatoricsProblem204Wanted

open Classical in
/-- **Path and cycle decomposition of real flows with supplies.** Let $V$ be finite and let
$A$ consist of ordered pairs of distinct vertices of $V$, with both orientations allowed.
Let $f : A \to \mathbb{R}$ be nonnegative on every arc, and let $b(x)$ be the total flow
leaving $x$ minus the total flow entering $x$.

There are finite families of directed paths $P_i$ and directed cycles $C_j$, with
nonnegative real weights $\alpha_i$ and $\beta_j$, such that on every arc $e$,
$f(e)=\sum_i \alpha_i\mathbf{1}_{P_i}(e)+\sum_j \beta_j\mathbf{1}_{C_j}(e)$.
Each path has distinct vertices. Each cycle is nonempty and repeats no vertex except
for the return to its starting vertex. Each path starts where $b>0$ and ends where $b<0$.
At every vertex $x$, the total weight of paths starting there is $\max\{b(x),0\}$,
and the total weight of paths ending there is $\max\{-b(x),0\}$. Either family may be empty.

Source: MIT OpenCourseWare, *Network Optimization*, 15.082J, Fall 2010, lecture of
21 September, slides 6–16. -/
theorem_wanted path_cycle_decomposition_of_nonneg_flow
    {U : Type} (V : Set U) (hV : V.Finite) (A : Finset (V × V))
    (_hloopless : ∀ a ∈ A, a.1 ≠ a.2) (f : A → ℝ) (_hf : ∀ e, 0 ≤ f e) :
    letI : Fintype V := hV.fintype
    let tail : A → V := fun e => e.val.1
    let head : A → V := fun e => e.val.2
    let D : Digraph V := ⟨fun x y => (x, y) ∈ A⟩
    let b : V → ℝ := fun x => -((incidenceMatrix tail head).mulVec f x)
    ∃ (m n : ℕ) (P : Fin m → List A) (s t : Fin m → V)
      (k : Fin n → ℕ) (c : (j : Fin n) → Fin (k j + 2) → V)
      (α : Fin m → ℝ) (β : Fin n → ℝ),
      let C : Fin n → Set (V × V) := fun j =>
        Set.range (fun i : Fin (k j + 1) => (c j i.castSucc, c j i.succ))
      (∀ i, IsArcWalk tail head (s i) (t i) (P i) ∧
        IsDirectedPath D (s i :: (P i).map head)) ∧
      -- A simple cycle of the full walk length in its arc set requires
      -- as many distinct departure vertices as the walk has steps.
      (∀ j, SimpleGraph.IsDirectedCycle D.Adj (k j) (c j) ∧
        HasDirCycle (⟨fun x y => (x, y) ∈ C j⟩ : Digraph V) (k j)) ∧
      (∀ i, 0 ≤ α i) ∧ (∀ j, 0 ≤ β j) ∧
      (∀ e : A, f e =
        (∑ i : Fin m, α i * (Set.indicatorOne {a : A | a ∈ P i} e : ℝ)) +
        ∑ j : Fin n, β j * (Set.indicatorOne (C j) e.val : ℝ)) ∧
      (∀ i, 0 < b (s i) ∧ b (t i) < 0) ∧
      (∀ x : V, (∑ i : Fin m, if s i = x then α i else 0) = max (b x) 0) ∧
      (∀ x : V, (∑ i : Fin m, if t i = x then α i else 0) = max (-(b x)) 0)

end WantedExt.ComputerScience.PathCycleDecompositionWithSuppliesWanted
