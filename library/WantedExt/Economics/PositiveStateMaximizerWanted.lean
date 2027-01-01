/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.ExpectedUtility.VonNeumannMorgenstern
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.Compact

@[expose] public section

namespace MathlibExt.Economics.PositiveStateMaximizerWanted

open Convexity Topology
open MathlibExt.Economics.ExpectedUtility
open scoped BigOperators

abbrev LotteryMenu (B : Type*) :=
  {x : Set (StdSimplex ℝ B) // IsClosed x ∧ x.Nonempty}

noncomputable def maxExpectedUtility {B : Type*} [Fintype B]
    (u : B → ℝ) (x : Set (StdSimplex ℝ B)) : ℝ :=
  sSup (expectedUtility u '' x)

noncomputable def menuValue {B I J : Type*} [Fintype B] [Fintype I] [Fintype J]
    (w : I → B → ℝ) (v : J → B → ℝ) (x : LotteryMenu B) : ℝ :=
  (∑ i, maxExpectedUtility (w i) x.val) - ∑ j, maxExpectedUtility (v j) x.val

def componentUtility {B I J : Type*} [Fintype B]
    (w : I → B → ℝ) (v : J → B → ℝ) : I ⊕ J → StdSimplex ℝ B → ℝ :=
  Sum.elim (fun i => expectedUtility (w i)) (fun j => expectedUtility (v j))

def adjoinFinite {B : Type*} [Finite B] (x : LotteryMenu B)
    (s : Set (StdSimplex ℝ B)) (hs : s.Finite) : LotteryMenu B := by
  haveI := (StdSimplex.isEmbedding_toFun_comp_weights ℝ B).t2Space
  exact ⟨x.val ∪ s, x.property.1.union hs.isClosed,
    x.property.2.mono Set.subset_union_left⟩

def adjoinLottery {B : Type*} [Finite B] (x : LotteryMenu B)
    (β : StdSimplex ℝ B) : LotteryMenu B :=
  adjoinFinite x {β} (Set.finite_singleton β)

def IsApproximateImprovement {B : Type*} [Finite B]
    (R : LotteryMenu B → LotteryMenu B → Prop) (x : LotteryMenu B)
    (β : StdSimplex ℝ B) : Prop :=
  β ∈ closure {γ | R (adjoinLottery x γ) x ∧ ¬ R x (adjoinLottery x γ)}

/-- **A positive-state maximizer is an approximate improvement for an enlarged menu.**
Let `B` be a finite nonempty prize type, and let `R` be a preference on closed nonempty
menus of lotteries in `StdSimplex ℝ B`, with its coordinate topology. Suppose `R` is
represented by `menuValue w v`, the sum of the maxima of a finite nonempty positive
family of expected utilities minus the sum of the maxima of a finite nonempty negative
family. Every component is nonconstant, and distinct components, including across the
two families, induce distinct weak preferences on lotteries. Maxima are encoded by
`sSup`; they are attained on these compact menus.

If `β` gives every prize positive probability and maximizes some positive component
over `x ∪ {β}`, there is a finite, possibly empty, set `x'` of lotteries such that `β`
lies in the closure of the lotteries whose addition strictly improves `x ∪ x'`.

Source: E. Dekel, B. L. Lipman and A. Rustichini, "Temptation-driven preferences",
Review of Economic Studies 76 (2009), 937–971,
https://doi.org/10.1111/j.1467-937X.2009.00560.x, Appendix E, regular representation
(p. 965) and Lemma 8 (pp. 965–966). -/
public theorem_wanted positiveStateMaximizer_approximateImprovement
    (B I J : Type*) [Fintype B] [Nonempty B] [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J]
    (R : LotteryMenu B → LotteryMenu B → Prop)
    (w : I → B → ℝ) (v : J → B → ℝ)
    (h_nonconstant : ∀ k : I ⊕ J, ∃ α β : StdSimplex ℝ B,
      componentUtility w v k α ≠ componentUtility w v k β)
    (h_distinct : ∀ k l : I ⊕ J, k ≠ l → ∃ α β : StdSimplex ℝ B,
      ¬ (componentUtility w v k α ≤ componentUtility w v k β ↔
        componentUtility w v l α ≤ componentUtility w v l β))
    (h_represents : ∀ x y : LotteryMenu B,
      R x y ↔ menuValue w v y ≤ menuValue w v x)
    (β : StdSimplex ℝ B) (h_interior : ∀ b : B, 0 < β.weights b)
    (x : LotteryMenu B)
    (h_maximizes : ∃ i : I,
      expectedUtility (w i) β = maxExpectedUtility (w i) (x.val ∪ {β})) :
    ∃ (x' : Set (StdSimplex ℝ B)) (hfinite : x'.Finite),
      IsApproximateImprovement R (adjoinFinite x x' hfinite) β

end MathlibExt.Economics.PositiveStateMaximizerWanted
