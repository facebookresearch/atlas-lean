/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Convex.ConvexSpace.Module
public import MathlibExt.GameTheory.FairDivision.Indivisible
import Mathlib.Tactic.NormNum.Inv

/-!
# Lotteries over feasible allocations

An outcome assigns each good to at most one bidder. A lottery gives real probability weights
to whole outcomes, without assuming independent assignments of goods. A bidder's value from
the allocation depends only on their own bundle.

## References

* S. Hart and N. Nisan, *Approximate Revenue Maximization with Multiple Items*, §2,
  arXiv:1204.1846v2 (marginal allocation probabilities for an additive buyer).
* I. Ashlagi, M. Braverman, A. Hassidim, and D. Monderer, *Monotonicity and Implementability*,
  Econometrica 78 (2010), §2 (linear evaluation of lotteries).
-/

@[expose] public noncomputable section

namespace MathlibExt.GameTheory.MechanismDesign

open Convexity
open FairDivision.Indivisible (bundle bundleValue bundleValue_empty bundleValue_singleton)

/-- A finite lottery over whole allocations. Each good is unassigned (`none`) or has a single
owner (`some i`). `StdSimplex` supplies nonnegative real weights summing to one. -/
abbrev AllocationLottery (G I : Type*) := StdSimplex ℝ (G → Option I)

/-- The goods assigned to bidder `i` in a deterministic allocation. -/
def allocationBundle {G I : Type*} [Fintype G] [DecidableEq I]
    (A : G → Option I) (i : I) : Finset G :=
  bundle A (some i)

/-- Membership in a bidder's bundle is equivalent to ownership of the good. -/
@[simp] theorem mem_allocationBundle {G I : Type*} [Fintype G] [DecidableEq I]
    {A : G → Option I} {i : I} {g : G} : g ∈ allocationBundle A i ↔ A g = some i := by
  simp [allocationBundle, bundle]

/-- In a deterministic allocation, the bundles of two distinct bidders are disjoint. -/
theorem disjoint_allocationBundle {G I : Type*} [Fintype G] [DecidableEq I] {i j : I} (hij : i ≠ j)
    (A : G → Option I) : Disjoint (allocationBundle A i) (allocationBundle A j) := by
  rw [Finset.disjoint_left]
  intro g hi hj
  exact hij (Option.some.inj ((mem_allocationBundle.mp hi).symm.trans
    (mem_allocationBundle.mp hj)))

/-- A bidder's normalized, monotone valuation on bundles. -/
structure BundleValuation (G : Type*) where
  /-- Value of a bundle, independent of other bidders' allocations. -/
  value : Finset G → ℝ
  /-- The empty bundle is worth zero. -/
  value_empty : value ∅ = 0
  /-- Adding goods cannot decrease value. -/
  monotone : Monotone value

namespace BundleValuation

/-- Every bundle has nonnegative value. -/
theorem value_nonneg {G : Type*} (v : BundleValuation G) (S : Finset G) : 0 ≤ v.value S :=
  v.value_empty ▸ v.monotone (Finset.empty_subset S)

/-- Nonnegative item values induce a normalized monotone valuation by summing over a bundle. -/
def ofAdditive {G : Type*} (v : G → ℝ) (hv : ∀ g, 0 ≤ v g) : BundleValuation G where
  value := bundleValue (fun _ : Unit => v) ()
  value_empty := bundleValue_empty _ _
  monotone := fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg h (fun g _ _ => hv g)

/-- The additive valuation of a singleton bundle `{g}` is `v g`. -/
@[simp] theorem ofAdditive_value_singleton {G : Type*} (v : G → ℝ) (hv : ∀ g, 0 ≤ v g) (g : G) :
    (ofAdditive v hv).value {g} = v g :=
  bundleValue_singleton (fun _ : Unit => v) () g

end BundleValuation

namespace AllocationLottery

/-- Probability that good `g` is given to bidder `i`, obtained by projecting a joint draw. -/
def marginal {G I : Type*} (L : AllocationLottery G I) (i : I) (g : G) : ℝ :=
  (L.map (fun A => A g)).weights (some i)

/-- Expected value of bidder `i`'s own bundle under the joint lottery. -/
def expectedValue {G I : Type*} [Fintype G] [DecidableEq I] (L : AllocationLottery G I)
    (i : I) (v : BundleValuation G) : ℝ :=
  L.iConvexComb (fun A => v.value (allocationBundle A i))

/-- With finitely many goods and bidders, bidder `i`'s expected value is
`∑ A, L.weights A * v.value (allocationBundle A i)` over all allocations `A`. -/
theorem expectedValue_eq_sum {G I : Type*} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
    (L : AllocationLottery G I) (i : I) (v : BundleValuation G) :
    L.expectedValue i v = ∑ A : G → Option I, L.weights A * v.value (allocationBundle A i) := by
  rw [expectedValue, iConvexComb_eq_sum, Finsupp.sum_fintype _ _ (by simp)]
  rfl

/-- A point mass gives the bidder their deterministic bundle value. -/
@[simp] theorem expectedValue_single {G I : Type*} [Fintype G] [DecidableEq I] (A : G → Option I)
    (i : I) (v : BundleValuation G) :
    expectedValue (.single A) i v = v.value (allocationBundle A i) := by
  simp [expectedValue]

/-- The marginal of good `g` for bidder `i` is the total weight of the outcomes in the support
that give `g` to `i`. -/
theorem marginal_eq_sum {G I : Type*} [DecidableEq I] (L : AllocationLottery G I) (i : I) (g : G) :
    L.marginal i g = ∑ A ∈ L.weights.support, if A g = some i then L.weights A else 0 := by
  simp [marginal, Finsupp.mapDomain_apply, Finsupp.sum, Finsupp.single_apply, eq_comm]

/-- For the additive valuation with nonnegative item values `v`, bidder `i`'s expected value
is `∑ g, L.marginal i g * v g`. -/
theorem expectedValue_ofAdditive {G I : Type*} [Fintype G] [DecidableEq I]
    (L : AllocationLottery G I) (i : I) (v : G → ℝ) (hv : ∀ g, 0 ≤ v g) :
    L.expectedValue i (BundleValuation.ofAdditive v hv) = ∑ g, L.marginal i g * v g := by
  simp only [expectedValue, iConvexComb_eq_sum, smul_eq_mul, BundleValuation.ofAdditive,
    bundleValue, allocationBundle, bundle]
  simp_rw [Finsupp.sum, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [marginal_eq_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun A _ => by rw [ite_mul, zero_mul]

/-- Over a finite index type, bidder `i`'s expected value under the mixture `w.iConvexComb L`
is `∑ k, w.weights k * (L k).expectedValue i v`. -/
theorem expectedValue_iConvexComb {G I : Type*} [Fintype G] [DecidableEq I] {K : Type*} [Fintype K]
    (w : StdSimplex ℝ K) (L : K → AllocationLottery G I) (i : I) (v : BundleValuation G) :
    expectedValue (w.iConvexComb L) i v = ∑ k, w.weights k * (L k).expectedValue i v := by
  rw [expectedValue, ← iConvexComb_assoc, iConvexComb_eq_sum, Finsupp.sum_fintype _ _ (by simp)]
  rfl

/-- Expectation of a binary mixture is the same mixture of the two expectations. -/
theorem expectedValue_convexCombPair {G I : Type*} [Fintype G] [DecidableEq I]
    (L M : AllocationLottery G I) (i : I) (v : BundleValuation G)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h : s + t = 1) :
    expectedValue (convexCombPair s t hs ht h L M) i v =
      s * L.expectedValue i v + t * M.expectedValue i v := by
  let f := StdSimplex.affineMapMk (R := ℝ) (fun A : G → Option I => v.value (allocationBundle A i))
  simpa only [f, StdSimplex.affineMapMk_apply, expectedValue, convexCombPair_eq_sum, smul_eq_mul]
    using f.isAffineMap.map_convexCombPair hs ht h L M

/-- A bidder's item marginal is nonnegative. -/
theorem marginal_nonneg {G I : Type*} (L : AllocationLottery G I) (i : I) (g : G) :
    0 ≤ L.marginal i g :=
  StdSimplex.weights_nonneg _

/-- For each good, the bidders' marginals sum to at most one. -/
theorem sum_marginal_le_one {G I : Type*} [Fintype I] (L : AllocationLottery G I) (g : G) :
    ∑ i, L.marginal i g ≤ 1 := by
  let p := L.map (fun A => A g)
  have h := p.total_of_fintype
  rw [Fintype.sum_option] at h
  exact (le_add_of_nonneg_left (p.weights_nonneg none)).trans_eq h

/-- Under the point mass on `A`, the marginal of good `g` for bidder `i` is one if
`A g = some i` and zero otherwise. -/
@[simp] theorem marginal_single {G I : Type*} [DecidableEq I] (A : G → Option I) (i : I) (g : G) :
    marginal (.single A) i g = if A g = some i then 1 else 0 := by
  simp [marginal, Finsupp.single_apply, eq_comm]

/-- The item marginal of a binary mixture of two lotteries is the same mixture of their
marginals. -/
theorem marginal_convexCombPair {G I : Type*} (L M : AllocationLottery G I) (i : I) (g : G)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h : s + t = 1) :
    marginal (convexCombPair s t hs ht h L M) i g = s * L.marginal i g + t * M.marginal i g := by
  unfold marginal
  rw [(StdSimplex.isAffineMap_map ℝ (fun A : G → Option I => A g)).map_convexCombPair hs ht h,
    StdSimplex.weights_convexCombPair]
  rfl

private def complementValue : BundleValuation Bool where
  value S := if false ∈ S ∧ true ∈ S then 1 else 0
  value_empty := by simp
  monotone := by
    intro S T h
    by_cases hS : false ∈ S ∧ true ∈ S
    · simp [hS, h hS.1, h hS.2]
    · simp only [hS, ite_false]
      split <;> simp

private def fairPair (A B : Bool → Option Unit) : AllocationLottery Bool Unit :=
  convexCombPair (1 / 2 : ℝ) (1 / 2) (div_nonneg zero_le_one zero_le_two)
    (div_nonneg zero_le_one zero_le_two) (by norm_num) (.single A) (.single B)

/-- Item marginals do not determine expected value for monotone bundle valuations: for one
bidder and two goods, the valuation worth one for the bundle of both goods and zero otherwise,
and some two lotteries whose marginals all equal `1/2`, have expected values `1/2` and `0`. -/
theorem exists_same_marginals_different_expectedValue :
    ∃ (v : BundleValuation Bool) (L M : AllocationLottery Bool Unit),
      (∀ S, v.value S = if false ∈ S ∧ true ∈ S then 1 else 0) ∧
      (∀ g, L.marginal () g = 1 / 2 ∧ M.marginal () g = 1 / 2) ∧
      L.expectedValue () v = 1 / 2 ∧ M.expectedValue () v = 0 := by
  refine ⟨complementValue, fairPair (fun _ => some ()) (fun _ => none),
    fairPair (fun g => if g then some () else none) (fun g => if g then none else some ()),
    fun _ => rfl, ?_, ?_, ?_⟩
  · intro g
    cases g <;> norm_num [fairPair, marginal_convexCombPair]
  · norm_num [fairPair, expectedValue_convexCombPair, complementValue]
  · norm_num [fairPair, expectedValue_convexCombPair, complementValue]

end AllocationLottery

end MathlibExt.GameTheory.MechanismDesign
