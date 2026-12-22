/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ApproximateNash
public import MathlibExt.GameTheory.LemkeHowson
public import MathlibExt.GameTheory.MixedNashSupport
public import Mathlib.Tactic.Linarith

/-!
# Affine equivalences for additive approximate Nash equilibria

Mixed unilateral deviations satisfy the same additive `ε` bound as pure deviations,
for `n`-player expected costs and for bimatrix payoffs where both players maximize.
These are the affine forms of Roughgarden Lecture 20 §2 and Papadimitriou AGT §2.6.6.
-/

@[expose] public section

namespace MathlibExt.GameTheory

open Convexity
open MixedNashExistence (expectedPayoff pureExpectedPayoff expectedPayoff_update_eq_sum)
open LemkeHowsonWanted (bilinPayoff bilinPayoff_eq_left bilinPayoff_eq_right)

/-- **Mixed deviations suffice for additive approximate Nash costs.** For finitely many
players with finite action sets and real costs `c`, the native pure-deviation predicate
`IsAdditiveApproxNashCost ε c σ` holds if and only if `0 ≤ ε` and every real mixed
unilateral deviation `τ` satisfies `E_i(σ) ≤ E_i(τ, σ_{-i}) + ε` for every player `i`.
Roughgarden, CS364A Lecture 20, §2, gives the pure-deviation test for exact bimatrix Nash
equilibrium. The additive cost version for finitely many players is derived here. -/
public theorem isAdditiveApproxNashCost_iff_forall_mixed {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : ι → Type*} [∀ i, Fintype (S i)] (ε : ℝ)
    (c : ι → (∀ i, S i) → ℝ) (σ : ∀ i, StdSimplex ℝ (S i)) :
    IsAdditiveApproxNashCost ε c σ ↔
      0 ≤ ε ∧ ∀ i (τ : StdSimplex ℝ (S i)),
        expectedPayoff c σ i ≤
          expectedPayoff c (Function.update σ i τ) i + ε := by
  constructor
  · rintro ⟨hε, hPure⟩
    refine ⟨hε, fun i τ => ?_⟩
    rw [expectedPayoff_update_eq_sum]
    have hbound : ∀ a : S i,
        expectedPayoff c σ i - ε ≤ pureExpectedPayoff c σ i a := by
      intro a
      linarith [hPure i a]
    have hmono : ∑ a, τ.weights a * (expectedPayoff c σ i - ε) ≤
        ∑ a, τ.weights a * pureExpectedPayoff c σ i a := by
      exact Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (hbound a) (τ.nonneg a)
    have havg : ∑ a, τ.weights a * (expectedPayoff c σ i - ε) =
        expectedPayoff c σ i - ε := by
      rw [← Finset.sum_mul, τ.total_of_fintype, one_mul]
    linarith
  · rintro ⟨hε, hMixed⟩
    refine ⟨hε, fun i a => ?_⟩
    have hmix := hMixed i (StdSimplex.single a)
    have heq : pureExpectedPayoff c σ i a =
        expectedPayoff c (Function.update σ i (StdSimplex.single a)) i := rfl
    linarith [heq ▸ hmix]

/-- **Mixed deviations suffice for additive approximate bimatrix Nash.** For real payoff
matrices `A` and `B` on finite row and column sets, the native pure-deviation predicate
`IsAdditiveApproxBimatrixNash ε A B x y` holds if and only if `0 ≤ ε` and all real mixed
row and column payoff upper bounds hold: `x'ᵀAy ≤ xᵀAy + ε` for every mixed row strategy
`x'`, and `xᵀBy' ≤ xᵀBy + ε` for every mixed column strategy `y'`. Both players maximize.
This is the affine form of Christos H. Papadimitriou, *Algorithmic Game Theory* §2.6.6. -/
public theorem isAdditiveApproxBimatrixNash_iff_forall_mixed {M N : Type*} [Fintype M]
    [Fintype N] (ε : ℝ) (A B : M → N → ℝ)
    (x : StdSimplex ℝ M) (y : StdSimplex ℝ N) :
    IsAdditiveApproxBimatrixNash ε A B x y ↔
      0 ≤ ε ∧ (∀ x' : StdSimplex ℝ M,
        bilinPayoff A x' y ≤ bilinPayoff A x y + ε) ∧
        ∀ y' : StdSimplex ℝ N,
          bilinPayoff B x y' ≤ bilinPayoff B x y + ε := by
  classical
  constructor
  · rintro ⟨hε, hRow, hCol⟩
    have hRowMixed : ∀ x' : StdSimplex ℝ M,
        bilinPayoff A x' y ≤ bilinPayoff A x y + ε := by
      intro x'
      rw [bilinPayoff_eq_left A x' y]
      calc ∑ i, x'.weights i * ∑ j, A i j * y.weights j
            ≤ ∑ i, x'.weights i * (bilinPayoff A x y + ε) := by
              refine Finset.sum_le_sum fun i _ =>
                mul_le_mul_of_nonneg_left ?_ (x'.nonneg i)
              simpa [bilinPayoff_eq_left, Finsupp.single_apply, ite_mul] using hRow i
        _ = bilinPayoff A x y + ε := by
            rw [← Finset.sum_mul, x'.total_of_fintype, one_mul]
    have hColMixed : ∀ y' : StdSimplex ℝ N,
        bilinPayoff B x y' ≤ bilinPayoff B x y + ε := by
      intro y'
      rw [bilinPayoff_eq_right B x y']
      calc ∑ j, y'.weights j * ∑ i, x.weights i * B i j
            ≤ ∑ j, y'.weights j * (bilinPayoff B x y + ε) := by
              refine Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_left ?_ (y'.nonneg j)
              simpa [bilinPayoff_eq_right, Finsupp.single_apply, ite_mul] using hCol j
        _ = bilinPayoff B x y + ε := by
            rw [← Finset.sum_mul, y'.total_of_fintype, one_mul]
    exact ⟨hε, hRowMixed, hColMixed⟩
  · rintro ⟨hε, hRowMixed, hColMixed⟩
    refine ⟨hε, fun i => hRowMixed (StdSimplex.single i), fun j => ?_⟩
    exact hColMixed (StdSimplex.single j)

end MathlibExt.GameTheory
