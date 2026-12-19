/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.TotallyMixedNash
public import MathlibExt.AlgebraicGeometry.PolynomialInequalities
public import MathlibExt.Analysis.Convex.StdSimplexWeights
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Mixed and totally mixed Nash equilibrium sets are semialgebraic

For finitely many players with finite nonempty action sets `A` and real costs `c`, view a profile
of mixed strategies as its vector of weights `x : (Σ j, A j) → ℝ`, a point of a real space with
one coordinate for each player–action pair. The weight vectors of the mixed Nash equilibria are
exactly the basic closed set (`MvPolynomial.basicClosedSet`) of finitely many polynomial
inequalities: the weights, the block sums minus `1` and their negatives, and the differences of
each pure-deviation cost polynomial and the player's expected-cost polynomial (`costPolynomial`)
are nonnegative. So they form a closed semialgebraic set (`TauCeti.IsSemialgebraic`). The weight
vectors of the totally mixed Nash equilibria are cut out by the strict inequalities `x ⟨i, a⟩ > 0`
and the polynomial equations `∑_a x ⟨i, a⟩ = 1` and `D_{i,a}(x) = D_{i,b}(x)`, so they form a
semialgebraic set.

## Main results

* `mixedNash_totallyMixedNash_isSemialgebraic`: both descriptions and both semialgebraicity
  statements.

## Implementation notes

The mixed case is `main`'s `isMixedNash_neg_iff_costPolynomial_le` (pure deviations suffice, with
the costs evaluated through the cost polynomials), with `main`'s `StdSimplex.ofWeights` for the
mixed strategies of given weights. The four families of inequalities are indexed by
`(Σ j, A j) ⊕ ι ⊕ ι ⊕ (Σ j, A j)`, with no equality, and the set is semialgebraic by `main`'s
`isSemialgebraic_basicClosedSet`; it is closed as polynomial evaluation is continuous. The totally
mixed case is `exists_isTotallyMixedNash_iff_costPolynomial_eq` (totally mixed equilibria are the
positive profiles with equal pure-strategy costs), with the closure of semialgebraic sets under
finite intersections.

## References

* Ruchira S. Datta, *Universality of Nash Equilibria*, Mathematics of Operations Research
  28(3) (2003), 424–432; numbering of arXiv:math/0301001 (the version read), §1 and §2, equation
  (1).
-/

@[expose] public section

namespace MathlibExt.GameTheory.MixedNashExistence

open Convexity Finset MvPolynomial TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]

-- A basic closed set is closed.
private theorem isClosed_basicClosedSet {σ κ μ : Type*} (I : Finset κ) (J : Finset μ)
    (g : κ → MvPolynomial σ ℝ) (h : μ → MvPolynomial σ ℝ) : IsClosed (basicClosedSet I J g h) := by
  have hI : IsClosed {x : σ → ℝ | ∀ k ∈ I, 0 ≤ eval x (g k)} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_eval (g k))
  have hJ : IsClosed {x : σ → ℝ | ∀ m ∈ J, eval x (h m) = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun m => isClosed_iInter fun _ =>
      isClosed_eq (continuous_eval (h m)) continuous_const
  exact hI.inter hJ

-- The weight vectors of the mixed Nash equilibria.
private theorem setOf_isMixedNash_eq (c : ι → (∀ j, A j) → ℝ) :
    {x : (Σ j, A j) → ℝ | ∃ σ : ∀ i, StdSimplex ℝ (A i),
        (∀ v, (σ v.1).weights v.2 = x v) ∧ IsMixedNash (fun i s => -c i s) σ} =
      {x | (∀ v, 0 ≤ eval x (X v)) ∧ (∀ i, 0 ≤ eval x (∑ a, X ⟨i, a⟩ - 1)) ∧
        (∀ i, 0 ≤ eval x (1 - ∑ a, X ⟨i, a⟩)) ∧
        ∀ i a, 0 ≤ eval x (costPolynomial c i (some a) - costPolynomial c i none)} := by
  ext x
  simp only [Set.mem_ofPred_eq, eval_X, map_sub, map_sum, map_one, sub_nonneg]
  constructor
  · rintro ⟨σ, hσ, hnash⟩
    have hx : x = fun v => (σ v.1).weights v.2 := funext fun v => (hσ v).symm
    have hsum : ∀ i, ∑ a, x ⟨i, a⟩ = 1 := fun i => by
      rw [← (σ i).total_of_fintype]
      exact sum_congr rfl fun a _ => (hσ ⟨i, a⟩).symm
    refine ⟨fun v => hσ v ▸ (σ v.1).nonneg v.2, fun i => (hsum i).ge, fun i => (hsum i).le,
      fun i a => ?_⟩
    rw [hx]
    exact (isMixedNash_neg_iff_costPolynomial_le c σ).1 hnash i a
  · rintro ⟨hx, hle, hge, hdev⟩
    have hsum : ∀ i, ∑ a, x ⟨i, a⟩ = 1 := fun i => le_antisymm (hge i) (hle i)
    refine ⟨fun i => StdSimplex.ofWeights (fun a => x ⟨i, a⟩) (fun a => hx ⟨i, a⟩) (hsum i),
      fun v => StdSimplex.ofWeights_weights _ _ _ v.2, ?_⟩
    rw [isMixedNash_neg_iff_costPolynomial_le]
    have hw : (fun v : Σ j, A j => (StdSimplex.ofWeights (fun a => x ⟨v.1, a⟩)
        (fun a => hx ⟨v.1, a⟩) (hsum v.1)).weights v.2) = x :=
      funext fun v => StdSimplex.ofWeights_weights _ _ _ v.2
    rw [hw]
    exact hdev

-- The weight vectors of the totally mixed Nash equilibria.
private theorem setOf_isTotallyMixedNash_eq [∀ i, Nonempty (A i)] (c : ι → (∀ j, A j) → ℝ) :
    {x : (Σ j, A j) → ℝ | ∃ σ : ∀ i, StdSimplex ℝ (A i),
        (∀ v, (σ v.1).weights v.2 = x v) ∧ IsTotallyMixedNash c σ} =
      {x | (∀ v, 0 < eval x (X v)) ∧ (∀ i, eval x (∑ a, X ⟨i, a⟩) = 1) ∧
        ∀ i (a b : A i),
          eval x (costPolynomial c i (some a)) = eval x (costPolynomial c i (some b))} := by
  ext x
  have h := exists_isTotallyMixedNash_iff_costPolynomial_eq c (fun i a => x ⟨i, a⟩)
  simp only [Set.mem_ofPred_eq, eval_X, eval_sum, Sigma.forall]
  exact h

/-- **Mixed and totally mixed Nash equilibrium sets are semialgebraic.** Let finitely many players
have finite nonempty action sets $S_i$ and real costs $c_i$ on pure profiles, and view a profile of
mixed strategies as its vector of weights $x = (x_{i,a})$, a point of $\mathbb{R}^{\sum_i |S_i|}$.
Write $E_i$ for player $i$'s expected-cost polynomial and $D_{i,a}$ for the polynomial of her
expected cost when she plays the pure action $a$ (`costPolynomial`).

1. The weight vectors of the mixed Nash equilibria (`IsMixedNash` for the payoffs $-c$) are exactly
   the basic closed set (`MvPolynomial.basicClosedSet`) where the finitely many polynomials
   $x_{i,a}$, $\pm(\sum_a x_{i,a} - 1)$ and $D_{i,a} - E_i$, for all players $i$ and actions $a$,
   are nonnegative; hence they form a closed semialgebraic set (`TauCeti.IsSemialgebraic`).
2. The weight vectors of the totally mixed Nash equilibria (`IsTotallyMixedNash`) are exactly the
   points with $x_{i,a} > 0$, $\sum_a x_{i,a} = 1$ and $D_{i,a}(x) = D_{i,b}(x)$ for all players
   $i$ and actions $a$, $b$; hence they form a semialgebraic set.

Source's version: Datta observes that the set of Nash equilibria of a game is a semialgebraic
variety, the solutions of a finite system of polynomial equations and inequalities in the mixed
strategies. For payoffs $u_i$, with $s_{i0}, s_{i1}, \dots$ the pure strategies of player $i$,
$\sigma_i$ her mixed strategy and $\sigma_{-i}$ the mixed profile of the others, Datta writes
the conditions for a totally mixed Nash equilibrium as the polynomial equations
$u_i(s_{ij}, \sigma_{-i}) = u_i(s_{i0}, \sigma_{-i})$ together with $0 < \sigma_i(s_i) < 1$ for
every pure strategy $s_i$ of player $i$. The explicit system for mixed equilibria, from pure
deviations, is derived here.

Source: Ruchira S. Datta, *Universality of Nash Equilibria*, Mathematics of Operations Research
28(3) (2003), 424–432; numbering of arXiv:math/0301001 (the version read), §1 and §2, equation
(1). -/
theorem mixedNash_totallyMixedNash_isSemialgebraic [∀ i, Nonempty (A i)]
    (c : ι → (∀ j, A j) → ℝ) :
    ({x : (Σ j, A j) → ℝ | ∃ σ : ∀ i, StdSimplex ℝ (A i),
        (∀ v, (σ v.1).weights v.2 = x v) ∧ IsMixedNash (fun i s => -c i s) σ} =
      basicClosedSet (univ : Finset ((Σ j, A j) ⊕ ι ⊕ ι ⊕ (Σ j, A j))) (∅ : Finset Empty)
        (Sum.elim (fun v => X v) (Sum.elim (fun i => ∑ a, X ⟨i, a⟩ - 1)
          (Sum.elim (fun i => 1 - ∑ a, X ⟨i, a⟩)
            fun v => costPolynomial c v.1 (some v.2) - costPolynomial c v.1 none)))
        Empty.elim) ∧
    IsSemialgebraic {x : (Σ j, A j) → ℝ | ∃ σ : ∀ i, StdSimplex ℝ (A i),
        (∀ v, (σ v.1).weights v.2 = x v) ∧ IsMixedNash (fun i s => -c i s) σ} ∧
    IsClosed {x : (Σ j, A j) → ℝ | ∃ σ : ∀ i, StdSimplex ℝ (A i),
        (∀ v, (σ v.1).weights v.2 = x v) ∧ IsMixedNash (fun i s => -c i s) σ} ∧
    ({x : (Σ j, A j) → ℝ | ∃ σ : ∀ i, StdSimplex ℝ (A i),
        (∀ v, (σ v.1).weights v.2 = x v) ∧ IsTotallyMixedNash c σ} =
      {x | (∀ v, 0 < eval x (X v)) ∧ (∀ i, eval x (∑ a, X ⟨i, a⟩) = 1) ∧
        ∀ i (a b : A i),
          eval x (costPolynomial c i (some a)) = eval x (costPolynomial c i (some b))}) ∧
    IsSemialgebraic {x : (Σ j, A j) → ℝ | ∃ σ : ∀ i, StdSimplex ℝ (A i),
        (∀ v, (σ v.1).weights v.2 = x v) ∧ IsTotallyMixedNash c σ} := by
  -- the mixed case: a basic closed set
  have hmixed : {x : (Σ j, A j) → ℝ | ∃ σ : ∀ i, StdSimplex ℝ (A i),
        (∀ v, (σ v.1).weights v.2 = x v) ∧ IsMixedNash (fun i s => -c i s) σ} =
      basicClosedSet (univ : Finset ((Σ j, A j) ⊕ ι ⊕ ι ⊕ (Σ j, A j))) (∅ : Finset Empty)
        (Sum.elim (fun v => X v) (Sum.elim (fun i => ∑ a, X ⟨i, a⟩ - 1)
          (Sum.elim (fun i => 1 - ∑ a, X ⟨i, a⟩)
            fun v => costPolynomial c v.1 (some v.2) - costPolynomial c v.1 none)))
        Empty.elim := by
    rw [setOf_isMixedNash_eq c]
    ext x
    simp only [Set.mem_ofPred_eq, mem_basicClosedSet, mem_univ, true_imp_iff, Sum.forall,
      Sum.elim_inl, Sum.elim_inr, notMem_empty, IsEmpty.forall_iff, and_true,
      Sigma.forall]
  -- the totally mixed case
  have htot := setOf_isTotallyMixedNash_eq c
  have hrhs' : {x : (Σ j, A j) → ℝ | (∀ v, 0 < eval x (X v)) ∧
      (∀ i, eval x (∑ a, X ⟨i, a⟩) = 1) ∧
      ∀ i (a b : A i),
        eval x (costPolynomial c i (some a)) = eval x (costPolynomial c i (some b))} =
      (⋂ v : Σ j, A j, {x | 0 < eval x (X v)}) ∩
        ((⋂ i : ι, {x | eval x (∑ a, X ⟨i, a⟩) = eval x 1}) ∩
          ⋂ v : Σ i, A i × A i,
            {x | eval x (costPolynomial c v.1 (some v.2.1)) =
              eval x (costPolynomial c v.1 (some v.2.2))}) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, map_one, Sigma.forall,
      Prod.forall]
  refine ⟨hmixed, ?_, ?_, htot, ?_⟩
  · rw [hmixed]
    exact isSemialgebraic_basicClosedSet _ _ _ _
  · rw [hmixed]
    exact isClosed_basicClosedSet _ _ _ _
  · rw [htot, hrhs']
    exact (IsSemialgebraic.iInter fun v => isSemialgebraic_eval_pos _).inter
      ((IsSemialgebraic.iInter fun i => isSemialgebraic_eval_eq _ _).inter
        (IsSemialgebraic.iInter fun v => isSemialgebraic_eval_eq _ _))

end MathlibExt.GameTheory.MixedNashExistence
