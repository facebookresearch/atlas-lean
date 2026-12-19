/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.FunctionalAnalysis.TikhonovRegularization
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Function.Iterate

/-!
# Ridge refits on shrinking sets of columns

A refit uses the Euclidean spaces of observations and active coefficients; in particular
neither norm is the supremum norm on a function space. Thresholding is applied *after*
minimizing on each current support, not as a convex penalty on the full set of columns.
-/

@[expose] public section

open MathlibExt.Analysis.FunctionalAnalysis.TikhonovRegularization

namespace Matrix

/-- For a real design matrix `X` with finitely many rows, observations `y`, a finite column set
`s` and real weight `lam`, the restricted ridge loss at coefficients `w` on `s` is
`‖X[:, s] w - y‖₂² + lam * ‖w‖₂²`. An empty set of columns is allowed.

Sources: S. H. Rudy et al., *Data-driven discovery of partial differential equations*,
Science Advances 3 (2017), e1602614, Methods, “Sparse regression”, doi:10.1126/sciadv.1602614;
real-valued restricted objective written using the Tikhonov functional. -/
noncomputable def restrictedRidgeLoss {m n : Type*} [Fintype m] [DecidableEq n]
    (X : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (lam : ℝ) (s : Finset n)
    (w : EuclideanSpace ℝ s) : ℝ :=
  tikhonovFunctional (X.submatrix id ((↑) : s → n)).toEuclideanLin.toContinuousLinearMap y lam w

/-- For any finite row set, real design and observations, any finite column set, and a
nonnegative ridge weight, the restricted ridge loss is convex in the active coefficients.
This concerns the refit at a fixed support, not selection among supports.

Sources: derived here for the ridge subproblem of Rudy et al., Science Advances 3 (2017),
e1602614, Methods, doi:10.1126/sciadv.1602614. -/
theorem convexOn_restrictedRidgeLoss {m n : Type*} [Fintype m] [DecidableEq n]
    (X : Matrix m n ℝ) (y : EuclideanSpace ℝ m) {lam : ℝ} (hlam : 0 ≤ lam) (s : Finset n) :
    ConvexOn ℝ Set.univ (X.restrictedRidgeLoss y lam s) := by
  let A := (X.submatrix id ((↑) : s → n)).toEuclideanLin
  have hd := ((convexOn_univ_dist y).pow (fun x _ => dist_nonneg) 2).comp_linearMap A
  have hn := (convexOn_univ_norm (E := EuclideanSpace ℝ s)).pow (fun x _ => norm_nonneg x) 2
  change ConvexOn ℝ Set.univ (fun w => ‖A w - y‖ ^ 2 + lam * ‖w‖ ^ 2)
  simpa [Function.comp_def, dist_eq_norm, Pi.add_def] using hd.add (hn.smul hlam)

/-- For positive weight `lam`, real observations `y` on a finite row set, and a finite set
`s` of columns of the real matrix `X`, the unique minimizer of the restricted ridge loss.
No rank condition is imposed, including on the empty support.

Sources: Rudy et al., Science Advances 3 (2017), e1602614, Methods,
doi:10.1126/sciadv.1602614; existence and uniqueness by Tikhonov regularization. -/
noncomputable def restrictedRidgeFit {m n : Type*} [Fintype m] [DecidableEq n]
    (X : Matrix m n ℝ) (y : EuclideanSpace ℝ m) {lam : ℝ} (hlam : 0 < lam) (s : Finset n) :
    EuclideanSpace ℝ s :=
  (existsUnique_tikhonov_minimizer
    (X.submatrix id ((↑) : s → n)).toEuclideanLin.toContinuousLinearMap y lam hlam).exists.choose

/-- With real observations on a finite row set, a finite active column set and positive ridge
weight, a coefficient vector minimizes the restricted ridge loss exactly when it is the refit.

Sources: derived here for the ridge subproblem of Rudy et al., Science Advances 3 (2017),
e1602614, Methods, doi:10.1126/sciadv.1602614. -/
theorem isMinOn_restrictedRidgeLoss_iff {m n : Type*} [Fintype m] [DecidableEq n]
    (X : Matrix m n ℝ) (y : EuclideanSpace ℝ m) {lam : ℝ} (hlam : 0 < lam) (s : Finset n)
    (w : EuclideanSpace ℝ s) : IsMinOn (X.restrictedRidgeLoss y lam s) Set.univ w ↔
      w = X.restrictedRidgeFit y hlam s := by
  let h := existsUnique_tikhonov_minimizer
    (X.submatrix id ((↑) : s → n)).toEuclideanLin.toContinuousLinearMap y lam hlam
  exact ⟨fun hw => h.unique (fun z => hw (Set.mem_univ z)) h.exists.choose_spec,
    fun e => e ▸ fun z _ => h.exists.choose_spec z⟩

/-- One sequential threshold ridge step on a finite support `s`: refit the real design `X`
against observations `y` on its finite row set with positive weight `lam`, then retain just
those active indices whose refitted coefficient has absolute value at least `tol`. Equality
is retained by convention; no final unregularized refit is part of this support update.

Sources: Rudy et al., Science Advances 3 (2017), e1602614, Methods, sequential threshold
ridge regression, doi:10.1126/sciadv.1602614; support-only formulation here. -/
noncomputable def thresholdRidgeStep {m n : Type*} [Fintype m] [DecidableEq n]
    (X : Matrix m n ℝ) (y : EuclideanSpace ℝ m) {lam : ℝ} (hlam : 0 < lam) (tol : ℝ)
    (s : Finset n) : Finset n := by
  classical
  exact s.filter fun j => ∃ hj : j ∈ s, tol ≤ |(X.restrictedRidgeFit y hlam s) ⟨j, hj⟩|

private theorem fixed_iterate_of_card_le {n : Type*} (f : Finset n → Finset n)
    (h : ∀ s, f s ⊆ s) (k : ℕ) (s : Finset n) (hs : s.card ≤ k) :
    f (f^[k] s) = f^[k] s := by
  induction k generalizing s with
  | zero =>
    change f s = s
    exact Finset.eq_of_subset_of_card_le (h s) (by omega)
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    by_cases he : f s = s
    · rw [he, Function.iterate_fixed he, he]
    · apply ih
      have hlt := Finset.card_lt_card (ssubset_of_subset_of_ne (h s) he)
      omega

/-- Starting at any finite support `s`, the sequential threshold ridge support update is at a
fixed point after `s.card` iterations. The real design has finitely many rows, the observations
and threshold are fixed, and the ridge weight is positive. This asserts stabilization of the
support, not recovery of a true support.

Sources: derived here for the fixed-tolerance ridge refits of Rudy et al., Science Advances 3
(2017), e1602614, Methods, doi:10.1126/sciadv.1602614. -/
theorem thresholdRidgeStep_stabilizes {m n : Type*} [Fintype m] [DecidableEq n]
    (X : Matrix m n ℝ) (y : EuclideanSpace ℝ m) {lam : ℝ} (hlam : 0 < lam) (tol : ℝ)
    (s : Finset n) : let step := X.thresholdRidgeStep y hlam tol
      step (step^[s.card] s) = step^[s.card] s := by
  classical
  exact fixed_iterate_of_card_le _ (fun t => Finset.filter_subset _ t) _ s le_rfl

end Matrix
