/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.SpecificLimits.Basic
import PhyslibAlpha.Mathematics.Geometry.Simplex

/-!
# Linearly separable dichotomies of a modular grid code

A modular grid code has `M` modules, and module `m` has `ℓ m` cells, its period. Vectors live in
`ℝ^{ℓ 0} × ⋯ × ℝ^{ℓ (M - 1)}`, written `∀ m : Fin M, Fin (ℓ m) → ℝ`. A grid-like pattern
(`gridPatterns`) has entries in `{0, 1}` and exactly one active cell in each module. A place cell
is a perceptron `(w, θ)`, active on a pattern `c` exactly when `θ < ∑ m, ∑ i, w m i * c m i`
(strict inequality), and the realizable dichotomies (`realizableDichotomies`) are the sets of
patterns on which some perceptron is active.

## Main results

* `ncard_gridPatterns`: there are `∏ m, ℓ m` patterns.
* `span_gridPatterns`, `finrank_span_gridPatterns`: if every module has a cell, the patterns span
  the vectors whose module sums agree, a space of dimension `∑ m, ℓ m - M + 1` when `M ≥ 1`.
* `exists_nonneg_weights_of_mem_realizableDichotomies`,
  `exists_zero_threshold_of_mem_realizableDichotomies`: every realizable dichotomy is cut out by a
  perceptron with non-negative weights, and, when `M ≥ 1`, by one with zero threshold.
* `convexHull_gridPatterns`, `extremePoints_convexHull_gridPatterns`,
  `finrank_direction_affineSpan_convexHull_gridPatterns`: the convex hull of the patterns is the
  product of the modules' standard simplices, its extreme points are the patterns, and, if every
  module has a cell, its affine dimension is `∑ m, ℓ m - M`.
* `not_affineIndependent_gridPatterns`: if every module has a cell and two modules have at least
  two cells each, then four distinct patterns are affinely dependent.
* `ncard_realizableDichotomies_two_active`: the realizable dichotomies made of exactly two
  patterns number `∑ m, (ℓ m).choose 2 * ∏ n ∈ univ.erase m, ℓ n`.
* `tendsto_ncard_realizableDichotomies_diagonal_div_two_pow`: for two modules of period `n`, the
  realizable dichotomies form a vanishing fraction of the `2 ^ (n ^ 2)` sets of patterns.

## Implementation notes

The convex hull and the extreme points of each module's standard simplex come from
`PhyslibAlpha.Mathematics.Geometry.Simplex` (`convexHull_range_single`,
`extremePoints_stdSimplexSet`).

## References

* M. Y. Yim, L. A. Sadun, I. R. Fiete and T. Taillefumier, *Place-cell capacity and volatility with
  grid-like inputs*, eLife 10 (2021), e62702, Appendices 1 and 2; Results, Eq. (3).
-/

public section

set_option autoImplicit false

namespace Domains.Biology.Neuroscience.GridCodeDichotomies

open Filter Finset Module Topology

variable {M : ℕ}

/-- **Grid-like patterns of a modular grid code.** Let $M$ grid modules have periods
$\lambda_1, \dots, \lambda_M$, natural numbers, with module $m$ made of $\lambda_m$ cells. For a
vector $c = (c_1, \dots, c_M)$ in
$\mathbb{R}^{\lambda_1} \times \dots \times \mathbb{R}^{\lambda_M}$, write $c_{m,i}$ for its entry
at cell $i$ of module $m$. The set $C_\lambda$ of grid-like patterns consists of the vectors $c$
whose entries all lie in $\{0, 1\}$ and whose entries in each module $m$ sum to one:
$\sum_{i=1}^{\lambda_m} c_{m,i} = 1$.

Source: introduced here, for the set $C_\lambda$ of M. Y. Yim, L. A. Sadun, I. R. Fiete and
T. Taillefumier, *Place-cell capacity and volatility with grid-like inputs*, eLife 10 (2021),
e62702, Appendix 1, Eq. (8), which is defined there for $M$ modules with integer periods. -/
def gridPatterns (ℓ : Fin M → ℕ) : Set (∀ m : Fin M, Fin (ℓ m) → ℝ) :=
  {c | (∀ m i, c m i = 0 ∨ c m i = 1) ∧ ∀ m, ∑ i, c m i = 1}

/-- **Realizable dichotomies of a modular grid code.** Let $M$ grid modules have periods
$\lambda_1, \dots, \lambda_M$, natural numbers, and let $C_\lambda$ be the set of grid-like
patterns: the vectors $c$ in $\mathbb{R}^{\lambda_1} \times \dots \times \mathbb{R}^{\lambda_M}$
whose entries $c_{m,i}$ lie in $\{0, 1\}$ and sum to one over the cells $i$ of each module $m$. A
perceptron $(w, \theta)$ has weights $w$ in the same space, with entries $w_{m,i}$, and a threshold
$\theta \in \mathbb{R}$; it is active on $c$ when $w^{\mathsf T} c > \theta$, where
$w^{\mathsf T} c = \sum_m \sum_i w_{m,i} c_{m,i}$, with strict inequality. A realizable dichotomy is
a set $S \subseteq C_\lambda$ of the form $S = \{c \in C_\lambda : w^{\mathsf T} c > \theta\}$ for
some perceptron $(w, \theta)$, the set of patterns on which that perceptron is active; the
definition excludes neither the empty set nor the whole of $C_\lambda$.

Source: introduced here, for the dichotomies of the patterns $C_\lambda$ that a perceptron separates
in M. Y. Yim, L. A. Sadun, I. R. Fiete and T. Taillefumier, *Place-cell capacity and volatility with
grid-like inputs*, eLife 10 (2021), e62702, Appendix 1, the paragraphs before and after
Proposition 2, which are defined there for $M$ modules with integer periods. -/
def realizableDichotomies (ℓ : Fin M → ℕ) : Set (Set (∀ m : Fin M, Fin (ℓ m) → ℝ)) :=
  {S | ∃ (w : ∀ m : Fin M, Fin (ℓ m) → ℝ) (θ : ℝ),
    S = {c | c ∈ gridPatterns ℓ ∧ θ < ∑ m, ∑ i, w m i * c m i}}

-- Unfolds `gridPatterns`.
theorem gridPatterns_def (ℓ : Fin M → ℕ) :
    gridPatterns ℓ = {c | (∀ m i, c m i = 0 ∨ c m i = 1) ∧ ∀ m, ∑ i, c m i = 1} :=
  Set.ext fun _ => Iff.rfl

-- Unfolds `realizableDichotomies`.
theorem realizableDichotomies_def (ℓ : Fin M → ℕ) :
    realizableDichotomies ℓ = {S | ∃ (w : ∀ m : Fin M, Fin (ℓ m) → ℝ) (θ : ℝ),
      S = {c | c ∈ gridPatterns ℓ ∧ θ < ∑ m, ∑ i, w m i * c m i}} :=
  Set.ext fun _ => Iff.rfl

variable {ℓ : Fin M → ℕ}

/-! ### Patterns as choices of one cell per module -/

-- A pattern has exactly one active cell in each module.
theorem mem_gridPatterns_iff {c : ∀ m : Fin M, Fin (ℓ m) → ℝ} :
    c ∈ gridPatterns ℓ ↔ ∀ m, ∃ i, c m = Pi.single i 1 := by
  constructor
  · rintro ⟨h01, hsum⟩ m
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
      (f := c m) (by rw [hsum m]; exact one_ne_zero)
    have hj1 : c m j = 1 := (h01 m j).resolve_left hj
    have hrest : ∑ i ∈ Finset.univ.erase j, c m i = 0 := by
      have := Finset.add_sum_erase Finset.univ (c m) (Finset.mem_univ j)
      rw [hsum m, hj1] at this
      linarith
    have hzero : ∀ i ∈ Finset.univ.erase j, c m i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by
        rcases h01 m i with h | h <;> simp [h]).1 hrest
    refine ⟨j, funext fun i => ?_⟩
    by_cases hij : i = j
    · subst hij; simp [hj1]
    · rw [Pi.single_eq_of_ne hij]
      exact hzero i (Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩)
  · intro h
    refine ⟨fun m i => ?_, fun m => ?_⟩
    · obtain ⟨j, hj⟩ := h m
      rw [hj, Pi.single_apply]
      split_ifs <;> simp
    · obtain ⟨j, hj⟩ := h m
      rw [hj]
      simp

private theorem gridPatterns_eq_pi :
    gridPatterns ℓ =
      Set.univ.pi fun m => Set.range fun i : Fin (ℓ m) => (Pi.single i 1 : _ → ℝ) := by
  ext c
  simp only [mem_gridPatterns_iff, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_range]
  exact forall_congr' fun m => exists_congr fun i => eq_comm

private theorem sum_mul_eq_of_mem {c : ∀ m : Fin M, Fin (ℓ m) → ℝ} (hc : c ∈ gridPatterns ℓ)
    (w : ∀ m : Fin M, Fin (ℓ m) → ℝ) (t : ℝ) :
    ∑ m, ∑ i, (w m i + t) * c m i = ∑ m, ∑ i, w m i * c m i + t * M := by
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hc.2, mul_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ### Non-negative weights and zero threshold -/

/-- **Non-negative weights suffice for grid-like inputs.** Let $M$ grid modules have periods
$\lambda_1, \dots, \lambda_M$ (natural numbers), and let $C_\lambda$ be the set of grid-like
patterns: the vectors $c$ in $\mathbb{R}^{\lambda_1} \times \dots \times \mathbb{R}^{\lambda_M}$
whose entries $c_{m,i}$ lie in $\{0, 1\}$ and sum to one over the cells $i$ of each module $m$. If a
set $S \subseteq C_\lambda$ equals $\{c \in C_\lambda : w^{\mathsf T} c > \theta\}$ for some weights
$w$ in the same space, with entries $w_{m,i}$, and some threshold $\theta$, where
$w^{\mathsf T} c = \sum_m \sum_i w_{m,i} c_{m,i}$, then it also equals
$\{c \in C_\lambda : w'^{\mathsf T} c > \theta'\}$ for some weights $w'$ with all entries
$w'_{m,i} \ge 0$ and some threshold $\theta'$.

Source: derived here, for Proposition 2 (i) of M. Y. Yim, L. A. Sadun, I. R. Fiete and
T. Taillefumier, *Place-cell capacity and volatility with grid-like inputs*, eLife 10 (2021),
e62702, Appendix 1, Proposition 2, Eq. (15), which states it there for realizable multi-field
structures, the realizable sets of more than one pattern, of $M$ modules with integer periods; the
Results section of the same work states the non-negative form for every separating hyperplane of
these patterns (Results, first paragraph of the subsection on counting realizable place field
arrangements). -/
theorem exists_nonneg_weights_of_mem_realizableDichotomies
    {S : Set (∀ m : Fin M, Fin (ℓ m) → ℝ)} (hS : S ∈ realizableDichotomies ℓ) :
    ∃ (w : ∀ m : Fin M, Fin (ℓ m) → ℝ) (θ : ℝ), (∀ m i, 0 ≤ w m i) ∧
      S = {c | c ∈ gridPatterns ℓ ∧ θ < ∑ m, ∑ i, w m i * c m i} := by
  obtain ⟨w, θ, rfl⟩ := hS
  set μ : ℝ := ∑ m, ∑ i, |w m i|
  refine ⟨fun m i => w m i + μ, θ + μ * M, fun m i => ?_, ?_⟩
  · have h1 : |w m i| ≤ ∑ i, |w m i| :=
      Finset.single_le_sum (f := fun i => |w m i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 : ∑ i, |w m i| ≤ μ :=
      Finset.single_le_sum (f := fun m => ∑ i, |w m i|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ m)
    have := neg_abs_le (w m i)
    linarith
  · ext c
    simp only [Set.mem_ofPred_eq]
    refine and_congr_right fun hc => ?_
    rw [sum_mul_eq_of_mem hc]
    constructor <;> intro h <;> linarith

/-- **Zero threshold suffices for grid-like inputs.** Let $M \ge 1$ grid modules have periods
$\lambda_1, \dots, \lambda_M$ (natural numbers), and let $C_\lambda$ be the set of grid-like
patterns: the vectors $c$ in $\mathbb{R}^{\lambda_1} \times \dots \times \mathbb{R}^{\lambda_M}$
whose entries $c_{m,i}$ lie in $\{0, 1\}$ and sum to one over the cells $i$ of each module $m$. If a
set $S \subseteq C_\lambda$ equals $\{c \in C_\lambda : w^{\mathsf T} c > \theta\}$ for some weights
$w$ in the same space, with entries $w_{m,i}$, and some threshold $\theta$, where
$w^{\mathsf T} c = \sum_m \sum_i w_{m,i} c_{m,i}$, then it also equals
$\{c \in C_\lambda : w'^{\mathsf T} c > 0\}$ for some weights $w'$. The condition $M \ge 1$
excludes only the code with no module.

Source: derived here, for Proposition 2 (ii) of M. Y. Yim, L. A. Sadun, I. R. Fiete and
T. Taillefumier, *Place-cell capacity and volatility with grid-like inputs*, eLife 10 (2021),
e62702, Appendix 1, Proposition 2, which states it there for realizable multi-field structures, the
realizable sets of more than one pattern, of $M$ modules with integer periods. -/
theorem exists_zero_threshold_of_mem_realizableDichotomies (hM : 0 < M)
    {S : Set (∀ m : Fin M, Fin (ℓ m) → ℝ)} (hS : S ∈ realizableDichotomies ℓ) :
    ∃ w : ∀ m : Fin M, Fin (ℓ m) → ℝ,
      S = {c | c ∈ gridPatterns ℓ ∧ 0 < ∑ m, ∑ i, w m i * c m i} := by
  obtain ⟨w, θ, rfl⟩ := hS
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  refine ⟨fun m i => w m i + -(θ / M), ?_⟩
  ext c
  simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun hc => ?_
  rw [sum_mul_eq_of_mem hc, neg_mul, div_mul_cancel₀ θ hM']
  constructor <;> intro h <;> linarith

/-! ### The convex hull of the patterns -/

/-- **The convex hull of the grid-like patterns equals a product of simplices.** Let $M$ grid
modules have periods $\lambda_1, \dots, \lambda_M$ (natural numbers), and let $C_\lambda$ be the set
of grid-like patterns: the vectors $c$ in
$\mathbb{R}^{\lambda_1} \times \dots \times \mathbb{R}^{\lambda_M}$ whose entries $c_{m,i}$ lie in
$\{0, 1\}$ and sum to one over the cells $i$ of each module $m$. The convex hull of $C_\lambda$ is
the product $\Delta_{\lambda_1} \times \dots \times \Delta_{\lambda_M}$ of standard simplices: the
set of vectors $y$ with $y_{m,i} \ge 0$ for all $m, i$ and $\sum_{i=1}^{\lambda_m} y_{m,i} = 1$ for
every module $m$.

Source: derived here, for Proposition 3 of M. Y. Yim, L. A. Sadun, I. R. Fiete and T. Taillefumier,
*Place-cell capacity and volatility with grid-like inputs*, eLife 10 (2021), e62702, Appendix 1,
Proposition 3, which states it there for $M$ modules with integer periods. -/
theorem convexHull_gridPatterns :
    convexHull ℝ (gridPatterns ℓ) = {y | ∀ m, (∀ i, 0 ≤ y m i) ∧ ∑ i, y m i = 1} := by
  rw [gridPatterns_eq_pi, convexHull_pi]
  ext y
  simp only [Set.mem_pi, Set.mem_univ, true_implies, convexHull_range_single, stdSimplexSet,
    Set.mem_ofPred_eq]

/-- **The vertices of the grid-code polytope are exactly the patterns.** Let $M$ grid modules have
periods $\lambda_1, \dots, \lambda_M$ (natural numbers), and let $C_\lambda$ be the set of grid-like
patterns: the vectors $c$ in $\mathbb{R}^{\lambda_1} \times \dots \times \mathbb{R}^{\lambda_M}$
whose entries $c_{m,i}$ lie in $\{0, 1\}$ and sum to one over the cells $i$ of each module $m$. The
extreme points of the convex hull of $C_\lambda$ are exactly the elements of $C_\lambda$.

Source: derived here, for Proposition 3 of M. Y. Yim, L. A. Sadun, I. R. Fiete and T. Taillefumier,
*Place-cell capacity and volatility with grid-like inputs*, eLife 10 (2021), e62702, Appendix 1,
Proposition 3, which states it there for $M$ modules with integer periods. -/
theorem extremePoints_convexHull_gridPatterns :
    Set.extremePoints ℝ (convexHull ℝ (gridPatterns ℓ)) = gridPatterns ℓ := by
  rw [gridPatterns_eq_pi, convexHull_pi, extremePoints_pi]
  congr 1
  funext m
  rw [convexHull_range_single, extremePoints_stdSimplexSet]

/-! ### Linear and affine spans -/

-- The module sums of a vector, as a linear map.
private def moduleSums (ℓ : Fin M → ℕ) : (∀ m : Fin M, Fin (ℓ m) → ℝ) →ₗ[ℝ] (Fin M → ℝ) where
  toFun y m := ∑ i, y m i
  map_add' y z := by
    funext m
    simp [Finset.sum_add_distrib]
  map_smul' a y := by
    funext m
    simp [Finset.mul_sum]

private theorem moduleSums_apply (y : ∀ m : Fin M, Fin (ℓ m) → ℝ) (m : Fin M) :
    moduleSums ℓ y m = ∑ i, y m i := rfl

-- The pattern that activates the first cell of every module.
private def basePattern (hℓ : ∀ m, 0 < ℓ m) : ∀ m : Fin M, Fin (ℓ m) → ℝ :=
  fun m => Pi.single ⟨0, hℓ m⟩ 1

private theorem basePattern_mem (hℓ : ∀ m, 0 < ℓ m) : basePattern hℓ ∈ gridPatterns ℓ :=
  mem_gridPatterns_iff.2 fun _ => ⟨_, rfl⟩

private theorem update_mem (hℓ : ∀ m, 0 < ℓ m) (m : Fin M) (i : Fin (ℓ m)) :
    Function.update (basePattern hℓ) m (Pi.single i 1) ∈ gridPatterns ℓ := by
  refine mem_gridPatterns_iff.2 fun m' => ?_
  by_cases h : m' = m
  · subst h; exact ⟨i, by simp⟩
  · exact ⟨⟨0, hℓ m'⟩, by simp [Function.update_of_ne h, basePattern]⟩

private theorem surjective_moduleSums (hℓ : ∀ m, 0 < ℓ m) :
    Function.Surjective (moduleSums ℓ) := by
  intro t
  refine ⟨fun m => Pi.single ⟨0, hℓ m⟩ (t m), funext fun m => ?_⟩
  simp [moduleSums_apply]

private theorem finrank_ker_moduleSums (hℓ : ∀ m, 0 < ℓ m) :
    finrank ℝ (LinearMap.ker (moduleSums ℓ)) = ∑ m, ℓ m - M := by
  have h := LinearMap.finrank_range_add_finrank_ker (moduleSums ℓ)
  rw [LinearMap.range_eq_top.2 (surjective_moduleSums hℓ), finrank_top, Module.finrank_fin_fun,
    Module.finrank_pi_fintype] at h
  simp only [Module.finrank_fin_fun] at h
  omega

private theorem vectorSpan_gridPatterns (hℓ : ∀ m, 0 < ℓ m) :
    vectorSpan ℝ (gridPatterns ℓ) = LinearMap.ker (moduleSums ℓ) := by
  apply le_antisymm
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨c, hc, c', hc', rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker]
    funext m
    simp [moduleSums_apply, Finset.sum_sub_distrib, hc.2 m, hc'.2 m]
  · intro y hy
    have hy' : ∀ m, ∑ i, y m i = 0 := fun m => congrFun hy m
    have hdec : y = ∑ m, ∑ i, y m i • (Function.update (basePattern hℓ) m (Pi.single i 1) -
        basePattern hℓ) := by
      funext m i
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [Finset.sum_eq_single m]
      · simp only [Function.update_self, basePattern, mul_sub, Finset.sum_sub_distrib,
          Pi.single_apply, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq]
        by_cases h0 : i = ⟨0, hℓ m⟩
        · simp [h0, hy' m]
        · simp [h0]
      · intro m' _ hm'
        refine Finset.sum_eq_zero fun i' _ => ?_
        rw [Function.update_of_ne (Ne.symm hm'), sub_self, mul_zero]
      · simp
    rw [hdec]
    exact Submodule.sum_mem _ fun m _ => Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ (update_mem hℓ m i) (basePattern_mem hℓ))

private theorem vectorSpan_le_span :
    vectorSpan ℝ (gridPatterns ℓ) ≤ Submodule.span ℝ (gridPatterns ℓ) := by
  rw [vectorSpan_def, Submodule.span_le]
  rintro _ ⟨c, hc, c', hc', rfl⟩
  exact Submodule.sub_mem _ (Submodule.subset_span hc) (Submodule.subset_span hc')

/-- **The span of the grid-like patterns.** Let $M$ grid modules have periods
$\lambda_1, \dots, \lambda_M \ge 1$, and let $C_\lambda$ be the set of grid-like patterns: the
vectors $c$ in $\mathbb{R}^{\lambda_1} \times \dots \times \mathbb{R}^{\lambda_M}$ whose entries
$c_{m,i}$ lie in $\{0, 1\}$ and sum to one over the cells $i$ of each module $m$. The linear span of
$C_\lambda$ consists of the vectors $y = (y_1, \dots, y_M)$ whose module sums agree:
$\sum_{i=1}^{\lambda_1} y_{1,i} = \dots = \sum_{i=1}^{\lambda_M} y_{M,i}$. The condition
$\lambda_m \ge 1$ excludes only modules without cells.

Source: derived here, for Proposition 1 of M. Y. Yim, L. A. Sadun, I. R. Fiete and T. Taillefumier,
*Place-cell capacity and volatility with grid-like inputs*, eLife 10 (2021), e62702, Appendix 1,
Proposition 1, Eq. (10), which states it there for $M$ modules with integer periods. -/
theorem span_gridPatterns (hℓ : ∀ m, 0 < ℓ m) :
    (Submodule.span ℝ (gridPatterns ℓ) : Set (∀ m : Fin M, Fin (ℓ m) → ℝ)) =
      {y | ∀ m m', ∑ i, y m i = ∑ i, y m' i} := by
  -- The vectors with equal module sums form a submodule containing the patterns.
  let E : Submodule ℝ (∀ m : Fin M, Fin (ℓ m) → ℝ) :=
    { carrier := {y | ∀ m m', ∑ i, y m i = ∑ i, y m' i}
      add_mem' := fun {y z} hy hz m m' => by
        simp only [Pi.add_apply, Finset.sum_add_distrib, hy m m', hz m m']
      zero_mem' := fun m m' => by simp
      smul_mem' := fun a y hy m m' => by
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hy m m'] }
  apply Set.Subset.antisymm
  · have : Submodule.span ℝ (gridPatterns ℓ) ≤ E := by
      rw [Submodule.span_le]
      intro c hc m m'
      rw [hc.2 m, hc.2 m']
    exact this
  · intro y hy
    rcases Nat.eq_zero_or_pos M with hM | hM
    · subst hM
      have : y = 0 := funext fun m => m.elim0
      rw [this]
      exact Submodule.zero_mem _
    · set s := ∑ i, y ⟨0, hM⟩ i
      have hker : y - s • basePattern hℓ ∈ LinearMap.ker (moduleSums ℓ) := by
        rw [LinearMap.mem_ker]
        funext m
        simp [moduleSums_apply, Finset.sum_sub_distrib, basePattern, s, hy m ⟨0, hM⟩,
          ← Finset.mul_sum]
      rw [← vectorSpan_gridPatterns hℓ] at hker
      have := Submodule.add_mem _ (vectorSpan_le_span hker)
        (Submodule.smul_mem _ s (Submodule.subset_span (basePattern_mem hℓ)))
      simpa using this

/-- **Dimension of the span of the grid-like patterns.** Let $M \ge 1$ grid modules have periods
$\lambda_1, \dots, \lambda_M \ge 1$, and let $C_\lambda$ be the set of grid-like patterns: the
vectors $c$ in $\mathbb{R}^{\lambda_1} \times \dots \times \mathbb{R}^{\lambda_M}$ whose entries
$c_{m,i}$ lie in $\{0, 1\}$ and sum to one over the cells $i$ of each module $m$. The linear span of
$C_\lambda$ has dimension $\sum_{m=1}^{M} \lambda_m - M + 1$. The conditions $M \ge 1$ and
$\lambda_m \ge 1$ exclude only codes with no module or with a module without cells.

Source: derived here, for Proposition 1 of M. Y. Yim, L. A. Sadun, I. R. Fiete and T. Taillefumier,
*Place-cell capacity and volatility with grid-like inputs*, eLife 10 (2021), e62702, Appendix 1,
Proposition 1, which states it there for $M$ modules with integer periods. -/
theorem finrank_span_gridPatterns (hM : 0 < M) (hℓ : ∀ m, 0 < ℓ m) :
    finrank ℝ (Submodule.span ℝ (gridPatterns ℓ)) = ∑ m, ℓ m - M + 1 := by
  set K := LinearMap.ker (moduleSums ℓ)
  set p := basePattern hℓ
  have hp0 : p ≠ 0 := by
    intro h
    have := congrFun (congrFun h ⟨0, hM⟩) ⟨0, hℓ _⟩
    simp [p, basePattern] at this
  have hspan : Submodule.span ℝ (gridPatterns ℓ) = K ⊔ ℝ ∙ p := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro c hc
      have hck : c - p ∈ K := by
        rw [LinearMap.mem_ker]
        funext m
        simp [moduleSums_apply, Finset.sum_sub_distrib, hc.2 m, p, basePattern]
      have := Submodule.add_mem _ (Submodule.mem_sup_left hck : c - p ∈ K ⊔ ℝ ∙ p)
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self p))
      simpa using this
    · refine sup_le ?_ ?_
      · rw [show K = vectorSpan ℝ (gridPatterns ℓ) from (vectorSpan_gridPatterns hℓ).symm]
        exact vectorSpan_le_span
      · rw [Submodule.span_singleton_le_iff_mem]
        exact Submodule.subset_span (basePattern_mem hℓ)
  have hinf : K ⊓ ℝ ∙ p = ⊥ := by
    rw [eq_bot_iff]
    rintro z ⟨hzK, hzp⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hzp
    have h := congrFun (LinearMap.mem_ker.1 hzK) ⟨0, hM⟩
    have ht : t = 0 := by
      simpa [moduleSums_apply, p, basePattern, ← Finset.mul_sum] using h
    simp [ht]
  have h := Submodule.finrank_sup_add_finrank_inf_eq K (ℝ ∙ p)
  rw [hinf, finrank_bot, finrank_span_singleton hp0, finrank_ker_moduleSums hℓ] at h
  rw [hspan]
  omega

/-- **Dimension of the grid-code polytope.** Let $M$ grid modules have periods
$\lambda_1, \dots, \lambda_M \ge 1$, and let $C_\lambda$ be the set of grid-like patterns: the
vectors $c$ in $\mathbb{R}^{\lambda_1} \times \dots \times \mathbb{R}^{\lambda_M}$ whose entries
$c_{m,i}$ lie in $\{0, 1\}$ and sum to one over the cells $i$ of each module $m$. The affine span of
the convex hull of $C_\lambda$ has dimension $\sum_{m=1}^{M} \lambda_m - M$. The condition
$\lambda_m \ge 1$ excludes only modules without cells.

Source: derived here, for Proposition 3 of M. Y. Yim, L. A. Sadun, I. R. Fiete and T. Taillefumier,
*Place-cell capacity and volatility with grid-like inputs*, eLife 10 (2021), e62702, Appendix 1,
Proposition 3, which states it there for $M$ modules with integer periods. -/
theorem finrank_direction_affineSpan_convexHull_gridPatterns (hℓ : ∀ m, 0 < ℓ m) :
    finrank ℝ (affineSpan ℝ (convexHull ℝ (gridPatterns ℓ))).direction = ∑ m, ℓ m - M := by
  rw [affineSpan_convexHull, direction_affineSpan, vectorSpan_gridPatterns hℓ,
    finrank_ker_moduleSums hℓ]

/-! ### Failure of general position -/

/-- **Grid-like patterns fail to be in general position.** Let $M$ grid modules have periods
$\lambda_1, \dots, \lambda_M \ge 1$, and let $C_\lambda$ be the set of grid-like patterns: the
vectors $c$ in $\mathbb{R}^{\lambda_1} \times \dots \times \mathbb{R}^{\lambda_M}$ whose entries
$c_{m,i}$ lie in $\{0, 1\}$ and sum to one over the cells $i$ of each module $m$. If two distinct
modules $m_1 \ne m_2$ have $\lambda_{m_1} \ge 2$ and $\lambda_{m_2} \ge 2$, then there are four
distinct patterns $p_{a,b} \in C_\lambda$, indexed by $a, b \in \{0, 1\}$, that are affinely
dependent. The condition $\lambda_m \ge 1$ for every module excludes only codes with a module
without cells.

Source: derived here, for the remark that follows Eq. (17) of M. Y. Yim, L. A. Sadun, I. R. Fiete
and T. Taillefumier, *Place-cell capacity and volatility with grid-like inputs*, eLife 10 (2021),
e62702, Appendix 1, Eq. (17), which states there that general position fails as soon as there are
two or more modules, giving the periods $(2, 3)$ as an example. -/
theorem not_affineIndependent_gridPatterns (hℓ : ∀ m, 0 < ℓ m) {m₁ m₂ : Fin M} (hm : m₁ ≠ m₂)
    (h₁ : 2 ≤ ℓ m₁) (h₂ : 2 ≤ ℓ m₂) :
    ∃ p : Fin 2 × Fin 2 → (∀ m : Fin M, Fin (ℓ m) → ℝ), Function.Injective p ∧
      (∀ k, p k ∈ gridPatterns ℓ) ∧ ¬ AffineIndependent ℝ p := by
  -- `q a b` activates cell `a` of module `m₁` and cell `b` of module `m₂`.
  let q : Fin 2 × Fin 2 → (∀ m : Fin M, Fin (ℓ m) → ℝ) := fun ab =>
    Function.update (Function.update (basePattern hℓ) m₁ (Pi.single (Fin.castLE h₁ ab.1) 1)) m₂
      (Pi.single (Fin.castLE h₂ ab.2) 1)
  have hq₁ : ∀ ab, q ab m₁ = Pi.single (Fin.castLE h₁ ab.1) 1 := fun ab => by
    simp [q, Function.update_of_ne hm]
  have hq₂ : ∀ ab, q ab m₂ = Pi.single (Fin.castLE h₂ ab.2) 1 := fun ab => by
    simp [q]
  have hqo : ∀ ab m, m ≠ m₁ → m ≠ m₂ → q ab m = basePattern hℓ m := fun ab m h1 h2 => by
    simp [q, Function.update_of_ne h1, Function.update_of_ne h2]
  refine ⟨q, ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have ha := congrFun (congrFun h m₁) (Fin.castLE h₁ a)
    have hb := congrFun (congrFun h m₂) (Fin.castLE h₂ b)
    rw [hq₁, hq₁] at ha
    rw [hq₂, hq₂] at hb
    have ha' : a = a' := by
      by_contra hne
      have hne' : Fin.castLE h₁ a ≠ Fin.castLE h₁ a' := fun h => hne (Fin.castLE_injective h₁ h)
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hne'] at ha
      exact one_ne_zero ha
    have hb' : b = b' := by
      by_contra hne
      have hne' : Fin.castLE h₂ b ≠ Fin.castLE h₂ b' := fun h => hne (Fin.castLE_injective h₂ h)
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hne'] at hb
      exact one_ne_zero hb
    rw [ha', hb']
  · intro ab
    refine mem_gridPatterns_iff.2 fun m => ?_
    by_cases h2 : m = m₂
    · subst h2; exact ⟨_, hq₂ ab⟩
    by_cases h1 : m = m₁
    · subst h1; exact ⟨_, hq₁ ab⟩
    exact ⟨⟨0, hℓ m⟩, hqo ab m h1 h2⟩
  · intro hind
    -- The four patterns satisfy `q (0,0) + q (1,1) = q (0,1) + q (1,0)`.
    let w : Fin 2 × Fin 2 → ℝ := fun ab => if ab.1 = ab.2 then 1 else -1
    have hw : ∑ ab, w ab = 0 := by
      simp [w, Fintype.sum_prod_type, Fin.sum_univ_two]
    have hwp : ∑ ab, w ab • q ab = 0 := by
      funext m i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type,
        Fin.sum_univ_two, Pi.zero_apply]
      by_cases h2 : m = m₂
      · subst h2
        simp only [hq₂]
        simp [w]
        ring
      by_cases h1 : m = m₁
      · subst h1
        simp only [hq₁]
        simp [w]
      simp only [hqo _ m h1 h2]
      simp [w]
    have := hind.eq_zero_of_sum_eq_zero hw hwp (0, 0) (Finset.mem_univ _)
    simp [w] at this

/-! ### Dichotomies with two active patterns -/

-- The pattern that activates cell `f m` of each module `m`.
private def pat (f : ∀ m : Fin M, Fin (ℓ m)) : ∀ m : Fin M, Fin (ℓ m) → ℝ :=
  fun m => Pi.single (f m) 1

private theorem pat_mem (f : ∀ m : Fin M, Fin (ℓ m)) : pat f ∈ gridPatterns ℓ :=
  mem_gridPatterns_iff.2 fun m => ⟨f m, rfl⟩

private theorem pat_injective : Function.Injective (pat (ℓ := ℓ)) := by
  intro f g h
  funext m
  have := congrFun (congrFun h m) (f m)
  by_contra hne
  simp [pat, Pi.single_eq_of_ne hne] at this

private theorem exists_pat_of_mem {c : ∀ m : Fin M, Fin (ℓ m) → ℝ} (hc : c ∈ gridPatterns ℓ) :
    ∃ f, c = pat f := by
  choose f hf using mem_gridPatterns_iff.1 hc
  exact ⟨f, funext hf⟩

private theorem sum_mul_pat (w : ∀ m : Fin M, Fin (ℓ m) → ℝ) (f : ∀ m : Fin M, Fin (ℓ m)) :
    ∑ m, ∑ i, w m i * pat f m i = ∑ m, w m (f m) :=
  Finset.sum_congr rfl fun m _ => dotProduct_single_one (w m) (f m)

/-- **Number of grid-like patterns.** Let $M$ grid modules have periods
$\lambda_1, \dots, \lambda_M$ (natural numbers), and let $C_\lambda$ be the set of grid-like
patterns: the vectors $c$ in $\mathbb{R}^{\lambda_1} \times \dots \times \mathbb{R}^{\lambda_M}$
whose entries $c_{m,i}$ lie in $\{0, 1\}$ and sum to one over the cells $i$ of each module $m$. Then
$C_\lambda$ has exactly $\Lambda = \prod_{m=1}^{M} \lambda_m$ elements.

Source: derived here, for the count given just before Eq. (8) of M. Y. Yim, L. A. Sadun, I. R. Fiete
and T. Taillefumier, *Place-cell capacity and volatility with grid-like inputs*, eLife 10 (2021),
e62702, Appendix 1, Eq. (8), which states it there for $M$ modules with integer periods. -/
theorem ncard_gridPatterns : (gridPatterns ℓ).ncard = ∏ m, ℓ m := by
  have h : gridPatterns ℓ = Set.range (pat (ℓ := ℓ)) := by
    ext c
    constructor
    · intro hc
      obtain ⟨f, rfl⟩ := exists_pat_of_mem hc
      exact ⟨f, rfl⟩
    · rintro ⟨f, rfl⟩
      exact pat_mem f
  rw [h, Set.ncard_range_of_injective pat_injective, Nat.card_eq_fintype_card, Fintype.card_pi]
  simp

-- Two choices that differ in two modules never form the active set of a perceptron: swapping
-- their cells in one of these modules gives two further patterns with the same total weight.
private theorem false_of_two_modules {w : ∀ m : Fin M, Fin (ℓ m) → ℝ} {θ : ℝ}
    {f g : ∀ m : Fin M, Fin (ℓ m)} {m₁ m₂ : Fin M} (hm : m₁ ≠ m₂) (h₁ : f m₁ ≠ g m₁)
    (h₂ : f m₂ ≠ g m₂)
    (hS : {c | c ∈ gridPatterns ℓ ∧ θ < ∑ m, ∑ i, w m i * c m i} = {pat f, pat g}) : False := by
  have hact : ∀ h, pat h ∈ ({pat f, pat g} : Set _) ↔ θ < ∑ m, w m (h m) := fun h => by
    rw [← hS]
    simp only [Set.mem_ofPred_eq, sum_mul_pat]
    exact and_iff_right (pat_mem h)
  have hf := (hact f).1 (Set.mem_insert _ _)
  have hg := (hact g).1 (Set.mem_insert_of_mem _ rfl)
  let f' := Function.update f m₂ (g m₂)
  let g' := Function.update g m₂ (f m₂)
  have hsum : ∑ m, w m (f' m) + ∑ m, w m (g' m) = ∑ m, w m (f m) + ∑ m, w m (g m) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases h : m = m₂
    · subst h
      simp [f', g', add_comm]
    · simp [f', g', Function.update_of_ne h]
  have hnot : ∀ h, (h m₁ = f m₁ ∧ h m₂ = g m₂) ∨ (h m₁ = g m₁ ∧ h m₂ = f m₂) →
      pat h ∉ ({pat f, pat g} : Set _) := by
    intro h hh hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with he | he <;> have he' := pat_injective he <;> rw [he'] at hh
    · rcases hh with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact h₂ h2
      · exact h₁ h1
    · rcases hh with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact h₁ h1.symm
      · exact h₂ h2.symm
  rcases lt_or_ge θ (∑ m, w m (f' m)) with h | h
  · exact hnot f' (Or.inl ⟨by simp [f', Function.update_of_ne hm], by simp [f']⟩) ((hact f').2 h)
  · exact hnot g' (Or.inr ⟨by simp [g', Function.update_of_ne hm], by simp [g']⟩)
      ((hact g').2 (by linarith))

-- Two patterns that differ in one module form a realizable dichotomy.
private theorem pair_mem_realizableDichotomies (f : ∀ m : Fin M, Fin (ℓ m)) (m₀ : Fin M)
    (i : Fin (ℓ m₀)) : {pat f, pat (Function.update f m₀ i)} ∈ realizableDichotomies ℓ := by
  let g := Function.update f m₀ i
  let t : (∀ m : Fin M, Fin (ℓ m)) → Fin M → ℝ := fun h m =>
    max ((Pi.single (f m) 1 : Fin (ℓ m) → ℝ) (h m)) ((Pi.single (g m) 1 : Fin (ℓ m) → ℝ) (h m))
  have ht1 : ∀ h m, t h m ≤ 1 := fun h m =>
    max_le (le_one_of_mem_stdSimplexSet (single_mem_stdSimplexSet _) _)
      (le_one_of_mem_stdSimplexSet (single_mem_stdSimplexSet _) _)
  refine ⟨fun m j => max ((Pi.single (f m) 1 : Fin (ℓ m) → ℝ) j)
    ((Pi.single (g m) 1 : Fin (ℓ m) → ℝ) j), M - 1 / 2, ?_⟩
  ext c
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · intro hc
    have hsum : ∀ h, (h = f ∨ h = g) → ∑ m, t h m = M := by
      intro h hh
      have : ∀ m, t h m = 1 := fun m => by
        rcases hh with rfl | rfl
        · exact le_antisymm (ht1 _ _) (le_max_of_le_left (by simp))
        · exact le_antisymm (ht1 _ _) (le_max_of_le_right (by simp))
      simp [this]
    rcases hc with rfl | rfl
    · refine ⟨pat_mem f, ?_⟩
      rw [sum_mul_pat]
      have := hsum f (Or.inl rfl)
      simp only [t] at this
      rw [this]
      linarith
    · refine ⟨pat_mem g, ?_⟩
      rw [sum_mul_pat]
      have := hsum g (Or.inr rfl)
      simp only [t] at this
      rw [this]
      linarith
  · rintro ⟨hc, hlt⟩
    obtain ⟨h, rfl⟩ := exists_pat_of_mem hc
    rw [sum_mul_pat] at hlt
    by_contra hne
    have hf : h ≠ f := fun e => hne (Or.inl (by rw [e]))
    have hg : h ≠ g := fun e => hne (Or.inr (by rw [e]))
    -- some module has a cell outside both patterns
    obtain ⟨m₁, hm₁f, hm₁g⟩ : ∃ m₁, h m₁ ≠ f m₁ ∧ h m₁ ≠ g m₁ := by
      obtain ⟨m, hm⟩ := Function.ne_iff.1 hf
      by_cases hm0 : m = m₀
      · subst hm0
        by_cases hgi : h m = g m
        · obtain ⟨m', hm'⟩ := Function.ne_iff.1 hg
          have hm'0 : m' ≠ m := fun e => hm' (e ▸ hgi)
          exact ⟨m', by simpa [g, Function.update_of_ne hm'0] using hm', hm'⟩
        · exact ⟨m, hm, hgi⟩
      · exact ⟨m, hm, by simpa [g, Function.update_of_ne hm0] using hm⟩
    have ht0 : t h m₁ = 0 := by
      simp [t, Pi.single_eq_of_ne hm₁f, Pi.single_eq_of_ne hm₁g]
    have hle : ∑ m, t h m ≤ (M : ℝ) - 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m₁), ht0, zero_add]
      calc ∑ m ∈ Finset.univ.erase m₁, t h m ≤ ∑ m ∈ Finset.univ.erase m₁, (1 : ℝ) :=
            Finset.sum_le_sum fun m _ => ht1 h m
        _ = (M : ℝ) - 1 := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub (Fin.pos m₁)]
            simp
    simp only [t] at hle
    linarith

-- The realizable dichotomies with two active patterns are the pairs of patterns that differ in
-- one module, listed here with the smaller cell first.
private theorem mem_twoActive_iff {S : Set (∀ m : Fin M, Fin (ℓ m) → ℝ)} :
    (S ∈ realizableDichotomies ℓ ∧ S.ncard = 2) ↔
      ∃ x : (Σ m : Fin M, (∀ m' : Fin M, Fin (ℓ m')) × Fin (ℓ m)), x.2.1 x.1 < x.2.2 ∧
        S = {pat x.2.1, pat (Function.update x.2.1 x.1 x.2.2)} := by
  constructor
  · rintro ⟨⟨w, θ, rfl⟩, h2⟩
    obtain ⟨x, y, hxy, hS⟩ := Set.ncard_eq_two.1 h2
    have hx : x ∈ gridPatterns ℓ := by
      have : x ∈ ({x, y} : Set _) := Set.mem_insert _ _
      rw [← hS] at this
      exact this.1
    have hy : y ∈ gridPatterns ℓ := by
      have : y ∈ ({x, y} : Set _) := Set.mem_insert_of_mem _ rfl
      rw [← hS] at this
      exact this.1
    obtain ⟨f, rfl⟩ := exists_pat_of_mem hx
    obtain ⟨g, rfl⟩ := exists_pat_of_mem hy
    have hfg : f ≠ g := fun e => hxy (by rw [e])
    obtain ⟨m, hm⟩ := Function.ne_iff.1 hfg
    have hrest : ∀ m', m' ≠ m → f m' = g m' := by
      intro m' hm'
      by_contra hne
      exact false_of_two_modules hm' hne hm hS
    have hg : g = Function.update f m (g m) := by
      funext m'
      by_cases h : m' = m
      · subst h; simp
      · rw [Function.update_of_ne h, hrest m' h]
    have hf : f = Function.update g m (f m) := by
      funext m'
      by_cases h : m' = m
      · subst h; simp
      · rw [Function.update_of_ne h, hrest m' h]
    rcases lt_or_gt_of_ne hm with hlt | hlt
    · exact ⟨⟨m, f, g m⟩, hlt, by rw [hS, ← hg]⟩
    · refine ⟨⟨m, g, f m⟩, hlt, ?_⟩
      rw [hS, ← hf, Set.pair_comm]
  · rintro ⟨⟨m, f, i⟩, hlt, rfl⟩
    refine ⟨pair_mem_realizableDichotomies f m i, Set.ncard_pair fun e => ?_⟩
    have := congrFun (pat_injective e) m
    simp only [Function.update_self] at this
    exact hlt.ne this

private theorem injOn_pairs :
    Set.InjOn (fun x : (Σ m : Fin M, (∀ m' : Fin M, Fin (ℓ m')) × Fin (ℓ m)) =>
        ({pat x.2.1, pat (Function.update x.2.1 x.1 x.2.2)} :
          Set (∀ m : Fin M, Fin (ℓ m) → ℝ)))
      {x | x.2.1 x.1 < x.2.2} := by
  rintro ⟨m, f, i⟩ hx ⟨m', f', i'⟩ hx' he
  simp only [Set.mem_ofPred_eq] at hx hx'
  simp only at he
  rcases (Set.pair_eq_pair_iff.1 he) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hf := pat_injective h1
    have hu := pat_injective h2
    subst hf
    have hmm : m = m' := by
      by_contra hne
      have := congrFun hu m
      rw [Function.update_self, Function.update_of_ne hne] at this
      exact hx.ne' this
    subst hmm
    have := congrFun hu m
    simp only [Function.update_self] at this
    rw [this]
  · have hf := pat_injective h1
    have hu := pat_injective h2
    exfalso
    have hm : m = m' := by
      by_contra hne
      have e1 := congrFun hf m
      have e2 := congrFun hu m
      rw [Function.update_of_ne hne] at e1
      rw [Function.update_self] at e2
      rw [e1] at hx
      exact (lt_irrefl _ (e2 ▸ hx))
    subst hm
    have e1 := congrFun hf m
    have e2 := congrFun hu m
    rw [Function.update_self] at e1 e2
    rw [e1] at hx
    rw [← e2] at hx'
    exact lt_asymm hx hx'

-- For a fixed module `m`, the pairs `(f, i)` with `f m < i`.
private theorem card_filter_lt (m : Fin M) :
    #{p : (∀ m' : Fin M, Fin (ℓ m')) × Fin (ℓ m) | p.1 m < p.2} =
      (ℓ m).choose 2 * ∏ n ∈ Finset.univ.erase m, ℓ n := by
  have hfib : ∀ i : Fin (ℓ m), #{f : ∀ m' : Fin M, Fin (ℓ m') | f m < i} =
      (i : ℕ) * ∏ n ∈ Finset.univ.erase m, ℓ n := by
    intro i
    have h1 : #{f : ∀ m' : Fin M, Fin (ℓ m') | f m < i} =
        ∑ a ∈ Finset.Iio i, #{f : ∀ m' : Fin M, Fin (ℓ m') | f m = a} := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun f : ∀ m' : Fin M, Fin (ℓ m') => f m)
        (t := Finset.Iio i) (fun f hf => by simpa using hf)]
      refine Finset.sum_congr rfl fun a ha => ?_
      congr 1
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨h ▸ Finset.mem_Iio.1 ha, h⟩
    have h2 : ∀ a : Fin (ℓ m), #{f : ∀ m' : Fin M, Fin (ℓ m') | f m = a} =
        ∏ n ∈ Finset.univ.erase m, ℓ n := fun a => by
      have := Fintype.card_filter_piFinset_eq_of_mem
        (fun m' => (Finset.univ : Finset (Fin (ℓ m')))) m (Finset.mem_univ a)
      simpa using this
    rw [h1, Finset.sum_congr rfl fun a _ => h2 a, Finset.sum_const, Fin.card_Iio, smul_eq_mul]
  have hprod : #{p : (∀ m' : Fin M, Fin (ℓ m')) × Fin (ℓ m) | p.1 m < p.2} =
      ∑ i : Fin (ℓ m), #{f : ∀ m' : Fin M, Fin (ℓ m') | f m < i} := by
    simp only [Finset.card_filter]
    rw [Fintype.sum_prod_type_right]
  rw [hprod, Finset.sum_congr rfl fun i _ => hfib i, ← Finset.sum_mul,
    Fin.sum_univ_eq_sum_range (fun i => i) (ℓ m), Nat.choose_two_right,
    Finset.sum_range_id]

/-- **Number of realizable two-field arrangements.** Let $M$ grid modules have periods
$\lambda_1, \dots, \lambda_M$ (natural numbers), and let $C_\lambda$ be the set of grid-like
patterns: the vectors $c$ in $\mathbb{R}^{\lambda_1} \times \dots \times \mathbb{R}^{\lambda_M}$
whose entries $c_{m,i}$ lie in $\{0, 1\}$ and sum to one over the cells $i$ of each module $m$. A
two-field arrangement is a realizable dichotomy
$S = \{c \in C_\lambda : w^{\mathsf T} c > \theta\}$, for weights $w$ in the same space, with
entries $w_{m,i}$, and a threshold $\theta$, where
$w^{\mathsf T} c = \sum_m \sum_i w_{m,i} c_{m,i}$, that contains exactly two patterns. The number of
two-field arrangements is

$$\sum_{m=1}^{M} \binom{\lambda_m}{2} \prod_{n \ne m} \lambda_n,$$

where $\binom{\lambda_m}{2} = \lambda_m (\lambda_m - 1) / 2$.

Source: derived here, for Eq. (36) of M. Y. Yim, L. A. Sadun, I. R. Fiete and T. Taillefumier,
*Place-cell capacity and volatility with grid-like inputs*, eLife 10 (2021), e62702, Appendix 2,
Eq. (36), which states it there for $M$ modules with integer periods. -/
theorem ncard_realizableDichotomies_two_active (ℓ : Fin M → ℕ) :
    {S | S ∈ realizableDichotomies ℓ ∧ S.ncard = 2}.ncard =
      ∑ m, (ℓ m).choose 2 * ∏ n ∈ Finset.univ.erase m, ℓ n := by
  classical
  let D : Finset (Σ m : Fin M, (∀ m' : Fin M, Fin (ℓ m')) × Fin (ℓ m)) :=
    Finset.univ.sigma fun m => {p : (∀ m' : Fin M, Fin (ℓ m')) × Fin (ℓ m) | p.1 m < p.2}
  have hset : {S | S ∈ realizableDichotomies ℓ ∧ S.ncard = 2} =
      (fun x : (Σ m : Fin M, (∀ m' : Fin M, Fin (ℓ m')) × Fin (ℓ m)) =>
        ({pat x.2.1, pat (Function.update x.2.1 x.1 x.2.2)} :
          Set (∀ m : Fin M, Fin (ℓ m) → ℝ))) '' (D : Set _) := by
    ext S
    rw [Set.mem_ofPred_eq, mem_twoActive_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, by simpa [D] using hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, by simpa [D] using hx, rfl⟩
  rw [hset, Set.InjOn.ncard_image (injOn_pairs.mono fun x hx => by simpa [D] using hx),
    Set.ncard_coe_finset, Finset.card_sigma]
  exact Finset.sum_congr rfl fun m _ => card_filter_lt m

/-! ### Two modules: the realizable fraction vanishes on the diagonal -/

section ThresholdRelation

variable {α β : Type*} [Fintype α] [Fintype β]

-- In a relation `θ < u i + v j`, the rows are nested. So a pair belongs to the relation exactly
-- when the rows at least as large as its row are at most as many as the members of its column.
private theorem threshold_iff (u : α → ℝ) (v : β → ℝ) (θ : ℝ) (i : α) (j : β) :
    θ < u i + v j ↔
      #{i' | #{j' | θ < u i + v j'} ≤ #{j' | θ < u i' + v j'}} ≤ #{i' | θ < u i' + v j} := by
  classical
  have hsub : ∀ i₁ i₂, u i₁ ≤ u i₂ →
      ({j' | θ < u i₁ + v j'} : Finset β) ⊆ ({j' | θ < u i₂ + v j'} : Finset β) := by
    intro i₁ i₂ h j' hj'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj' ⊢
    linarith
  have hcard : ∀ i₁ i₂,
      #({j' | θ < u i₁ + v j'} : Finset β) ≤ #({j' | θ < u i₂ + v j'} : Finset β) →
      ({j' | θ < u i₁ + v j'} : Finset β) ⊆ ({j' | θ < u i₂ + v j'} : Finset β) := by
    intro i₁ i₂ h
    rcases le_total (u i₁) (u i₂) with h' | h'
    · exact hsub _ _ h'
    · rw [Finset.eq_of_subset_of_card_le (hsub _ _ h') h]
  constructor
  · intro hij
    apply Finset.card_le_card
    intro i' hi'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
    exact (Finset.mem_filter.1 (hcard i i' hi' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩))).2
  · intro hle
    by_contra hij
    have hsubset : ({i' | θ < u i' + v j} : Finset α) ⊆
        ({i' | #{j' | θ < u i + v j'} ≤ #{j' | θ < u i' + v j'}} : Finset α).erase i := by
      intro i' hi'
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
      refine ⟨fun h => hij (h ▸ hi'), not_lt.1 fun hlt => hij ?_⟩
      exact (Finset.mem_filter.1 (hcard i' i hlt.le
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi'⟩))).2
    have h1 := Finset.card_le_card hsubset
    rw [Finset.card_erase_of_mem (by simp)] at h1
    have hpos : 0 < #({i' | #{j' | θ < u i + v j'} ≤ #{j' | θ < u i' + v j'}} : Finset α) :=
      Finset.card_pos.2 ⟨i, by simp⟩
    omega

end ThresholdRelation

-- The pattern of a two-module code with active cells `i` and `j`.
private def pat2 {a b : ℕ} (i : Fin a) (j : Fin b) : ∀ m, Fin (![a, b] m) → ℝ :=
  pat ((piFinTwoEquiv fun m : Fin 2 => Fin (![a, b] m)).symm (i, j))

private theorem pat_eq_pat2 {a b : ℕ} (f : ∀ m, Fin (![a, b] m)) :
    pat f = pat2 (f 0) (f 1) := by
  rw [pat2]
  congr 1
  exact ((piFinTwoEquiv fun m : Fin 2 => Fin (![a, b] m)).symm_apply_apply f).symm

private theorem pat2_mem_iff {a b : ℕ} {w : ∀ m, Fin (![a, b] m) → ℝ} {θ : ℝ}
    (i : Fin a) (j : Fin b) :
    pat2 i j ∈ {c | c ∈ gridPatterns ![a, b] ∧ θ < ∑ m, ∑ k, w m k * c m k} ↔
      θ < w 0 i + w 1 j := by
  have hm : pat2 i j ∈ gridPatterns ![a, b] := pat_mem _
  change pat2 i j ∈ gridPatterns ![a, b] ∧ θ < ∑ m, ∑ k, w m k * pat _ m k ↔ _
  rw [sum_mul_pat, Fin.sum_univ_two, and_iff_right hm]
  exact Iff.rfl

-- Realizable dichotomies of a two-module code are determined by their row and column counts.
private theorem ncard_realizableDichotomies_two_le (a b : ℕ) :
    (realizableDichotomies ![a, b]).ncard ≤ (b + 1) ^ a * (a + 1) ^ b := by
  classical
  let Φ : Set (∀ m, Fin (![a, b] m) → ℝ) → (Fin a → Fin (b + 1)) × (Fin b → Fin (a + 1)) :=
    fun S => (fun i => ⟨#{j : Fin b | pat2 i j ∈ S},
        Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩,
      fun j => ⟨#{i : Fin a | pat2 i j ∈ S},
        Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩)
  have hinj : Set.InjOn Φ (realizableDichotomies ![a, b]) := by
    rintro _ ⟨w, θ, rfl⟩ _ ⟨w', θ', rfl⟩ hΦ
    have hrow : ∀ i : Fin a, #{j : Fin b | θ < w 0 i + w 1 j} =
        #{j : Fin b | θ' < w' 0 i + w' 1 j} := by
      intro i
      have h := congrArg (fun x => ((x.1 i : Fin (b + 1)) : ℕ)) hΦ
      simp only [Φ, pat2_mem_iff] at h
      convert h using 2
    have hcol : ∀ j : Fin b, #{i : Fin a | θ < w 0 i + w 1 j} =
        #{i : Fin a | θ' < w' 0 i + w' 1 j} := by
      intro j
      have h := congrArg (fun x => ((x.2 j : Fin (a + 1)) : ℕ)) hΦ
      simp only [Φ, pat2_mem_iff] at h
      convert h using 2
    have hP : ∀ (i : Fin a) (j : Fin b), θ < w 0 i + w 1 j ↔ θ' < w' 0 i + w' 1 j := by
      intro i j
      rw [threshold_iff (fun i : Fin a => w 0 i) (fun j : Fin b => w 1 j),
        threshold_iff (fun i : Fin a => w' 0 i) (fun j : Fin b => w' 1 j)]
      simp only [hrow, hcol]
    ext c
    constructor
    · intro hc
      obtain ⟨f, rfl⟩ := exists_pat_of_mem hc.1
      rw [pat_eq_pat2] at hc ⊢
      exact (pat2_mem_iff _ _).2 ((hP _ _).1 ((pat2_mem_iff _ _).1 hc))
    · intro hc
      obtain ⟨f, rfl⟩ := exists_pat_of_mem hc.1
      rw [pat_eq_pat2] at hc ⊢
      exact (pat2_mem_iff _ _).2 ((hP _ _).2 ((pat2_mem_iff _ _).1 hc))
  calc (realizableDichotomies ![a, b]).ncard
      ≤ (Set.univ : Set ((Fin a → Fin (b + 1)) × (Fin b → Fin (a + 1)))).ncard :=
        Set.ncard_le_ncard_of_injOn Φ (fun _ _ => Set.mem_univ _) hinj
    _ = (b + 1) ^ a * (a + 1) ^ b := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card]
        simp

private theorem two_mul_sq_le_two_pow {n : ℕ} (hn : 10 ≤ n) : 2 * (n + 1) ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    calc 2 * (n + 1 + 1) ^ 2 ≤ 2 * (2 * (n + 1) ^ 2) := by nlinarith
      _ ≤ 2 * 2 ^ n := by omega
      _ = 2 ^ (n + 1) := by ring

/-- **Realizable dichotomies are a vanishing fraction on the diagonal.** For a natural number $n$,
let two grid modules both have period $n$, and let $C_{(n,n)}$ be the set of the $n^2$ grid-like
patterns: the vectors $c \in \mathbb{R}^{n} \times \mathbb{R}^{n}$ whose entries $c_{m,i}$, one for
each module $m \in \{1, 2\}$ and cell $i \in \{1, \dots, n\}$, lie in $\{0, 1\}$ and sum to one over
the cells of each module. Let $N_{n,n}$ count the realizable dichotomies of $C_{(n,n)}$: the sets
$\{c \in C_{(n,n)} : w^{\mathsf T} c > \theta\}$ for weights
$w \in \mathbb{R}^{n} \times \mathbb{R}^{n}$, with entries $w_{m,i}$, and thresholds
$\theta \in \mathbb{R}$, where $w^{\mathsf T} c = \sum_m \sum_i w_{m,i} c_{m,i}$, the empty set and
the whole of $C_{(n,n)}$ included. Then $N_{n,n} / 2^{n^2} \to 0$ as $n \to \infty$: among all
$2^{n^2}$ subsets of $C_{(n,n)}$, the realizable ones form a vanishing fraction.

Source: derived here, for the claim after Eq. (3) of M. Y. Yim, L. A. Sadun, I. R. Fiete and
T. Taillefumier, *Place-cell capacity and volatility with grid-like inputs*, eLife 10 (2021),
e62702, Results, paragraph after Eq. (3), and Table 1, which states it there for two modules of
equal period. -/
theorem tendsto_ncard_realizableDichotomies_diagonal_div_two_pow :
    Tendsto (fun n : ℕ => ((realizableDichotomies ![n, n]).ncard : ℝ) / 2 ^ (n ^ 2)) atTop
      (𝓝 0) := by
  have hb : ∀ n : ℕ, ((realizableDichotomies ![n, n]).ncard : ℝ) / 2 ^ (n ^ 2) ≤
      (((n : ℝ) + 1) ^ 2 / 2 ^ n) ^ n := by
    intro n
    have h := ncard_realizableDichotomies_two_le n n
    have h' : ((realizableDichotomies ![n, n]).ncard : ℝ) ≤ ((n : ℝ) + 1) ^ (2 * n) := by
      have : ((n + 1) ^ n * (n + 1) ^ n : ℕ) = (n + 1) ^ (2 * n) := by ring
      exact_mod_cast h.trans this.le
    rw [div_pow, ← pow_mul, ← pow_mul, ← sq]
    exact div_le_div_of_nonneg_right h' (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [eventually_ge_atTop 10] with n hn
  refine (hb n).trans (pow_le_pow_left₀ (by positivity) ?_ n)
  rw [div_le_iff₀ (by positivity)]
  have := two_mul_sq_le_two_pow hn
  have h2 : (2 * ((n : ℝ) + 1) ^ 2) ≤ 2 ^ n := by exact_mod_cast this
  linarith

end Domains.Biology.Neuroscience.GridCodeDichotomies
