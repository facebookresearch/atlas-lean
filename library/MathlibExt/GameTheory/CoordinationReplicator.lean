/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.LemkeHowson
public import MathlibExt.Analysis.Convex.StdSimplexWeights
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Order.Star.Real

/-!
# Discrete replicator dynamics in two-player coordination games

A real `M × N` matrix `B` defines the coordination game `(B, B)`: when player 1 plays the pure
strategy `i` and player 2 plays `j`, both receive `B i j`. Mixed strategies are points of the
standard simplices `Δ_M = Convexity.StdSimplex ℝ M` and `Δ_N`; a pair of them is sent to its
pair of weight vectors in `(M → ℝ) × (N → ℝ)` by `profileVec`, and both players receive the
expected payoff `xᵀ B y` (`payoff`). The discrete replicator dynamics maps `z = (x, y)` to
`replicatorMap B z = (x', y')`,

  `x'ᵢ = xᵢ (B y)ᵢ / xᵀ B y`,   `y'ⱼ = yⱼ (xᵀ B)ⱼ / xᵀ B y`

(Mehta, Panageas and Piliouras 2015, equation (4) with `A = B`).

Linear stability of a fixed point `r` is read on the derivative at `r` of the map above, which is
defined by the same formula on all pairs of vectors with `xᵀ B y ≠ 0`, restricted to the tangent
space `tangentSpace M N` of `Δ_M × Δ_N`, the pairs of vectors whose coordinates each sum to zero
(`tangentJacobian`): `r` is linearly stable when every complex root of the characteristic
polynomial of that restriction has modulus at most `1` (`IsLinearlyStable`, Mehta, Panageas and
Piliouras 2015, Definition 8). The source takes the Jacobian of the map in an affine chart that
eliminates one coordinate of each player, `x_{i₀} = 1 - ∑_{i ≠ i₀} xᵢ` and
`y_{j₀} = 1 - ∑_{j ≠ j₀} yⱼ` (`chartJacobian`, `hasFDerivAt_chart`, `chartInv_fst`); where
`xᵀ B y ≠ 0`, it has the characteristic polynomial of the restriction above
(`charpoly_chartJacobian`).

## Main definitions

* `payoff B z`: the common expected payoff `xᵀ B y`.
* `replicatorMap B`: the discrete replicator dynamics of the coordination game `(B, B)`.
* `profileVec w`: the weight vectors of a pair `w` of mixed strategies.
* `IsWeaklyStable B x y`: weakly stable Nash equilibrium (Kleinberg, Piliouras and Tardos 2009;
  Mehta, Panageas and Piliouras 2015, Definition 5).
* `IsPure x y`: both players play a pure strategy.
* `tangentSpace M N`, `tangentJacobian B r`, `IsLinearlyStable B r`: linear stability of a fixed
  point (Definition 8 of the source).
* `chartLin`, `chartInvLin`, `chartJacobian B r i₀ j₀`: the affine chart of `Δ_M × Δ_N` that drops
  the coordinates `i₀` and `j₀`, and `P ∘ Df(r) ∘ L`, the Jacobian of the map in it where
  `xᵀ B y ≠ 0`.
* `profileChart i₀ j₀`: the coordinates of a pair of mixed strategies in that chart.

## Main results

* `replicatorMap_mem_range`: for a matrix with positive entries the map sends `Δ_M × Δ_N` to
  itself.
* `isFixedPt_replicatorMap_iff`: where `xᵀ B y ≠ 0`, the fixed points are the profiles at which
  every strategy in use earns the mean payoff.
* `exists_isOpen_contDiffOn_replicatorMap`: for a matrix with positive entries the map is smooth
  on an open neighbourhood of `Δ_M × Δ_N`.
* `fderiv_replicatorMap_apply`: the derivative of the map where `xᵀ B y ≠ 0`.
* `IsWeaklyStable.isPure`: if the entries of each row and of each column of `B` are distinct,
  every weakly stable Nash equilibrium is pure (Lemma 6 of the source, which states it for "a row
  or a column"; both are needed, as in its Theorem 13).
* `isBimatrixNash_iff_le`: Nash equilibria of `(B, B)` by pure deviations.
* `isBimatrixNash_of_isLinearlyStable`: a linearly stable fixed point with positive payoff is
  a Nash equilibrium (Lemma 9 of the source).
* `isWeaklyStable_of_isLinearlyStable`: a linearly stable fixed point with positive payoff is a
  weakly stable Nash equilibrium (Lemma 10 of the source).
* `hasFDerivAt_chart`, `charpoly_chartJacobian`: where `xᵀ B y ≠ 0`, the chart Jacobian is the
  derivative of the map in the chart and has the characteristic polynomial of the tangent
  Jacobian.
* `profileChart_injective`: the chart is injective on `Δ_M × Δ_N`.
* `setOf_not_tendsto_isWeaklyStable_subset`, `setOf_not_tendsto_isPure_subset`: for a matrix with
  positive entries (for the second, also with distinct entries in each row and in each column), if
  every orbit converges to a fixed point, an initial condition whose orbit converges to no weakly
  stable (no pure) Nash equilibrium converges to a fixed point that is not linearly stable (the
  deduction of Theorem 13 from Theorem 12 in the source).

## References

* R. Mehta, I. Panageas and G. Piliouras, *Natural selection as an inhibitor of genetic
  diversity: multiplicative weights updates algorithm and a conjecture of haploid genetics*,
  Proceedings of ITCS 2015, ACM (2015), 73 (one-page abstract), doi:10.1145/2688073.2688118;
  full version and numbering:
  arXiv:1408.6270v3: equation (4), equation (8), Definitions 5 and 8, Lemmas 6, 9 and 10, and the
  proof of Theorem 13.
* R. Kleinberg, G. Piliouras and É. Tardos, *Multiplicative updates outperform generic no-regret
  learning in congestion games*, Proceedings of STOC 2009, ACM (2009), 533–542 (weakly stable
  equilibria).
-/

@[expose] public section

open Finset Filter Topology Convexity
open scoped Matrix ContDiff

namespace MathlibExt.GameTheory.CoordinationReplicator

variable {M N : Type*} [Fintype M] [Fintype N]

/-! ### The map -/

-- **Common expected payoff of a coordination game.** For a real `M × N` matrix `B` and a pair `z =
-- (x, y)` of vectors, `payoff B z = xᵀ B y = ∑ᵢ xᵢ ∑ⱼ Bᵢⱼ yⱼ`. When `x` and `y` are mixed
-- strategies, both players of the coordination game `(B, B)` receive this expected payoff.
def payoff (B : Matrix M N ℝ) (z : (M → ℝ) × (N → ℝ)) : ℝ :=
  z.1 ⬝ᵥ (B *ᵥ z.2)

/-- **Discrete replicator dynamics of a coordination game** (Mehta, Panageas and Piliouras 2015,
equation (4) with `A = B`). For a real `M × N` matrix `B`, the map sends `z = (x, y)` to
`(x', y')` with `x'ᵢ = xᵢ (B y)ᵢ / xᵀ B y` and `y'ⱼ = yⱼ (xᵀ B)ⱼ / xᵀ B y`. It is defined for all
pairs of vectors, with Lean's `a / 0 = 0` where `xᵀ B y = 0`. -/
noncomputable def replicatorMap (B : Matrix M N ℝ) (z : (M → ℝ) × (N → ℝ)) :
    (M → ℝ) × (N → ℝ) :=
  (fun i => z.1 i * (B *ᵥ z.2) i / payoff B z, fun j => z.2 j * (z.1 ᵥ* B) j / payoff B z)

variable {B : Matrix M N ℝ} {z : (M → ℝ) × (N → ℝ)}

-- The payoff as the `y`-weighted mean of the column payoffs `(xᵀ B)ⱼ`.
theorem payoff_eq_vecMul_dotProduct (B : Matrix M N ℝ) (z : (M → ℝ) × (N → ℝ)) :
    payoff B z = (z.1 ᵥ* B) ⬝ᵥ z.2 := by
  rw [payoff, Matrix.dotProduct_mulVec]

-- **The weight vectors of a pair of mixed strategies**, as a point of `(M → ℝ) × (N → ℝ)`. Its
-- range is the product `Δ_M × Δ_N` of the standard simplices (`mem_range_profileVec_iff`).
def profileVec (w : StdSimplex ℝ M × StdSimplex ℝ N) : (M → ℝ) × (N → ℝ) :=
  (fun i => w.1.weights i, fun j => w.2.weights j)

omit [Fintype M] [Fintype N] in
@[simp]
theorem profileVec_fst (w : StdSimplex ℝ M × StdSimplex ℝ N) (i : M) :
    (profileVec w).1 i = w.1.weights i := rfl

omit [Fintype M] [Fintype N] in
@[simp]
theorem profileVec_snd (w : StdSimplex ℝ M × StdSimplex ℝ N) (j : N) :
    (profileVec w).2 j = w.2.weights j := rfl

-- The range of `profileVec` is `Δ_M × Δ_N`: the pairs of vectors with nonnegative coordinates that
-- each sum to `1`.
theorem mem_range_profileVec_iff :
    z ∈ Set.range (profileVec (M := M) (N := N)) ↔
      (∀ i, 0 ≤ z.1 i) ∧ ∑ i, z.1 i = 1 ∧ (∀ j, 0 ≤ z.2 j) ∧ ∑ j, z.2 j = 1 := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨fun i => w.1.weights_nonneg i, w.1.total_of_fintype, fun j => w.2.weights_nonneg j,
      w.2.total_of_fintype⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨(StdSimplex.ofWeights z.1 h1 h2, StdSimplex.ofWeights z.2 h3 h4), by
      ext <;> simp⟩

-- The common expected payoff of a pair of mixed strategies is the bimatrix payoff
-- `LemkeHowsonWanted.bilinPayoff`.
theorem payoff_profileVec (B : Matrix M N ℝ) (w : StdSimplex ℝ M × StdSimplex ℝ N) :
    payoff B (profileVec w) = LemkeHowsonWanted.bilinPayoff B w.1 w.2 := by
  simp only [payoff, LemkeHowsonWanted.bilinPayoff, dotProduct, Matrix.mulVec, profileVec,
    Finset.mul_sum, mul_assoc]

-- Some coordinate of a mixed strategy is positive.
theorem exists_weights_pos {ι : Type*} (x : StdSimplex ℝ ι) : ∃ i, 0 < x.weights i := by
  obtain ⟨i, hi⟩ := x.support_weights_nonempty
  exact ⟨i, lt_of_le_of_ne (x.weights_nonneg i) (Ne.symm (Finsupp.mem_support_iff.1 hi))⟩

-- A mixed strategy whose positive coordinates are all at `i₀` is the pure strategy `i₀`.
theorem eq_single_of_forall_pos {ι : Type*} (x : StdSimplex ℝ ι) {i₀ : ι}
    (h : ∀ i, 0 < x.weights i → i = i₀) : x = StdSimplex.single i₀ := by
  have hpos : ∀ i, x.weights i ≠ 0 ↔ i = i₀ := by
    intro i
    constructor
    · intro hi
      exact h i (lt_of_le_of_ne (x.weights_nonneg i) (Ne.symm hi))
    · rintro rfl
      obtain ⟨j, hj⟩ := exists_weights_pos x
      rw [← h j hj]
      exact hj.ne'
  rw [← StdSimplex.support_weights_eq_singleton]
  ext i
  simp [hpos]

omit [Fintype M] in
-- With positive entries, `(B y)ᵢ > 0` for every mixed strategy `y`.
theorem mulVec_weights_pos (hB : ∀ i j, 0 < B i j) (y : StdSimplex ℝ N) (i : M) :
    0 < (B *ᵥ fun j => y.weights j) i := by
  obtain ⟨j, hj⟩ := exists_weights_pos y
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hB i k).le (y.weights_nonneg k))
    ⟨j, Finset.mem_univ j, mul_pos (hB i j) hj⟩

omit [Fintype N] in
-- With positive entries, `(xᵀ B)ⱼ > 0` for every mixed strategy `x`.
theorem vecMul_weights_pos (hB : ∀ i j, 0 < B i j) (x : StdSimplex ℝ M) (j : N) :
    0 < ((fun i => x.weights i) ᵥ* B) j := by
  obtain ⟨i, hi⟩ := exists_weights_pos x
  exact Finset.sum_pos' (fun k _ => mul_nonneg (x.weights_nonneg k) (hB k j).le)
    ⟨i, Finset.mem_univ i, mul_pos hi (hB i j)⟩

-- With positive entries, the payoff of a pair of mixed strategies is positive.
theorem payoff_profileVec_pos (hB : ∀ i j, 0 < B i j) (w : StdSimplex ℝ M × StdSimplex ℝ N) :
    0 < payoff B (profileVec w) := by
  obtain ⟨i, hi⟩ := exists_weights_pos w.1
  exact Finset.sum_pos' (fun k _ => mul_nonneg (w.1.weights_nonneg k)
      (mulVec_weights_pos hB w.2 k).le)
    ⟨i, Finset.mem_univ i, mul_pos hi (mulVec_weights_pos hB w.2 i)⟩

/-- **The dynamics stays on `Δ_M × Δ_N`.** For a real matrix `B` with positive entries, the
discrete replicator map sends the weight vectors of a pair of mixed strategies to the weight
vectors of a pair of mixed strategies. -/
theorem replicatorMap_mem_range (hB : ∀ i j, 0 < B i j) (w : StdSimplex ℝ M × StdSimplex ℝ N) :
    replicatorMap B (profileVec w) ∈ Set.range profileVec := by
  have hP := payoff_profileVec_pos hB w
  rw [mem_range_profileVec_iff]
  refine ⟨fun i => ?_, ?_, fun j => ?_, ?_⟩
  · exact div_nonneg (mul_nonneg (w.1.weights_nonneg i) (mulVec_weights_pos hB w.2 i).le) hP.le
  · simp only [replicatorMap, ← Finset.sum_div]
    exact div_self hP.ne'
  · exact div_nonneg (mul_nonneg (w.2.weights_nonneg j) (vecMul_weights_pos hB w.1 j).le) hP.le
  · simp only [replicatorMap, ← Finset.sum_div]
    rw [show ∑ j, (profileVec w).2 j * ((profileVec w).1 ᵥ* B) j = payoff B (profileVec w) by
      rw [payoff_eq_vecMul_dotProduct, dotProduct_comm]; rfl]
    exact div_self hP.ne'

/-- **Fixed points.** Where `xᵀ B y ≠ 0`, `z = (x, y)` is a fixed point of the discrete
replicator map exactly when every strategy in use earns the mean payoff:
`(B y)ᵢ = xᵀ B y` whenever `xᵢ ≠ 0`, and `(xᵀ B)ⱼ = xᵀ B y` whenever `yⱼ ≠ 0`. -/
theorem isFixedPt_replicatorMap_iff (hz : payoff B z ≠ 0) :
    Function.IsFixedPt (replicatorMap B) z ↔
      (∀ i, z.1 i ≠ 0 → (B *ᵥ z.2) i = payoff B z) ∧
        ∀ j, z.2 j ≠ 0 → (z.1 ᵥ* B) j = payoff B z := by
  have key : ∀ a b : ℝ, a * b / payoff B z = a ↔ (a ≠ 0 → b = payoff B z) := by
    intro a b
    rw [div_eq_iff hz]
    constructor
    · intro h ha
      exact mul_left_cancel₀ ha h
    · intro h
      by_cases ha : a = 0
      · simp [ha]
      · rw [h ha]
  rw [Function.IsFixedPt, Prod.ext_iff, funext_iff, funext_iff]
  exact Iff.and (forall_congr' fun i => key _ _) (forall_congr' fun j => key _ _)

/-! ### Equilibria -/

-- **Nash equilibria of a coordination game by pure deviations.** A pair `(x, y)` of mixed
-- strategies is a Nash equilibrium of the coordination game `(B, B)` exactly when no pure strategy
-- earns more than `xᵀ B y` against the other player's mixed strategy: `(B y)ᵢ ≤ xᵀ B y` for every
-- `i` and `(xᵀ B)ⱼ ≤ xᵀ B y` for every `j`.
theorem isBimatrixNash_iff_le (x : StdSimplex ℝ M) (y : StdSimplex ℝ N) :
    LemkeHowsonWanted.IsBimatrixNash B B x y ↔
      (∀ i, (B *ᵥ (profileVec (x, y)).2) i ≤ payoff B (profileVec (x, y))) ∧
        ∀ j, ((profileVec (x, y)).1 ᵥ* B) j ≤ payoff B (profileVec (x, y)) := by
  classical
  refine (LemkeHowsonWanted.isBimatrixNash_iff_forall_pure_deviation_le B B x y).trans ?_
  rw [payoff_profileVec]
  refine Iff.and (forall_congr' fun i => ?_) (forall_congr' fun j => ?_)
  · simp [LemkeHowsonWanted.bilinPayoff, Finsupp.single_apply, ite_mul, Matrix.mulVec,
      dotProduct, profileVec]
  · simp [LemkeHowsonWanted.bilinPayoff, Finsupp.single_apply, mul_ite, Matrix.vecMul,
      dotProduct, profileVec]

/-- **Weakly stable Nash equilibrium** (Kleinberg, Piliouras and Tardos 2009; Mehta, Panageas and
Piliouras 2015, Definition 5). A Nash equilibrium `(x, y)` of the coordination game `(B, B)`
(`LemkeHowsonWanted.IsBimatrixNash B B x y`) is weakly stable when fixing either player to a pure
strategy in the support of its mixed strategy leaves the other player indifferent among the
strategies in its own support: `B i j = B i j'` for `i` with `xᵢ > 0` and `j`, `j'` with
`yⱼ, yⱼ' > 0`, and `B i j = B i' j` for `j` with `yⱼ > 0` and `i`, `i'` with `xᵢ, xᵢ' > 0`. -/
def IsWeaklyStable (B : Matrix M N ℝ) (x : StdSimplex ℝ M) (y : StdSimplex ℝ N) : Prop :=
  LemkeHowsonWanted.IsBimatrixNash B B x y ∧
    (∀ i, 0 < x.weights i → ∀ j j', 0 < y.weights j → 0 < y.weights j' → B i j = B i j') ∧
      ∀ j, 0 < y.weights j → ∀ i i', 0 < x.weights i → 0 < x.weights i' → B i j = B i' j

-- **Pure strategy profile.** Both players play a single pure strategy: `x = StdSimplex.single i`
-- and `y = StdSimplex.single j`.
def IsPure (x : StdSimplex ℝ M) (y : StdSimplex ℝ N) : Prop :=
  ∃ i j, x = StdSimplex.single i ∧ y = StdSimplex.single j

/-- **Weakly stable equilibria are pure when payoffs are distinct** (Mehta, Panageas and
Piliouras 2015, Lemma 6). If the entries of each row of `B` are pairwise distinct and the entries
of each column of `B` are pairwise distinct, every weakly stable Nash equilibrium of the
coordination game `(B, B)` is a pure strategy profile. The source states Lemma 6 for "a row or a
column"; both hypotheses are used here, as in the source's Theorem 13. -/
theorem IsWeaklyStable.isPure {x : StdSimplex ℝ M} {y : StdSimplex ℝ N}
    (h : IsWeaklyStable B x y) (hrow : ∀ i j j', j ≠ j' → B i j ≠ B i j')
    (hcol : ∀ j i i', i ≠ i' → B i j ≠ B i' j) : IsPure x y := by
  obtain ⟨-, hw1, hw2⟩ := h
  obtain ⟨i₀, hi₀⟩ := exists_weights_pos x
  obtain ⟨j₀, hj₀⟩ := exists_weights_pos y
  refine ⟨i₀, j₀, ?_, ?_⟩
  · refine eq_single_of_forall_pos x fun i hi => ?_
    by_contra hne
    exact hcol j₀ i i₀ hne (hw2 j₀ hj₀ i i₀ hi hi₀)
  · refine eq_single_of_forall_pos y fun j hj => ?_
    by_contra hne
    exact hrow i₀ j j₀ hne (hw1 i₀ hi₀ j j₀ hj hj₀)

/-! ### Smoothness and derivative -/

omit [Fintype M] in
private lemma mulVec_eq_sum (B : Matrix M N ℝ) (y : N → ℝ) (i : M) :
    (B *ᵥ y) i = ∑ j, B i j * y j := rfl

omit [Fintype N] in
private lemma vecMul_eq_sum (B : Matrix M N ℝ) (x : M → ℝ) (j : N) :
    (x ᵥ* B) j = ∑ i, x i * B i j := rfl

private lemma payoff_eq_sum (B : Matrix M N ℝ) (z : (M → ℝ) × (N → ℝ)) :
    payoff B z = ∑ i, z.1 i * ∑ j, B i j * z.2 j := rfl

-- The set where the payoff does not vanish is open.
theorem isOpen_setOf_payoff_ne_zero (B : Matrix M N ℝ) :
    IsOpen {z : (M → ℝ) × (N → ℝ) | payoff B z ≠ 0} := by
  refine isOpen_ne_fun ?_ continuous_const
  have : payoff B = fun z : (M → ℝ) × (N → ℝ) => ∑ i, z.1 i * ∑ j, B i j * z.2 j :=
    funext (payoff_eq_sum B)
  rw [this]
  fun_prop

-- **Smoothness.** The discrete replicator map is smooth on the open set where `xᵀ B y ≠ 0`.
theorem contDiffOn_replicatorMap (B : Matrix M N ℝ) :
    ContDiffOn ℝ ∞ (replicatorMap B) {z | payoff B z ≠ 0} := by
  have hP : ContDiff ℝ ∞ (payoff B) := by
    have : payoff B = fun z : (M → ℝ) × (N → ℝ) => ∑ i, z.1 i * ∑ j, B i j * z.2 j :=
      funext (payoff_eq_sum B)
    rw [this]
    fun_prop
  refine ContDiffOn.prodMk (contDiffOn_pi.2 fun i => ?_) (contDiffOn_pi.2 fun j => ?_)
  · refine ContDiffOn.div (ContDiff.contDiffOn ?_) hP.contDiffOn fun z hz => hz
    simp only [mulVec_eq_sum]
    fun_prop
  · refine ContDiffOn.div (ContDiff.contDiffOn ?_) hP.contDiffOn fun z hz => hz
    simp only [vecMul_eq_sum]
    fun_prop

/-- **The map is smooth near `Δ_M × Δ_N`.** For a real matrix `B` with positive entries, the
discrete replicator map is smooth on an open set containing `Δ_M × Δ_N`. -/
theorem exists_isOpen_contDiffOn_replicatorMap (hB : ∀ i j, 0 < B i j) :
    ∃ U : Set ((M → ℝ) × (N → ℝ)), IsOpen U ∧ Set.range profileVec ⊆ U ∧
      ContDiffOn ℝ ∞ (replicatorMap B) U :=
  ⟨_, isOpen_setOf_payoff_ne_zero B, by
    rintro _ ⟨w, rfl⟩
    exact (payoff_profileVec_pos hB w).ne', contDiffOn_replicatorMap B⟩

-- The discrete replicator map is differentiable where `xᵀ B y ≠ 0`.
theorem differentiableAt_replicatorMap (hz : payoff B z ≠ 0) :
    DifferentiableAt ℝ (replicatorMap B) z :=
  ((contDiffOn_replicatorMap B).differentiableOn (by simp)).differentiableAt
    ((isOpen_setOf_payoff_ne_zero B).mem_nhds hz)

/-- The payoff along the line `t ↦ z + t v` is a quadratic polynomial in `t`. -/
private lemma payoff_add_smul (B : Matrix M N ℝ) (z v : (M → ℝ) × (N → ℝ)) (t : ℝ) :
    payoff B (z + t • v) = payoff B z + t * (v.1 ⬝ᵥ (B *ᵥ z.2) + z.1 ⬝ᵥ (B *ᵥ v.2)) +
      t ^ 2 * (v.1 ⬝ᵥ (B *ᵥ v.2)) := by
  simp only [payoff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  ring

-- **Derivative of the discrete replicator map.** Where `xᵀ B y ≠ 0`, the derivative of
-- `replicatorMap B` at `z = (x, y)` sends `v = (u, w)` to the pair with coordinates `(uᵢ (B y)ᵢ +
-- xᵢ (B w)ᵢ) / P - xᵢ (B y)ᵢ P' / P²` and `(wⱼ (xᵀ B)ⱼ + yⱼ (uᵀ B)ⱼ) / P - yⱼ (xᵀ B)ⱼ P' / P²`,
-- where `P = xᵀ B y` and `P' = uᵀ B y + xᵀ B w`.
theorem fderiv_replicatorMap_apply (hz : payoff B z ≠ 0) (v : (M → ℝ) × (N → ℝ)) :
    fderiv ℝ (replicatorMap B) z v =
      (fun i => (v.1 i * (B *ᵥ z.2) i + z.1 i * (B *ᵥ v.2) i) / payoff B z -
          z.1 i * (B *ᵥ z.2) i * (v.1 ⬝ᵥ (B *ᵥ z.2) + z.1 ⬝ᵥ (B *ᵥ v.2)) / payoff B z ^ 2,
        fun j => (v.2 j * (z.1 ᵥ* B) j + z.2 j * (v.1 ᵥ* B) j) / payoff B z -
          z.2 j * (z.1 ᵥ* B) j * (v.1 ⬝ᵥ (B *ᵥ z.2) + z.1 ⬝ᵥ (B *ᵥ v.2)) / payoff B z ^ 2) := by
  have h1 : HasDerivAt (fun t : ℝ => replicatorMap B (z + t • v))
      (fderiv ℝ (replicatorMap B) z v) 0 := by
    have hl : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
      rwa [one_smul] at this
    have hd : HasFDerivAt (replicatorMap B) (fderiv ℝ (replicatorMap B) z) (z + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]
      exact (differentiableAt_replicatorMap hz).hasFDerivAt
    exact hd.comp_hasDerivAt (0 : ℝ) hl
  -- the line through `z` in the direction `v`, coordinate by coordinate
  have hlin : ∀ a b : ℝ, ∀ f : ℝ → ℝ, (∀ t, f t = a + t * b) → HasDerivAt f b 0 := by
    intro a b f hf
    have h := ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
    refine (h.congr_deriv (by simp)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    simp [hf t]
  have hc : HasDerivAt (fun t : ℝ => payoff B (z + t • v))
      (v.1 ⬝ᵥ (B *ᵥ z.2) + z.1 ⬝ᵥ (B *ᵥ v.2)) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).mul_const
      (v.1 ⬝ᵥ (B *ᵥ z.2) + z.1 ⬝ᵥ (B *ᵥ v.2))).const_add (payoff B z)).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (v.1 ⬝ᵥ (B *ᵥ v.2)))
    refine (h.congr_deriv (by simp)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    simp only [Pi.add_apply, id]
    exact payoff_add_smul B z v t
  have hc0 : payoff B (z + (0 : ℝ) • v) ≠ 0 := by rwa [zero_smul, add_zero]
  have h2 : HasDerivAt (fun t : ℝ => replicatorMap B (z + t • v))
      (fun i => (v.1 i * (B *ᵥ z.2) i + z.1 i * (B *ᵥ v.2) i) / payoff B z -
          z.1 i * (B *ᵥ z.2) i * (v.1 ⬝ᵥ (B *ᵥ z.2) + z.1 ⬝ᵥ (B *ᵥ v.2)) / payoff B z ^ 2,
        fun j => (v.2 j * (z.1 ᵥ* B) j + z.2 j * (v.1 ᵥ* B) j) / payoff B z -
          z.2 j * (z.1 ᵥ* B) j * (v.1 ⬝ᵥ (B *ᵥ z.2) + z.1 ⬝ᵥ (B *ᵥ v.2)) / payoff B z ^ 2)
      0 := by
    refine HasDerivAt.prodMk (hasDerivAt_pi.2 fun i => ?_) (hasDerivAt_pi.2 fun j => ?_)
    · have ha : HasDerivAt (fun t : ℝ => (z + t • v).1 i) (v.1 i) 0 :=
        hlin (z.1 i) (v.1 i) _ fun t => by simp
      have hb : HasDerivAt (fun t : ℝ => (B *ᵥ (z + t • v).2) i) ((B *ᵥ v.2) i) 0 :=
        hlin ((B *ᵥ z.2) i) ((B *ᵥ v.2) i) _ fun t => by
          simp [Matrix.mulVec_add, Matrix.mulVec_smul]
      refine ((ha.mul hb).div hc hc0).congr_deriv ?_
      simp only [zero_smul, add_zero, Pi.mul_apply]
      field_simp
    · have ha : HasDerivAt (fun t : ℝ => (z + t • v).2 j) (v.2 j) 0 :=
        hlin (z.2 j) (v.2 j) _ fun t => by simp
      have hb : HasDerivAt (fun t : ℝ => ((z + t • v).1 ᵥ* B) j) ((v.1 ᵥ* B) j) 0 :=
        hlin ((z.1 ᵥ* B) j) ((v.1 ᵥ* B) j) _ fun t => by
          simp [Matrix.add_vecMul, Matrix.smul_vecMul]
      refine ((ha.mul hb).div hc hc0).congr_deriv ?_
      simp only [zero_smul, add_zero, Pi.mul_apply]
      field_simp
  exact h1.unique h2

/-! ### Linear stability -/

-- The vectors of `ι → ℝ` whose coordinates sum to zero.
def sumZero (ι : Type*) [Fintype ι] : Submodule ℝ (ι → ℝ) where
  carrier := {v | ∑ i, v i = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib] at *
    rw [ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' := by
    intro c v hv
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at *
    rw [hv, mul_zero]

theorem mem_sumZero {ι : Type*} [Fintype ι] {v : ι → ℝ} : v ∈ sumZero ι ↔ ∑ i, v i = 0 :=
  Iff.rfl

-- **Tangent space of `Δ_M × Δ_N`**: the pairs `(u, w)` of vectors with `∑ᵢ uᵢ = 0` and `∑ⱼ wⱼ = 0`.
def tangentSpace (M N : Type*) [Fintype M] [Fintype N] : Submodule ℝ ((M → ℝ) × (N → ℝ)) :=
  (sumZero M).prod (sumZero N)

theorem mem_tangentSpace {v : (M → ℝ) × (N → ℝ)} :
    v ∈ tangentSpace M N ↔ ∑ i, v.1 i = 0 ∧ ∑ j, v.2 j = 0 :=
  Iff.rfl

-- The derivative of the discrete replicator map takes values in the tangent space of `Δ_M × Δ_N`
-- wherever `xᵀ B y ≠ 0`.
theorem fderiv_replicatorMap_mem_tangentSpace (hz : payoff B z ≠ 0) (v : (M → ℝ) × (N → ℝ)) :
    fderiv ℝ (replicatorMap B) z v ∈ tangentSpace M N := by
  rw [fderiv_replicatorMap_apply hz, mem_tangentSpace]
  have h1 : ∑ i, z.1 i * (B *ᵥ z.2) i = payoff B z := rfl
  have h2 : ∑ j, z.2 j * (z.1 ᵥ* B) j = payoff B z := by
    rw [payoff_eq_vecMul_dotProduct, dotProduct_comm]; rfl
  have h3 : ∑ i, v.1 i * (B *ᵥ z.2) i = v.1 ⬝ᵥ (B *ᵥ z.2) := rfl
  have h4 : ∑ i, z.1 i * (B *ᵥ v.2) i = z.1 ⬝ᵥ (B *ᵥ v.2) := rfl
  have h5 : ∑ j, v.2 j * (z.1 ᵥ* B) j = z.1 ⬝ᵥ (B *ᵥ v.2) := by
    rw [Matrix.dotProduct_mulVec, dotProduct_comm]; rfl
  have h6 : ∑ j, z.2 j * (v.1 ᵥ* B) j = v.1 ⬝ᵥ (B *ᵥ z.2) := by
    rw [Matrix.dotProduct_mulVec, dotProduct_comm]; rfl
  constructor
  · simp only [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib, h3, h4]
    rw [show ∑ i, z.1 i * (B *ᵥ z.2) i * (v.1 ⬝ᵥ (B *ᵥ z.2) + z.1 ⬝ᵥ (B *ᵥ v.2)) =
        payoff B z * (v.1 ⬝ᵥ (B *ᵥ z.2) + z.1 ⬝ᵥ (B *ᵥ v.2)) by rw [← h1, Finset.sum_mul]]
    field_simp
    ring
  · simp only [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib, h5, h6]
    rw [show ∑ j, z.2 j * (z.1 ᵥ* B) j * (v.1 ⬝ᵥ (B *ᵥ z.2) + z.1 ⬝ᵥ (B *ᵥ v.2)) =
        payoff B z * (v.1 ⬝ᵥ (B *ᵥ z.2) + z.1 ⬝ᵥ (B *ᵥ v.2)) by rw [← h2, Finset.sum_mul]]
    field_simp
    ring

/-- **Jacobian of the discrete replicator map on the tangent space.** At a point `r` where the
derivative of `replicatorMap B` maps `tangentSpace M N` into itself (every `r` with
`payoff B r ≠ 0`, `fderiv_replicatorMap_mem_tangentSpace`), the restriction of that derivative to
`tangentSpace M N`, an endomorphism of `tangentSpace M N`; it is `0` at the other points. -/
noncomputable def tangentJacobian (B : Matrix M N ℝ) (r : (M → ℝ) × (N → ℝ)) :
    Module.End ℝ (tangentSpace M N) := by
  classical
  exact if h : ∀ v ∈ tangentSpace M N, fderiv ℝ (replicatorMap B) r v ∈ tangentSpace M N then
    (fderiv ℝ (replicatorMap B) r : ((M → ℝ) × (N → ℝ)) →ₗ[ℝ] ((M → ℝ) × (N → ℝ))).restrict h
  else 0

theorem tangentJacobian_apply (hz : payoff B z ≠ 0) (t : tangentSpace M N) :
    (tangentJacobian B z t : (M → ℝ) × (N → ℝ)) = fderiv ℝ (replicatorMap B) z t := by
  rw [tangentJacobian, dite_eq_left fun v _ => fderiv_replicatorMap_mem_tangentSpace hz v]
  rfl

-- Extension of a vector on `{i // i ≠ i₀}` to `ι`, by `-∑ₖ aₖ` at `i₀`: the result has coordinates
-- summing to zero.
def extendSumZero {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι) :
    ({i // i ≠ i₀} → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun a i := if h : i = i₀ then -∑ k, a k else a ⟨i, h⟩
  map_add' a b := by
    funext i
    by_cases h : i = i₀
    · simp only [h, dite_true, Pi.add_apply, Finset.sum_add_distrib]
      ring
    · simp [h]
  map_smul' c a := by
    funext i
    by_cases h : i = i₀
    · simp [h, Finset.mul_sum]
    · simp [h]

-- **Linear part of an affine chart of `Δ_M × Δ_N`**: drop the coordinates `i₀` and `j₀`.
def chartLin (i₀ : M) (j₀ : N) :
    ((M → ℝ) × (N → ℝ)) →ₗ[ℝ] (({i // i ≠ i₀} → ℝ) × ({j // j ≠ j₀} → ℝ)) :=
  (LinearMap.funLeft ℝ ℝ (Subtype.val : {i // i ≠ i₀} → M)).prodMap
    (LinearMap.funLeft ℝ ℝ (Subtype.val : {j // j ≠ j₀} → N))

-- **Linear part of the inverse chart**: restore the coordinates `i₀` and `j₀` so that each vector
-- sums to zero.
def chartInvLin [DecidableEq M] [DecidableEq N] (i₀ : M) (j₀ : N) :
    (({i // i ≠ i₀} → ℝ) × ({j // j ≠ j₀} → ℝ)) →ₗ[ℝ] ((M → ℝ) × (N → ℝ)) :=
  (extendSumZero i₀).prodMap (extendSumZero j₀)

section Chart

variable [DecidableEq M] [DecidableEq N]

omit [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N] in
private lemma extendSumZero_apply_ne {ι : Type*} [Fintype ι] [DecidableEq ι] {i₀ : ι}
    (a : {i // i ≠ i₀} → ℝ) (i : {i // i ≠ i₀}) : extendSumZero i₀ a i = a i := by
  simp [extendSumZero, i.2]

omit [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N] in
private lemma extendSumZero_mem {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι)
    (a : {i // i ≠ i₀} → ℝ) : extendSumZero i₀ a ∈ sumZero ι := by
  rw [mem_sumZero, Fintype.sum_eq_add_sum_subtype_ne _ i₀]
  simp only [extendSumZero_apply_ne]
  simp [extendSumZero]

omit [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N] in
private lemma extendSumZero_funLeft {ι : Type*} [Fintype ι] [DecidableEq ι] {i₀ : ι}
    {v : ι → ℝ} (hv : v ∈ sumZero ι) :
    extendSumZero i₀ (LinearMap.funLeft ℝ ℝ Subtype.val v) = v := by
  funext i
  by_cases h : i = i₀
  · subst h
    have := hv
    rw [mem_sumZero, Fintype.sum_eq_add_sum_subtype_ne _ i] at this
    simp only [extendSumZero, dite_true, LinearMap.funLeft_apply, LinearMap.coe_mk,
      AddHom.coe_mk]
    linarith
  · simp [extendSumZero, h]

theorem chartInvLin_mem (i₀ : M) (j₀ : N) (a : ({i // i ≠ i₀} → ℝ) × ({j // j ≠ j₀} → ℝ)) :
    chartInvLin i₀ j₀ a ∈ tangentSpace M N :=
  ⟨extendSumZero_mem i₀ a.1, extendSumZero_mem j₀ a.2⟩

theorem chartLin_chartInvLin (i₀ : M) (j₀ : N)
    (a : ({i // i ≠ i₀} → ℝ) × ({j // j ≠ j₀} → ℝ)) : chartLin i₀ j₀ (chartInvLin i₀ j₀ a) = a :=
  Prod.ext (funext fun i => extendSumZero_apply_ne a.1 i)
    (funext fun j => extendSumZero_apply_ne a.2 j)

theorem chartInvLin_chartLin {v : (M → ℝ) × (N → ℝ)} (hv : v ∈ tangentSpace M N) (i₀ : M)
    (j₀ : N) : chartInvLin i₀ j₀ (chartLin i₀ j₀ v) = v :=
  Prod.ext (extendSumZero_funLeft hv.1) (extendSumZero_funLeft hv.2)

-- The inverse chart through a pair `r` of mixed strategies, `a ↦ r + L (a - P r)` with `P =
-- chartLin i₀ j₀` and `L = chartInvLin i₀ j₀`, gives the coordinate `x_{i₀}` the value `1 - ∑_{i ≠
-- i₀} aᵢ`, as in Mehta, Panageas and Piliouras (2015, Section 5).
theorem chartInv_fst (r : StdSimplex ℝ M × StdSimplex ℝ N) (i₀ : M) (j₀ : N)
    (a : ({i // i ≠ i₀} → ℝ) × ({j // j ≠ j₀} → ℝ)) :
    (profileVec r + chartInvLin i₀ j₀ (a - chartLin i₀ j₀ (profileVec r))).1 i₀ =
      1 - ∑ i, a.1 i := by
  have h := r.1.total_of_fintype
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i₀] at h
  simp only [Prod.fst_add, Pi.add_apply, chartInvLin, LinearMap.prodMap_apply, chartLin,
    Prod.fst_sub, extendSumZero, dite_true, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply,
    LinearMap.funLeft_apply, profileVec_fst, Finset.sum_sub_distrib]
  linarith

-- **Jacobian in an affine chart** (Mehta, Panageas and Piliouras 2015, (8)). The map `P ∘ Df(r) ∘
-- L`, with `P = chartLin i₀ j₀`, `L = chartInvLin i₀ j₀` and `Df(r)` the derivative at `r` of
-- `replicatorMap B`. Where `xᵀ B y ≠ 0` at `r`, it is the derivative at `P r` of the map in the
-- chart, `a ↦ P (replicatorMap B (r + L (a - P r)))` (`hasFDerivAt_chart`), and it has the
-- characteristic polynomial of `tangentJacobian B r` (`charpoly_chartJacobian`).
noncomputable def chartJacobian (B : Matrix M N ℝ) (r : (M → ℝ) × (N → ℝ)) (i₀ : M) (j₀ : N) :
    Module.End ℝ (({i // i ≠ i₀} → ℝ) × ({j // j ≠ j₀} → ℝ)) :=
  chartLin i₀ j₀ ∘ₗ (fderiv ℝ (replicatorMap B) r : ((M → ℝ) × (N → ℝ)) →ₗ[ℝ] ((M → ℝ) × (N → ℝ)))
    ∘ₗ chartInvLin i₀ j₀

-- **The chart Jacobian is the derivative of the map in the chart.** Where `xᵀ B y ≠ 0` at `r`, the
-- map `a ↦ P (replicatorMap B (r + L (a - P r)))`, `P = chartLin i₀ j₀`, `L = chartInvLin i₀ j₀`,
-- has derivative `chartJacobian B r i₀ j₀` at `P r`.
theorem hasFDerivAt_chart {r : (M → ℝ) × (N → ℝ)} (hr : payoff B r ≠ 0) (i₀ : M) (j₀ : N) :
    HasFDerivAt (fun a => chartLin i₀ j₀ (replicatorMap B (r + chartInvLin i₀ j₀
        (a - chartLin i₀ j₀ r))))
      (LinearMap.toContinuousLinearMap (chartJacobian B r i₀ j₀)) (chartLin i₀ j₀ r) := by
  set P := LinearMap.toContinuousLinearMap (chartLin (M := M) (N := N) i₀ j₀)
  set L := LinearMap.toContinuousLinearMap (chartInvLin (M := M) (N := N) i₀ j₀)
  have hin : HasFDerivAt (fun a => r + chartInvLin i₀ j₀ (a - chartLin i₀ j₀ r)) L
      (chartLin i₀ j₀ r) := by
    have h := (L.hasFDerivAt.comp (chartLin i₀ j₀ r)
      ((hasFDerivAt_id (chartLin i₀ j₀ r)).sub_const (chartLin i₀ j₀ r))).const_add r
    simpa [L] using h
  have hF : HasFDerivAt (replicatorMap B) (fderiv ℝ (replicatorMap B) r)
      (r + chartInvLin i₀ j₀ (chartLin i₀ j₀ r - chartLin i₀ j₀ r)) := by
    rw [sub_self, map_zero, add_zero]
    exact (differentiableAt_replicatorMap hr).hasFDerivAt
  have h := P.hasFDerivAt.comp (chartLin i₀ j₀ r) (hF.comp (chartLin i₀ j₀ r) hin)
  convert h using 1
  · funext a
    simp [P]
  · apply ContinuousLinearMap.ext
    intro a
    simp [P, L, chartJacobian]

-- **The chart Jacobian has the characteristic polynomial of the tangent Jacobian.** Where `xᵀ B y ≠
-- 0` at `r`, for every `i₀ : M` and `j₀ : N`, `chartJacobian B r i₀ j₀` and `tangentJacobian B r`
-- have the same characteristic polynomial; the proof conjugates the second into the first by the
-- isomorphism `chartLin i₀ j₀` from `tangentSpace M N` onto `({i // i ≠ i₀} → ℝ) × ({j // j ≠ j₀} →
-- ℝ)`.
theorem charpoly_chartJacobian {r : (M → ℝ) × (N → ℝ)} (hr : payoff B r ≠ 0) (i₀ : M)
    (j₀ : N) :
    (chartJacobian B r i₀ j₀).charpoly = (tangentJacobian B r).charpoly := by
  let e : tangentSpace M N ≃ₗ[ℝ] (({i // i ≠ i₀} → ℝ) × ({j // j ≠ j₀} → ℝ)) :=
    { toFun := fun t => chartLin i₀ j₀ t
      invFun := fun a => ⟨chartInvLin i₀ j₀ a, chartInvLin_mem i₀ j₀ a⟩
      map_add' := fun s t => by simp
      map_smul' := fun c t => by simp
      left_inv := fun t => Subtype.ext (chartInvLin_chartLin t.2 i₀ j₀)
      right_inv := fun a => chartLin_chartInvLin i₀ j₀ a }
  have h : chartJacobian B r i₀ j₀ = e.conj (tangentJacobian B r) := by
    refine LinearMap.ext fun a => ?_
    rw [LinearEquiv.conj_apply_apply]
    simp only [chartJacobian, LinearMap.coe_comp, Function.comp_apply, e, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_symm_mk', tangentJacobian_apply hr]
    rfl
  rw [h, LinearEquiv.charpoly_conj]

end Chart

/-- **Linearly stable fixed point** (Mehta, Panageas and Piliouras 2015, Definition 8). The
point `r` is linearly stable for the discrete replicator dynamics of the coordination game
`(B, B)` when every eigenvalue of its Jacobian on the tangent space of `Δ_M × Δ_N`, every complex
root of the characteristic polynomial of `tangentJacobian B r`, has modulus at most `1`; it is
linearly unstable otherwise, when some eigenvalue has modulus greater than `1`. Where
`xᵀ B y ≠ 0` at `r`, that characteristic polynomial is the one of the Jacobian
`chartJacobian B r i₀ j₀` of the map in the affine chart that drops the coordinates `i₀` and `j₀`,
for every `i₀` and `j₀` (`charpoly_chartJacobian`), as in the source. -/
def IsLinearlyStable (B : Matrix M N ℝ) (r : (M → ℝ) × (N → ℝ)) : Prop :=
  ∀ μ : ℂ, ((tangentJacobian B r).charpoly.map (algebraMap ℝ ℂ)).IsRoot μ → ‖μ‖ ≤ 1

-- A real eigenvalue of the tangent Jacobian of a linearly stable point is at most `1` in absolute
-- value.
theorem IsLinearlyStable.abs_le_one {r : (M → ℝ) × (N → ℝ)} (h : IsLinearlyStable B r) {μ : ℝ}
    (hμ : (tangentJacobian B r).HasEigenvalue μ) : |μ| ≤ 1 := by
  have hroot := (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).1 hμ
  have := h (μ : ℂ) (by simpa using hroot.map (algebraMap ℝ ℂ))
  rwa [Complex.norm_real, Real.norm_eq_abs] at this

/-- On a finite-dimensional space, if a linear functional `φ` that does not vanish satisfies
`φ (f v) = μ * φ v` for every `v`, then `μ` is an eigenvalue of `f`. -/
private lemma hasEigenvalue_of_functional {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {f : Module.End ℝ V} {μ : ℝ} (φ : V →ₗ[ℝ] ℝ) {v₀ : V}
    (hv₀ : φ v₀ ≠ 0) (h : ∀ v, φ (f v) = μ * φ v) : f.HasEigenvalue μ := by
  rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_def]
  intro hker
  have hsurj := LinearMap.injective_iff_surjective.1 (LinearMap.ker_eq_bot.1 hker)
  obtain ⟨w, hw⟩ := hsurj v₀
  apply hv₀
  rw [← hw]
  simp [h]

/-- **A linearly stable fixed point is a Nash equilibrium** (Mehta, Panageas and Piliouras 2015,
Lemma 9). Let `r = (p, q)` be a pair of mixed strategies that is a fixed point of the discrete
replicator map of the coordination game `(B, B)`, with positive payoff `pᵀ B q > 0`. If `r` is
linearly stable, it is a Nash equilibrium of `(B, B)`. -/
theorem isBimatrixNash_of_isLinearlyStable {r : StdSimplex ℝ M × StdSimplex ℝ N}
    (hfix : Function.IsFixedPt (replicatorMap B) (profileVec r))
    (hpos : 0 < payoff B (profileVec r)) (hstab : IsLinearlyStable B (profileVec r)) :
    LemkeHowsonWanted.IsBimatrixNash B B r.1 r.2 := by
  classical
  obtain ⟨hfp, hfq⟩ := (isFixedPt_replicatorMap_iff hpos.ne').1 hfix
  rw [isBimatrixNash_iff_le]
  constructor
  · intro i
    by_contra hlt
    push Not at hlt
    have hpi : r.1.weights i = 0 := by
      by_contra hne
      have := hfp i hne
      exact absurd this (ne_of_gt hlt)
    obtain ⟨i', hi'⟩ := exists_weights_pos r.1
    have hii' : i ≠ i' := by
      rintro rfl
      rw [hpi] at hi'
      exact lt_irrefl 0 hi'
    set μ := (B *ᵥ (profileVec r).2) i / payoff B (profileVec r) with hμ
    have hμ1 : 1 < μ := (one_lt_div hpos).2 hlt
    let φ : tangentSpace M N →ₗ[ℝ] ℝ :=
      (LinearMap.proj i ∘ₗ LinearMap.fst ℝ (M → ℝ) (N → ℝ)) ∘ₗ (tangentSpace M N).subtype
    let t₀ : tangentSpace M N := ⟨(Pi.single i 1 - Pi.single i' 1, 0), by
      rw [mem_tangentSpace]
      simp [Finset.sum_sub_distrib]⟩
    have heig : (tangentJacobian B (profileVec r)).HasEigenvalue μ := by
      refine hasEigenvalue_of_functional φ (v₀ := t₀) ?_ fun t => ?_
      · simp [φ, t₀, hii']
      · simp only [φ, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
          LinearMap.fst_apply, LinearMap.coe_proj, Function.eval]
        rw [tangentJacobian_apply hpos.ne', fderiv_replicatorMap_apply hpos.ne']
        simp only [profileVec_fst, hpi, zero_mul, add_zero, zero_div, sub_zero, hμ]
        ring
    have := hstab.abs_le_one heig
    rw [abs_of_pos (by linarith)] at this
    linarith
  · intro j
    by_contra hlt
    push Not at hlt
    have hqj : r.2.weights j = 0 := by
      by_contra hne
      have := hfq j hne
      exact absurd this (ne_of_gt hlt)
    obtain ⟨j', hj'⟩ := exists_weights_pos r.2
    have hjj' : j ≠ j' := by
      rintro rfl
      rw [hqj] at hj'
      exact lt_irrefl 0 hj'
    set μ := ((profileVec r).1 ᵥ* B) j / payoff B (profileVec r) with hμ
    have hμ1 : 1 < μ := (one_lt_div hpos).2 hlt
    let φ : tangentSpace M N →ₗ[ℝ] ℝ :=
      (LinearMap.proj j ∘ₗ LinearMap.snd ℝ (M → ℝ) (N → ℝ)) ∘ₗ (tangentSpace M N).subtype
    let t₀ : tangentSpace M N := ⟨(0, Pi.single j 1 - Pi.single j' 1), by
      rw [mem_tangentSpace]
      simp [Finset.sum_sub_distrib]⟩
    have heig : (tangentJacobian B (profileVec r)).HasEigenvalue μ := by
      refine hasEigenvalue_of_functional φ (v₀ := t₀) ?_ fun t => ?_
      · simp [φ, t₀, hjj']
      · simp only [φ, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
          LinearMap.snd_apply, LinearMap.coe_proj, Function.eval]
        rw [tangentJacobian_apply hpos.ne', fderiv_replicatorMap_apply hpos.ne']
        simp only [profileVec_snd, hqj, zero_mul, add_zero, zero_div, sub_zero, hμ]
        ring
    have := hstab.abs_le_one heig
    rw [abs_of_pos (by linarith)] at this
    linarith

/-- **A linearly stable fixed point is a weakly stable Nash equilibrium** (Mehta, Panageas and
Piliouras 2015, Lemma 10). Let `r = (p, q)` be a pair of mixed strategies that is a fixed point
of the discrete replicator map of the coordination game `(B, B)`, with positive payoff
`pᵀ B q > 0`. If `r` is linearly stable, it is a weakly stable Nash equilibrium of `(B, B)`. -/
theorem isWeaklyStable_of_isLinearlyStable {r : StdSimplex ℝ M × StdSimplex ℝ N}
    (hfix : Function.IsFixedPt (replicatorMap B) (profileVec r))
    (hpos : 0 < payoff B (profileVec r)) (hstab : IsLinearlyStable B (profileVec r)) :
    IsWeaklyStable B r.1 r.2 := by
  classical
  have hN := isBimatrixNash_of_isLinearlyStable hfix hpos hstab
  obtain ⟨hfp, hfq⟩ := (isFixedPt_replicatorMap_iff hpos.ne').1 hfix
  set z := profileVec r with hzdef
  set P := payoff B z with hPdef
  have hp0 : ∀ i, 0 ≤ z.1 i := fun i => r.1.weights_nonneg i
  have hq0 : ∀ j, 0 ≤ z.2 j := fun j => r.2.weights_nonneg j
  have hp1 : ∑ i, z.1 i = 1 := r.1.total_of_fintype
  have hq1 : ∑ j, z.2 j = 1 := r.2.total_of_fintype
  -- It suffices that `B` is constant, equal to `P`, on the product of the supports.
  suffices key : ∀ i l, 0 < z.1 i → 0 < z.2 l → B i l = P by
    refine ⟨hN, fun i hi j j' hj hj' => ?_, fun j hj i i' hi hi' => ?_⟩
    · rw [key i j hi hj, key i j' hi hj']
    · rw [key i j hi hj, key i' j hi' hj]
  by_contra hcon
  push Not at hcon
  obtain ⟨i₀, l₀, hi₀, hl₀, hne⟩ := hcon
  -- The positive semidefinite matrix `W = Dᴴ D`, `D l i = √qₗ (B i l - P) √pᵢ`.
  let D : Matrix N M ℝ := Matrix.of fun l i => Real.sqrt (z.2 l) * (B i l - P) * Real.sqrt (z.1 i)
  have hW : (Dᴴ * D).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self D
  have hH : (Dᴴ * D).IsHermitian := hW.isHermitian
  have hWapp : ∀ i k, (Dᴴ * D) i k =
      ∑ l, Real.sqrt (z.1 i) * (B i l - P) * z.2 l * (B k l - P) * Real.sqrt (z.1 k) := by
    intro i k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, D, Matrix.of_apply, star_trivial]
    refine Finset.sum_congr rfl fun l _ => ?_
    calc Real.sqrt (z.2 l) * (B i l - P) * Real.sqrt (z.1 i) *
          (Real.sqrt (z.2 l) * (B k l - P) * Real.sqrt (z.1 k))
        = Real.sqrt (z.1 i) * (B i l - P) * (Real.sqrt (z.2 l) * Real.sqrt (z.2 l)) *
            (B k l - P) * Real.sqrt (z.1 k) := by ring
      _ = _ := by rw [Real.mul_self_sqrt (hq0 l)]
  -- Its trace is the variance `∑ pᵢ qₗ (B i l - P)²`, positive by the choice of `(i₀, l₀)`.
  have htr : (Dᴴ * D).trace = ∑ i, ∑ l, z.1 i * z.2 l * (B i l - P) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, hWapp]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    calc Real.sqrt (z.1 i) * (B i l - P) * z.2 l * (B i l - P) * Real.sqrt (z.1 i)
        = (Real.sqrt (z.1 i) * Real.sqrt (z.1 i)) * z.2 l * (B i l - P) ^ 2 := by ring
      _ = _ := by rw [Real.mul_self_sqrt (hp0 i)]
  have htr_pos : 0 < (Dᴴ * D).trace := by
    rw [htr]
    refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun l _ =>
      mul_nonneg (mul_nonneg (hp0 i) (hq0 l)) (sq_nonneg _)) ⟨i₀, Finset.mem_univ _, ?_⟩
    refine Finset.sum_pos' (fun l _ => mul_nonneg (mul_nonneg (hp0 i₀) (hq0 l)) (sq_nonneg _))
      ⟨l₀, Finset.mem_univ _, ?_⟩
    exact mul_pos (mul_pos hi₀ hl₀)
      (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 hne))))
  -- Hence `W` has a positive eigenvalue `κ`, with an eigenvector `w`.
  obtain ⟨k, hk⟩ : ∃ k, 0 < hH.eigenvalues k := by
    by_contra h
    push Not at h
    have : (Dᴴ * D).trace ≤ 0 := by
      rw [hH.trace_eq_sum_eigenvalues]
      exact Finset.sum_nonpos fun k _ => by simpa using h k
    linarith
  set κ := hH.eigenvalues k with hκ
  set w : M → ℝ := ⇑(hH.eigenvectorBasis k) with hw
  have hWw : (Dᴴ * D) *ᵥ w = κ • w := hH.mulVec_eigenvectorBasis k
  have hw0 : w ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2 (hH.eigenvectorBasis.orthonormal.ne_zero k)
  -- The eigenvector `(u, v)` of the tangent Jacobian, with eigenvalue `1 + τ`, `τ = √κ / P`.
  set τ := Real.sqrt κ / P with hτdef
  have hτ : 0 < τ := div_pos (Real.sqrt_pos.2 hk) hpos
  have hτP : τ * τ * (P * P) = κ := by
    rw [hτdef, div_mul_div_comm, div_mul_eq_mul_div, Real.mul_self_sqrt hk.le]
    field_simp
  set u : M → ℝ := fun i => Real.sqrt (z.1 i) * w i with hu
  set v : N → ℝ := fun l => z.2 l * (∑ i, (B i l - P) * u i) / (P * τ) with hv
  have hS : ∀ i, z.1 i * ∑ l, (B i l - P) * z.2 l * ∑ k, (B k l - P) * u k = κ * u i := by
    intro i
    have h1 := congrFun hWw i
    simp only [Matrix.mulVec, dotProduct, hWapp, Pi.smul_apply, smul_eq_mul] at h1
    calc z.1 i * ∑ l, (B i l - P) * z.2 l * ∑ k, (B k l - P) * u k
        = Real.sqrt (z.1 i) * (Real.sqrt (z.1 i) *
            ∑ l, (B i l - P) * z.2 l * ∑ k, (B k l - P) * u k) := by
          rw [← mul_assoc, Real.mul_self_sqrt (hp0 i)]
      _ = Real.sqrt (z.1 i) * ∑ k, (∑ l, Real.sqrt (z.1 i) * (B i l - P) * z.2 l *
            (B k l - P) * Real.sqrt (z.1 k)) * w k := by
          congr 1
          simp only [Finset.mul_sum, Finset.sum_mul, hu]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      _ = Real.sqrt (z.1 i) * (κ * w i) := by rw [h1]
      _ = κ * u i := by simp only [hu]; ring
  have hKv : ∀ i, z.1 i * ∑ l, (B i l - P) * v l = τ * P * u i := by
    intro i
    have : z.1 i * ∑ l, (B i l - P) * v l =
        (z.1 i * ∑ l, (B i l - P) * z.2 l * ∑ k, (B k l - P) * u k) / (P * τ) := by
      rw [mul_div_assoc, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [hv]
      ring
    rw [this, hS i, ← hτP]
    field_simp
  have hu_supp : ∀ i, u i ≠ 0 → (B *ᵥ z.2) i = P := fun i hui => hfp i fun hpi => hui (by
    simp [hu, hpi])
  have hv_supp : ∀ l, v l ≠ 0 → (z.1 ᵥ* B) l = P := fun l hvl => hfq l fun hql => hvl (by
    simp [hv, hql])
  have hcol : ∀ l, ∑ i, z.1 i * ((B i l - P) * v l) = v l * ((z.1 ᵥ* B) l - P) := by
    intro l
    rw [show (z.1 ᵥ* B) l - P = ∑ i, (z.1 i * B i l - P * z.1 i) by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hp1, mul_one]; rfl, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hrow : ∀ i, ∑ l, z.2 l * ((B i l - P) * u i) = u i * ((B *ᵥ z.2) i - P) := by
    intro i
    rw [show (B *ᵥ z.2) i - P = ∑ l, (B i l * z.2 l - P * z.2 l) by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hq1, mul_one]; rfl, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hu0 : ∑ i, u i = 0 := by
    have h : τ * P * ∑ i, u i = 0 := by
      rw [Finset.mul_sum]
      simp_rw [← hKv, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [hcol l]
      by_cases hvl : v l = 0
      · rw [hvl, zero_mul]
      · rw [hv_supp l hvl, sub_self, mul_zero]
    exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero hτ.ne' hpos.ne')
  have hv0 : ∑ l, v l = 0 := by
    have : ∑ l, v l = (∑ i, u i * ((B *ᵥ z.2) i - P)) / (P * τ) := by
      simp only [hv, ← Finset.sum_div, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => hrow i
    rw [this, Finset.sum_eq_zero fun i _ => ?_, zero_div]
    by_cases hui : u i = 0
    · rw [hui, zero_mul]
    · rw [hu_supp i hui, sub_self, mul_zero]
  have hD0 : u ⬝ᵥ (B *ᵥ z.2) + z.1 ⬝ᵥ (B *ᵥ v) = 0 := by
    have h1 : u ⬝ᵥ (B *ᵥ z.2) = 0 := by
      calc u ⬝ᵥ (B *ᵥ z.2) = ∑ i, u i * P := Finset.sum_congr rfl fun i _ => by
              by_cases hui : u i = 0
              · rw [hui, zero_mul, zero_mul]
              · rw [hu_supp i hui]
        _ = 0 := by rw [← Finset.sum_mul, hu0, zero_mul]
    have h2 : z.1 ⬝ᵥ (B *ᵥ v) = 0 := by
      rw [Matrix.dotProduct_mulVec]
      calc (z.1 ᵥ* B) ⬝ᵥ v = ∑ l, P * v l := Finset.sum_congr rfl fun l _ => by
              by_cases hvl : v l = 0
              · rw [hvl, mul_zero, mul_zero]
              · rw [hv_supp l hvl]
        _ = 0 := by rw [← Finset.mul_sum, hv0, mul_zero]
    rw [h1, h2, add_zero]
  have hJ : fderiv ℝ (replicatorMap B) z (u, v) = (1 + τ) • (u, v) := by
    rw [fderiv_replicatorMap_apply hpos.ne', ← hPdef]
    simp only [hD0, mul_zero, zero_div, sub_zero]
    refine Prod.ext (funext fun i => ?_) (funext fun l => ?_)
    · have e1 : u i * (B *ᵥ z.2) i = u i * P := by
        by_cases hui : u i = 0
        · rw [hui, zero_mul, zero_mul]
        · rw [hu_supp i hui]
      have e2 : (B *ᵥ v) i = ∑ l, (B i l - P) * v l := by
        simp only [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
          hv0, mul_zero, sub_zero]
      simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
      rw [e1, e2, hKv i]
      field_simp
    · have e1 : v l * (z.1 ᵥ* B) l = v l * P := by
        by_cases hvl : v l = 0
        · rw [hvl, zero_mul, zero_mul]
        · rw [hv_supp l hvl]
      have e2 : z.2 l * (u ᵥ* B) l = v l * (P * τ) := by
        have : (u ᵥ* B) l = ∑ i, (B i l - P) * u i := by
          have h : ∑ i, (B i l - P) * u i = ∑ i, u i * B i l - P * ∑ i, u i := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [h, hu0, mul_zero, sub_zero]
          rfl
        rw [this, hv]
        field_simp
      simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      rw [e1, e2]
      field_simp
  have hmem : (u, v) ∈ tangentSpace M N := mem_tangentSpace.2 ⟨hu0, hv0⟩
  have hne0 : (u, v) ≠ 0 := by
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
      by_contra h
      push Not at h
      exact hw0 (funext h)
    intro h0
    have hui : u i = 0 := by simpa using congrFun (congrArg Prod.fst h0) i
    have hsq : Real.sqrt (z.1 i) = 0 := (mul_eq_zero.1 hui).resolve_right hi
    have h1 := congrFun hWw i
    simp only [Matrix.mulVec, dotProduct, hWapp, hsq, zero_mul, Finset.sum_const_zero,
      Pi.smul_apply, smul_eq_mul] at h1
    exact hi ((mul_eq_zero.1 h1.symm).resolve_left hk.ne')
  have heig : (tangentJacobian B z).HasEigenvalue (1 + τ) := by
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := ⟨(u, v), hmem⟩) ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff]
      apply Subtype.ext
      rw [tangentJacobian_apply hpos.ne']
      simpa using hJ
    · intro h
      exact hne0 (by simpa using congrArg Subtype.val h)
  have := hstab.abs_le_one heig
  rw [abs_of_pos (by linarith)] at this
  linarith

/-! ### Charts and the reduction of the main theorem to the unstable fixed points -/

omit [Fintype M] [Fintype N] in
-- **Affine chart of `Δ_M × Δ_N`.** For `i₀ : M` and `j₀ : N`, the map sending a pair `(x, y)` of
-- mixed strategies to the coordinates `((xᵢ)_{i ≠ i₀}, (yⱼ)_{j ≠ j₀})`, the image of its weight
-- vectors under `chartLin i₀ j₀`; it is injective (`profileChart_injective`), the dropped
-- coordinates being `1 - ∑_{i ≠ i₀} xᵢ` and `1 - ∑_{j ≠ j₀} yⱼ`. Mehta, Panageas and Piliouras
-- (2015, Appendix A) measure sets of initial conditions by the Lebesgue measure of their image
-- under such a chart.
def profileChart (i₀ : M) (j₀ : N) (w : StdSimplex ℝ M × StdSimplex ℝ N) :
    ({i // i ≠ i₀} → ℝ) × ({j // j ≠ j₀} → ℝ) :=
  chartLin i₀ j₀ (profileVec w)

omit [Fintype M] [Fintype N] in
/-- A coordinate of a mixed strategy is one minus the sum of the others. -/
private lemma weights_eq_one_sub {ι : Type*} [Fintype ι] [DecidableEq ι] (x : StdSimplex ℝ ι)
    (i₀ : ι) : x.weights i₀ = 1 - ∑ i : {i // i ≠ i₀}, x.weights i := by
  rw [← x.total_of_fintype, ← Finset.sum_erase_add _ _ (Finset.mem_univ i₀)]
  rw [Finset.sum_subtype (Finset.univ.erase i₀) (p := fun i => i ≠ i₀) (by simp)]
  ring

omit [Fintype M] [Fintype N] in
-- The chart `profileChart i₀ j₀` is injective.
theorem profileChart_injective [Finite M] [Finite N] (i₀ : M) (j₀ : N) :
    Function.Injective (profileChart (M := M) (N := N) i₀ j₀) := by
  classical
  have := Fintype.ofFinite M
  have := Fintype.ofFinite N
  intro w w' h
  simp only [profileChart, chartLin, LinearMap.prodMap_apply, Prod.mk.injEq, funext_iff,
    LinearMap.funLeft_apply, profileVec_fst, profileVec_snd] at h
  obtain ⟨h1, h2⟩ := h
  have e1 : ∀ i, w.1.weights i = w'.1.weights i := by
    intro i
    by_cases hi : i = i₀
    · subst hi
      rw [weights_eq_one_sub w.1 i, weights_eq_one_sub w'.1 i]
      simp only [h1]
    · exact h1 ⟨i, hi⟩
  have e2 : ∀ j, w.2.weights j = w'.2.weights j := by
    intro j
    by_cases hj : j = j₀
    · subst hj
      rw [weights_eq_one_sub w.2 j, weights_eq_one_sub w'.2 j]
      simp only [h2]
    · exact h2 ⟨j, hj⟩
  exact Prod.ext (StdSimplex.ext (Finsupp.ext e1)) (StdSimplex.ext (Finsupp.ext e2))

-- **Unstable fixed points carry every initial condition that does not reach a weakly stable
-- equilibrium** (the deduction of Theorem 13 from Theorem 12 and Lemma 10 in Mehta, Panageas and
-- Piliouras 2015). Let `B` have positive entries, and suppose that the orbit `t ↦ (replicatorMap
-- B)^[t] (profileVec w)` of every pair `w` of mixed strategies converges to the weight vectors of a
-- pair of mixed strategies that is a fixed point. Then every `w` whose orbit converges to no weakly
-- stable Nash equilibrium has an orbit that converges to a fixed point that is not linearly stable.
theorem setOf_not_tendsto_isWeaklyStable_subset (hB : ∀ i j, 0 < B i j)
    (hconv : ∀ w : StdSimplex ℝ M × StdSimplex ℝ N, ∃ r : StdSimplex ℝ M × StdSimplex ℝ N,
      Function.IsFixedPt (replicatorMap B) (profileVec r) ∧
        Tendsto (fun t : ℕ => (replicatorMap B)^[t] (profileVec w)) atTop
          (𝓝 (profileVec r))) :
    {w : StdSimplex ℝ M × StdSimplex ℝ N | ¬ ∃ r : StdSimplex ℝ M × StdSimplex ℝ N,
        IsWeaklyStable B r.1 r.2 ∧
          Tendsto (fun t : ℕ => (replicatorMap B)^[t] (profileVec w)) atTop
            (𝓝 (profileVec r))} ⊆
      {w | ∃ r : StdSimplex ℝ M × StdSimplex ℝ N,
        Function.IsFixedPt (replicatorMap B) (profileVec r) ∧
          ¬ IsLinearlyStable B (profileVec r) ∧
            Tendsto (fun t : ℕ => (replicatorMap B)^[t] (profileVec w)) atTop
              (𝓝 (profileVec r))} := by
  intro w hw
  obtain ⟨r, hfix, hlim⟩ := hconv w
  refine ⟨r, hfix, fun hstab => hw ⟨r, ?_, hlim⟩, hlim⟩
  exact isWeaklyStable_of_isLinearlyStable hfix (payoff_profileVec_pos hB r) hstab

-- **Unstable fixed points carry every initial condition that does not reach a pure equilibrium**
-- when the entries of each row and of each column of `B` are distinct (the second part of Theorem
-- 13 of Mehta, Panageas and Piliouras 2015, from Lemmas 6 and 10). Let `B` have positive entries,
-- pairwise distinct in each row and in each column, and suppose that the orbit of every pair of
-- mixed strategies converges to the weight vectors of a pair of mixed strategies that is a fixed
-- point. Then every `w` whose orbit converges to no pure Nash equilibrium has an orbit that
-- converges to a fixed point that is not linearly stable.
theorem setOf_not_tendsto_isPure_subset (hB : ∀ i j, 0 < B i j)
    (hrow : ∀ i j j', j ≠ j' → B i j ≠ B i j') (hcol : ∀ j i i', i ≠ i' → B i j ≠ B i' j)
    (hconv : ∀ w : StdSimplex ℝ M × StdSimplex ℝ N, ∃ r : StdSimplex ℝ M × StdSimplex ℝ N,
      Function.IsFixedPt (replicatorMap B) (profileVec r) ∧
        Tendsto (fun t : ℕ => (replicatorMap B)^[t] (profileVec w)) atTop
          (𝓝 (profileVec r))) :
    {w : StdSimplex ℝ M × StdSimplex ℝ N | ¬ ∃ r : StdSimplex ℝ M × StdSimplex ℝ N,
        IsPure r.1 r.2 ∧ LemkeHowsonWanted.IsBimatrixNash B B r.1 r.2 ∧
          Tendsto (fun t : ℕ => (replicatorMap B)^[t] (profileVec w)) atTop
            (𝓝 (profileVec r))} ⊆
      {w | ∃ r : StdSimplex ℝ M × StdSimplex ℝ N,
        Function.IsFixedPt (replicatorMap B) (profileVec r) ∧
          ¬ IsLinearlyStable B (profileVec r) ∧
            Tendsto (fun t : ℕ => (replicatorMap B)^[t] (profileVec w)) atTop
              (𝓝 (profileVec r))} := by
  intro w hw
  obtain ⟨r, hfix, hlim⟩ := hconv w
  refine ⟨r, hfix, fun hstab => hw ⟨r, ?_, ?_, hlim⟩, hlim⟩
  · exact (isWeaklyStable_of_isLinearlyStable hfix (payoff_profileVec_pos hB r) hstab).isPure
      hrow hcol
  · exact (isWeaklyStable_of_isLinearlyStable hfix (payoff_profileVec_pos hB r) hstab).1

end MathlibExt.GameTheory.CoordinationReplicator
