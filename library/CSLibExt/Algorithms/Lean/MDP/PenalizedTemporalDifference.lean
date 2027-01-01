/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Temporal differences with a convex penalty

Least-squares temporal differences with many features is penalized, for instance by the `ℓ¹` norm of
the weights. With values `Φ θ` in a real inner product space `H`, a penalty `pen` on the weights,
and an operator `T` on `H` (the Bellman operator of the evaluated policy, `γ`-Lipschitz with `0 ≤ γ
< 1`), a solution is a fixed point rather than a minimizer: `θ` minimizes `θ' ↦ ‖T (Φ θ) - Φ θ'‖² +
pen θ'` (`IsPenalizedFixedPoint`).

* `penalizedTD_exists_unique_bound`: if `H` is complete, the penalty is convex and nonnegative and
  every penalized regression `θ ↦ ‖y - Φ θ‖² + pen θ` has a minimizer, then solutions exist, all
  have the same values `Φ θ`, and they are within `(1 - γ)⁻¹ √(‖V - Φ θ'‖² + pen θ')` of the fixed
  point `V` of `T` for every `θ'`; with a perturbed operator `T + η`, the bound gains `(1 - γ)⁻¹
  ‖η‖`.
* `pathwise_penalizedTD`: on one trajectory and for `0 ≤ γ < 1`, the pathwise operator `(T u)_t =
  r_t + γ u_{t+1}` (`pathwiseOp`) is `γ`-Lipschitz for the Euclidean norm, so for any features, any
  finite-dimensional normed space of weights and the penalty `c ‖θ‖`, `c ≥ 0`, solutions exist and
  have the same values.

The proof: for minimizers `θ` and `θ'` of the penalized regressions with data `y` and `y'`, the
first-order conditions `2 ⟪y - Φ θ, Φ θ'' - Φ θ⟫ ≤ pen θ'' - pen θ` (from convexity, letting the
step tend to `0`) add up to `‖Φ θ - Φ θ'‖² ≤ ⟪y - y', Φ θ - Φ θ'⟫`, so the map from the data to the
values of the minimizers is nonexpansive. Composed with `T` it is a contraction, whose fixed point
is the value of the solutions. The bound follows from
`‖Φ θ - V‖ ≤ γ ‖Φ θ - V‖ + ‖T V - V‖ + ‖Φ θ_V - V‖`, where `θ_V` minimizes the regression with data
`V`. The minimizers for `c ‖θ‖` exist by coercivity when `c > 0`, and by the nearest point of the
range of `Φ` when `c = 0`.

## References

* M. Ghavamzadeh, A. Lazaric, R. Munos and M. Hoffman, *Finite-Sample Analysis of Lasso-TD*,
  International Conference on Machine Learning (ICML), 2011 (not read; unverified).
-/

@[expose] public section

open Filter Set
open scoped InnerProductSpace RealInnerProductSpace

namespace Cslib.Algorithms.Lean.MarkovDecision.PenalizedTemporalDifference

variable {H W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [AddCommGroup W]
  [Module ℝ W]

/-! ### Definitions -/

/-- **Solution of penalized temporal differences.** Let $H$ be a real inner product space, $W$ a
real vector space of weights, $\Phi : W \to H$ linear, $\mathrm{pen}$ a real function on $W$ and $T$
a map from $H$ to $H$. A weight $\theta$ is a solution when it minimizes $\theta' \mapsto
\|T(\Phi\theta) - \Phi\theta'\|^2 + \mathrm{pen}(\theta')$.

Source: the fixed point of Lasso-TD of M. Ghavamzadeh, A. Lazaric, R. Munos and M. Hoffman,
*Finite-Sample Analysis of Lasso-TD*, International Conference on Machine Learning (ICML), 2011 (not
read; unverified); adapted: here for any penalty and any map $T$. -/
def IsPenalizedFixedPoint (T : H → H) (Φ : W →ₗ[ℝ] H) (pen : W → ℝ) (θ : W) : Prop :=
  ∀ θ', ‖T (Φ θ) - Φ θ‖ ^ 2 + pen θ ≤ ‖T (Φ θ) - Φ θ'‖ ^ 2 + pen θ'

/-- **Pathwise operator of one trajectory.** For a real number $\gamma$ and rewards $r_0, \dots,
r_{n-1}$, the map on $\mathbb{R}^n$, with the Euclidean norm, given by $(Tu)_t = r_t + \gamma
u_{t+1}$ for $t < n - 1$ and $(Tu)_{n-1} = r_{n-1}$.

Source: introduced here as notation. -/
noncomputable def pathwiseOp {n : ℕ} (γ : ℝ) (r : Fin n → ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun t ↦ r t + if h : t.val + 1 < n then γ * u.ofLp ⟨t.val + 1, h⟩ else 0

/-! ### The proximal step -/

-- If `a ≤ t b + c` for every `t ∈ (0, 1]` and `b ≥ 0`, then `a ≤ c`.
private theorem le_of_forall_le_mul_add {a b c : ℝ} (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → a ≤ t * b + c) : a ≤ c := by
  by_contra hlt
  push Not at hlt
  set δ := a - c
  have hδ : 0 < δ := by simp only [δ]; linarith
  set t := min 1 (δ / (b + 1))
  have ht0 : 0 < t := lt_min one_pos (div_pos hδ (by linarith))
  have htb : t * b < δ := by
    have h1 : t ≤ δ / (b + 1) := min_le_right _ _
    calc t * b ≤ δ / (b + 1) * b := mul_le_mul_of_nonneg_right h1 hb
      _ < δ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith
  have := h t ht0 (min_le_left _ _)
  linarith

-- First-order condition of a minimizer `θ` of `‖y - Φ θ‖² + pen θ`:
-- `2 ⟪y - Φ θ, Φ θ' - Φ θ⟫ ≤ pen θ' - pen θ`.
private theorem inner_le_of_isMin (Φ : W →ₗ[ℝ] H) {pen : W → ℝ}
    (hpen : ConvexOn ℝ Set.univ pen) {y : H} {θ : W}
    (hθ : ∀ θ', ‖y - Φ θ‖ ^ 2 + pen θ ≤ ‖y - Φ θ'‖ ^ 2 + pen θ') (θ' : W) :
    2 * ⟪y - Φ θ, Φ θ' - Φ θ⟫ ≤ pen θ' - pen θ := by
  set D := Φ θ' - Φ θ
  refine le_of_forall_le_mul_add (sq_nonneg ‖D‖) fun t ht0 ht1 ↦ ?_
  have hconv := hpen.2 (mem_univ θ) (mem_univ θ') (by linarith : (0 : ℝ) ≤ 1 - t) ht0.le
    (by ring : 1 - t + t = 1)
  have hmin := hθ ((1 - t) • θ + t • θ')
  have hΦ : Φ ((1 - t) • θ + t • θ') = Φ θ + t • D := by
    rw [map_add, map_smul, map_smul, sub_smul, one_smul]
    simp only [D, smul_sub]
    abel
  have hexp : ‖y - Φ ((1 - t) • θ + t • θ')‖ ^ 2 =
      ‖y - Φ θ‖ ^ 2 - 2 * t * ⟪y - Φ θ, D⟫ + t ^ 2 * ‖D‖ ^ 2 := by
    rw [hΦ, show y - (Φ θ + t • D) = (y - Φ θ) - t • D by abel, norm_sub_sq_real,
      inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  simp only [smul_eq_mul] at hconv
  rw [hexp] at hmin
  have key : t * (2 * ⟪y - Φ θ, D⟫) ≤ t * (t * ‖D‖ ^ 2 + (pen θ' - pen θ)) := by nlinarith
  exact le_of_mul_le_mul_left key ht0

-- The penalized regression is firmly nonexpansive in the values: for minimizers `θ` (data `y`)
-- and `θ'` (data `y'`), `‖Φ θ - Φ θ'‖ ≤ ‖y - y'‖`.
private theorem norm_sub_le_of_isMin (Φ : W →ₗ[ℝ] H) {pen : W → ℝ}
    (hpen : ConvexOn ℝ Set.univ pen) {y y' : H} {θ θ' : W}
    (hθ : ∀ θ'', ‖y - Φ θ‖ ^ 2 + pen θ ≤ ‖y - Φ θ''‖ ^ 2 + pen θ'')
    (hθ' : ∀ θ'', ‖y' - Φ θ'‖ ^ 2 + pen θ' ≤ ‖y' - Φ θ''‖ ^ 2 + pen θ'') :
    ‖Φ θ - Φ θ'‖ ≤ ‖y - y'‖ := by
  have h1 := inner_le_of_isMin Φ hpen hθ θ'
  have h2 := inner_le_of_isMin Φ hpen hθ' θ
  set D := Φ θ - Φ θ'
  have hsum : ‖D‖ ^ 2 ≤ ⟪y - y', D⟫ := by
    have e1 : ⟪y - Φ θ, Φ θ' - Φ θ⟫ = -⟪y, D⟫ + ⟪Φ θ, D⟫ := by
      rw [show Φ θ' - Φ θ = -D by simp [D], inner_neg_right, inner_sub_left]; ring
    have e2 : ⟪y' - Φ θ', Φ θ - Φ θ'⟫ = ⟪y', D⟫ - ⟪Φ θ', D⟫ := by rw [inner_sub_left]
    have e3 : ‖D‖ ^ 2 = ⟪Φ θ, D⟫ - ⟪Φ θ', D⟫ := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left]
    have e4 : ⟪y - y', D⟫ = ⟪y, D⟫ - ⟪y', D⟫ := inner_sub_left _ _ _
    rw [e1] at h1
    rw [e2] at h2
    linarith
  have hcs := real_inner_le_norm (y - y') D
  rcases (norm_nonneg D).eq_or_lt with h0 | h0
  · rw [← h0]; exact norm_nonneg _
  · nlinarith

-- The error bound for any `γ`-Lipschitz operator `S` and any `V`:
-- `‖Φ θ - V‖ ≤ (1 - γ)⁻¹ (√(‖V - Φ θ'‖² + pen θ') + ‖S V - V‖)`.
private theorem norm_sub_le_of_isPenalizedFixedPoint (Φ : W →ₗ[ℝ] H) {pen : W → ℝ}
    (hpen : ConvexOn ℝ Set.univ pen) (hpen0 : ∀ θ, 0 ≤ pen θ)
    (hmin : ∀ y : H, ∃ θ, ∀ θ', ‖y - Φ θ‖ ^ 2 + pen θ ≤ ‖y - Φ θ'‖ ^ 2 + pen θ')
    {S : H → H} {γ : ℝ} (hγ1 : γ < 1) (hS : ∀ u v, ‖S u - S v‖ ≤ γ * ‖u - v‖) {θ : W}
    (hθ : IsPenalizedFixedPoint S Φ pen θ) (V : H) (θ' : W) :
    ‖Φ θ - V‖ ≤ (1 - γ)⁻¹ * (√(‖V - Φ θ'‖ ^ 2 + pen θ') + ‖S V - V‖) := by
  obtain ⟨θV, hθV⟩ := hmin V
  have h1 : ‖Φ θ - Φ θV‖ ≤ ‖S (Φ θ) - V‖ := norm_sub_le_of_isMin Φ hpen hθ hθV
  have h2 : ‖S (Φ θ) - V‖ ≤ γ * ‖Φ θ - V‖ + ‖S V - V‖ := by
    calc ‖S (Φ θ) - V‖ = ‖(S (Φ θ) - S V) + (S V - V)‖ := by congr 1; abel
      _ ≤ ‖S (Φ θ) - S V‖ + ‖S V - V‖ := norm_add_le _ _
      _ ≤ γ * ‖Φ θ - V‖ + ‖S V - V‖ := by linarith [hS (Φ θ) V]
  have h3 : ‖Φ θV - V‖ ≤ √(‖V - Φ θ'‖ ^ 2 + pen θ') := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_rev]
    exact Real.sqrt_le_sqrt (by linarith [hθV θ', hpen0 θV])
  have h4 : ‖Φ θ - V‖ ≤ ‖Φ θ - Φ θV‖ + ‖Φ θV - V‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hγ : 0 < 1 - γ := by linarith
  rw [le_inv_mul_iff₀ hγ]
  nlinarith

/-! ### The theorems -/

/-- **Temporal differences with a convex penalty have solutions, all with the same values, and
these values are close to the fixed point.** Let $H$ be a complete real inner product space of
value functions, $W$ a real vector space of weights, $\Phi : W \to H$ linear, and
$\mathrm{pen} : W \to [0, \infty)$ convex, such that for every $y \in H$ the penalized regression
$\theta \mapsto \|y - \Phi\theta\|^2 + \mathrm{pen}(\theta)$ has a minimizer. Let $T : H \to H$
satisfy $\|Tu - Tv\| \le \gamma \|u - v\|$ with $0 \le \gamma < 1$. For an operator $S$ on $H$,
a solution for $S$ is a weight $\hat\theta$ that minimizes
$\theta \mapsto \|S(\Phi\hat\theta) - \Phi\theta\|^2 + \mathrm{pen}(\theta)$.

1. There is a solution for $T$.
2. Any two solutions $\hat\theta$, $\hat\theta'$ for $T$ have the same values:
   $\Phi\hat\theta = \Phi\hat\theta'$.
3. If $V$ is the fixed point of $T$ and $\hat\theta$ a solution for $T$, then for every weight
   $\theta$, $\|\Phi\hat\theta - V\| \le \frac{1}{1 - \gamma}
   \sqrt{\|V - \Phi\theta\|^2 + \mathrm{pen}(\theta)}$.
4. If $V$ is the fixed point of $T$, $\eta \in H$, and $\hat\theta$ is a solution for
   $u \mapsto Tu + \eta$, then for every weight $\theta$,
   $\|\Phi\hat\theta - V\| \le \frac{1}{1 - \gamma} \bigl(\sqrt{\|V - \Phi\theta\|^2 +
   \mathrm{pen}(\theta)} + \|\eta\|\bigr)$.

Source: for the $\ell^1$ penalty, that the fixed point exists and is unique in its values is shown
in M. Ghavamzadeh, A. Lazaric, R. Munos and M. Hoffman, *Finite-Sample Analysis of Lasso-TD*,
International Conference on Machine Learning (ICML), 2011 (not read; unverified), who also bound its
prediction error. Derived here: the statements for every convex nonnegative penalty whose
regressions have minimizers, and the bounds of items 3 and 4, with their proofs. -/
theorem penalizedTD_exists_unique_bound [CompleteSpace H] (Φ : W →ₗ[ℝ] H) {pen : W → ℝ}
    (hpen : ConvexOn ℝ Set.univ pen) (hpen0 : ∀ θ, 0 ≤ pen θ)
    (hmin : ∀ y : H, ∃ θ, ∀ θ', ‖y - Φ θ‖ ^ 2 + pen θ ≤ ‖y - Φ θ'‖ ^ 2 + pen θ')
    {T : H → H} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hT : ∀ u v, ‖T u - T v‖ ≤ γ * ‖u - v‖) :
    (∃ θ, IsPenalizedFixedPoint T Φ pen θ) ∧
    (∀ θ θ', IsPenalizedFixedPoint T Φ pen θ → IsPenalizedFixedPoint T Φ pen θ' → Φ θ = Φ θ') ∧
    (∀ θ, IsPenalizedFixedPoint T Φ pen θ → ∀ V, T V = V → ∀ θ',
      ‖Φ θ - V‖ ≤ (1 - γ)⁻¹ * √(‖V - Φ θ'‖ ^ 2 + pen θ')) ∧
    (∀ (η : H) θ, IsPenalizedFixedPoint (fun u ↦ T u + η) Φ pen θ → ∀ V, T V = V → ∀ θ',
      ‖Φ θ - V‖ ≤ (1 - γ)⁻¹ * (√(‖V - Φ θ'‖ ^ 2 + pen θ') + ‖η‖)) := by
  choose θof hθof using hmin
  -- The proximal map `p y = Φ (θof y)` is nonexpansive, so `p ∘ T` is a contraction.
  set p : H → H := fun y ↦ Φ (θof y)
  have hp : ∀ y y', ‖p y - p y'‖ ≤ ‖y - y'‖ := fun y y' ↦
    norm_sub_le_of_isMin Φ hpen (hθof y) (hθof y')
  have hcon : ContractingWith ⟨γ, hγ0⟩ (p ∘ T) := by
    refine ⟨by exact_mod_cast hγ1, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
    simp only [dist_eq_norm, Function.comp_apply]
    exact (hp _ _).trans (hT u v)
  have hmin' : ∀ y : H, ∃ θ, ∀ θ', ‖y - Φ θ‖ ^ 2 + pen θ ≤ ‖y - Φ θ'‖ ^ 2 + pen θ' :=
    fun y ↦ ⟨θof y, hθof y⟩
  refine ⟨?_, fun θ θ' hθ hθ' ↦ ?_, fun θ hθ V hV θ' ↦ ?_, fun η θ hθ V hV θ' ↦ ?_⟩
  · -- The fixed point of `p ∘ T` is the value of a solution.
    set z := ContractingWith.fixedPoint (p ∘ T) hcon
    have hz : p (T z) = z := ContractingWith.fixedPoint_isFixedPt hcon
    refine ⟨θof (T z), fun θ' ↦ ?_⟩
    have h := hθof (T z) θ'
    change ‖T (p (T z)) - p (T z)‖ ^ 2 + pen (θof (T z)) ≤ ‖T (p (T z)) - Φ θ'‖ ^ 2 + pen θ'
    have hz' : T (p (T z)) = T z := by rw [hz]
    rw [hz']
    exact h
  · -- Two solutions have the same values, by nonexpansiveness and contraction.
    have h := (norm_sub_le_of_isMin Φ hpen hθ hθ').trans (hT (Φ θ) (Φ θ'))
    have h0 : ‖Φ θ - Φ θ'‖ = 0 := by
      have := norm_nonneg (Φ θ - Φ θ')
      nlinarith
    exact sub_eq_zero.1 (norm_eq_zero.1 h0)
  · have h := norm_sub_le_of_isPenalizedFixedPoint Φ hpen hpen0 hmin' hγ1 hT hθ V θ'
    rwa [hV, sub_self, norm_zero, add_zero] at h
  · have hS : ∀ u v, ‖(T u + η) - (T v + η)‖ ≤ γ * ‖u - v‖ := fun u v ↦ by
      rw [add_sub_add_right_eq_sub]; exact hT u v
    have h := norm_sub_le_of_isPenalizedFixedPoint Φ hpen hpen0 hmin' hγ1 hS hθ V θ'
    rwa [hV, add_sub_cancel_left] at h

-- The pathwise operator is `γ`-Lipschitz for the Euclidean norm.
private theorem pathwiseOp_lipschitz {n : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (r : Fin n → ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ‖pathwiseOp γ r u - pathwiseOp γ r v‖ ≤ γ * ‖u - v‖ := by
  set x := u - v
  have hx : ∀ t, (pathwiseOp γ r u - pathwiseOp γ r v).ofLp t =
      if h : t.val + 1 < n then γ * x.ofLp ⟨t.val + 1, h⟩ else 0 := fun t ↦ by
    simp only [PiLp.sub_apply, pathwiseOp, x]
    split_ifs <;> ring
  have hsq : ‖pathwiseOp γ r u - pathwiseOp γ r v‖ ^ 2 ≤ (γ * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    simp only [hx]
    cases n with
    | zero => simp
    | succ m =>
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (f := fun i ↦ γ ^ 2 * ‖x.ofLp i‖ ^ 2)]
      have hlast : (if h : (Fin.last m).val + 1 < m + 1 then γ * x.ofLp ⟨(Fin.last m).val + 1, h⟩
          else 0) = 0 := by simp
      rw [hlast, norm_zero, zero_pow two_ne_zero, add_zero]
      have hcs : ∀ i : Fin m, ‖(if h : (Fin.castSucc i).val + 1 < m + 1 then
          γ * x.ofLp ⟨(Fin.castSucc i).val + 1, h⟩ else 0)‖ ^ 2 = γ ^ 2 * ‖x.ofLp i.succ‖ ^ 2 := by
        intro i
        have hi : (Fin.castSucc i).val + 1 < m + 1 := by simp
        simp only [hi, ↓reduceDIte, norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]
        rfl
      simp only [hcs]
      have h0 : 0 ≤ γ ^ 2 * ‖x.ofLp 0‖ ^ 2 := by positivity
      linarith
  have h1 : 0 ≤ γ * ‖x‖ := mul_nonneg hγ0 (norm_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) h1 two_ne_zero).1 hsq

-- With `c ≥ 0` and finite-dimensional weights, `θ ↦ ‖y - Φ θ‖² + c ‖θ‖` has a minimizer.
private theorem exists_isMin_norm_penalty {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (Φ : W →ₗ[ℝ] H) {c : ℝ} (hc : 0 ≤ c) (y : H) :
    ∃ θ, ∀ θ', ‖y - Φ θ‖ ^ 2 + c * ‖θ‖ ≤ ‖y - Φ θ'‖ ^ 2 + c * ‖θ'‖ := by
  rcases hc.eq_or_lt with h0 | hpos
  · -- `c = 0`: the nearest point of the finite-dimensional range of `Φ`.
    subst h0
    set K := LinearMap.range Φ
    obtain ⟨v, hvK, hv⟩ := Submodule.exists_norm_eq_iInf_of_complete_subspace K
      (Submodule.isComplete_of_finiteDimensional K) y
    obtain ⟨θ, rfl⟩ := LinearMap.mem_range.1 hvK
    refine ⟨θ, fun θ' ↦ ?_⟩
    have hle : ‖y - Φ θ‖ ≤ ‖y - Φ θ'‖ := by
      rw [hv]
      exact ciInf_le ⟨0, fun _ ⟨w, hw⟩ ↦ hw ▸ norm_nonneg _⟩
        (⟨Φ θ', LinearMap.mem_range_self Φ θ'⟩ : (K : Set H))
    simp only [zero_mul, add_zero]
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  · -- `c > 0`: the objective is continuous and tends to infinity.
    have hΦ : Continuous Φ := LinearMap.continuous_of_finiteDimensional Φ
    have hf : Continuous fun θ : W ↦ ‖y - Φ θ‖ ^ 2 + c * ‖θ‖ := by fun_prop
    have hlim : Tendsto (fun θ : W ↦ ‖y - Φ θ‖ ^ 2 + c * ‖θ‖) (Filter.cocompact W) atTop := by
      refine tendsto_atTop_mono (fun θ ↦ ?_)
        ((tendsto_norm_cocompact_atTop).const_mul_atTop hpos)
      have := sq_nonneg ‖y - Φ θ‖
      linarith
    exact hf.exists_forall_le hlim

/-- **On one trajectory, temporal differences with a norm penalty have solutions, all with the
same values, for any features.** Let $r_0, \dots, r_{n-1}$ be the rewards observed along one
trajectory, $0 \le \gamma < 1$, and $T$ the pathwise operator on $\mathbb{R}^n$ with the Euclidean
norm: $(Tu)_t = r_t + \gamma u_{t+1}$ for $t < n - 1$ and $(Tu)_{n-1} = r_{n-1}$. Let $W$ be a
finite-dimensional real normed space of weights (for instance $\mathbb{R}^d$ with the $\ell^1$
norm), $\Phi : W \to \mathbb{R}^n$ linear (any features), and $c \ge 0$. A solution is a weight
$\hat\theta$ that minimizes $\theta \mapsto \|T(\Phi\hat\theta) - \Phi\theta\|^2 + c\|\theta\|$.

1. $\|Tu - Tv\| \le \gamma \|u - v\|$ for all $u, v$.
2. There is a solution.
3. Any two solutions $\hat\theta$, $\hat\theta'$ have the same values:
   $\Phi\hat\theta = \Phi\hat\theta'$.

Source: derived here. -/
theorem pathwise_penalizedTD {n : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (Φ : W →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) {c γ : ℝ} (hc : 0 ≤ c)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (r : Fin n → ℝ) :
    (∀ u v, ‖pathwiseOp γ r u - pathwiseOp γ r v‖ ≤ γ * ‖u - v‖) ∧
    (∃ θ, IsPenalizedFixedPoint (pathwiseOp γ r) Φ (fun θ ↦ c * ‖θ‖) θ) ∧
    ∀ θ θ', IsPenalizedFixedPoint (pathwiseOp γ r) Φ (fun θ ↦ c * ‖θ‖) θ →
      IsPenalizedFixedPoint (pathwiseOp γ r) Φ (fun θ ↦ c * ‖θ‖) θ' → Φ θ = Φ θ' := by
  have hL := pathwiseOp_lipschitz hγ0 r
  have hpen : ConvexOn ℝ Set.univ fun θ : W ↦ c * ‖θ‖ := by
    simpa [smul_eq_mul] using (convexOn_norm convex_univ).smul hc
  have h := penalizedTD_exists_unique_bound Φ hpen (fun θ ↦ mul_nonneg hc (norm_nonneg θ))
    (exists_isMin_norm_penalty Φ hc) hγ0 hγ1 hL
  exact ⟨hL, h.1, h.2.1⟩

end Cslib.Algorithms.Lean.MarkovDecision.PenalizedTemporalDifference
