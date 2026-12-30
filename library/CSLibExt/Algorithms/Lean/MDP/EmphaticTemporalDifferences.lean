/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Emphatic temporal differences

Off-policy temporal-difference learning with linear features evaluates a target policy, with
transition matrix `P`, from states weighted by a behaviour distribution `d`. Its expected update
can diverge, because `P` need not be a non-expansion in the `d`-weighted norm. Emphatic temporal
differences weight the states by the emphasis `f`, the solution of `f = d + β Pᵀ f`. In the
`f`-weighted norm, `β ‖P v‖_f² ≤ ‖v‖_f² - ‖v‖_d²`, so the Bellman operator contracts when
`γ² (1 - κ) < β` with `κ f ≤ d`: the emphatic temporal-difference solution exists, is unique in
the span of the features, and is within a factor of the best approximation; its key matrix is
positive definite, and the expected update converges for small steps.

## Main statements

* `emphaticTD_contraction_error_bound`: the emphasis, the contraction, and existence, uniqueness
  and error bound of the emphatic temporal-difference solution.
* `emphaticTD_key_matrix_stability`: positive definiteness of the key matrix, convergence of the
  expected update, and the recursion of the follow-on trace.

## Implementation notes

Weighted sums are turned into Euclidean inner products and norms by `x ↦ (√(f s) x s)ₛ`. The
temporal-difference solution and the best approximation are built from the isomorphism between
the span of the features and its dual given by `u ↦ ⟨L u, ·⟩_f`, and the step size of the
expected update from the minimum of the quadratic form `θ ↦ θᵀ A θ` on the Euclidean unit sphere.

## References

* [A. Hallak, A. Tamar, R. Munos and S. Mannor, *Generalized Emphatic Temporal Difference
  Learning: Bias-Variance Analysis*][hallak2016emphatic]
* [R. S. Sutton, A. R. Mahmood and M. White, *An Emphatic Approach to the Problem of Off-policy
  Temporal-Difference Learning*][sutton2016emphatic]
* D. P. Bertsekas and J. N. Tsitsiklis, *Neuro-Dynamic Programming*, Athena Scientific, 1996 (not
  read; unverified)
* H. Yu, *On Convergence of Emphatic Temporal-Difference Learning*, Proceedings of the 28th
  Conference on Learning Theory, PMLR 40, 1724–1751, 2015 (not read; unverified)
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Matrix Finset Filter Topology Simplex

variable {S ι : Type*} [Fintype S] [Fintype ι]

/-! ### Weighted inner products -/

-- The map `x ↦ (√(d s) x s)ₛ`, which carries the weighted inner product to the Euclidean one.
private noncomputable def emb (d : S → ℝ) : (S → ℝ) →ₗ[ℝ] EuclideanSpace ℝ S where
  toFun x := WithLp.toLp 2 fun s => √(d s) * x s
  map_add' x y := by ext s; simp [mul_add]
  map_smul' c x := by ext s; simp; ring

private theorem inner_emb {d : S → ℝ} (hd : ∀ s, 0 ≤ d s) (x y : S → ℝ) :
    inner ℝ (emb d x) (emb d y) = ∑ s, d s * x s * y s := by
  simp only [emb, LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply]
  refine sum_congr rfl fun s _ => ?_
  simp only [RCLike.inner_apply, conj_trivial]
  have := Real.mul_self_sqrt (hd s)
  linear_combination (x s * y s) * this

private theorem norm_emb_sq {d : S → ℝ} (hd : ∀ s, 0 ≤ d s) (x : S → ℝ) :
    ‖emb d x‖ ^ 2 = ∑ s, d s * x s ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_emb hd]
  simp [sq, mul_assoc]

-- For positive weights, `x` is determined by its image.
private theorem eq_zero_of_norm_emb {d : S → ℝ} (hd : ∀ s, 0 < d s) {x : S → ℝ}
    (h : ‖emb d x‖ = 0) : x = 0 := by
  have h2 : ∑ s, d s * x s ^ 2 = 0 := by
    rw [← norm_emb_sq (fun s => (hd s).le), h]
    simp
  funext s
  have h3 := (sum_eq_zero_iff_of_nonneg fun s _ => mul_nonneg (hd s).le (sq_nonneg (x s))).1 h2 s
    (mem_univ s)
  have h4 := (mul_eq_zero.1 h3).resolve_left (hd s).ne'
  simpa using h4


-- A solution in `U` of `⟨L u, v⟩_w = ⟨y, v⟩_w` for all `v ∈ U`, when only `0` in `U` has
-- `⟨L u, v⟩_w = 0` for all `v ∈ U`.
private theorem exists_mem_forall_eq (w : S → ℝ) (U : Submodule ℝ (S → ℝ))
    (L : (S → ℝ) →ₗ[ℝ] S → ℝ) (hinj : ∀ u ∈ U, (∀ v ∈ U, ∑ s, w s * L u s * v s = 0) → u = 0)
    (y : S → ℝ) : ∃ u ∈ U, ∀ v ∈ U, ∑ s, w s * L u s * v s = ∑ s, w s * y s * v s := by
  let B : (S → ℝ) →ₗ[ℝ] Module.Dual ℝ U :=
    LinearMap.mk₂ ℝ (fun x (v : U) => ∑ s, w s * L x s * (v : S → ℝ) s)
      (fun x y v => by simp [mul_add, add_mul, sum_add_distrib])
      (fun c x v => by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_sum]
        exact sum_congr rfl fun s _ => by ring)
      (fun x v v' => by simp [mul_add, sum_add_distrib])
      (fun c x v => by
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, mul_sum]
        exact sum_congr rfl fun s _ => by ring)
  have hB : ∀ x (v : U), B x v = ∑ s, w s * L x s * (v : S → ℝ) s := fun _ _ => rfl
  let Φ : U →ₗ[ℝ] Module.Dual ℝ U := B.domRestrict U
  have hΦ : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    refine Subtype.ext (hinj u u.2 fun v hv => ?_)
    have := LinearMap.congr_fun hu ⟨v, hv⟩
    simpa [Φ, hB] using this
  let e := LinearMap.linearEquivOfInjective Φ hΦ Subspace.dual_finrank_eq.symm
  let ℓ : Module.Dual ℝ U :=
    { toFun := fun v => ∑ s, w s * y s * (v : S → ℝ) s
      map_add' := fun v v' => by simp [mul_add, sum_add_distrib]
      map_smul' := fun c v => by
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, mul_sum, RingHom.id_apply]
        exact sum_congr rfl fun s _ => by ring }
  refine ⟨e.symm ℓ, (e.symm ℓ).2, fun v hv => ?_⟩
  have he := LinearMap.congr_fun (e.apply_symm_apply ℓ) ⟨v, hv⟩
  rw [LinearMap.linearEquivOfInjective_apply] at he
  exact he

variable [DecidableEq S]

-- Jensen's inequality for the rows of a row-stochastic matrix, with nonnegative weights `w`.
private theorem sum_mul_mulVec_sq_le {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S)
    {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (x : S → ℝ) :
    ∑ s, w s * (P *ᵥ x) s ^ 2 ≤ ∑ t, (∑ s, w s * P s t) * x t ^ 2 := by
  have hj : ∀ s, (P *ᵥ x) s ^ 2 ≤ ∑ t, P s t * x t ^ 2 := fun s => by
    have := (Even.convexOn_pow (𝕜 := ℝ) even_two).map_sum_le (t := univ) (w := fun t => P s t)
      (p := x) (fun t _ => nonneg_of_mem_rowStochastic hP) (sum_row_of_mem_rowStochastic hP s)
      (fun t _ => Set.mem_univ _)
    simpa [mulVec, dotProduct] using this
  calc ∑ s, w s * (P *ᵥ x) s ^ 2 ≤ ∑ s, w s * ∑ t, P s t * x t ^ 2 :=
        sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hj s) (hw s)
    _ = ∑ t, (∑ s, w s * P s t) * x t ^ 2 := by
        simp only [mul_sum, sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun t _ => sum_congr rfl fun s _ => by ring

/-! ### The emphasis -/

section Emphasis

variable {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
  {d f : S → ℝ} (hd : ∀ s, 0 ≤ d s) (hf : ∀ t, f t = d t + β * ∑ s, P s t * f s)
include hP hβ0 hβ1 hd hf

-- The emphasis is at least the weights it is built from.
private theorem le_emphasis (t : S) : d t ≤ f t := by
  set g : S → ℝ := fun s => min (f s) 0
  have hg0 : ∀ s, g s ≤ 0 := fun s => min_le_right _ _
  have hstep : ∀ t, β * ∑ s, P s t * g s ≤ g t := by
    intro t
    have h1 : β * ∑ s, P s t * g s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ0
      (sum_nonpos fun s _ => mul_nonpos_of_nonneg_of_nonpos (nonneg_of_mem_rowStochastic hP)
        (hg0 s))
    have h2 : β * ∑ s, P s t * g s ≤ f t := by
      have h3 : ∑ s, P s t * g s ≤ ∑ s, P s t * f s := sum_le_sum fun s _ =>
        mul_le_mul_of_nonneg_left (min_le_left _ _) (nonneg_of_mem_rowStochastic hP)
      rw [hf t]
      nlinarith [hd t, mul_le_mul_of_nonneg_left h3 hβ0]
    exact le_min h2 h1
  have hcol : ∑ t, ∑ s, P s t * g s = ∑ s, g s := by
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [← sum_mul, sum_row_of_mem_rowStochastic hP s, one_mul]
  have hsum : β * ∑ s, g s ≤ ∑ t, g t := by
    calc β * ∑ s, g s = ∑ t, β * ∑ s, P s t * g s := by rw [← mul_sum, hcol]
      _ ≤ ∑ t, g t := sum_le_sum fun t _ => hstep t
  have h0 : ∑ t, g t ≤ 0 := sum_nonpos fun t _ => hg0 t
  have hS : ∑ t, g t = 0 := by nlinarith
  have hft : ∀ s, 0 ≤ f s := fun s => by
    have := (sum_eq_zero_iff_of_nonpos fun t _ => hg0 t).1 hS s (mem_univ s)
    exact min_eq_right_iff.1 this
  have : 0 ≤ β * ∑ s, P s t * f s :=
    mul_nonneg hβ0 (sum_nonneg fun s _ => mul_nonneg (nonneg_of_mem_rowStochastic hP) (hft s))
  linarith [hf t]

-- `β ‖P v‖_f² ≤ ‖v‖_f² - ‖v‖_d²`.
private theorem mul_sum_emphasis_mulVec_sq_le (v : S → ℝ) :
    β * ∑ s, f s * (P *ᵥ v) s ^ 2 ≤ ∑ s, f s * v s ^ 2 - ∑ s, d s * v s ^ 2 := by
  have hf0 : ∀ s, 0 ≤ f s := fun s => (hd s).trans (le_emphasis hP hβ0 hβ1 hd hf s)
  have h := mul_le_mul_of_nonneg_left (sum_mul_mulVec_sq_le hP hf0 v) hβ0
  refine h.trans (le_of_eq ?_)
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun t _ => ?_
  have : β * ∑ s, f s * P s t = f t - d t := by
    rw [hf t]
    simp only [mul_comm (f _)]
    ring
  rw [← mul_assoc, this]
  ring

-- With `κ f ≤ d`: `β (γ ⟨v, P v⟩_f)² ≤ γ² (1 - κ) ‖v‖_f⁴`.
private theorem mul_sq_inner_le {κ γ : ℝ} (hκ : ∀ s, κ * f s ≤ d s) (v : S → ℝ) :
    β * (γ * ∑ s, f s * v s * (P *ᵥ v) s) ^ 2 ≤
      γ ^ 2 * (1 - κ) * (∑ s, f s * v s ^ 2) ^ 2 := by
  have hf0 : ∀ s, 0 ≤ f s := fun s => (hd s).trans (le_emphasis hP hβ0 hβ1 hd hf s)
  have hkey := mul_sum_emphasis_mulVec_sq_le hP hβ0 hβ1 hd hf v
  have hdκ : κ * ∑ s, f s * v s ^ 2 ≤ ∑ s, d s * v s ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum fun s _ => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hκ s) (sq_nonneg _)
  have hcs := real_inner_mul_inner_self_le (emb f v) (emb f (P *ᵥ v))
  rw [inner_emb hf0, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_emb_sq hf0,
    norm_emb_sq hf0] at hcs
  set a := ∑ s, f s * v s ^ 2
  set b := ∑ s, f s * (P *ᵥ v) s ^ 2
  set c := ∑ s, f s * v s * (P *ᵥ v) s
  have ha : 0 ≤ a := sum_nonneg fun s _ => mul_nonneg (hf0 s) (sq_nonneg _)
  have hb : β * b ≤ (1 - κ) * a := by linarith
  calc β * (γ * c) ^ 2 = γ ^ 2 * (β * (c * c)) := by ring
    _ ≤ γ ^ 2 * (β * (a * b)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs hβ0) (sq_nonneg γ)
    _ = γ ^ 2 * a * (β * b) := by ring
    _ ≤ γ ^ 2 * a * ((1 - κ) * a) :=
        mul_le_mul_of_nonneg_left hb (mul_nonneg (sq_nonneg γ) ha)
    _ = γ ^ 2 * (1 - κ) * a ^ 2 := by ring

-- When `γ² (1 - κ) < β`, a function with `⟨v - γ P v, v⟩_f = 0` is zero.
private theorem eq_zero_of_inner_sub (hdpos : ∀ s, 0 < d s) {κ γ : ℝ}
    (hκ : ∀ s, κ * f s ≤ d s) (hlt : γ ^ 2 * (1 - κ) < β) {v : S → ℝ}
    (h : ∑ s, f s * (v s - γ * (P *ᵥ v) s) * v s = 0) : v = 0 := by
  have hf0 : ∀ s, 0 < f s := fun s => (hdpos s).trans_le (le_emphasis hP hβ0 hβ1 hd hf s)
  have h1 := mul_sq_inner_le hP hβ0 hβ1 hd hf hκ (γ := γ) v
  have e : γ * ∑ s, f s * v s * (P *ᵥ v) s = ∑ s, f s * v s ^ 2 := by
    rw [mul_sum]
    have := h
    simp only [mul_sub, sub_mul, sum_sub_distrib] at this
    rw [sub_eq_zero] at this
    rw [show ∑ s, f s * v s ^ 2 = ∑ s, f s * v s * v s from
      sum_congr rfl fun s _ => by ring, this]
    exact sum_congr rfl fun s _ => by ring
  rw [e] at h1
  have h2 : (β - γ ^ 2 * (1 - κ)) * (∑ s, f s * v s ^ 2) ^ 2 ≤ 0 := by linarith
  have h3 : ∑ s, f s * v s ^ 2 = 0 := by
    have h4 : (∑ s, f s * v s ^ 2) ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right h2 (by linarith)
    exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (le_antisymm h4 (sq_nonneg _))
  apply eq_zero_of_norm_emb hf0
  rw [← sq_eq_zero_iff, norm_emb_sq fun s => (hf0 s).le, h3]

end Emphasis

/-! ### Inner products with the features -/

omit [Fintype ι] in
-- `θ ⬝ᵥ Φᵀ diag(f) x = ⟨x, Φ θ⟩_f`.
private theorem dotProduct_gram [Fintype ι] (Φ : Matrix S ι ℝ) (f x : S → ℝ) (θ : ι → ℝ) :
    θ ⬝ᵥ ((Φᵀ * diagonal f) *ᵥ x) = ∑ s, f s * x s * (Φ *ᵥ θ) s := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp only [dotProduct, mulVec_diagonal]
  exact sum_congr rfl fun s _ => by ring

-- `Φᵀ diag(f) x = 0` exactly when `x` is `f`-orthogonal to every combination of the features.
private theorem gram_mulVec_eq_zero_iff (Φ : Matrix S ι ℝ) (f x : S → ℝ) :
    (Φᵀ * diagonal f) *ᵥ x = 0 ↔ ∀ θ, ∑ s, f s * x s * (Φ *ᵥ θ) s = 0 := by
  constructor
  · intro h θ
    rw [← dotProduct_gram, h, dotProduct_zero]
  · intro h
    have := h ((Φᵀ * diagonal f) *ᵥ x)
    rw [← dotProduct_gram] at this
    exact dotProduct_self_eq_zero.1 this

/-! ### Positive definite iterations -/

omit [Fintype S] [DecidableEq S] in
-- A continuous positive quadratic form is bounded below by a multiple of the squared Euclidean
-- norm.
private theorem exists_pos_mul_le (Q : (ι → ℝ) → ℝ) (hQc : Continuous Q)
    (hQ2 : ∀ (t : ℝ) e, Q (t • e) = t ^ 2 * Q e) (hpos : ∀ e, e ≠ 0 → 0 < Q e) :
    ∃ c > 0, ∀ e, c * (e ⬝ᵥ e) ≤ Q e := by
  have hQ0 : Q 0 = 0 := by
    have := hQ2 0 0
    simpa using this
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · refine ⟨1, one_pos, fun e => ?_⟩
    rw [Subsingleton.elim e 0, hQ0]
    simp
  classical
  set K : Set (ι → ℝ) := {e | e ⬝ᵥ e = 1}
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_eq (continuous_id.dotProduct continuous_id) continuous_const)
      (Metric.isBounded_closedBall (x := (0 : ι → ℝ)) (r := 1) |>.subset fun e he => ?_)
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have h1 : e i ^ 2 ≤ e ⬝ᵥ e := by
      simp only [dotProduct, ← sq]
      exact single_le_sum (f := fun j => e j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
    have he' : e ⬝ᵥ e = 1 := he
    rw [he'] at h1
    rw [Real.norm_eq_abs]
    exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  have hKne : K.Nonempty := ⟨Pi.single i₀ 1, by simp [K, dotProduct, Pi.single_apply]⟩
  obtain ⟨e₀, he₀, hmin⟩ := hKc.exists_isMinOn hKne hQc.continuousOn
  have he₀ne : e₀ ≠ 0 := by
    rintro rfl
    have : (0 : ι → ℝ) ⬝ᵥ 0 = 1 := he₀
    simp at this
  refine ⟨Q e₀, hpos e₀ he₀ne, fun e => ?_⟩
  by_cases he : e = 0
  · rw [he, hQ0]
    simp
  have hee : 0 < e ⬝ᵥ e := by
    rcases (sum_nonneg fun i _ => mul_self_nonneg (e i) : 0 ≤ e ⬝ᵥ e).eq_or_lt with h | h
    · exact absurd (dotProduct_self_eq_zero.1 h.symm) he
    · exact h
  set t := √(e ⬝ᵥ e)
  have ht : 0 < t := Real.sqrt_pos.2 hee
  have htt : t ^ 2 = e ⬝ᵥ e := Real.sq_sqrt hee.le
  have hmem : t⁻¹ • e ∈ K := by
    change (t⁻¹ • e) ⬝ᵥ (t⁻¹ • e) = 1
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← htt]
    field_simp
  have h1 := hmin hmem
  have h2 : Q e = t ^ 2 * Q (t⁻¹ • e) := by
    rw [← hQ2, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  rw [h2, ← htt, mul_comm]
  exact mul_le_mul_of_nonneg_left h1 (sq_nonneg t)

omit [Fintype S] [DecidableEq S] in
-- `‖A e‖² ≤ (∑ᵢⱼ Aᵢⱼ²) ‖e‖²`.
private theorem mulVec_dotProduct_self_le (A : Matrix ι ι ℝ) (e : ι → ℝ) :
    (A *ᵥ e) ⬝ᵥ (A *ᵥ e) ≤ (∑ i, ∑ j, A i j ^ 2) * (e ⬝ᵥ e) := by
  have h : ∀ i, (A *ᵥ e) i ^ 2 ≤ (∑ j, A i j ^ 2) * ∑ j, e j ^ 2 := fun i => by
    simpa [mulVec, dotProduct] using sum_mul_sq_le_sq_mul_sq univ (fun j => A i j) e
  calc (A *ᵥ e) ⬝ᵥ (A *ᵥ e) = ∑ i, (A *ᵥ e) i ^ 2 := by simp [dotProduct, sq]
    _ ≤ ∑ i, (∑ j, A i j ^ 2) * ∑ j, e j ^ 2 := sum_le_sum fun i _ => h i
    _ = (∑ i, ∑ j, A i j ^ 2) * (e ⬝ᵥ e) := by rw [← sum_mul]; simp [dotProduct, sq]

omit [Fintype S] [DecidableEq S] in
-- If `c ‖e‖² ≤ e ⬝ᵥ A e`, the iteration `θ ↦ θ + α (b - A θ)` converges to every solution of
-- `A w = b` for small `α > 0`.
private theorem tendsto_of_pos_mul_le (A : Matrix ι ι ℝ) {c : ℝ} (hc : 0 < c)
    (hA : ∀ e, c * (e ⬝ᵥ e) ≤ e ⬝ᵥ (A *ᵥ e)) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ → ∀ (b w : ι → ℝ), A *ᵥ w = b →
      ∀ θ : ℕ → ι → ℝ,
      (∀ k, θ (k + 1) = θ k + α • (b - A *ᵥ θ k)) → Tendsto θ atTop (𝓝 w) := by
  set L := ∑ i, ∑ j, A i j ^ 2
  have hL0 : 0 ≤ L := sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
  refine ⟨c / (L + 1), div_pos hc (by linarith), fun α hα hαle b w hw θ hθ => ?_⟩
  set e : ℕ → ι → ℝ := fun k => θ k - w
  have he : ∀ k, e (k + 1) = e k - α • (A *ᵥ e k) := fun k => by
    simp only [e, hθ k, ← hw, mulVec_sub, smul_sub]
    abel
  set q := max (1 - α * c) 0
  have hq0 : 0 ≤ q := le_max_right _ _
  have hq1 : q < 1 := max_lt (by nlinarith) one_pos
  have hstep : ∀ k, e (k + 1) ⬝ᵥ e (k + 1) ≤ q * (e k ⬝ᵥ e k) := fun k => by
    have hee : 0 ≤ e k ⬝ᵥ e k := sum_nonneg fun i _ => mul_self_nonneg (e k i)
    have hLα : α * L ≤ c := by
      calc α * L ≤ c / (L + 1) * L := mul_le_mul_of_nonneg_right hαle hL0
        _ ≤ c := by
            rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
            nlinarith
    have h1 := hA (e k)
    have h2 := mulVec_dotProduct_self_le A (e k)
    have e1 : e (k + 1) ⬝ᵥ e (k + 1) = e k ⬝ᵥ e k - 2 * α * (e k ⬝ᵥ (A *ᵥ e k)) +
        α ^ 2 * ((A *ᵥ e k) ⬝ᵥ (A *ᵥ e k)) := by
      rw [he k]
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        dotProduct_comm (A *ᵥ e k) (e k)]
      ring
    rw [e1]
    calc e k ⬝ᵥ e k - 2 * α * (e k ⬝ᵥ (A *ᵥ e k)) + α ^ 2 * ((A *ᵥ e k) ⬝ᵥ (A *ᵥ e k))
        ≤ e k ⬝ᵥ e k - 2 * α * (c * (e k ⬝ᵥ e k)) + α * (α * L) * (e k ⬝ᵥ e k) := by
          have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg α)
          nlinarith
      _ ≤ e k ⬝ᵥ e k - 2 * α * (c * (e k ⬝ᵥ e k)) + α * c * (e k ⬝ᵥ e k) := by
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLα hα.le) hee
          linarith
      _ = (1 - α * c) * (e k ⬝ᵥ e k) := by ring
      _ ≤ q * (e k ⬝ᵥ e k) := mul_le_mul_of_nonneg_right (le_max_left _ _) hee
  have hbound : ∀ k, e k ⬝ᵥ e k ≤ q ^ k * (e 0 ⬝ᵥ e 0) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      calc e (k + 1) ⬝ᵥ e (k + 1) ≤ q * (e k ⬝ᵥ e k) := hstep k
        _ ≤ q * (q ^ k * (e 0 ⬝ᵥ e 0)) := mul_le_mul_of_nonneg_left ih hq0
        _ = q ^ (k + 1) * (e 0 ⬝ᵥ e 0) := by ring
  have hlim : Tendsto (fun k => √(q ^ k * (e 0 ⬝ᵥ e 0))) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (e 0 ⬝ᵥ e 0)).sqrt
    simpa using this
  rw [tendsto_pi_nhds]
  intro i
  have hi : ∀ k, |θ k i - w i| ≤ √(q ^ k * (e 0 ⬝ᵥ e 0)) := fun k => by
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ((?_ : (e k i) ^ 2 ≤ e k ⬝ᵥ e k).trans (hbound k))
    simp only [dotProduct, ← sq]
    exact single_le_sum (f := fun j => e k j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
  have h0 : Tendsto (fun k => θ k i - w i) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k => by rw [Real.norm_eq_abs]; exact hi k) hlim
  simpa using h0.add_const (w i)

/-! ### Contraction and error bound -/

/-- **Emphatic weighting makes off-policy temporal differences a contraction.** Let $P$ be a
row-stochastic matrix on a finite set $S$ of states (nonnegative entries, rows summing to $1$), the
transition matrix of the target policy, let $d(s) > 0$ be weights on the states, for instance the
state distribution of a behaviour policy, and let $0 < \beta < 1$ and $0 \le \gamma < 1$. Let the
emphasis $f$ satisfy
$f(t) = d(t) + \beta \sum_s P(s, t) f(s)$ for every state $t$, and write
$\lVert v \rVert_w^2 = \sum_s w(s) v(s)^2$ for weights $w$. Let $\kappa$ be a number with
$\kappa f(s) \le d(s)$ for every state $s$, for instance $\kappa = \min_s d(s) / f(s)$.

1. $d(s) \le f(s)$ for every state $s$.
2. $\beta \lVert P v \rVert_f^2 \le \lVert v \rVert_f^2 - \lVert v \rVert_d^2$ for every
   function $v$ on the states.
3. $\beta \lVert P v \rVert_f^2 \le (1 - \kappa) \lVert v \rVert_f^2$ for every $v$.
4. Suppose that $\gamma^2 (1 - \kappa) < \beta$. Let $r$ be a reward with value $V$, the unique
   solution of $V = r + \gamma P V$, and $\Phi$ a real matrix whose columns, indexed by a finite
   set, are features. Call $w$ an emphatic temporal-difference solution if the Bellman
   residual $r + \gamma P \Phi w - \Phi w$ is $f$-orthogonal to every feature,
   $\Phi^\top \operatorname{diag}(f) (r + \gamma P \Phi w - \Phi w) = 0$, that is, $\Phi w$ is the
   $f$-weighted orthogonal projection of $r + \gamma P \Phi w$ onto the span of the features. Such
   a $w$ exists, $\Phi w$ is the same for all of them, and every one satisfies
   $(\beta - \gamma^2 (1 - \kappa)) \lVert V - \Phi w \rVert_f^2 \le \beta
   \lVert V - \Phi \theta \rVert_f^2$ for every $\theta$.

Source: [A. Hallak, A. Tamar, R. Munos and S. Mannor, *Generalized Emphatic Temporal Difference
Learning: Bias-Variance Analysis* (§2, equation (2), p. 4; §3, Theorem 1 and its proof, pp. 4–5,
and Corollary 1, p. 6)][hallak2016emphatic], there for $d$ the stationary distribution of the
behaviour policy and $\kappa = \min_s d(s)/f(s)$. Items 2 and 3 are the inequalities of the proof
of Theorem 1. The bound of item 4 is the first bound of Corollary 1, squared and stated against
every combination $\Phi \theta$ of the features instead of the projection of $V$; the paper derives
it from the contraction of Theorem 1 and Lemma 6.9 of D. P. Bertsekas and J. N. Tsitsiklis,
*Neuro-Dynamic Programming*, Athena Scientific, 1996 (not read; unverified), and the existence and
uniqueness of the solution follow there from the contraction. Item 1, and the existence and
uniqueness through the positivity of $\lVert v \rVert_f^2 - \gamma \langle v, P v \rangle_f$ on
the span of the features, are derived here. -/
theorem emphaticTD_contraction_error_bound {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S)
    {β γ κ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {d f : S → ℝ}
    (hd : ∀ s, 0 < d s) (hf : ∀ t, f t = d t + β * ∑ s, P s t * f s)
    (hκ : ∀ s, κ * f s ≤ d s) :
    (∀ s, d s ≤ f s) ∧
    (∀ v, β * ∑ s, f s * (P *ᵥ v) s ^ 2 ≤ ∑ s, f s * v s ^ 2 - ∑ s, d s * v s ^ 2) ∧
    (∀ v, β * ∑ s, f s * (P *ᵥ v) s ^ 2 ≤ (1 - κ) * ∑ s, f s * v s ^ 2) ∧
    (γ ^ 2 * (1 - κ) < β → ∀ (Φ : Matrix S ι ℝ) (r : S → ℝ),
      (∃ w, (Φᵀ * diagonal f) *ᵥ (r + γ • (P *ᵥ (Φ *ᵥ w)) - Φ *ᵥ w) = 0) ∧
      (∀ w w', (Φᵀ * diagonal f) *ᵥ (r + γ • (P *ᵥ (Φ *ᵥ w)) - Φ *ᵥ w) = 0 →
        (Φᵀ * diagonal f) *ᵥ (r + γ • (P *ᵥ (Φ *ᵥ w')) - Φ *ᵥ w') = 0 → Φ *ᵥ w = Φ *ᵥ w') ∧
      ∀ w, (Φᵀ * diagonal f) *ᵥ (r + γ • (P *ᵥ (Φ *ᵥ w)) - Φ *ᵥ w) = 0 → ∀ θ,
        (β - γ ^ 2 * (1 - κ)) * ∑ s, f s * (mrpValue P hP hγ0 hγ1 r s - (Φ *ᵥ w) s) ^ 2 ≤
          β * ∑ s, f s * (mrpValue P hP hγ0 hγ1 r s - (Φ *ᵥ θ) s) ^ 2) := by
  have hd0 : ∀ s, 0 ≤ d s := fun s => (hd s).le
  have hdf := le_emphasis hP hβ0.le hβ1 hd0 hf
  have hf0 : ∀ s, 0 ≤ f s := fun s => (hd0 s).trans (hdf s)
  have hfpos : ∀ s, 0 < f s := fun s => (hd s).trans_le (hdf s)
  have h2 := mul_sum_emphasis_mulVec_sq_le hP hβ0.le hβ1 hd0 hf
  have h3 : ∀ v, β * ∑ s, f s * (P *ᵥ v) s ^ 2 ≤ (1 - κ) * ∑ s, f s * v s ^ 2 := fun v => by
    have hdκ : κ * ∑ s, f s * v s ^ 2 ≤ ∑ s, d s * v s ^ 2 := by
      rw [mul_sum]
      exact sum_le_sum fun s _ => by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hκ s) (sq_nonneg _)
    linarith [h2 v]
  refine ⟨hdf, h2, h3, fun hlt Φ r => ?_⟩
  set U := LinearMap.range (mulVecLin Φ)
  set L : (S → ℝ) →ₗ[ℝ] S → ℝ := LinearMap.id - γ • Matrix.toLin' P
  have hL : ∀ x s, L x s = x s - γ * (P *ᵥ x) s := fun x s => by simp [L]
  have hmemU : ∀ u ∈ U, ∃ θ, Φ *ᵥ θ = u := fun u hu => by
    obtain ⟨θ, hθ⟩ := hu
    exact ⟨θ, hθ⟩
  have hΦU : ∀ θ, Φ *ᵥ θ ∈ U := fun θ => ⟨θ, rfl⟩
  -- the temporal-difference condition as orthogonality
  have htd : ∀ w, (Φᵀ * diagonal f) *ᵥ (r + γ • (P *ᵥ (Φ *ᵥ w)) - Φ *ᵥ w) = 0 ↔
      ∀ θ, ∑ s, f s * (r s + γ * (P *ᵥ (Φ *ᵥ w)) s - (Φ *ᵥ w) s) * (Φ *ᵥ θ) s = 0 := fun w => by
    rw [gram_mulVec_eq_zero_iff]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  -- injectivity of the temporal-difference form on the span
  have hinj : ∀ u ∈ U, (∀ v ∈ U, ∑ s, f s * L u s * v s = 0) → u = 0 := fun u hu h => by
    refine eq_zero_of_inner_sub hP hβ0.le hβ1 hd0 hf hd hκ hlt ?_
    have := h u hu
    simpa only [hL] using this
  refine ⟨?_, fun w w' hw hw' => ?_, fun w hw θ => ?_⟩
  · -- existence
    obtain ⟨u, hu, hu'⟩ := exists_mem_forall_eq f U L hinj r
    obtain ⟨w, rfl⟩ := hmemU u hu
    refine ⟨w, (htd w).2 fun θ => ?_⟩
    have := hu' _ (hΦU θ)
    simp only [hL] at this
    rw [← sub_eq_zero] at this
    have e : ∑ s, f s * (r s + γ * (P *ᵥ (Φ *ᵥ w)) s - (Φ *ᵥ w) s) * (Φ *ᵥ θ) s =
        -(∑ s, f s * ((Φ *ᵥ w) s - γ * (P *ᵥ (Φ *ᵥ w)) s) * (Φ *ᵥ θ) s -
          ∑ s, f s * r s * (Φ *ᵥ θ) s) := by
      rw [← sum_sub_distrib, ← sum_neg_distrib]
      exact sum_congr rfl fun s _ => by ring
    rw [e, this, neg_zero]
  · -- uniqueness
    have h1 := (htd w).1 hw (w - w')
    have h2 := (htd w').1 hw' (w - w')
    have e : Φ *ᵥ w - Φ *ᵥ w' = 0 := by
      refine eq_zero_of_inner_sub hP hβ0.le hβ1 hd0 hf hd hκ hlt ?_
      rw [← sub_eq_zero.2 (h2.trans h1.symm), ← sum_sub_distrib]
      refine sum_congr rfl fun s _ => ?_
      simp only [mulVec_sub, Pi.sub_apply]
      ring
    exact sub_eq_zero.1 e
  · -- the error bound
    set V := mrpValue P hP hγ0 hγ1 r
    set u := Φ *ᵥ w
    obtain ⟨p, hp, hp'⟩ := exists_mem_forall_eq f U LinearMap.id
      (fun u hu h => eq_zero_of_norm_emb hfpos (by
        have := h u hu
        simp only [LinearMap.id_apply] at this
        rw [← sq_eq_zero_iff, norm_emb_sq hf0]
        rw [← this]
        exact sum_congr rfl fun s _ => by ring)) V
    simp only [LinearMap.id_apply] at hp'
    set E := emb f
    -- orthogonality of `V - p` to the span
    have horth : ∀ v ∈ U, inner ℝ (E (V - p)) (E v) = 0 := fun v hv => by
      rw [inner_emb hf0]
      have := hp' v hv
      simp only [Pi.sub_apply, sub_mul, mul_sub, sum_sub_distrib]
      linarith
    -- orthogonality of the residual of `u` to the span
    have hres : ∀ v ∈ U, inner ℝ (E (r + γ • (P *ᵥ u) - u)) (E v) = 0 := fun v hv => by
      obtain ⟨θ', rfl⟩ := hmemU v hv
      rw [inner_emb hf0]
      have := (htd w).1 hw θ'
      simpa only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using this
    -- `V - u = γ P (V - u) + (r + γ P u - u)`
    have hV : V - u = γ • (P *ᵥ (V - u)) + (r + γ • (P *ᵥ u) - u) := by
      funext s
      have := mrpValue_eq hP hγ0 hγ1 r s
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec_sub]
      simp only [mulVec, dotProduct] at this ⊢
      linarith
    have hpu : p - u ∈ U := U.sub_mem hp (hΦU w)
    -- `‖p - u‖² = γ ⟨P (V - u), p - u⟩`
    have hy : ‖E (p - u)‖ ^ 2 = γ * inner ℝ (E (P *ᵥ (V - u))) (E (p - u)) := by
      have e1 : E (p - u) = E (V - u) - E (V - p) := by
        rw [← map_sub]
        congr 1
        abel
      calc ‖E (p - u)‖ ^ 2 = inner ℝ (E (p - u)) (E (p - u)) :=
            (real_inner_self_eq_norm_sq _).symm
        _ = inner ℝ (E (V - u) - E (V - p)) (E (p - u)) := by rw [← e1]
        _ = inner ℝ (E (V - u)) (E (p - u)) := by rw [inner_sub_left, horth _ hpu, sub_zero]
        _ = γ * inner ℝ (E (P *ᵥ (V - u))) (E (p - u)) := by
            conv_lhs => rw [hV]
            rw [map_add, inner_add_left, hres _ hpu, add_zero, map_smul, real_inner_smul_left]
    have hy2 : ‖E (p - u)‖ ^ 2 ≤ γ ^ 2 * ‖E (P *ᵥ (V - u))‖ ^ 2 := by
      have hcs := real_inner_le_norm (E (P *ᵥ (V - u))) (E (p - u))
      rcases (norm_nonneg (E (p - u))).eq_or_lt with h0 | h0
      · rw [← h0, zero_pow two_ne_zero]
        positivity
      have : ‖E (p - u)‖ ≤ γ * ‖E (P *ᵥ (V - u))‖ := by
        have h4 : ‖E (p - u)‖ ^ 2 ≤ γ * ‖E (P *ᵥ (V - u))‖ * ‖E (p - u)‖ := by
          rw [hy, mul_assoc]
          exact mul_le_mul_of_nonneg_left hcs hγ0
        nlinarith
      calc ‖E (p - u)‖ ^ 2 ≤ (γ * ‖E (P *ᵥ (V - u))‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) this 2
        _ = γ ^ 2 * ‖E (P *ᵥ (V - u))‖ ^ 2 := by ring
    -- Pythagoras
    have hpy : ∀ q ∈ U, ‖E (V - q)‖ ^ 2 = ‖E (V - p)‖ ^ 2 + ‖E (p - q)‖ ^ 2 := fun q hq => by
      have e : E (V - q) = E (V - p) + E (p - q) := by
        rw [← map_add]
        congr 1
        abel
      rw [e, norm_add_sq_real, horth _ (U.sub_mem hp hq)]
      ring
    have hP3 := h3 (V - u)
    rw [← norm_emb_sq hf0, ← norm_emb_sq hf0] at hP3
    have hu := hpy u (hΦU w)
    have hθ := hpy (Φ *ᵥ θ) (hΦU θ)
    rw [← norm_emb_sq hf0, ← norm_emb_sq hf0]
    change (β - γ ^ 2 * (1 - κ)) * ‖E (V - u)‖ ^ 2 ≤ β * ‖E (V - Φ *ᵥ θ)‖ ^ 2
    have hβy : β * ‖E (p - u)‖ ^ 2 ≤ γ ^ 2 * (1 - κ) * ‖E (V - u)‖ ^ 2 := by
      calc β * ‖E (p - u)‖ ^ 2 ≤ β * (γ ^ 2 * ‖E (P *ᵥ (V - u))‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hy2 hβ0.le
        _ = γ ^ 2 * (β * ‖E (P *ᵥ (V - u))‖ ^ 2) := by ring
        _ ≤ γ ^ 2 * ((1 - κ) * ‖E (V - u)‖ ^ 2) := mul_le_mul_of_nonneg_left hP3 (sq_nonneg γ)
        _ = γ ^ 2 * (1 - κ) * ‖E (V - u)‖ ^ 2 := by ring
    nlinarith [sq_nonneg ‖E (p - Φ *ᵥ θ)‖]

/-! ### Stability of the updates -/

-- `θ ⬝ᵥ Φᵀ diag(f) (1 - γ P) Φ θ = ‖Φ θ‖_f² - γ ⟨Φ θ, P Φ θ⟩_f`.
private theorem dotProduct_keyMatrix (Φ : Matrix S ι ℝ) (P : Matrix S S ℝ) (f : S → ℝ) (γ : ℝ)
    (θ : ι → ℝ) :
    θ ⬝ᵥ ((Φᵀ * diagonal f * (1 - γ • P) * Φ) *ᵥ θ) =
      ∑ s, f s * (Φ *ᵥ θ) s ^ 2 - γ * ∑ s, f s * (Φ *ᵥ θ) s * (P *ᵥ (Φ *ᵥ θ)) s := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_gram, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  simp only [sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

-- The residual seen by the features is `b - A w`.
private theorem gram_residual (Φ : Matrix S ι ℝ) (P : Matrix S S ℝ) (f r : S → ℝ) (γ : ℝ)
    (w : ι → ℝ) :
    (Φᵀ * diagonal f) *ᵥ (r + γ • (P *ᵥ (Φ *ᵥ w)) - Φ *ᵥ w) =
      (Φᵀ * diagonal f) *ᵥ r - (Φᵀ * diagonal f * (1 - γ • P) * Φ) *ᵥ w := by
  have hA : (Φᵀ * diagonal f * (1 - γ • P) * Φ) *ᵥ w =
      (Φᵀ * diagonal f) *ᵥ ((1 - γ • P) *ᵥ (Φ *ᵥ w)) := by
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  rw [hA, ← mulVec_sub]
  congr 1
  rw [sub_mulVec, one_mulVec, smul_mulVec]
  abel

/-- **Stability of emphatic temporal differences.** Let $P$ be a row-stochastic matrix on a finite
set $S$ of states (nonnegative entries, rows summing to $1$), $d(s) > 0$ weights on the states,
$0 < \beta < 1$ and $\gamma$ a real number, let the emphasis $f$ satisfy
$f(t) = d(t) + \beta \sum_s P(s, t) f(s)$ for every state $t$, write
$\lVert v \rVert_f^2 = \sum_s f(s) v(s)^2$, and let $\kappa$ be a number with
$\kappa f(s) \le d(s)$ for every state $s$. Let $\Phi$ be a real matrix whose columns, indexed by a
finite set, are features, and let $A = \Phi^\top \operatorname{diag}(f) (I - \gamma P) \Phi$ and,
for a reward $r$, $b = \Phi^\top \operatorname{diag}(f) r$. An emphatic temporal-difference
solution is a $w$ with $\Phi^\top \operatorname{diag}(f) (r + \gamma P \Phi w - \Phi w) = 0$, that
is, $A w = b$.

1. If $\rho \ge 0$ and $\gamma^2 (1 - \kappa) \le \beta \rho^2$, then
   $\theta^\top A \theta \ge (1 - \rho) \lVert \Phi \theta \rVert_f^2$ for every $\theta$.
2. If $\gamma^2 (1 - \kappa) < \beta$ and the columns of $\Phi$ are linearly independent, there is
   $\alpha_0 > 0$ such that, for every step size $0 < \alpha \le \alpha_0$, every reward $r$, every
   emphatic temporal-difference solution $w$ and every sequence with
   $\theta_{k+1} = \theta_k + \alpha (b - A \theta_k)$, the sequence $\theta_k$ converges to $w$.
3. Every sequence of functions $m_t$ on the states with $m_{t+1}(s) = d(s) + \beta \sum_x P(x, s)
   m_t(x)$ satisfies $\sum_s \lvert m_t(s) - f(s) \rvert \le \beta^t \sum_s \lvert m_0(s) - f(s)
   \rvert$ for every $t$.

Source: [R. S. Sutton, A. R. Mahmood and M. White, *An Emphatic Approach to the Problem of
Off-policy Temporal-Difference Learning* (§2, p. 5; §4, equations (10)–(13), pp. 10–12; §6, the
derivation of equation (25), p. 17, and Theorem 1, pp. 18–19)][sutton2016emphatic], for $\beta =
\gamma$, where the key matrix is $\operatorname{diag}(f)(I - \gamma P)$ and the follow-on trace is
$F_t = \gamma \rho_{t-1} F_{t-1} + 1$. The paper proves that $A$ is positive definite through the
column sums of the key matrix, and concludes that the expected update is stable, which is item 2
for $\beta = \gamma$. The computation in its derivation of (25), done there for the limits, shows
that $m_t(s) = \mathbb{E}[F_t \mathbf{1}\{S_t = s\}]$, for the behaviour process started from its
stationary distribution $d$, satisfies the recursion of item 3; [A. Hallak, A. Tamar, R. Munos and
S. Mannor, *Generalized Emphatic Temporal Difference Learning: Bias-Variance Analysis* (§2,
equation (1), p. 3)][hallak2016emphatic] use the trace $F_t = \beta \rho_{t-1} F_{t-1} + 1$.
Derived here: the lower bound of item 1, which follows from the inequality of the proof of Theorem
1 of Hallak et al. (§3, pp. 4–5); item 2 under the general condition $\gamma^2 (1 - \kappa) <
\beta$, with its proof; and the bound of item 3. -/
theorem emphaticTD_key_matrix_stability {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S)
    {β γ κ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {d f : S → ℝ}
    (hd : ∀ s, 0 < d s) (hf : ∀ t, f t = d t + β * ∑ s, P s t * f s)
    (hκ : ∀ s, κ * f s ≤ d s) (Φ : Matrix S ι ℝ) :
    (∀ ρ, 0 ≤ ρ → γ ^ 2 * (1 - κ) ≤ β * ρ ^ 2 → ∀ θ,
      (1 - ρ) * ∑ s, f s * (Φ *ᵥ θ) s ^ 2 ≤ θ ⬝ᵥ ((Φᵀ * diagonal f * (1 - γ • P) * Φ) *ᵥ θ)) ∧
    (γ ^ 2 * (1 - κ) < β → (∀ θ, Φ *ᵥ θ = 0 → θ = 0) →
      ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ → ∀ (r : S → ℝ) (w : ι → ℝ),
        (Φᵀ * diagonal f) *ᵥ (r + γ • (P *ᵥ (Φ *ᵥ w)) - Φ *ᵥ w) = 0 → ∀ θ : ℕ → ι → ℝ,
          (∀ k, θ (k + 1) = θ k + α • ((Φᵀ * diagonal f) *ᵥ r -
            (Φᵀ * diagonal f * (1 - γ • P) * Φ) *ᵥ θ k)) → Tendsto θ atTop (𝓝 w)) ∧
    ∀ m : ℕ → S → ℝ, (∀ t s, m (t + 1) s = d s + β * ∑ x, P x s * m t x) →
      ∀ t, ∑ s, |m t s - f s| ≤ β ^ t * ∑ s, |m 0 s - f s| := by
  classical
  have hd0 : ∀ s, 0 ≤ d s := fun s => (hd s).le
  have hdf := le_emphasis hP hβ0.le hβ1 hd0 hf
  have hf0 : ∀ s, 0 ≤ f s := fun s => (hd0 s).trans (hdf s)
  have hfpos : ∀ s, 0 < f s := fun s => (hd s).trans_le (hdf s)
  set A := Φᵀ * diagonal f * (1 - γ • P) * Φ
  refine ⟨fun ρ hρ0 hρ θ => ?_, fun hlt hinj => ?_, fun m hm t => ?_⟩
  · -- item 1
    rw [dotProduct_keyMatrix]
    set v := Φ *ᵥ θ
    have h1 := mul_sq_inner_le hP hβ0.le hβ1 hd0 hf hκ (γ := γ) v
    set a := ∑ s, f s * v s ^ 2
    set c := ∑ s, f s * v s * (P *ᵥ v) s
    have ha : 0 ≤ a := sum_nonneg fun s _ => mul_nonneg (hf0 s) (sq_nonneg _)
    suffices γ * c ≤ ρ * a by linarith
    rcases le_or_gt (γ * c) 0 with h | h
    · exact h.trans (mul_nonneg hρ0 ha)
    have h2 : β * (γ * c) ^ 2 ≤ β * (ρ * a) ^ 2 := by
      calc β * (γ * c) ^ 2 ≤ γ ^ 2 * (1 - κ) * a ^ 2 := h1
        _ ≤ β * ρ ^ 2 * a ^ 2 := mul_le_mul_of_nonneg_right hρ (sq_nonneg a)
        _ = β * (ρ * a) ^ 2 := by ring
    have h3 := le_of_mul_le_mul_left h2 hβ0
    exact (pow_le_pow_iff_left₀ h.le (mul_nonneg hρ0 ha) two_ne_zero).1 h3
  · -- item 2
    have hpos : ∀ e, e ≠ 0 → 0 < e ⬝ᵥ (A *ᵥ e) := fun e he => by
      rw [dotProduct_keyMatrix]
      set v := Φ *ᵥ e
      have hv : v ≠ 0 := fun h => he (hinj e h)
      have h1 := mul_sq_inner_le hP hβ0.le hβ1 hd0 hf hκ (γ := γ) v
      set a := ∑ s, f s * v s ^ 2
      set c := ∑ s, f s * v s * (P *ᵥ v) s
      have ha : 0 < a := by
        rcases (sum_nonneg fun s _ => mul_nonneg (hf0 s) (sq_nonneg (v s)) : 0 ≤ a).eq_or_lt
          with h | h
        · refine absurd (eq_zero_of_norm_emb hfpos ?_) hv
          rw [← sq_eq_zero_iff, norm_emb_sq hf0]
          exact h.symm
        · exact h
      have h2 : (γ * c) ^ 2 < a ^ 2 := by
        by_contra hc
        rw [not_lt] at hc
        have : β * a ^ 2 ≤ γ ^ 2 * (1 - κ) * a ^ 2 :=
          (mul_le_mul_of_nonneg_left hc hβ0.le).trans h1
        have := le_of_mul_le_mul_right this (pow_pos ha 2)
        linarith
      have h3 : γ * c < a := by
        rcases le_or_gt (γ * c) 0 with h | h
        · linarith
        · exact (pow_lt_pow_iff_left₀ h.le ha.le two_ne_zero).1 h2
      linarith
    have hQc : Continuous fun e : ι → ℝ => e ⬝ᵥ (A *ᵥ e) :=
      continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
    have hQ2 : ∀ (t : ℝ) (e : ι → ℝ), (t • e) ⬝ᵥ (A *ᵥ (t • e)) = t ^ 2 * (e ⬝ᵥ (A *ᵥ e)) :=
      fun t e => by
        rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        ring
    obtain ⟨c, hc, hcA⟩ := exists_pos_mul_le _ hQc hQ2 hpos
    obtain ⟨α₀, hα₀, hconv⟩ := tendsto_of_pos_mul_le A hc hcA
    refine ⟨α₀, hα₀, fun α hα hαle r w hw θ hθ => hconv α hα hαle _ w ?_ θ hθ⟩
    rw [gram_residual, sub_eq_zero] at hw
    exact hw.symm
  · -- item 3
    induction t with
    | zero => simp
    | succ t ih =>
      have e : ∀ s, m (t + 1) s - f s = β * ∑ x, P x s * (m t x - f x) := fun s => by
        rw [hm, hf s]
        simp only [mul_sub, sum_sub_distrib]
        ring
      calc ∑ s, |m (t + 1) s - f s| = ∑ s, β * |∑ x, P x s * (m t x - f x)| := by
            refine sum_congr rfl fun s _ => ?_
            rw [e, abs_mul, abs_of_pos hβ0]
        _ ≤ ∑ s, β * ∑ x, P x s * |m t x - f x| := sum_le_sum fun s _ =>
            mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (le_of_eq
              (sum_congr rfl fun x _ => by
                rw [abs_mul, abs_of_nonneg (nonneg_of_mem_rowStochastic hP)]))) hβ0.le
        _ = β * ∑ x, |m t x - f x| := by
            rw [← mul_sum, sum_comm]
            congr 1
            refine sum_congr rfl fun x _ => ?_
            rw [← sum_mul, sum_row_of_mem_rowStochastic hP x, one_mul]
        _ ≤ β * (β ^ t * ∑ s, |m 0 s - f s|) := mul_le_mul_of_nonneg_left ih hβ0.le
        _ = β ^ (t + 1) * ∑ s, |m 0 s - f s| := by ring

end Cslib.Algorithms.Lean.MarkovDecision
