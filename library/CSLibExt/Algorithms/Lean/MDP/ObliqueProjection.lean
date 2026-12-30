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
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Temporal-difference solutions and Bellman-residual minimisers as oblique projections

Fix a Markov reward process with row-stochastic transition matrix `P` and discount `0 ≤ γ < 1`,
positive weights `d` on the states, the weighted inner product `⟨x, y⟩ = ∑ₛ d s x s y s`, and a
subspace `U` of value functions. Writing `L x = x - γ P x`, the Bellman residual of `w` for the
reward `r` is `r + γ P w - w = L (V_r - w)`, where `V_r` is the value of `r`. The functions
`w ∈ U` whose residual is orthogonal to `M U`, for a linear map `M`, are then the images
`Q V_r` of the values under one projection `Q` onto `U`, which does not depend on `r`. The
temporal-difference solution is the case `M = 1` and the Bellman-residual minimiser the case
`M = L`. The error `V_r - Q V_r` is at most `κ` times the distance from `V_r` to `U` for every
reward exactly when `‖1 - Q‖ ≤ κ`.

## Main statements

* `tdSolution_bellmanResidual_obliqueProjection`

## Implementation notes

Weighted sums are turned into Euclidean inner products and norms by `x ↦ (√(d s) x s)ₛ`. The
projection `Q` is built from the isomorphism `U ≃ Dual U` given by `u ↦ ⟨L u, M ·⟩` on `U`.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Matrix Finset Simplex

variable {S : Type*} [Fintype S]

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

-- The projection onto `U` along the functions `x` with `∑ₛ d s (A x) s (M v) s = 0` for all
-- `v ∈ U`, when only `0` in `U` is such a function.
private theorem exists_proj (d : S → ℝ) (U : Submodule ℝ (S → ℝ)) (A M : (S → ℝ) →ₗ[ℝ] S → ℝ)
    (hinj : ∀ u ∈ U, (∀ v ∈ U, ∑ s, d s * A u s * M v s = 0) → u = 0) :
    ∃ Q : (S → ℝ) →ₗ[ℝ] S → ℝ, IsIdempotentElem Q ∧ LinearMap.range Q = U ∧
      ∀ x w, (w ∈ U ∧ ∀ v ∈ U, ∑ s, d s * A (x - w) s * M v s = 0) ↔ w = Q x := by
  let B : (S → ℝ) →ₗ[ℝ] Module.Dual ℝ U :=
    LinearMap.mk₂ ℝ (fun x (v : U) => ∑ s, d s * A x s * M v s)
      (fun x y v => by simp [mul_add, add_mul, sum_add_distrib])
      (fun c x v => by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_sum]
        exact sum_congr rfl fun s _ => by ring)
      (fun x v v' => by simp [mul_add, sum_add_distrib])
      (fun c x v => by
        simp only [SetLike.val_smul, map_smul, Pi.smul_apply, smul_eq_mul, mul_sum]
        exact sum_congr rfl fun s _ => by ring)
  have hB : ∀ x (v : U), B x v = ∑ s, d s * A x s * M v s := fun _ _ => rfl
  let Φ : U →ₗ[ℝ] Module.Dual ℝ U := B.domRestrict U
  have hΦ : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    refine Subtype.ext (hinj u u.2 fun v hv => ?_)
    have := LinearMap.congr_fun hu ⟨v, hv⟩
    simpa [Φ, hB] using this
  let e := LinearMap.linearEquivOfInjective Φ hΦ Subspace.dual_finrank_eq.symm
  let Q : (S → ℝ) →ₗ[ℝ] S → ℝ := U.subtype ∘ₗ e.symm.toLinearMap ∘ₗ B
  have hQ : ∀ x, Q x = (e.symm (B x) : S → ℝ) := fun _ => rfl
  have hsub : ∀ x w v, ∑ s, d s * A (x - w) s * M v s =
      ∑ s, d s * A x s * M v s - ∑ s, d s * A w s * M v s := fun x w v => by
    simp [mul_sub, sub_mul, sum_sub_distrib]
  have hchar : ∀ x w, (w ∈ U ∧ ∀ v ∈ U, ∑ s, d s * A (x - w) s * M v s = 0) ↔ w = Q x := by
    intro x w
    constructor
    · rintro ⟨hw, h⟩
      have he : e ⟨w, hw⟩ = B x := by
        ext v
        rw [LinearMap.linearEquivOfInjective_apply]
        change ∑ s, d s * A w s * M v s = ∑ s, d s * A x s * M v s
        have := h v v.2
        rw [hsub] at this
        linarith
      rw [hQ, ← he, LinearEquiv.symm_apply_apply]
    · rintro rfl
      refine ⟨(e.symm (B x)).2, fun v hv => ?_⟩
      have he := LinearMap.congr_fun (e.apply_symm_apply (B x)) ⟨v, hv⟩
      rw [LinearMap.linearEquivOfInjective_apply] at he
      change ∑ s, d s * A (e.symm (B x) : S → ℝ) s * M v s = ∑ s, d s * A x s * M v s at he
      rw [hsub, hQ, he, sub_self]
  have hmem : ∀ x, Q x ∈ U := fun x => (e.symm (B x)).2
  have hfix : ∀ u ∈ U, Q u = u := fun u hu => ((hchar u u).1 ⟨hu, fun v _ => by simp⟩).symm
  refine ⟨Q, LinearMap.ext fun x => hfix _ (hmem x), ?_, hchar⟩
  ext y
  exact ⟨by rintro ⟨x, rfl⟩; exact hmem x, fun hy => ⟨y, hfix y hy⟩⟩

variable [DecidableEq S]

-- A weighted average of squares bounds the square of the average.
private theorem sum_mul_mulVec_sq_le {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S)
    {d : S → ℝ} (hd : ∀ s, 0 ≤ d s) (hdP : ∀ t, ∑ s, d s * P s t ≤ d t) (x : S → ℝ) :
    ∑ s, d s * (P *ᵥ x) s ^ 2 ≤ ∑ s, d s * x s ^ 2 := by
  have hj : ∀ s, (P *ᵥ x) s ^ 2 ≤ ∑ t, P s t * x t ^ 2 := fun s => by
    have := (Even.convexOn_pow (𝕜 := ℝ) even_two).map_sum_le (t := univ) (w := fun t => P s t)
      (p := x) (fun t _ => nonneg_of_mem_rowStochastic hP) (sum_row_of_mem_rowStochastic hP s)
      (fun t _ => Set.mem_univ _)
    simpa [mulVec, dotProduct] using this
  calc ∑ s, d s * (P *ᵥ x) s ^ 2 ≤ ∑ s, d s * ∑ t, P s t * x t ^ 2 :=
        sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hj s) (hd s)
    _ = ∑ t, (∑ s, d s * P s t) * x t ^ 2 := by
        simp only [mul_sum, sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun t _ => sum_congr rfl fun s _ => by ring
    _ ≤ ∑ t, d t * x t ^ 2 :=
        sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (hdP t) (sq_nonneg _)

-- The map `x ↦ x - γ P x`.
private noncomputable def bellmanDiff (P : Matrix S S ℝ) (γ : ℝ) : (S → ℝ) →ₗ[ℝ] S → ℝ :=
  LinearMap.id - γ • Matrix.toLin' P

private theorem bellmanDiff_apply (P : Matrix S S ℝ) (γ : ℝ) (x : S → ℝ) (s : S) :
    bellmanDiff P γ x s = x s - γ * (P *ᵥ x) s := by
  simp [bellmanDiff]

section MRP

variable {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
include hP hγ0 hγ1

-- The Bellman residual of `w` for the reward `r` is `(1 - γ P) (V_r - w)`.
private theorem residual_eq (r w : S → ℝ) (s : S) :
    r s + γ * (P *ᵥ w) s - w s = bellmanDiff P γ (mrpValue P hP hγ0 hγ1 r - w) s := by
  rw [bellmanDiff_apply, mulVec_sub]
  simp only [Pi.sub_apply]
  have h := mrpValue_eq hP hγ0 hγ1 r s
  simp only [mulVec, dotProduct] at h ⊢
  linarith

-- The value of the reward `x - γ P x` is `x`.
private theorem mrpValue_bellmanDiff (x : S → ℝ) :
    mrpValue P hP hγ0 hγ1 (bellmanDiff P γ x) = x :=
  (eq_mrpValue hP hγ0 hγ1 fun s => by
    rw [bellmanDiff_apply]
    simp only [mulVec, dotProduct]
    ring).symm

private theorem eq_zero_of_bellmanDiff {x : S → ℝ} (h : bellmanDiff P γ x = 0) : x = 0 := by
  rw [← mrpValue_bellmanDiff hP hγ0 hγ1 x, h]
  have := mrpValue_const hP hγ0 hγ1 0
  simp only [zero_div] at this
  exact this

end MRP

private theorem emb_bellmanDiff {P : Matrix S S ℝ} {d : S → ℝ} {γ : ℝ} (x : S → ℝ) :
    emb d (bellmanDiff P γ x) = emb d x - γ • emb d (P *ᵥ x) := by
  rw [← map_smul, ← map_sub]
  rfl

section Nonexpansive

variable {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S) {d : S → ℝ} (hd : ∀ s, 0 ≤ d s)
  (hdP : ∀ t, ∑ s, d s * P s t ≤ d t) {γ : ℝ}
include hP hd hdP

private theorem norm_emb_mulVec_le (x : S → ℝ) : ‖emb d (P *ᵥ x)‖ ≤ ‖emb d x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_emb_sq hd, norm_emb_sq hd]
  exact sum_mul_mulVec_sq_le hP hd hdP x

private theorem norm_emb_bellmanDiff_le (hγ0 : 0 ≤ γ) (x : S → ℝ) :
    ‖emb d (bellmanDiff P γ x)‖ ≤ (1 + γ) * ‖emb d x‖ := by
  rw [emb_bellmanDiff]
  calc ‖emb d x - γ • emb d (P *ᵥ x)‖ ≤ ‖emb d x‖ + ‖γ • emb d (P *ᵥ x)‖ := norm_sub_le _ _
    _ ≤ ‖emb d x‖ + γ * ‖emb d x‖ := by
        rw [norm_smul, Real.norm_of_nonneg hγ0]
        gcongr
        exact norm_emb_mulVec_le hP hd hdP x
    _ = (1 + γ) * ‖emb d x‖ := by ring

private theorem le_norm_emb_bellmanDiff (hγ0 : 0 ≤ γ) (x : S → ℝ) :
    (1 - γ) * ‖emb d x‖ ≤ ‖emb d (bellmanDiff P γ x)‖ := by
  have h := norm_sub_norm_le (emb d x) (γ • emb d (P *ᵥ x))
  rw [← emb_bellmanDiff, norm_smul, Real.norm_of_nonneg hγ0] at h
  nlinarith [norm_emb_mulVec_le hP hd hdP x]

private theorem le_inner_emb_bellmanDiff (hγ0 : 0 ≤ γ) (u : S → ℝ) :
    (1 - γ) * ‖emb d u‖ ^ 2 ≤ inner ℝ (emb d (bellmanDiff P γ u)) (emb d u) := by
  rw [emb_bellmanDiff, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have h1 := real_inner_le_norm (emb d (P *ᵥ u)) (emb d u)
  have h2 := norm_emb_mulVec_le hP hd hdP u
  have h3 := mul_le_mul_of_nonneg_right h2 (norm_nonneg (emb d u))
  nlinarith [mul_le_mul_of_nonneg_left (h1.trans h3) hγ0]

end Nonexpansive

/-- **Temporal-difference solutions and Bellman-residual minimisers are oblique projections.**
Let $P$ be a row-stochastic matrix on a finite set $S$ of states (entries $P(s, t) \ge 0$ with
$\sum_t P(s, t) = 1$), let $0 \le \gamma < 1$, and for a reward $r : S \to \mathbb{R}$ let $V_r$ be
its value, the unique solution of $V_r = r + \gamma P V_r$. Let $d(s) > 0$ be weights on the
states, $\langle x, y \rangle = \sum_s d(s) x(s) y(s)$ and $\lVert x \rVert^2 = \langle x, x
\rangle$, let $L x = x - \gamma P x$, so that the Bellman residual of a function $w$ is
$r + \gamma P w - w = L (V_r - w)$, and let $U$ be a subspace of the functions on $S$.

1. Let $M$ be a linear map of the functions on $S$ such that the only $u \in U$ with
   $\langle L u, M v \rangle = 0$ for all $v \in U$ is $u = 0$. Then there is a linear map $Q$
   with $Q^2 = Q$ and range $U$ such that, for every reward $r$, the functions $w \in U$ with
   $\langle r + \gamma P w - w, M v \rangle = 0$ for all $v \in U$ are exactly $w = Q V_r$.
   Moreover, for $\kappa \ge 0$, the bound $\lVert V_r - Q V_r \rVert \le \kappa \lVert V_r - u
   \rVert$ holds for every reward $r$ and every $u \in U$ if and only if $\lVert x - Q x \rVert \le
   \kappa \lVert x \rVert$ for every function $x$; so the least such $\kappa$ is the operator norm
   of $1 - Q$ for the norm $\lVert \cdot \rVert$.
2. The hypothesis of item 1 holds for $M = L$.
3. For $w \in U$, $w$ minimises the Bellman residual, that is $\lVert r + \gamma P w - w \rVert \le
   \lVert r + \gamma P u - u \rVert$ for every $u \in U$, if and only if $\langle r + \gamma P w -
   w, L v \rangle = 0$ for every $v \in U$. With items 1 and 2, the minimiser exists, is unique,
   and is $Q V_r$ for one projection $Q$ onto $U$ that does not depend on $r$.
4. Suppose that $\sum_s d(s) P(s, t) \le d(t)$ for every state $t$. Then the hypothesis of item 1
   holds for $M$ the identity, whose solutions, the $w \in U$ with
   $\langle r + \gamma P w - w, v \rangle = 0$ for every $v \in U$, are the temporal-difference
   solutions. For every $u \in U$, every temporal-difference solution $w$ satisfies
   $(1 - \gamma^2) \lVert V_r - w \rVert^2 \le \lVert V_r - u \rVert^2$, and every
   Bellman-residual minimiser $w$ satisfies
   $(1 - \gamma)^2 \lVert V_r - w \rVert^2 \le (1 + \gamma)^2 \lVert V_r - u \rVert^2$.

Source: [B. Scherrer, *Should one compute the Temporal Difference fix point or minimize the Bellman
Residual? The unified oblique projection view* (§1, equations (1) and (2), p. 2; §3, equation (3),
p. 4; §4, Propositions 2 and 3 and their proofs, pp. 4–5)][scherrer2010oblique]. Scherrer takes
the span of a feature matrix of full column rank, describes the projection direction by a matrix,
assumes that the inverses it uses exist, and bounds the error by the norm of the projection, which
equals that of $1 - Q$. It quotes the bound for temporal-difference solutions as equation (3),
when $P$ has norm $1$ for $\lVert \cdot \rVert$ (for instance when $d$ is the stationary
distribution of $P$), from D. P. Bertsekas and J. N. Tsitsiklis, *Neuro-Dynamic Programming*,
Athena Scientific, 1996 (not read; unverified), and J. N. Tsitsiklis and B. Van Roy, *An analysis
of temporal-difference learning with function approximation*, IEEE Transactions on Automatic
Control 42(5), 674–690, 1997 (not read; unverified). Here the
subspace and the map $M$ are arbitrary, existence and uniqueness follow from the injectivity
hypothesis, the least constant is identified, the bound (3) is proved under
$\sum_s d(s) P(s, t) \le d(t)$, which makes the norm of $P$ at most $1$, and the bound for
Bellman-residual minimisers is derived here. -/
theorem tdSolution_bellmanResidual_obliqueProjection {P : Matrix S S ℝ}
    (hP : P ∈ rowStochastic ℝ S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {d : S → ℝ}
    (hd : ∀ s, 0 < d s) (U : Submodule ℝ (S → ℝ)) :
    (∀ M : (S → ℝ) →ₗ[ℝ] S → ℝ,
      (∀ u ∈ U, (∀ v ∈ U, ∑ s, d s * (u s - γ * (P *ᵥ u) s) * M v s = 0) → u = 0) →
      ∃ Q : (S → ℝ) →ₗ[ℝ] S → ℝ, IsIdempotentElem Q ∧ LinearMap.range Q = U ∧
        (∀ (r : S → ℝ) w, (w ∈ U ∧ ∀ v ∈ U, ∑ s, d s * (r s + γ * (P *ᵥ w) s - w s) * M v s = 0) ↔
          w = Q (mrpValue P hP hγ0 hγ1 r)) ∧
        ∀ κ, 0 ≤ κ →
          ((∀ r : S → ℝ, ∀ u ∈ U, ∑ s, d s * (mrpValue P hP hγ0 hγ1 r s -
              Q (mrpValue P hP hγ0 hγ1 r) s) ^ 2 ≤
                κ ^ 2 * ∑ s, d s * (mrpValue P hP hγ0 hγ1 r s - u s) ^ 2) ↔
            ∀ x, ∑ s, d s * (x s - Q x s) ^ 2 ≤ κ ^ 2 * ∑ s, d s * x s ^ 2)) ∧
    (∀ u ∈ U, (∀ v ∈ U, ∑ s, d s * (u s - γ * (P *ᵥ u) s) * (v s - γ * (P *ᵥ v) s) = 0) →
      u = 0) ∧
    (∀ r : S → ℝ, ∀ w ∈ U, (∀ u ∈ U, ∑ s, d s * (r s + γ * (P *ᵥ w) s - w s) ^ 2 ≤
        ∑ s, d s * (r s + γ * (P *ᵥ u) s - u s) ^ 2) ↔
      ∀ v ∈ U, ∑ s, d s * (r s + γ * (P *ᵥ w) s - w s) * (v s - γ * (P *ᵥ v) s) = 0) ∧
    ((∀ t, ∑ s, d s * P s t ≤ d t) →
      (∀ u ∈ U, (∀ v ∈ U, ∑ s, d s * (u s - γ * (P *ᵥ u) s) * v s = 0) → u = 0) ∧
      (∀ r : S → ℝ, ∀ w ∈ U, (∀ v ∈ U, ∑ s, d s * (r s + γ * (P *ᵥ w) s - w s) * v s = 0) →
        ∀ u ∈ U, (1 - γ ^ 2) * ∑ s, d s * (mrpValue P hP hγ0 hγ1 r s - w s) ^ 2 ≤
          ∑ s, d s * (mrpValue P hP hγ0 hγ1 r s - u s) ^ 2) ∧
      (∀ r : S → ℝ, ∀ w ∈ U, (∀ u ∈ U, ∑ s, d s * (r s + γ * (P *ᵥ w) s - w s) ^ 2 ≤
          ∑ s, d s * (r s + γ * (P *ᵥ u) s - u s) ^ 2) →
        ∀ u ∈ U, (1 - γ) ^ 2 * ∑ s, d s * (mrpValue P hP hγ0 hγ1 r s - w s) ^ 2 ≤
          (1 + γ) ^ 2 * ∑ s, d s * (mrpValue P hP hγ0 hγ1 r s - u s) ^ 2)) := by
  have hd0 : ∀ s, 0 ≤ d s := fun s => (hd s).le
  have hL : ∀ u s, u s - γ * (P *ᵥ u) s = bellmanDiff P γ u s := fun u s =>
    (bellmanDiff_apply P γ u s).symm
  have hres := residual_eq hP hγ0 hγ1
  have hV := mrpValue_bellmanDiff hP hγ0 hγ1
  have hsq : ∀ x, ∑ s, d s * x s ^ 2 = ‖emb d x‖ ^ 2 := fun x => (norm_emb_sq hd0 x).symm
  have hip : ∀ x y, ∑ s, d s * x s * y s = inner ℝ (emb d x) (emb d y) := fun x y =>
    (inner_emb hd0 x y).symm
  have hsq' : ∀ f g : S → ℝ, ∑ s, d s * (f s - g s) ^ 2 = ‖emb d (f - g)‖ ^ 2 := fun f g =>
    hsq (f - g)
  refine ⟨fun M hM => ?_, fun u hu h => ?_, fun r w hw => ?_, fun hdP => ?_⟩
  · -- item 1
    obtain ⟨Q, hQ, hR, hc⟩ := exists_proj d U (bellmanDiff P γ) M fun u hu h =>
      hM u hu fun v hv => by simpa only [hL] using h v hv
    have hfix : ∀ u ∈ U, Q u = u := fun u hu => ((hc u u).1 ⟨hu, fun v _ => by simp⟩).symm
    refine ⟨Q, hQ, hR, fun r w => ?_, fun κ _ => ⟨fun h x => ?_, fun h r u hu => ?_⟩⟩
    · simp only [hres]
      exact hc _ w
    · have := h (bellmanDiff P γ x) 0 U.zero_mem
      simpa [hV] using this
    · have e : ∀ s, mrpValue P hP hγ0 hγ1 r s - Q (mrpValue P hP hγ0 hγ1 r) s =
          (mrpValue P hP hγ0 hγ1 r - u) s - Q (mrpValue P hP hγ0 hγ1 r - u) s := fun s => by
        simp [map_sub, hfix u hu]
      simp only [e]
      exact h _
  · -- item 2
    have h2 := h u hu
    simp only [hL] at h2
    rw [hip, real_inner_self_eq_norm_sq] at h2
    exact eq_zero_of_bellmanDiff hP hγ0 hγ1
      (eq_zero_of_norm_emb hd (pow_eq_zero_iff two_ne_zero |>.1 h2))
  · -- item 3
    simp only [hres, hL, hsq, hip]
    have hdiff : ∀ u, emb d (bellmanDiff P γ (mrpValue P hP hγ0 hγ1 r - u)) =
        emb d (bellmanDiff P γ (mrpValue P hP hγ0 hγ1 r - w)) -
          emb d (bellmanDiff P γ (u - w)) := fun u => by
      rw [← map_sub, ← map_sub]
      congr 2
      abel
    constructor
    · intro h v hv
      set a := emb d (bellmanDiff P γ (mrpValue P hP hγ0 hγ1 r - w))
      set b := emb d (bellmanDiff P γ v)
      set t := inner ℝ a b / (‖b‖ ^ 2 + 1)
      have ht : t * (‖b‖ ^ 2 + 1) = inner ℝ a b := div_mul_cancel₀ _ (by positivity)
      have key := h (w + t • v) (U.add_mem hw (U.smul_mem t hv))
      rw [hdiff, show w + t • v - w = t • v by abel, map_smul, map_smul, norm_sub_sq_real,
        real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at key
      change ‖a‖ ^ 2 ≤ ‖a‖ ^ 2 - 2 * (t * inner ℝ a b) + t ^ 2 * ‖b‖ ^ 2 at key
      have htc : t * inner ℝ a b = t ^ 2 * (‖b‖ ^ 2 + 1) := by rw [← ht]; ring
      have h0 : t ^ 2 * (‖b‖ ^ 2 + 2) ≤ 0 := by linarith
      have ht0 : t = 0 := by
        have := sq_nonneg t
        have hpos : 0 < ‖b‖ ^ 2 + 2 := by positivity
        nlinarith
      rw [← ht, ht0, zero_mul]
    · intro h u hu
      rw [hdiff u, norm_sub_sq_real, h _ (U.sub_mem hu hw)]
      nlinarith [sq_nonneg ‖emb d (bellmanDiff P γ (u - w))‖]
  · -- item 4
    refine ⟨fun u hu h => ?_, fun r w hw h u hu => ?_, fun r w hw h u hu => ?_⟩
    · have h2 := h u hu
      simp only [hL] at h2
      rw [hip] at h2
      have h3 := le_inner_emb_bellmanDiff hP hd0 hdP hγ0 u
      rw [h2] at h3
      have h4 : ‖emb d u‖ ^ 2 ≤ 0 := by nlinarith
      exact eq_zero_of_norm_emb hd (by nlinarith [norm_nonneg (emb d u)])
    · obtain ⟨Pr, -, -, hPr⟩ := exists_proj d U LinearMap.id LinearMap.id fun u hu h => by
        have h2 := h u hu
        simp only [LinearMap.id_apply] at h2
        rw [hip, real_inner_self_eq_norm_sq] at h2
        exact eq_zero_of_norm_emb hd (pow_eq_zero_iff two_ne_zero |>.1 h2)
      simp only [hres] at h
      rw [hsq', hsq']
      generalize mrpValue P hP hγ0 hγ1 r = V at h ⊢
      have hp := (hPr V (Pr V)).2 rfl
      have horth : ∀ v ∈ U, inner ℝ (emb d (V - Pr V)) (emb d v) = 0 := fun v hv => by
        rw [← hip]
        simpa using hp.2 v hv
      have htd : ∀ v ∈ U, inner ℝ (emb d (bellmanDiff P γ (V - w))) (emb d v) = 0 :=
        fun v hv => by rw [← hip]; exact h v hv
      have hz : Pr V - w ∈ U := U.sub_mem hp.1 hw
      have hez : V - w = (V - Pr V) + (Pr V - w) := by abel
      have hpy : ‖emb d (V - w)‖ ^ 2 = ‖emb d (V - Pr V)‖ ^ 2 + ‖emb d (Pr V - w)‖ ^ 2 := by
        rw [hez, map_add, norm_add_sq_real, horth _ hz]
        ring
      have hz2 : ‖emb d (Pr V - w)‖ ^ 2 = inner ℝ (emb d (V - w)) (emb d (Pr V - w)) := by
        rw [hez, map_add, inner_add_left, horth _ hz, zero_add, real_inner_self_eq_norm_sq]
      have hz3 : inner ℝ (emb d (V - w)) (emb d (Pr V - w)) =
          γ * inner ℝ (emb d (P *ᵥ (V - w))) (emb d (Pr V - w)) := by
        have := htd _ hz
        rw [emb_bellmanDiff, inner_sub_left, real_inner_smul_left] at this
        linarith
      have hz4 : ‖emb d (Pr V - w)‖ ≤ γ * ‖emb d (V - w)‖ := by
        have h1 := real_inner_le_norm (emb d (P *ᵥ (V - w))) (emb d (Pr V - w))
        have h2 := norm_emb_mulVec_le hP hd0 hdP (V - w)
        rcases (norm_nonneg (emb d (Pr V - w))).eq_or_lt with h0 | h0
        · rw [← h0]
          positivity
        have : ‖emb d (Pr V - w)‖ ^ 2 ≤ γ * ‖emb d (V - w)‖ * ‖emb d (Pr V - w)‖ := by
          rw [hz2, hz3]
          nlinarith [mul_le_mul_of_nonneg_right h2 h0.le]
        nlinarith
      have hbest : ‖emb d (V - Pr V)‖ ^ 2 ≤ ‖emb d (V - u)‖ ^ 2 := by
        have e : V - u = (V - Pr V) + (Pr V - u) := by abel
        rw [e, map_add, norm_add_sq_real, horth _ (U.sub_mem hp.1 hu)]
        nlinarith [sq_nonneg ‖emb d (Pr V - u)‖]
      have hz5 : ‖emb d (Pr V - w)‖ ^ 2 ≤ γ ^ 2 * ‖emb d (V - w)‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hz4 2
        rwa [mul_pow] at this
      nlinarith
    · simp only [hres, hsq] at h
      have h1 := h u hu
      rw [hsq', hsq']
      have h2 := le_norm_emb_bellmanDiff hP hd0 hdP hγ0 (mrpValue P hP hγ0 hγ1 r - w)
      have h3 := norm_emb_bellmanDiff_le hP hd0 hdP hγ0 (mrpValue P hP hγ0 hγ1 r - u)
      have h4 := pow_le_pow_left₀ (mul_nonneg (by linarith) (norm_nonneg _)) h2 2
      have h5 := pow_le_pow_left₀ (norm_nonneg _) h3 2
      rw [mul_pow] at h4 h5
      linarith

end Cslib.Algorithms.Lean.MarkovDecision
