/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Pathwise LSTD: a solution exists and is unique for any features

Least-squares temporal difference (LSTD) learning evaluates a policy from a single sample path
`x_0, …, x_n` with rewards `r ∈ ℝ^{n+1}`, using features `Φ : Matrix (Fin (n + 1)) (Fin d) ℝ`
(row `t` holds the features of `x_t`). Pathwise LSTD replaces the transition operator by the
pathwise shift `pathShift n`, `(P̂ v)_t = v_{t+1}` for `t < n` and `(P̂ v)_n = 0`, so that the
last state has no successor. With `F` the column space of `Φ` and `Π` the orthogonal projection
onto `F` (`F.starProjection`), the empirical projected Bellman operator is
`T v = Π (r + γ P̂ v)`.

* `norm_pathShift_le`: `‖P̂ v‖ ≤ ‖v‖` in the Euclidean norm.
* `pathwiseLSTD_fixedPoint`: for `0 ≤ γ < 1`, `T` is a `γ`-contraction, so it has a unique fixed
  point `u ∈ F`, the pathwise LSTD solution, to which every iteration of `T` converges; every
  `α` with `Φ α = u` solves the LSTD normal equations `Φᵀ (Φ α - r - γ P̂ Φ α) = 0` and
  conversely, and such `α` exist. So the pathwise LSTD system is always solvable, with no
  invertibility assumption on the empirical matrix, and all its solutions have the same value
  `Φ α = u`.

## References

* A. Lazaric, M. Ghavamzadeh and R. Munos, *Finite-Sample Analysis of LSTD*, Proceedings of the
  27th International Conference on Machine Learning (ICML), 2010 (not read; unverified), as
  background.
* A. Lazaric, M. Ghavamzadeh and R. Munos, *Finite-Sample Analysis of Least-Squares Policy
  Iteration*, Journal of Machine Learning Research 13, 2012 (not read; unverified), as background.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.PathwiseLSTD

open Filter Topology

/-- **The pathwise shift.** For $n \in \mathbb{N}$, the pathwise shift on $\mathbb{R}^{n+1}$ maps
a vector $v = (v_0, \dots, v_n)$ to $(v_1, \dots, v_n, 0)$: $(\hat P v)_t = v_{t+1}$ for $t < n$
and $(\hat P v)_n = 0$. Along a sample path of $n + 1$ states, $\hat P v$ gives at each time the
value of the next state, and $0$ at the last state, which has no successor in the path. -/
noncomputable def pathShift (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toFun v := WithLp.toLp 2 fun t => if h : (t : ℕ) < n then v (Fin.succ ⟨t, h⟩) else 0
  map_add' v w := by
    ext t
    by_cases h : (t : ℕ) < n <;> simp [h]
  map_smul' c v := by
    ext t
    by_cases h : (t : ℕ) < n <;> simp [h]

theorem pathShift_apply (n : ℕ) (v : EuclideanSpace ℝ (Fin (n + 1))) (t : Fin (n + 1)) :
    pathShift n v t = if h : (t : ℕ) < n then v (Fin.succ ⟨t, h⟩) else 0 := rfl

-- The pathwise shift does not increase the Euclidean norm: it drops `v_0` and appends a `0`.
theorem norm_pathShift_le (n : ℕ) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖pathShift n v‖ ≤ ‖v‖ := by
  have h : ‖pathShift n v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc,
      Fin.sum_univ_succ]
    have hlast : pathShift n v (Fin.last n) = 0 := by simp [pathShift_apply]
    have hcast : ∀ i : Fin n, pathShift n v i.castSucc = v i.succ := fun i => by
      simp only [pathShift_apply, Fin.val_castSucc, i.isLt, ↓reduceDIte]
    simp only [hlast, hcast, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
    linarith [sq_nonneg ‖v 0‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- **Pathwise LSTD: a solution exists and is unique for any features.** Let $n, d \in \mathbb{N}$,
and give $\mathbb{R}^{n+1}$ its Euclidean norm and inner product. Let $r \in \mathbb{R}^{n+1}$ be
the rewards along a sample path of $n + 1$ states, let $0 \le \gamma < 1$, and let $\hat P$ be
the pathwise shift, $(\hat P v)_t = v_{t+1}$ for $t < n$ and $(\hat P v)_n = 0$. Let
$F \subseteq \mathbb{R}^{n+1}$ be a subspace, $\Pi$ the orthogonal projection onto $F$, and
$T(v) = \Pi(r + \gamma \hat P v)$. Then:

1. $\lVert T(v) - T(w) \rVert \le \gamma \lVert v - w \rVert$ for all $v, w \in \mathbb{R}^{n+1}$;
2. $T$ has exactly one fixed point $\hat v$; it lies in $F$, and for every
   $v_0 \in \mathbb{R}^{n+1}$ the iterates $T^k(v_0)$ converge to $\hat v$ as $k \to \infty$;
3. if $F$ is the column space of a real $(n + 1) \times d$ matrix $\Phi$, then some
   $\alpha \in \mathbb{R}^d$ satisfies $\Phi \alpha = \hat v$, and the solutions
   $\alpha \in \mathbb{R}^d$ of the normal equations
   $\Phi^\top (\Phi \alpha - r - \gamma \hat P \Phi \alpha) = 0$ are exactly the $\alpha$ with
   $\Phi \alpha = \hat v$.

Source: derived here. Background: A. Lazaric, M. Ghavamzadeh and R. Munos, *Finite-Sample
Analysis of LSTD*, Proceedings of the 27th International Conference on Machine Learning (ICML),
2010 (not read; unverified); A. Lazaric, M. Ghavamzadeh and R. Munos, *Finite-Sample Analysis of
Least-Squares Policy Iteration*, Journal of Machine Learning Research 13, 2012 (not read;
unverified). -/
theorem pathwiseLSTD_fixedPoint {n d : ℕ} (F : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))))
    (r : EuclideanSpace ℝ (Fin (n + 1))) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (∀ v w, ‖F.starProjection (r + γ • pathShift n v) -
        F.starProjection (r + γ • pathShift n w)‖ ≤ γ * ‖v - w‖) ∧
      ∃ u, u ∈ F ∧ F.starProjection (r + γ • pathShift n u) = u ∧
        (∀ v, F.starProjection (r + γ • pathShift n v) = v → v = u) ∧
        (∀ v₀, Tendsto (fun k => (fun v => F.starProjection (r + γ • pathShift n v))^[k] v₀)
          atTop (𝓝 u)) ∧
        ∀ Φ : Matrix (Fin (n + 1)) (Fin d) ℝ, LinearMap.range (Matrix.toEuclideanLin Φ) = F →
          (∃ α, Matrix.toEuclideanLin Φ α = u) ∧
          ∀ α, Matrix.toEuclideanLin Φ.transpose (Matrix.toEuclideanLin Φ α - r -
              γ • pathShift n (Matrix.toEuclideanLin Φ α)) = 0 ↔
            Matrix.toEuclideanLin Φ α = u := by
  set T : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun v => F.starProjection (r + γ • pathShift n v) with hT
  -- Item 1: the projection and the shift do not increase distances.
  have hcontr : ∀ v w, ‖T v - T w‖ ≤ γ * ‖v - w‖ := by
    intro v w
    have hdiff : (r + γ • pathShift n v) - (r + γ • pathShift n w) =
        γ • pathShift n (v - w) := by
      rw [map_sub, smul_sub]
      abel
    calc ‖T v - T w‖ = ‖F.starProjection ((r + γ • pathShift n v) - (r + γ • pathShift n w))‖ := by
          rw [map_sub]
      _ ≤ ‖(r + γ • pathShift n v) - (r + γ • pathShift n w)‖ := F.norm_starProjection_apply_le _
      _ = γ * ‖pathShift n (v - w)‖ := by rw [hdiff, norm_smul, Real.norm_of_nonneg hγ0]
      _ ≤ γ * ‖v - w‖ := mul_le_mul_of_nonneg_left (norm_pathShift_le n _) hγ0
  -- Item 2: Banach's fixed point theorem.
  have hK : ContractingWith ⟨γ, hγ0⟩ T :=
    ⟨hγ1, LipschitzWith.of_dist_le_mul fun v w => by
      rw [dist_eq_norm, dist_eq_norm]
      exact hcontr v w⟩
  set u := ContractingWith.fixedPoint T hK with hu
  have hfix : T u = u := ContractingWith.fixedPoint_isFixedPt (f := T) hK
  have hmem : u ∈ F := by
    rw [← hfix]
    exact F.starProjection_apply_mem _
  refine ⟨hcontr, u, hmem, hfix, fun v hv => ContractingWith.fixedPoint_unique hK hv,
    fun v₀ => ContractingWith.tendsto_iterate_fixedPoint hK v₀, fun Φ hΦ => ?_⟩
  -- Item 3: the normal equations say that the residual is orthogonal to the columns of `Φ`.
  have hadj : Matrix.toEuclideanLin Φ.transpose = LinearMap.adjoint (Matrix.toEuclideanLin Φ) := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  refine ⟨by rw [← hΦ] at hmem; exact hmem, fun α => ⟨fun hnormal => ?_, fun hα => ?_⟩⟩
  · -- A solution of the normal equations gives a fixed point of `T`.
    set x := Matrix.toEuclideanLin Φ α with hx
    have horth : ∀ z ∈ F, inner ℝ (r + γ • pathShift n x - x) z = 0 := by
      intro z hz
      rw [← hΦ] at hz
      obtain ⟨β, rfl⟩ := hz
      have h := congrArg (fun w => inner ℝ w β) hnormal
      simp only [hadj, LinearMap.adjoint_inner_left, inner_zero_left] at h
      have heq : r + γ • pathShift n x - x = -(x - r - γ • pathShift n x) := by abel
      rw [heq, inner_neg_left, h, neg_zero]
    have hxF : x ∈ F := by
      rw [← hΦ]
      exact LinearMap.mem_range_self _ _
    exact ContractingWith.fixedPoint_unique hK
      (Submodule.eq_starProjection_of_mem_of_inner_eq_zero hxF horth)
  · rw [hα]
    set y := r + γ • pathShift n u with hy
    have hres : u - r - γ • pathShift n u = -(y - F.starProjection y) := by
      have : F.starProjection y = u := hfix
      rw [this, hy]
      abel
    rw [hres, map_neg, neg_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
    rw [hadj, LinearMap.adjoint_inner_left]
    refine F.starProjection_inner_eq_zero y _ ?_
    rw [← hΦ]
    exact LinearMap.mem_range_self _ _

end Cslib.Algorithms.Lean.PathwiseLSTD
