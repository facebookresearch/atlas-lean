/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.Module.LinearPMap
import Mathlib.Tactic.Module

/-!
# Strong convergence of the scaled resolvent and Yosida approximations

Let `A` be a closed, densely defined operator on a real Banach space `X` such that, for every
`λ > 0`, `λ I - A` is a bijection from the domain of `A` onto `X` whose inverse `R_λ` has norm at
most `1 / λ`. The scaled resolvents `J_λ = λ R_λ` and the Yosida approximations
`A_λ = λ A R_λ = λ (J_λ - I)` are bounded, `‖J_λ‖ ≤ 1`, the `A_λ` commute, and, as `λ → ∞`,
`J_λ x → x` for every `x` and `A_λ x → A x` for every `x` in the domain.

## Main results

* `MathlibExt.Analysis.FunctionalAnalysis.YosidaApproximation.yosida_approximation`: the
  statements above.

## Implementation notes

The operator is a `LinearPMap`. The resolvent is a family of functions `R λ : X → X` that map
into the domain and invert `λ I - A` on both sides there, which says that `λ I - A` is a bijection
with inverse `R λ`; the norm bound is stated pointwise, so that the boundedness of `J_λ` and `A_λ`
is a conclusion. The commutation comes from the resolvent identity
`R_λ - R_μ = (μ - λ) R_λ R_μ`, and the convergence on all of `X` from the estimate on the dense
domain.
-/

@[expose] public section

namespace MathlibExt.Analysis.FunctionalAnalysis.YosidaApproximation

open Filter Topology

/-- **Strong convergence of the scaled resolvent and Yosida approximations.** Let $X$ be a real
Banach space and let $A : D(A) \to X$ be a closed, densely defined linear operator. Suppose that for
every $\lambda > 0$, $\lambda I - A : D(A) \to X$ is bijective and
$R_\lambda = (\lambda I - A)^{-1}$ satisfies $\|R_\lambda\| \le 1 / \lambda$. Set
$J_\lambda = \lambda R_\lambda$ and $A_\lambda = \lambda A R_\lambda = \lambda (J_\lambda - I)$.
Then $J_\lambda$ and $A_\lambda$ are bounded operators on $X$, $\|J_\lambda\| \le 1$, and the
approximations $A_\lambda$ commute with each other. For $x \in D(A)$,
$$\|J_\lambda x - x\| \le \frac{\|A x\|}{\lambda}, \qquad A_\lambda x = J_\lambda A x.$$
Consequently, $J_\lambda x \to x$ for every $x \in X$, and $A_\lambda x \to A x$ for every
$x \in D(A)$, in norm as $\lambda \to \infty$. The source states the result for a closed operator
$A$ on a Banach space $X$; the extension without assuming $A$ closed is derived here (completeness
of $X$ is kept in the typeclass context).

Here the resolvent is a family $R_\lambda$ of maps $X \to X$ into $D(A)$ that invert
$\lambda I - A$ on both sides, and $\|R_\lambda\| \le 1 / \lambda$ is the bound
$\|R_\lambda x\| \le \|x\| / \lambda$ for every $x$.

Source: [A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential
Equations* (Chapter 1, §1.3, Lemmas 3.2 and 3.3 and
equation (3.9)) (not read; unverified)][pazy1983semigroups]. -/
theorem yosida_approximation {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [_hX : CompleteSpace X] (A : X →ₗ.[ℝ] X) (hdense : Dense (A.domain : Set X))
    (R : ℝ → X → X) (hR_mem : ∀ r > 0, ∀ x, R r x ∈ A.domain)
    (hR_right : ∀ (r : ℝ) (hr : 0 < r) (x : X), r • R r x - A ⟨R r x, hR_mem r hr x⟩ = x)
    (hR_left : ∀ r > 0, ∀ y : A.domain, R r (r • (y : X) - A y) = y)
    (hR_norm : ∀ r > 0, ∀ x, ‖R r x‖ ≤ 1 / r * ‖x‖) :
    let J : ℝ → X → X := fun r x => r • R r x
    let AY : ℝ → X → X := fun r x => r • (J r x - x)
    (∀ r > 0, (∃ T : X →L[ℝ] X, ⇑T = J r ∧ ‖T‖ ≤ 1) ∧ ∃ T : X →L[ℝ] X, ⇑T = AY r) ∧
      (∀ (r : ℝ) (hr : 0 < r) (x : X), AY r x = r • A ⟨R r x, hR_mem r hr x⟩) ∧
      (∀ r > 0, ∀ s > 0, ∀ x, AY r (AY s x) = AY s (AY r x)) ∧
      (∀ r > 0, ∀ y : A.domain, ‖J r y - y‖ ≤ ‖A y‖ / r ∧ AY r y = J r (A y)) ∧
      (∀ x, Tendsto (fun r => J r x) atTop (𝓝 x)) ∧
      ∀ y : A.domain, Tendsto (fun r => AY r y) atTop (𝓝 (A y)) := by
  intro J AY
  -- `A (R r x) = r • R r x - x`
  have hAR : ∀ (r : ℝ) (hr : 0 < r) (x : X), A ⟨R r x, hR_mem r hr x⟩ = r • R r x - x := by
    intro r hr x
    have h := hR_right r hr x
    rw [sub_eq_iff_eq_add] at h
    rw [h, add_sub_cancel_left]
  -- each `R r` is linear
  have hRadd : ∀ r (hr : 0 < r) (x y : X), R r (x + y) = R r x + R r y := by
    intro r hr x y
    have h := hR_left r hr (⟨R r x, hR_mem r hr x⟩ + ⟨R r y, hR_mem r hr y⟩)
    rw [A.map_add, Submodule.coe_add, Submodule.coe_mk, Submodule.coe_mk, smul_add,
      add_sub_add_comm, hR_right r hr x, hR_right r hr y] at h
    exact h
  have hRsmul : ∀ r (hr : 0 < r) (c : ℝ) (x : X), R r (c • x) = c • R r x := by
    intro r hr c x
    have h := hR_left r hr (c • ⟨R r x, hR_mem r hr x⟩)
    rw [A.map_smul, Submodule.coe_smul, Submodule.coe_mk, smul_comm r c, ← smul_sub,
      hR_right r hr x] at h
    exact h
  let Rl : ∀ r : ℝ, 0 < r → X →ₗ[ℝ] X := fun r hr =>
    { toFun := R r, map_add' := hRadd r hr, map_smul' := hRsmul r hr }
  have hRl : ∀ r (hr : 0 < r) (x : X), Rl r hr x = R r x := fun _ _ _ => rfl
  have hRsub : ∀ r (hr : 0 < r) (x y : X), R r (x - y) = R r x - R r y := fun r hr x y => by
    simpa only [hRl] using (Rl r hr).map_sub x y
  -- `‖J r x‖ ≤ ‖x‖`
  have hJbound : ∀ r > 0, ∀ x, ‖J r x‖ ≤ ‖x‖ := by
    intro r hr x
    change ‖r • R r x‖ ≤ ‖x‖
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    calc r * ‖R r x‖ ≤ r * (1 / r * ‖x‖) := mul_le_mul_of_nonneg_left (hR_norm r hr x) hr.le
      _ = ‖x‖ := by field_simp
  -- the resolvents commute
  have hres : ∀ r (hr : 0 < r) s (hs : 0 < s) (x : X),
      R r x - R s x = (s - r) • R r (R s x) := by
    intro r hr s hs x
    have h := hR_left r hr (⟨R r x, hR_mem r hr x⟩ - ⟨R s x, hR_mem s hs x⟩)
    rw [A.map_sub, Submodule.coe_sub, Submodule.coe_mk, Submodule.coe_mk, hAR r hr x,
      hAR s hs x] at h
    have e : r • (R r x - R s x) - (r • R r x - x - (s • R s x - x)) = (s - r) • R s x := by
      module
    rw [e, hRsmul r hr] at h
    exact h.symm
  have hcomm : ∀ r (hr : 0 < r) s (hs : 0 < s) (x : X), R r (R s x) = R s (R r x) := by
    intro r hr s hs x
    by_cases hrs : r = s
    · subst hrs
      rfl
    have h1 := hres r hr s hs x
    have h2 := hres s hs r hr x
    have h4 : (s - r) • (R r (R s x) - R s (R r x)) = 0 := by
      rw [smul_sub, ← h1]
      have : (s - r) • R s (R r x) = R r x - R s x := by
        rw [show s - r = -(r - s) by ring, neg_smul, ← h2, neg_sub]
      rw [this, sub_self]
    rcases smul_eq_zero.1 h4 with h5 | h5
    · exact absurd (sub_eq_zero.1 h5).symm hrs
    · exact sub_eq_zero.1 h5
  -- the estimate on the domain
  have hdom : ∀ r > 0, ∀ y : A.domain, ‖J r y - y‖ ≤ ‖A y‖ / r ∧ AY r y = J r (A y) := by
    intro r hr y
    have hRA : r • R r y - (y : X) = R r (A y) := by
      have h := hR_left r hr y
      rw [hRsub r hr, hRsmul r hr, sub_eq_iff_eq_add] at h
      rw [h, add_sub_cancel_left]
    refine ⟨?_, ?_⟩
    · change ‖r • R r y - (y : X)‖ ≤ ‖A y‖ / r
      rw [hRA]
      calc ‖R r (A y)‖ ≤ 1 / r * ‖A y‖ := hR_norm r hr _
        _ = ‖A y‖ / r := by ring
    · change r • (r • R r y - (y : X)) = r • R r (A y)
      rw [hRA]
  -- `J r x → x` for every `x`
  have hJlim : ∀ x, Tendsto (fun r => J r x) atTop (𝓝 x) := by
    intro x
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨y', hy'mem, hy'⟩ := Metric.mem_closure_iff.1 (hdense x) (ε / 3) (by positivity)
    let y : A.domain := ⟨y', hy'mem⟩
    refine ⟨max 1 (3 * ‖A y‖ / ε + 1), fun r hr => ?_⟩
    have hr0 : 0 < r := lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) hr)
    have hbig : 3 * ‖A y‖ / ε < r :=
      lt_of_lt_of_le (lt_add_one _) (le_trans (le_max_right _ _) hr)
    have hsplit : J r x - x = J r (x - y') + (J r y' - y') + (y' - x) := by
      change r • R r x - x = r • R r (x - y') + (r • R r y' - y') + (y' - x)
      rw [hRsub r hr0]
      module
    have h1 : ‖J r (x - y')‖ ≤ ‖x - y'‖ := hJbound r hr0 _
    have h2 : ‖J r y' - y'‖ ≤ ‖A y‖ / r := (hdom r hr0 y).1
    have h3 : ‖A y‖ / r < ε / 3 := by
      rw [div_lt_iff₀ hr0]
      have := (div_lt_iff₀ hε).1 hbig
      linarith
    have hxy : ‖x - y'‖ < ε / 3 := by rwa [← dist_eq_norm]
    have hyx : ‖y' - x‖ < ε / 3 := by rwa [norm_sub_rev]
    rw [dist_eq_norm, hsplit]
    calc ‖J r (x - y') + (J r y' - y') + (y' - x)‖
        ≤ ‖J r (x - y')‖ + ‖J r y' - y'‖ + ‖y' - x‖ := norm_add₃_le
      _ < ε := by linarith
  refine ⟨fun r hr => ?_, fun r hr x => ?_, fun r hr s hs x => ?_, hdom, hJlim, fun y => ?_⟩
  · -- boundedness
    let T : X →L[ℝ] X := (r • Rl r hr).mkContinuous 1 fun x => by
      simpa only [LinearMap.smul_apply, hRl, one_mul] using hJbound r hr x
    have hT : ⇑T = J r := rfl
    refine ⟨⟨T, hT, LinearMap.mkContinuous_norm_le _ zero_le_one _⟩,
      r • (T - ContinuousLinearMap.id ℝ X), ?_⟩
    funext x
    rfl
  · -- `A_λ = λ A R_λ`
    change r • (r • R r x - x) = r • A ⟨R r x, hR_mem r hr x⟩
    rw [hAR r hr x]
  · -- commutation
    change r • (r • R r (s • (s • R s x - x)) - s • (s • R s x - x)) =
      s • (s • R s (r • (r • R r x - x)) - r • (r • R r x - x))
    rw [hRsmul r hr, hRsub r hr, hRsmul r hr, hRsmul s hs, hRsub s hs, hRsmul s hs,
      hcomm r hr s hs x]
    module
  · -- `A_λ y → A y` on the domain
    refine (hJlim (A y)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    exact ((hdom r hr y).2).symm

end MathlibExt.Analysis.FunctionalAnalysis.YosidaApproximation
