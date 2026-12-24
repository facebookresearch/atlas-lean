/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.TwoPatchPredationDispersal
import MathlibExt.Analysis.ODE.BarrierDissipation
import MathlibExt.Analysis.ODE.LinearizedStability
import MathlibExt.LinearAlgebra.Matrix.TriangularHurwitz
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# Predator extinction in the two-patch predation-driven dispersal model

For the two-patch Rosenzweig–MacArthur model with predation-driven dispersal of
`Domains.Biology.Ecology.TwoPatchPredationDispersal`:

* `Domains.Biology.Ecology.TwoPatchPredationDispersal.Params.predatorExtinction`: for
  $\rho_1, \rho_2 \ge 0$, $a_i > d_i$ and $\mu_i = d_i / (a_i - d_i) > K_i$ for $i = 1, 2$, the
  boundary equilibrium $(K_1, 0, K_2, 0)$ is Lyapunov stable and attracts every forward solution
  starting in $\mathbb{R}_+^4$ with $x_1(0), x_2(0) > 0$, and there is no equilibrium with all
  four densities positive.
-/

public section

open Filter Set Topology

namespace Domains.Biology.Ecology.TwoPatchPredationDispersal

open MathlibExt.Analysis.ODE

namespace Params

variable {P : Params} {ρ₁ ρ₂ : ℝ} {z : ℝ → Fin 4 → ℝ}

/-! ### Predator extinction -/

-- The predator's per-capita growth `a x / (1 + x) - d` is at most
-- `-(a - d) (μ - K) / (2 (1 + μ))` for `0 ≤ x ≤ (K + μ) / 2`, where `μ = d / (a - d) > K`.
private theorem response_sub_le {a d K x : ℝ} (hda : d < a) (hK0 : 0 < K) (hK : K < d / (a - d))
    (hx : 0 ≤ x) (hxK : x ≤ (K + d / (a - d)) / 2) :
    a * x / (1 + x) - d ≤ -((a - d) * (d / (a - d) - K) / (2 * (1 + d / (a - d)))) := by
  have had : 0 < a - d := sub_pos.2 hda
  set μ := d / (a - d) with hμ
  have hμd : (a - d) * μ = d := by rw [hμ]; field_simp
  have hμ0 : 0 < μ := hK0.trans hK
  have heq : a * x / (1 + x) - d = (a - d) * (x - μ) / (1 + x) := by
    rw [eq_div_iff (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
    linear_combination hμd
  rw [heq]
  calc (a - d) * (x - μ) / (1 + x) ≤ (a - d) * (x - μ) / (1 + μ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_nonneg had.le (sq_nonneg (x - μ))]
    _ ≤ (a - d) * (-(μ - K) / 2) / (1 + μ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) had.le)
          (by positivity)
    _ = -((a - d) * (μ - K) / (2 * (1 + μ))) := by
        field_simp

-- A nonnegative function `u` with `u' ≤ -c u` (`c > 0`) after a time `T` tends to `0`.
private theorem tendsto_zero_of_deriv_le {u u' : ℝ → ℝ} {T c : ℝ} (hc : 0 < c)
    (hu : ∀ t, T < t → HasDerivAt u (u' t) t) (hle : ∀ t, T < t → u' t ≤ -(c * u t))
    (hnn : ∀ t, T < t → 0 ≤ u t) : Tendsto u atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((BarrierDissipation.eventually_le_of_deriv_le (t₀ := T)
    (L := η / 2) (c := c * (η / 2)) (by positivity) hu fun t ht hL =>
      (hle t ht).trans (neg_le_neg (mul_le_mul_of_nonneg_left hL hc.le))).and
    (eventually_gt_atTop T))
  refine ⟨N, fun t ht => ?_⟩
  obtain ⟨h1, h2⟩ := hN t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn t h2)]
  linarith

-- A positive prey density with `x' = x (r (1 - x / K) - a y / (1 + x))`, where `y → 0`, is
-- eventually at least `K - ε`, for every `0 < ε < K`: while `x ≤ K - ε` and `y` is small,
-- `-log x` decreases at rate at least `r ε / (2 K)`.
private theorem eventually_ge_of_logistic {x y : ℝ → ℝ} {r K a ε : ℝ} (hr : 0 < r) (hK : 0 < K)
    (ha : 0 < a) (hε : 0 < ε) (hεK : ε < K)
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (x t * (r * (1 - x t / K) - a * y t / (1 + x t))) t)
    (hpos : ∀ t, 0 ≤ t → 0 < x t) (hy : Tendsto y atTop (𝓝 0)) :
    ∀ᶠ t in atTop, K - ε ≤ x t := by
  have hη0 : 0 < r * ε / (2 * K * a) := by positivity
  obtain ⟨T, hT⟩ := eventually_atTop.1
    ((hy.eventually (gt_mem_nhds hη0)).and (eventually_ge_atTop 0))
  have hKε : 0 < K - ε := by linarith
  have hev := BarrierDissipation.eventually_le_of_deriv_le (t₀ := T)
    (f := fun t => -Real.log (x t)) (L := -Real.log (K - ε)) (c := r * ε / (2 * K))
    (by positivity) (fun t ht => ((hx t (hT t ht.le).2).log (hpos t (hT t ht.le).2).ne').neg)
    (fun t ht hL => by
      obtain ⟨hyt, ht0⟩ := hT t ht.le
      have hxt := hpos t ht0
      have hle : x t ≤ K - ε := by
        rwa [neg_le_neg_iff, Real.log_le_log_iff hxt hKε] at hL
      have hq : a * y t / (1 + x t) ≤ r * ε / (2 * K) := by
        rw [div_le_iff₀ (by linarith)]
        have h1 : a * y t ≤ a * (r * ε / (2 * K * a)) := mul_le_mul_of_nonneg_left hyt.le ha.le
        have h2 : a * (r * ε / (2 * K * a)) = r * ε / (2 * K) := by field_simp
        have h3 : 0 ≤ r * ε / (2 * K) * x t := by positivity
        nlinarith
      have hl : r * ε / K ≤ r * (1 - x t / K) := by
        have h1 : r * (1 - x t / K) = r * (K - x t) / K := by field_simp
        rw [h1]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hr.le) hK.le
      have hdiv : x t * (r * (1 - x t / K) - a * y t / (1 + x t)) / x t =
          r * (1 - x t / K) - a * y t / (1 + x t) := by field_simp
      rw [hdiv]
      have h4 : r * ε / K = 2 * (r * ε / (2 * K)) := by field_simp
      linarith)
  filter_upwards [hev, eventually_ge_atTop 0] with t ht ht0
  rwa [neg_le_neg_iff, Real.log_le_log_iff hKε (hpos t ht0)] at ht

-- The boundary equilibrium `(K₁, 0, K₂, 0)` is locally exponentially stable when the predators
-- cannot grow at the carrying capacities: the Jacobian there is upper triangular with diagonal
-- `-1, a₁ K₁ / (1 + K₁) - d₁, -r, a₂ K₂ / (1 + K₂) - d₂`.
theorem isLocallyExponentiallyStable_boundary (h₁ : P.a₁ * P.K₁ / (1 + P.K₁) < P.d₁)
    (h₂ : P.a₂ * P.K₂ / (1 + P.K₂) < P.d₂) :
    IsLocallyExponentiallyStable (P.field ρ₁ ρ₂) ![P.K₁, 0, P.K₂, 0] := by
  have hK₁ := P.K₁_pos
  have hK₂ := P.K₂_pos
  have hE : P.field ρ₁ ρ₂ ![P.K₁, 0, P.K₂, 0] = 0 := by
    ext i
    fin_cases i <;> simp [field_apply_zero, field_apply_one, field_apply_two,
      field_apply_three, hK₁.ne', hK₂.ne']
  have hJ : HasFDerivAt (P.field ρ₁ ρ₂) (LinearMap.toContinuousLinearMap (Matrix.toLin'
      !![-1, -(P.a₁ * P.K₁ / (1 + P.K₁)), 0, 0; 0, P.a₁ * P.K₁ / (1 + P.K₁) - P.d₁, 0, 0;
        0, 0, -P.r, -(P.a₂ * P.K₂ / (1 + P.K₂)); 0, 0, 0, P.a₂ * P.K₂ / (1 + P.K₂) - P.d₂]))
      ![P.K₁, 0, P.K₂, 0] := by
    convert hasFDerivAt_field ρ₁ ρ₂ (P := P) (z := ![P.K₁, 0, P.K₂, 0])
      (by simp; linarith) (by simp; linarith) using 3
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring
  obtain ⟨δ, C, α, hδ, hC, hα, hdec⟩ := LinearizedStability.globalSolution_decay_of_hasFDerivAt hE
    hJ ((Matrix.IsUpperTriangular.isHurwitz_iff fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp_all).2 fun i => by
        fin_cases i <;> simp <;> linarith [P.r_pos])
  exact ⟨δ, C, α, hδ, hC, hα, fun x hx hx0 t ht => hdec x hx hx0 t ht⟩

-- With `μᵢ > Kᵢ`, the predators' per-capita growth at the carrying capacities is negative.
private theorem response_lt_of_lt {a d K : ℝ} (hda : d < a) (hK0 : 0 < K) (hK : K < d / (a - d)) :
    a * K / (1 + K) < d := by
  have had : 0 < a - d := sub_pos.2 hda
  rw [div_lt_iff₀ (by linarith)]
  rw [lt_div_iff₀ had] at hK
  linarith

-- No equilibrium has all four densities positive when the predators cannot grow at the carrying
-- capacities: there `xᵢ < Kᵢ`, so both predators' per-capita growth is negative, while the two
-- predator equations force one of them to be nonnegative.
theorem field_ne_zero_of_pos (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂)
    (h₁ : P.a₁ * P.K₁ / (1 + P.K₁) < P.d₁) (h₂ : P.a₂ * P.K₂ / (1 + P.K₂) < P.d₂)
    {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) : P.field ρ₁ ρ₂ w ≠ 0 := by
  intro hE
  have e0 := congrFun hE 0
  have e1 := congrFun hE 1
  have e2 := congrFun hE 2
  have e3 := congrFun hE 3
  rw [field_apply_zero, Pi.zero_apply] at e0
  rw [field_apply_one, Pi.zero_apply] at e1
  rw [field_apply_two, Pi.zero_apply] at e2
  rw [field_apply_three, Pi.zero_apply] at e3
  have w0 := hw 0
  have w1 := hw 1
  have w2 := hw 2
  have w3 := hw 3
  have ha₁ := P.a₁_pos
  have ha₂ := P.a₂_pos
  -- the prey densities are below the carrying capacities
  have hx₁ : w 0 < P.K₁ := by
    by_contra h
    push Not at h
    have : 0 < P.a₁ * w 0 * w 1 / (1 + w 0) := by positivity
    have : w 0 * (1 - w 0 / P.K₁) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos w0.le
      (by rw [sub_nonpos, one_le_div P.K₁_pos]; exact h)
    linarith
  have hx₂ : w 2 < P.K₂ := by
    by_contra h
    push Not at h
    have : 0 < P.a₂ * w 2 * w 3 / (1 + w 2) := by positivity
    have : P.r * w 2 * (1 - w 2 / P.K₂) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg P.r_pos.le w2.le) (by rw [sub_nonpos, one_le_div P.K₂_pos]; exact h)
    linarith
  -- so the per-capita growths are negative
  have hg₁ : P.a₁ * w 0 / (1 + w 0) < P.d₁ := by
    refine lt_of_le_of_lt ?_ h₁
    rw [div_le_div_iff₀ (by positivity) (by linarith [P.K₁_pos])]
    nlinarith
  have hg₂ : P.a₂ * w 2 / (1 + w 2) < P.d₂ := by
    refine lt_of_le_of_lt ?_ h₂
    rw [div_le_div_iff₀ (by positivity) (by linarith [P.K₂_pos])]
    nlinarith
  -- the predator equations
  have f1 : P.a₁ * w 0 / (1 + w 0) - P.d₁ +
      ρ₁ * w 3 * (P.a₁ * w 0 / (1 + w 0) - P.a₂ * w 2 / (1 + w 2)) = 0 := by
    have h : w 1 * (P.a₁ * w 0 / (1 + w 0) - P.d₁ +
        ρ₁ * w 3 * (P.a₁ * w 0 / (1 + w 0) - P.a₂ * w 2 / (1 + w 2))) = 0 := by
      rw [← e1]
      ring
    exact (mul_eq_zero.1 h).resolve_left w1.ne'
  have f3 : P.a₂ * w 2 / (1 + w 2) - P.d₂ +
      ρ₂ * w 1 * (P.a₂ * w 2 / (1 + w 2) - P.a₁ * w 0 / (1 + w 0)) = 0 := by
    have h : w 3 * (P.a₂ * w 2 / (1 + w 2) - P.d₂ +
        ρ₂ * w 1 * (P.a₂ * w 2 / (1 + w 2) - P.a₁ * w 0 / (1 + w 0))) = 0 := by
      rw [← e3]
      ring
    exact (mul_eq_zero.1 h).resolve_left w3.ne'
  rcases le_total (P.a₂ * w 2 / (1 + w 2)) (P.a₁ * w 0 / (1 + w 0)) with h | h
  · have : 0 ≤ ρ₂ * w 1 * (P.a₁ * w 0 / (1 + w 0) - P.a₂ * w 2 / (1 + w 2)) :=
      mul_nonneg (mul_nonneg hρ₂ w1.le) (sub_nonneg.2 h)
    linarith
  · have : 0 ≤ ρ₁ * w 3 * (P.a₂ * w 2 / (1 + w 2) - P.a₁ * w 0 / (1 + w 0)) :=
      mul_nonneg (mul_nonneg hρ₁ w3.le) (sub_nonneg.2 h)
    linarith

-- Every forward solution starting in `ℝ⁴₊` with positive prey densities converges to
-- `(K₁, 0, K₂, 0)` when `μᵢ > Kᵢ`: once `xᵢ < (Kᵢ + μᵢ) / 2` the predators decay (through
-- `ρ₂ y₁ + ρ₁ y₂`, in which the dispersal terms cancel, or patch by patch when a dispersal constant
-- vanishes), and then the prey densities approach their carrying capacities.
theorem tendsto_boundary (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂)
    (h₁ : P.d₁ < P.a₁ ∧ P.K₁ < P.d₁ / (P.a₁ - P.d₁))
    (h₂ : P.d₂ < P.a₂ ∧ P.K₂ < P.d₂ / (P.a₂ - P.d₂))
    (hz : IsForwardSolution (P.field ρ₁ ρ₂) z) (h0 : ∀ i, 0 ≤ z 0 i) (hx₁0 : 0 < z 0 0)
    (hx₂0 : 0 < z 0 2) : Tendsto z atTop (𝓝 ![P.K₁, 0, P.K₂, 0]) := by
  have hd : ∀ i : Fin 4, ∀ s, 0 ≤ s → HasDerivAt (fun s => z s i) (P.field ρ₁ ρ₂ (z s) i) s :=
    fun i s hs => hasDerivAt_pi.1 (hz s hs) i
  have hn : ∀ s, 0 ≤ s → ∀ i, 0 ≤ z s i := fun s hs i => nonneg_of_isForwardSolution hz h0 hs i
  have hco : ∀ i : Fin 4, ContinuousOn (fun s => z s i) (Ici 0) :=
    fun i s hs => (hd i s hs).continuousAt.continuousWithinAt
  have ha₁ := P.a₁_pos
  have ha₂ := P.a₂_pos
  -- positive prey densities
  have hx₁ : ∀ s, 0 ≤ s → 0 < z s 0 := fun s hs =>
    BarrierDissipation.pos_of_hasDerivWithinAt_eq_mul (d := fun s => z s 0)
      (g := fun s => 1 * (1 - z s 0 / P.K₁) - P.a₁ * z s 1 / (1 + z s 0))
      ((continuousOn_const.mul (continuousOn_const.sub ((hco 0).div_const _))).sub
        ((continuousOn_const.mul (hco 1)).div (continuousOn_const.add (hco 0))
          fun s hs => (by linarith [hn s hs 0] : (0 : ℝ) < 1 + z s 0).ne'))
      (fun s hs =>
        ((hd 0 s hs).congr_deriv (by simp only [field_apply_zero]; ring)).hasDerivWithinAt)
      hx₁0 hs
  have hx₂ : ∀ s, 0 ≤ s → 0 < z s 2 := fun s hs =>
    BarrierDissipation.pos_of_hasDerivWithinAt_eq_mul (d := fun s => z s 2)
      (g := fun s => P.r * (1 - z s 2 / P.K₂) - P.a₂ * z s 3 / (1 + z s 2))
      ((continuousOn_const.mul (continuousOn_const.sub ((hco 2).div_const _))).sub
        ((continuousOn_const.mul (hco 3)).div (continuousOn_const.add (hco 2))
          fun s hs => (by linarith [hn s hs 2] : (0 : ℝ) < 1 + z s 2).ne'))
      (fun s hs =>
        ((hd 2 s hs).congr_deriv (by simp only [field_apply_two]; ring)).hasDerivWithinAt)
      hx₂0 hs
  have hφ₁ : ∀ s, 0 ≤ s → P.a₁ * z s 0 / (1 + z s 0) ≤ P.a₁ := fun s hs => by
    rw [div_le_iff₀ (by linarith [hn s hs 0])]
    nlinarith [hn s hs 0]
  have hφ₂ : ∀ s, 0 ≤ s → P.a₂ * z s 2 / (1 + z s 2) ≤ P.a₂ := fun s hs => by
    rw [div_le_iff₀ (by linarith [hn s hs 2])]
    nlinarith [hn s hs 2]
  have hφ₁0 : ∀ s, 0 ≤ s → 0 ≤ P.a₁ * z s 0 / (1 + z s 0) := fun s hs => by
    have := hn s hs 0; positivity
  have hφ₂0 : ∀ s, 0 ≤ s → 0 ≤ P.a₂ * z s 2 / (1 + z s 2) := fun s hs => by
    have := hn s hs 2; positivity
  -- eventually both predators have per-capita growth at most `-c`
  set c := min ((P.a₁ - P.d₁) * (P.d₁ / (P.a₁ - P.d₁) - P.K₁) / (2 * (1 + P.d₁ / (P.a₁ - P.d₁))))
    ((P.a₂ - P.d₂) * (P.d₂ / (P.a₂ - P.d₂) - P.K₂) / (2 * (1 + P.d₂ / (P.a₂ - P.d₂)))) with hc
  have hc0 : 0 < c := by
    have hμ₁ : 0 < P.d₁ / (P.a₁ - P.d₁) := P.K₁_pos.trans h₁.2
    have hμ₂ : 0 < P.d₂ / (P.a₂ - P.d₂) := P.K₂_pos.trans h₂.2
    have e₁ : 0 < P.a₁ - P.d₁ := sub_pos.2 h₁.1
    have e₂ : 0 < P.a₂ - P.d₂ := sub_pos.2 h₂.1
    have f₁ : 0 < P.d₁ / (P.a₁ - P.d₁) - P.K₁ := sub_pos.2 h₁.2
    have f₂ : 0 < P.d₂ / (P.a₂ - P.d₂) - P.K₂ := sub_pos.2 h₂.2
    exact lt_min (by positivity) (by positivity)
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((eventually_prey₁_le hz h0
    (ε := (P.d₁ / (P.a₁ - P.d₁) - P.K₁) / 2) (by linarith [h₁.2])).and
    ((eventually_prey₂_le hz h0 (ε := (P.d₂ / (P.a₂ - P.d₂) - P.K₂) / 2)
      (by linarith [h₂.2])).and (eventually_ge_atTop 0)))
  have hT0 : 0 ≤ T := (hT T le_rfl).2.2
  have hgrowth : ∀ t, T ≤ t → P.a₁ * z t 0 / (1 + z t 0) - P.d₁ ≤ -c ∧
      P.a₂ * z t 2 / (1 + z t 2) - P.d₂ ≤ -c := fun t ht => by
    obtain ⟨ht1, ht2, ht0⟩ := hT t ht
    exact ⟨(response_sub_le h₁.1 P.K₁_pos h₁.2 (hn t ht0 0) (by linarith)).trans
        (neg_le_neg (min_le_left _ _)),
      (response_sub_le h₂.1 P.K₂_pos h₂.2 (hn t ht0 2) (by linarith)).trans
        (neg_le_neg (min_le_right _ _))⟩
  -- the predator densities tend to `0`
  have hy : Tendsto (fun t => z t 1) atTop (𝓝 0) ∧ Tendsto (fun t => z t 3) atTop (𝓝 0) := by
    have hF1 : ∀ t, 0 ≤ t → P.field ρ₁ ρ₂ (z t) 1 = z t 1 * (P.a₁ * z t 0 / (1 + z t 0) - P.d₁ +
        ρ₁ * z t 3 * (P.a₁ * z t 0 / (1 + z t 0) - P.a₂ * z t 2 / (1 + z t 2))) := fun t _ => by
      rw [field_apply_one]
      ring
    have hF3 : ∀ t, 0 ≤ t → P.field ρ₁ ρ₂ (z t) 3 = z t 3 * (P.a₂ * z t 2 / (1 + z t 2) - P.d₂ +
        ρ₂ * z t 1 * (P.a₂ * z t 2 / (1 + z t 2) - P.a₁ * z t 0 / (1 + z t 0))) := fun t _ => by
      rw [field_apply_three]
      ring
    rcases hρ₂.eq_or_lt with h₂' | h₂'
    · have hy₂ : Tendsto (fun t => z t 3) atTop (𝓝 0) :=
        tendsto_zero_of_deriv_le hc0 (fun t ht => hd 3 t (hT0.trans ht.le)) (fun t ht => by
          have ht0 := hT0.trans ht.le
          rw [hF3 t ht0, ← h₂']
          simp only [zero_mul, add_zero]
          rw [← neg_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hgrowth t ht.le).2 (hn t ht0 3))
          fun t ht => hn t (hT0.trans ht.le) 3
      obtain ⟨T', hT'⟩ := eventually_atTop.1 ((hy₂.eventually (gt_mem_nhds
        (show (0 : ℝ) < c / (2 * (ρ₁ * P.a₁ + 1)) by positivity))).and (eventually_ge_atTop T))
      have hT'T : T ≤ T' := (hT' T' le_rfl).2
      refine ⟨tendsto_zero_of_deriv_le (c := c / 2) (by positivity)
        (fun t ht => hd 1 t (hT0.trans (hT'T.trans ht.le))) (fun t ht => ?_)
        (fun t ht => hn t (hT0.trans (hT'T.trans ht.le)) 1), hy₂⟩
      have ht0 : 0 ≤ t := hT0.trans (hT'T.trans ht.le)
      obtain ⟨hy₃, -⟩ := hT' t ht.le
      have hg := (hgrowth t (hT'T.trans ht.le)).1
      have k1 : ρ₁ * z t 3 * (P.a₁ * z t 0 / (1 + z t 0) - P.a₂ * z t 2 / (1 + z t 2)) ≤
          c / 2 := by
        have h1 : ρ₁ * z t 3 * (P.a₁ * z t 0 / (1 + z t 0) - P.a₂ * z t 2 / (1 + z t 2)) ≤
            ρ₁ * P.a₁ * z t 3 := by
          have := mul_nonneg hρ₁ (hn t ht0 3)
          nlinarith [hφ₁ t ht0, hφ₂0 t ht0]
        have h2 : ρ₁ * P.a₁ * z t 3 ≤ ρ₁ * P.a₁ * (c / (2 * (ρ₁ * P.a₁ + 1))) :=
          mul_le_mul_of_nonneg_left hy₃.le (by positivity)
        have h3 : ρ₁ * P.a₁ * (c / (2 * (ρ₁ * P.a₁ + 1))) ≤ c / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [mul_nonneg hρ₁ ha₁.le]
        linarith
      rw [hF1 t ht0]
      nlinarith [hn t ht0 1]
    · rcases hρ₁.eq_or_lt with h₁' | h₁'
      · have hy₁ : Tendsto (fun t => z t 1) atTop (𝓝 0) :=
          tendsto_zero_of_deriv_le hc0 (fun t ht => hd 1 t (hT0.trans ht.le)) (fun t ht => by
            have ht0 := hT0.trans ht.le
            rw [hF1 t ht0, ← h₁']
            simp only [zero_mul, add_zero]
            rw [← neg_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (hgrowth t ht.le).1 (hn t ht0 1))
            fun t ht => hn t (hT0.trans ht.le) 1
        obtain ⟨T', hT'⟩ := eventually_atTop.1 ((hy₁.eventually (gt_mem_nhds
          (show (0 : ℝ) < c / (2 * (ρ₂ * P.a₂ + 1)) by positivity))).and (eventually_ge_atTop T))
        have hT'T : T ≤ T' := (hT' T' le_rfl).2
        refine ⟨hy₁, tendsto_zero_of_deriv_le (c := c / 2) (by positivity)
          (fun t ht => hd 3 t (hT0.trans (hT'T.trans ht.le))) (fun t ht => ?_)
          (fun t ht => hn t (hT0.trans (hT'T.trans ht.le)) 3)⟩
        have ht0 : 0 ≤ t := hT0.trans (hT'T.trans ht.le)
        obtain ⟨hy₃, -⟩ := hT' t ht.le
        have hg := (hgrowth t (hT'T.trans ht.le)).2
        have k1 : ρ₂ * z t 1 * (P.a₂ * z t 2 / (1 + z t 2) - P.a₁ * z t 0 / (1 + z t 0)) ≤
            c / 2 := by
          have h1 : ρ₂ * z t 1 * (P.a₂ * z t 2 / (1 + z t 2) - P.a₁ * z t 0 / (1 + z t 0)) ≤
              ρ₂ * P.a₂ * z t 1 := by
            have := mul_nonneg hρ₂ (hn t ht0 1)
            nlinarith [hφ₂ t ht0, hφ₁0 t ht0]
          have h2 : ρ₂ * P.a₂ * z t 1 ≤ ρ₂ * P.a₂ * (c / (2 * (ρ₂ * P.a₂ + 1))) :=
            mul_le_mul_of_nonneg_left hy₃.le (by positivity)
          have h3 : ρ₂ * P.a₂ * (c / (2 * (ρ₂ * P.a₂ + 1))) ≤ c / 2 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith [mul_nonneg hρ₂ ha₂.le]
          linarith
        rw [hF3 t ht0]
        nlinarith [hn t ht0 3]
      · have hW : Tendsto (fun t => ρ₂ * z t 1 + ρ₁ * z t 3) atTop (𝓝 0) :=
          tendsto_zero_of_deriv_le hc0
            (fun t ht => ((hd 1 t (hT0.trans ht.le)).const_mul ρ₂).add
              ((hd 3 t (hT0.trans ht.le)).const_mul ρ₁)) (fun t ht => by
            have ht0 := hT0.trans ht.le
            have hg := hgrowth t ht.le
            have hF : ρ₂ * P.field ρ₁ ρ₂ (z t) 1 + ρ₁ * P.field ρ₁ ρ₂ (z t) 3 =
                ρ₂ * z t 1 * (P.a₁ * z t 0 / (1 + z t 0) - P.d₁) +
                  ρ₁ * z t 3 * (P.a₂ * z t 2 / (1 + z t 2) - P.d₂) := by
              rw [field_apply_one, field_apply_three]
              ring
            rw [hF]
            have k1 := mul_le_mul_of_nonneg_left hg.1 (mul_nonneg hρ₂ (hn t ht0 1))
            have k2 := mul_le_mul_of_nonneg_left hg.2 (mul_nonneg hρ₁ (hn t ht0 3))
            nlinarith)
            fun t ht => add_nonneg (mul_nonneg hρ₂ (hn t (hT0.trans ht.le) 1))
              (mul_nonneg hρ₁ (hn t (hT0.trans ht.le) 3))
        have hev : ∀ᶠ t : ℝ in atTop, 0 ≤ t := eventually_ge_atTop 0
        refine ⟨squeeze_zero' (hev.mono fun t ht => hn t ht 1) (hev.mono fun t ht => ?_)
          (by simpa using hW.div_const ρ₂), squeeze_zero' (hev.mono fun t ht => hn t ht 3)
          (hev.mono fun t ht => ?_) (by simpa using hW.div_const ρ₁)⟩
        · rw [le_div_iff₀ h₂']
          nlinarith [mul_nonneg hρ₁ (hn t ht 3)]
        · rw [le_div_iff₀ h₁']
          nlinarith [mul_nonneg hρ₂ (hn t ht 1)]
  -- the prey densities tend to the carrying capacities
  have hprey : ∀ (x y : ℝ → ℝ) (r K a : ℝ), 0 < r → 0 < K → 0 < a →
      (∀ t, 0 ≤ t → HasDerivAt x (x t * (r * (1 - x t / K) - a * y t / (1 + x t))) t) →
      (∀ t, 0 ≤ t → 0 < x t) → Tendsto y atTop (𝓝 0) → (∀ ε > 0, ∀ᶠ t in atTop, x t ≤ K + ε) →
      Tendsto x atTop (𝓝 K) := fun x y r K a hr hK ha hx hpos hy hup => by
    rw [tendsto_order]
    refine ⟨fun b hb => ?_, fun b hb => (hup ((b - K) / 2) (by linarith)).mono fun t ht => by
      linarith⟩
    have hε : 0 < min ((K - b) / 2) (K / 2) := lt_min (by linarith) (by linarith)
    refine (eventually_ge_of_logistic hr hK ha hε ((min_le_right _ _).trans_lt (by linarith)) hx
      hpos hy).mono fun t ht => ?_
    linarith [min_le_left ((K - b) / 2) (K / 2)]
  have hxK₁ := hprey (fun t => z t 0) (fun t => z t 1) 1 P.K₁ P.a₁ one_pos P.K₁_pos ha₁
    (fun t ht => (hd 0 t ht).congr_deriv (by simp only [field_apply_zero]; ring)) hx₁ hy.1
    fun ε hε => eventually_prey₁_le hz h0 hε
  have hxK₂ := hprey (fun t => z t 2) (fun t => z t 3) P.r P.K₂ P.a₂ P.r_pos P.K₂_pos ha₂
    (fun t ht => (hd 2 t ht).congr_deriv (by simp only [field_apply_two]; ring)) hx₂ hy.2
    fun ε hε => eventually_prey₂_le hz h0 hε
  rw [tendsto_pi_nhds]
  intro i
  fin_cases i
  · simpa using hxK₁
  · simpa using hy.1
  · simpa using hxK₂
  · simpa using hy.2

/-- **Predator extinction in the two-patch predation-driven dispersal model.** For the parameters
of the model (prey growth rates $1$ and $r$, predation rates $a_1, a_2$, carrying capacities
$K_1, K_2$ and predator death rates $d_1, d_2$) and dispersal constants $\rho_1, \rho_2 \ge 0$,
let $a_i > d_i$ and $\mu_i = d_i / (a_i - d_i) > K_i$ for $i = 1, 2$. Then the boundary
equilibrium $(K_1, 0, K_2, 0)$ is globally asymptotically stable: it is Lyapunov stable, and every
solution $(x_1, y_1, x_2, y_2)$ of the model on $[0, \infty)$ with
$x_1(0), y_1(0), x_2(0), y_2(0) \ge 0$ and $x_1(0), x_2(0) > 0$ converges to it. Moreover no
equilibrium has all four densities positive.

The page writes the condition as $\mu_i > K_i$, which presupposes $a_i > d_i$. Global attraction
is stated for the solutions starting in $\mathbb{R}_+^4$ with positive prey densities; this
reading is introduced here.

Source: as stated on the repository page
[Stability of the two-patch Rosenzweig–MacArthur model with predation-driven dispersal](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/stochastic-evolutionary-and-interacting-population-models/part-03/predator-dispersal-driven-by-predation-strength/stability-of-the-two-patch-rosenzweig-macarthur-model-with-predation-driven-dispersal.md),
which credits [Y. Kang, S. K. Sasmal and K. Messan, *A two-patch prey-predator model with
dispersal in predators driven by the strength of predation* (Theorems 3.2 and 3.5 (global stability
of the predator-free state; no interior equilibrium))][kang2015twopatch] (not read; unverified). -/
theorem predatorExtinction (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂)
    (h₁ : P.d₁ < P.a₁ ∧ P.K₁ < P.d₁ / (P.a₁ - P.d₁))
    (h₂ : P.d₂ < P.a₂ ∧ P.K₂ < P.d₂ / (P.a₂ - P.d₂)) :
    IsLyapunovStable (P.field ρ₁ ρ₂) ![P.K₁, 0, P.K₂, 0] ∧
      (∀ z : ℝ → Fin 4 → ℝ, IsForwardSolution (P.field ρ₁ ρ₂) z → (∀ i, 0 ≤ z 0 i) →
        0 < z 0 0 → 0 < z 0 2 → Tendsto z atTop (𝓝 ![P.K₁, 0, P.K₂, 0])) ∧
      ∀ w : Fin 4 → ℝ, (∀ i, 0 < w i) → P.field ρ₁ ρ₂ w ≠ 0 := by
  have g₁ := response_lt_of_lt h₁.1 P.K₁_pos h₁.2
  have g₂ := response_lt_of_lt h₂.1 P.K₂_pos h₂.2
  exact ⟨(isLocallyExponentiallyStable_boundary g₁ g₂).isLyapunovStable,
    fun z hz h0 hx₁ hx₂ => tendsto_boundary hρ₁ hρ₂ h₁ h₂ hz h0 hx₁ hx₂,
    fun w hw => field_ne_zero_of_pos hρ₁ hρ₂ g₁ g₂ hw⟩

end Params

end Domains.Biology.Ecology.TwoPatchPredationDispersal
