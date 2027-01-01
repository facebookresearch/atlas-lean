/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.MirrorProx

/-!
# Mirror-prox for convex-concave saddle-point problems

For a function `f` on `X × Y`, convex in `x` and concave in `y`, the saddle-point problem
`min_{x ∈ X} max_{y ∈ Y} f(x, y)` is the variational inequality with the monotone operator
`F(x, y) = (∂ₓf(x, y), -∂ᵧf(x, y))`. Running mirror-prox (`MirrorProx`) on it, the averages
`(x̄_N, ȳ_N)` of the leading points satisfy `f(x̄_N, y) - f(x, ȳ_N) ≤ V_{z₀}(x, y) / (γ N)` for all
`(x, y) ∈ X × Y`, hence the saddle-point accuracy
`max_y f(x̄_N, y) - min_x f(x, ȳ_N) ≤ √2 Θ L / (α N)` of A. Nemirovski, *Prox-method with rate of
convergence O(1/t) for variational inequalities with Lipschitz continuous monotone operators and
smooth convex-concave saddle point problems*, SIAM J. Optim. 15 (2004), Theorem 3.2, (3.10).

The partial derivatives enter only through the first-order inequalities of convexity in `x` and
concavity in `y`, at the leading points and at the averages; these inequalities give Jensen's
inequality in each variable, so beyond them only the convexity of the sets `X` and `Y` is assumed.

* `mirror_prox_sum_le`: the telescoped bound `γ ∑_{t<N} F(w_t)(w_t - u) ≤ V_{z₀}(u)`.
* `mirror_prox_saddle_le`, `mirror_prox_saddle_le_sqrt_two`: the saddle-point bounds.
-/

@[expose] public section

open Finset

namespace MathlibExt.Analysis.Convex.MirrorProx

open MathlibExt.Analysis.Convex.MirrorDescent

/-- **Telescoped mirror-prox bound.** In the setting of `mirror_prox_average_le` but without
monotonicity, with `0 ≤ γ`, `γ L ≤ α` and `F` `L`-Lipschitz on `Z`, the leading points satisfy
`γ ∑_{t<N} F(w_t)(w_t - u) ≤ V_{z₀}(u)` for every `u ∈ Z` and every `N`. No sign condition on the
modulus `α` is needed: the one-step argument of `mirror_prox_step_le` only uses `0 ≤ α`, and if
`α < 0` then `γ L ≤ α` forces `L < 0`, so the Lipschitz bound makes `Z` a subsingleton and both
sides vanish.
This is the sum over the steps of Lemma 3.1, (3.7.b)–(3.7.d), in A. Nemirovski, *Prox-method with
rate of convergence O(1/t) for variational inequalities with Lipschitz continuous monotone operators
and smooth convex-concave saddle point problems*, SIAM J. Optim. 15 (2004), as in the proof of
Proposition 2.2 there; the source's setting `α > 0`, `γ > 0` is a special case. -/
theorem mirror_prox_sum_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ω : E → ℝ) (ω' : E → E →L[ℝ] ℝ) {α γ L : ℝ}
    (hγ : 0 ≤ γ) (hγL : γ * L ≤ α) {Z : Set E}
    (hsc : ∀ x ∈ Z, ∀ u ∈ Z, α / 2 * ‖u - x‖ ^ 2 ≤ bregman ω ω' x u)
    (F : E → E →L[ℝ] ℝ) (hlip : ∀ a ∈ Z, ∀ b ∈ Z, ‖F a - F b‖ ≤ L * ‖a - b‖)
    {z w : ℕ → E} (hz : ∀ t, z t ∈ Z) (hw : ∀ t, w t ∈ Z)
    (hoptw : ∀ t, ∀ u ∈ Z, 0 ≤ (γ • F (z t) - ω' (z t) + ω' (w t)) (u - w t))
    (hoptz : ∀ t, ∀ u ∈ Z, 0 ≤ (γ • F (w t) - ω' (z t) + ω' (z (t + 1))) (u - z (t + 1)))
    {u : E} (hu : u ∈ Z) (N : ℕ) :
    γ * ∑ t ∈ range N, F (w t) (w t - u) ≤ bregman ω ω' (z 0) u := by
  rcases lt_or_ge α 0 with hα | hα
  · -- `α < 0`: then `0 < γ` and `L < 0`, so `Z` is a subsingleton and both sides vanish.
    have hγpos : 0 < γ := by
      rcases hγ.eq_or_lt with h | h
      · rw [← h, zero_mul] at hγL; linarith
      · exact h
    have hL : L < 0 := by
      by_contra! h
      nlinarith [mul_nonneg hγ h]
    have hsub : ∀ a ∈ Z, ∀ b ∈ Z, a = b := by
      intro a ha b hb
      have h1 := hlip a ha b hb
      have h3 : ‖a - b‖ = 0 := by
        by_contra h
        have hpos : 0 < ‖a - b‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
        nlinarith [norm_nonneg (F a - F b)]
      exact sub_eq_zero.mp (norm_eq_zero.mp h3)
    have hwu : ∀ t, w t = u := fun t => hsub _ (hw t) _ hu
    have hz0 : z 0 = u := hsub _ (hz 0) _ hu
    simp [hwu, hz0, bregman]
  -- `0 ≤ α`: the one-step inequality, by the argument of `mirror_prox_step_le` (which only
  -- needs `0 ≤ α`).
  have key : ∀ {z₁ w₁ z₂ : E}, z₁ ∈ Z → w₁ ∈ Z → z₂ ∈ Z →
      (∀ v ∈ Z, 0 ≤ (γ • F z₁ - ω' z₁ + ω' w₁) (v - w₁)) →
      (∀ v ∈ Z, 0 ≤ (γ • F w₁ - ω' z₁ + ω' z₂) (v - z₂)) →
      γ * ‖F z₁ - F w₁‖ ≤ α * ‖z₁ - w₁‖ →
      γ * F w₁ (w₁ - u) ≤ bregman ω ω' z₁ u - bregman ω ω' z₂ u := by
    intro z₁ w₁ z₂ hz₁ hw₁ hz₂ hoptw₁ hoptz₂ hlip₁
    have h1 := bregman_three_point ω ω' z₁ z₂ u
    have h2 := bregman_three_point ω ω' z₁ w₁ z₂
    have hz' := hoptz₂ u hu
    have hw' := hoptw₁ z₂ hz₂
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul] at hz' hw'
    have hsplit : F w₁ (w₁ - u) = F w₁ (w₁ - z₂) + F w₁ (z₂ - u) := by
      rw [← map_add]; congr 1; abel
    have hneg1 : F w₁ (z₂ - u) = -F w₁ (u - z₂) := by rw [← map_neg, neg_sub]
    have hneg2 : F z₁ (w₁ - z₂) = -F z₁ (z₂ - w₁) := by rw [← map_neg, neg_sub]
    have hdiff : F w₁ (w₁ - z₂) - F z₁ (w₁ - z₂) = (F w₁ - F z₁) (w₁ - z₂) := by
      rw [sub_apply]
    have hdual : (F w₁ - F z₁) (w₁ - z₂) ≤ ‖F z₁ - F w₁‖ * ‖w₁ - z₂‖ := by
      calc (F w₁ - F z₁) (w₁ - z₂) ≤ |(F w₁ - F z₁) (w₁ - z₂)| := le_abs_self _
        _ = ‖(F w₁ - F z₁) (w₁ - z₂)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖F w₁ - F z₁‖ * ‖w₁ - z₂‖ := (F w₁ - F z₁).le_opNorm _
        _ = ‖F z₁ - F w₁‖ * ‖w₁ - z₂‖ := by rw [norm_sub_rev]
    have hsc1 := hsc z₁ hz₁ w₁ hw₁
    have hsc2 := hsc w₁ hw₁ z₂ hz₂
    have hdist : ‖z₂ - w₁‖ = ‖w₁ - z₂‖ := norm_sub_rev _ _
    have hdist2 : ‖w₁ - z₁‖ = ‖z₁ - w₁‖ := norm_sub_rev _ _
    rw [hdist] at hsc2
    rw [hdist2] at hsc1
    have hprod : γ * (‖F z₁ - F w₁‖ * ‖w₁ - z₂‖) ≤ α * ‖z₁ - w₁‖ * ‖w₁ - z₂‖ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hlip₁ (norm_nonneg _)
    have hamgm :
        α * ‖z₁ - w₁‖ * ‖w₁ - z₂‖ ≤ α / 2 * ‖z₁ - w₁‖ ^ 2 + α / 2 * ‖w₁ - z₂‖ ^ 2 := by
      nlinarith [mul_nonneg hα (sq_nonneg (‖z₁ - w₁‖ - ‖w₁ - z₂‖))]
    have hγd := mul_le_mul_of_nonneg_left hdual hγ
    rw [hsplit, hneg1, mul_add]
    have hd' : γ * F w₁ (w₁ - z₂) - γ * F z₁ (w₁ - z₂) = γ * (F w₁ - F z₁) (w₁ - z₂) := by
      rw [← hdiff]; ring
    rw [hneg2] at hd'
    simp only [sub_apply] at h1 h2
    simp only [mul_neg, sub_neg_eq_add] at hd' ⊢
    linarith [hd', h1, h2, hz', hw', hγd, hprod, hamgm, hsc1, hsc2]
  have hstep : ∀ t, γ * F (w t) (w t - u) ≤ bregman ω ω' (z t) u - bregman ω ω' (z (t + 1)) u := by
    intro t
    refine key (hz t) (hw t) (hz (t + 1)) (hoptw t) (hoptz t) ?_
    calc γ * ‖F (z t) - F (w t)‖ ≤ γ * (L * ‖z t - w t‖) :=
          mul_le_mul_of_nonneg_left (hlip _ (hz t) _ (hw t)) hγ
      _ = (γ * L) * ‖z t - w t‖ := by ring
      _ ≤ α * ‖z t - w t‖ := mul_le_mul_of_nonneg_right hγL (norm_nonneg _)
  have htel : ∀ n, γ * ∑ t ∈ range n, F (w t) (w t - u) ≤
      bregman ω ω' (z 0) u - bregman ω ω' (z n) u := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, mul_add]
      linarith [hstep n]
  have hlast : 0 ≤ bregman ω ω' (z N) u :=
    le_trans (mul_nonneg (by linarith) (sq_nonneg _)) (hsc _ (hz N) _ hu)
  linarith [htel N]

variable {Ex Ey : Type*} [NormedAddCommGroup Ex] [NormedSpace ℝ Ex] [NormedAddCommGroup Ey]
  [NormedSpace ℝ Ey]

/-- **Mirror-prox for convex-concave saddle points.** Let `X ⊆ Ex`, `Y ⊆ Ey` be convex, and let
the operator `F(x, y)(a, b) = Fₓ(x, y)(a) - F_y(x, y)(b)` on `Ex × Ey` (with the product norm) be
built from partial (super/sub)gradients of `f`: `f(x', y) ≥ f(x, y) + Fₓ(x, y)(x' - x)` and
`f(x, y') ≤ f(x, y) + F_y(x, y)(y' - y)` for `(x, y) ∈ X × Y`, `x' ∈ X`, `y' ∈ Y`. No separate
convexity–concavity of `f` is assumed: these first-order inequalities, applied at the averages,
already give Jensen's inequality in each variable. Let `F` be `L`-Lipschitz on `Z = X × Y`, let `ω`
satisfy the strong-convexity bound `V_p(q) ≥ (α/2) ‖q - p‖²` on `Z` (no sign condition on `α` is
needed), and let `0 < γ` with `γ L ≤ α`. If `z t, w t ∈ Z` satisfy the optimality conditions of the
mirror-prox steps, then for `N ≥ 1` the average `(x̄_N, ȳ_N) = N⁻¹ ∑_{t<N} w_t` satisfies
`f(x̄_N, y) - f(x, ȳ_N) ≤ V_{z₀}(x, y) / (γ N)` for every `(x, y) ∈ X × Y`.
This generalises the saddle-point part of Proposition 2.2(ii) (the bound on `ε_f`, with `ε_t = 0`)
of A. Nemirovski, *Prox-method with rate of convergence O(1/t) for variational inequalities with
Lipschitz continuous monotone operators and smooth convex-concave saddle point problems*, SIAM J.
Optim. 15 (2004), for constant steps and the iteration that always performs both prox steps; the
source's setting, `f` continuously differentiable and convex–concave on convex `X × Y` with
`F = (f'ₓ, -f'_y)` and `α > 0`, is a special case. -/
theorem mirror_prox_saddle_le (ω : Ex × Ey → ℝ) (ω' : Ex × Ey → (Ex × Ey) →L[ℝ] ℝ)
    {α γ L : ℝ} (hγ : 0 < γ) (hγL : γ * L ≤ α) {X : Set Ex} {Y : Set Ey}
    (hsc : ∀ p ∈ X ×ˢ Y, ∀ q ∈ X ×ˢ Y, α / 2 * ‖q - p‖ ^ 2 ≤ bregman ω ω' p q)
    {f : Ex × Ey → ℝ} (hX : Convex ℝ X) (hY : Convex ℝ Y)
    (F : Ex × Ey → (Ex × Ey) →L[ℝ] ℝ) (Fx : Ex × Ey → Ex →L[ℝ] ℝ) (Fy : Ex × Ey → Ey →L[ℝ] ℝ)
    (hF : ∀ p q, F p q = Fx p q.1 - Fy p q.2)
    (hgx : ∀ p ∈ X ×ˢ Y, ∀ x' ∈ X, f p + Fx p (x' - p.1) ≤ f (x', p.2))
    (hgy : ∀ p ∈ X ×ˢ Y, ∀ y' ∈ Y, f (p.1, y') ≤ f p + Fy p (y' - p.2))
    (hlip : ∀ a ∈ X ×ˢ Y, ∀ b ∈ X ×ˢ Y, ‖F a - F b‖ ≤ L * ‖a - b‖)
    {z w : ℕ → Ex × Ey} (hz : ∀ t, z t ∈ X ×ˢ Y) (hw : ∀ t, w t ∈ X ×ˢ Y)
    (hoptw : ∀ t, ∀ u ∈ X ×ˢ Y, 0 ≤ (γ • F (z t) - ω' (z t) + ω' (w t)) (u - w t))
    (hoptz : ∀ t, ∀ u ∈ X ×ˢ Y, 0 ≤ (γ • F (w t) - ω' (z t) + ω' (z (t + 1))) (u - z (t + 1)))
    {N : ℕ} (hN : 0 < N) {x : Ex} {y : Ey} (hx : x ∈ X) (hy : y ∈ Y) :
    f (((N : ℝ)⁻¹ • ∑ t ∈ range N, w t).1, y) - f (x, ((N : ℝ)⁻¹ • ∑ t ∈ range N, w t).2) ≤
      bregman ω ω' (z 0) (x, y) / (γ * N) := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hu : (x, y) ∈ X ×ˢ Y := ⟨hx, hy⟩
  have hsum := mirror_prox_sum_le ω ω' hγ.le hγL hsc F hlip hz hw hoptw hoptz hu N
  -- Each leading point: `F(w)(w - (x, y)) ≥ f(w.1, y) - f(x, w.2)`.
  have hgap : ∀ t, f ((w t).1, y) - f (x, (w t).2) ≤ F (w t) (w t - (x, y)) := by
    intro t
    have h1 := hgx (w t) (hw t) x hx
    have h2 := hgy (w t) (hw t) y hy
    rw [hF]
    have e1 : Fx (w t) (x - (w t).1) = -Fx (w t) ((w t - (x, y)).1) := by
      rw [← map_neg]; congr 1; simp
    have e2 : Fy (w t) (y - (w t).2) = -Fy (w t) ((w t - (x, y)).2) := by
      rw [← map_neg]; congr 1; simp
    linarith
  have hw0 : ∀ t ∈ range N, (0 : ℝ) ≤ (N : ℝ)⁻¹ := fun _ _ => by positivity
  have hw1 : ∑ _t ∈ range N, (N : ℝ)⁻¹ = 1 := by
    rw [sum_const, card_range, nsmul_eq_mul, mul_inv_cancel₀ hNr.ne']
  have hfst : ((N : ℝ)⁻¹ • ∑ t ∈ range N, w t).1 = ∑ t ∈ range N, (N : ℝ)⁻¹ • (w t).1 := by
    rw [Prod.smul_fst, Prod.fst_sum, smul_sum]
  have hsnd : ((N : ℝ)⁻¹ • ∑ t ∈ range N, w t).2 = ∑ t ∈ range N, (N : ℝ)⁻¹ • (w t).2 := by
    rw [Prod.smul_snd, Prod.snd_sum, smul_sum]
  -- Jensen in each variable, from the first-order inequalities at the averages.
  have hj1 : f (∑ t ∈ range N, (N : ℝ)⁻¹ • (w t).1, y) ≤
      ∑ t ∈ range N, (N : ℝ)⁻¹ * f ((w t).1, y) := by
    set xb := ∑ t ∈ range N, (N : ℝ)⁻¹ • (w t).1 with hxbdef
    have hxb : xb ∈ X := hX.sum_mem hw0 hw1 (fun t _ => (hw t).1)
    have key : ∀ t ∈ range N, (N : ℝ)⁻¹ * (f (xb, y) + Fx (xb, y) ((w t).1 - xb)) ≤
        (N : ℝ)⁻¹ * f ((w t).1, y) := fun t ht =>
      mul_le_mul_of_nonneg_left (hgx (xb, y) ⟨hxb, hy⟩ _ (hw t).1) (hw0 t ht)
    have hlin : ∑ t ∈ range N, (N : ℝ)⁻¹ * Fx (xb, y) ((w t).1 - xb) = 0 := by
      have hz0 : ∑ t ∈ range N, (N : ℝ)⁻¹ • ((w t).1 - xb) = 0 := by
        simp only [smul_sub, sum_sub_distrib, ← sum_smul, hw1, one_smul, ← hxbdef, sub_self]
      have := congrArg (Fx (xb, y)) hz0
      simpa [map_sum, map_smul, smul_eq_mul] using this
    have hs := sum_le_sum key
    simp only [mul_add, sum_add_distrib, hlin, add_zero, ← sum_mul, hw1, one_mul] at hs
    exact hs
  have hj2 : ∑ t ∈ range N, (N : ℝ)⁻¹ * f (x, (w t).2) ≤
      f (x, ∑ t ∈ range N, (N : ℝ)⁻¹ • (w t).2) := by
    set yb := ∑ t ∈ range N, (N : ℝ)⁻¹ • (w t).2 with hybdef
    have hyb : yb ∈ Y := hY.sum_mem hw0 hw1 (fun t _ => (hw t).2)
    have key : ∀ t ∈ range N, (N : ℝ)⁻¹ * f (x, (w t).2) ≤
        (N : ℝ)⁻¹ * (f (x, yb) + Fy (x, yb) ((w t).2 - yb)) := fun t ht =>
      mul_le_mul_of_nonneg_left (hgy (x, yb) ⟨hx, hyb⟩ _ (hw t).2) (hw0 t ht)
    have hlin : ∑ t ∈ range N, (N : ℝ)⁻¹ * Fy (x, yb) ((w t).2 - yb) = 0 := by
      have hz0 : ∑ t ∈ range N, (N : ℝ)⁻¹ • ((w t).2 - yb) = 0 := by
        simp only [smul_sub, sum_sub_distrib, ← sum_smul, hw1, one_smul, ← hybdef, sub_self]
      have := congrArg (Fy (x, yb)) hz0
      simpa [map_sum, map_smul, smul_eq_mul] using this
    have hs := sum_le_sum key
    simp only [mul_add, sum_add_distrib, hlin, add_zero, ← sum_mul, hw1, one_mul] at hs
    exact hs
  rw [hfst, hsnd]
  have havg : ∑ t ∈ range N, (N : ℝ)⁻¹ * f ((w t).1, y) -
      ∑ t ∈ range N, (N : ℝ)⁻¹ * f (x, (w t).2) =
      (∑ t ∈ range N, (f ((w t).1, y) - f (x, (w t).2))) / N := by
    rw [← mul_sum, ← mul_sum, ← mul_sub, ← sum_sub_distrib, inv_mul_eq_div]
  have hle : (∑ t ∈ range N, (f ((w t).1, y) - f (x, (w t).2))) / N ≤
      bregman ω ω' (z 0) (x, y) / (γ * N) := by
    rw [div_le_div_iff₀ hNr (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left (sum_le_sum fun t (_ : t ∈ range N) => hgap t) hγ.le
    have h2 := mul_le_mul_of_nonneg_right (h1.trans hsum) hNr.le
    calc (∑ t ∈ range N, (f ((w t).1, y) - f (x, (w t).2))) * (γ * N)
        = γ * (∑ t ∈ range N, (f ((w t).1, y) - f (x, (w t).2))) * N := by ring
      _ ≤ bregman ω ω' (z 0) (x, y) * N := h2
  linarith

/-- **The `O(1/N)` saddle-point accuracy of mirror-prox with the step `α / (√2 L)`.** In the setting
of `mirror_prox_saddle_le` with `α > 0`, `L > 0` and the step `γ = α / (√2 L)`, if
`V_{z₀}(x, y) ≤ Θ` at the point `(x, y) ∈ X × Y`, then `f(x̄_N, y) - f(x, ȳ_N) ≤ √2 Θ L / (α N)`.
When `V_{z₀} ≤ Θ` on all of `X × Y`, as in the source, this holds for all `x ∈ X`, `y ∈ Y`, and
taking the supremum over `y` and the infimum over `x` gives the accuracy
`ε_f(z̄_N) ≤ √2 Θ L / (α N)`.
This generalises the efficiency estimate (3.10) of Theorem 3.2 in A. Nemirovski, *Prox-method with
rate of convergence O(1/t) for variational inequalities with Lipschitz continuous monotone operators
and smooth convex-concave saddle point problems*, SIAM J. Optim. 15 (2004), with the step (3.2),
which is the special case of a uniform bound `Θ` on `X × Y`. -/
theorem mirror_prox_saddle_le_sqrt_two (ω : Ex × Ey → ℝ) (ω' : Ex × Ey → (Ex × Ey) →L[ℝ] ℝ)
    {α L Θ : ℝ} (hα : 0 < α) (hL : 0 < L) {X : Set Ex} {Y : Set Ey}
    (hsc : ∀ p ∈ X ×ˢ Y, ∀ q ∈ X ×ˢ Y, α / 2 * ‖q - p‖ ^ 2 ≤ bregman ω ω' p q)
    {f : Ex × Ey → ℝ} (hX : Convex ℝ X) (hY : Convex ℝ Y)
    (F : Ex × Ey → (Ex × Ey) →L[ℝ] ℝ) (Fx : Ex × Ey → Ex →L[ℝ] ℝ) (Fy : Ex × Ey → Ey →L[ℝ] ℝ)
    (hF : ∀ p q, F p q = Fx p q.1 - Fy p q.2)
    (hgx : ∀ p ∈ X ×ˢ Y, ∀ x' ∈ X, f p + Fx p (x' - p.1) ≤ f (x', p.2))
    (hgy : ∀ p ∈ X ×ˢ Y, ∀ y' ∈ Y, f (p.1, y') ≤ f p + Fy p (y' - p.2))
    (hlip : ∀ a ∈ X ×ˢ Y, ∀ b ∈ X ×ˢ Y, ‖F a - F b‖ ≤ L * ‖a - b‖)
    {z w : ℕ → Ex × Ey} (hz : ∀ t, z t ∈ X ×ˢ Y) (hw : ∀ t, w t ∈ X ×ˢ Y)
    (hoptw : ∀ t, ∀ u ∈ X ×ˢ Y,
      0 ≤ ((α / (√2 * L)) • F (z t) - ω' (z t) + ω' (w t)) (u - w t))
    (hoptz : ∀ t, ∀ u ∈ X ×ˢ Y,
      0 ≤ ((α / (√2 * L)) • F (w t) - ω' (z t) + ω' (z (t + 1))) (u - z (t + 1)))
    {N : ℕ} {x : Ex} {y : Ey} (hΘ : bregman ω ω' (z 0) (x, y) ≤ Θ) (hN : 0 < N)
    (hx : x ∈ X) (hy : y ∈ Y) :
    f (((N : ℝ)⁻¹ • ∑ t ∈ range N, w t).1, y) - f (x, ((N : ℝ)⁻¹ • ∑ t ∈ range N, w t).2) ≤
      √2 * Θ * L / (α * N) := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hs2 : (1 : ℝ) ≤ √2 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hγ : 0 < α / (√2 * L) := by positivity
  have hγL : α / (√2 * L) * L ≤ α := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hs2 (mul_pos hα hL).le]
  refine (mirror_prox_saddle_le ω ω' hγ hγL hsc hX hY F Fx Fy hF hgx hgy hlip hz hw
    hoptw hoptz hN hx hy).trans ?_
  have hval : Θ / (α / (√2 * L) * N) = √2 * Θ * L / (α * N) := by field_simp
  rw [← hval]
  exact div_le_div_of_nonneg_right hΘ (by positivity)

end MathlibExt.Analysis.Convex.MirrorProx
