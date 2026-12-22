/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Critical radius of insulation on a cylinder

For a cylinder hotter than its surroundings, insulated by a sleeve of outer radius `b` with an
outer convective film, the steady heat rate is
`Q(b) = (T_i - T_∞) / (log (b / a) / (2π k L) + 1 / (2π b L h))`. `criticalInsulationRadius`
shows that `Q` increases up to the critical radius `b_c = k / h` and decreases after it, so that
`max a b_c` is the unique outer radius of maximal heat loss.
-/

@[expose] public section

namespace PhyslibExt.HeatTransfer.CriticalInsulationRadius

open Real

/-- The total resistance increases on `[b_c, ∞)` and decreases on `(0, b_c]`. -/
private theorem resistance_lt {a L k h b₁ b₂ : ℝ} (ha : 0 < a) (hL : 0 < L) (hk : 0 < k)
    (hh : 0 < h) (hb₁ : 0 < b₁) (h12 : b₁ < b₂) :
    (b₂ ≤ k / h → log (b₂ / a) / (2 * π * k * L) + 1 / (2 * π * b₂ * L * h) <
      log (b₁ / a) / (2 * π * k * L) + 1 / (2 * π * b₁ * L * h)) ∧
    (k / h ≤ b₁ → log (b₁ / a) / (2 * π * k * L) + 1 / (2 * π * b₁ * L * h) <
      log (b₂ / a) / (2 * π * k * L) + 1 / (2 * π * b₂ * L * h)) := by
  have hb₂ : 0 < b₂ := by linarith
  have hlog : log (b₂ / a) - log (b₁ / a) = log (b₂ / b₁) := by
    rw [← log_div (by positivity) (by positivity)]
    congr 1
    field_simp
  have hr : b₂ / b₁ ≠ 1 := by
    intro h
    rw [div_eq_one_iff_eq hb₁.ne'] at h
    linarith
  have hpi := pi_pos
  -- `1 - b₁ / b₂ < log (b₂ / b₁) < b₂ / b₁ - 1`.
  have hup : log (b₂ / b₁) < b₂ / b₁ - 1 := log_lt_sub_one_of_pos (by positivity) hr
  have hlow : 1 - b₁ / b₂ < log (b₂ / b₁) := by
    have h := log_lt_sub_one_of_pos (by positivity : 0 < b₁ / b₂) (by
      intro h
      rw [div_eq_one_iff_eq hb₂.ne'] at h
      linarith)
    have : log (b₁ / b₂) = -log (b₂ / b₁) := by
      rw [← log_inv, inv_div]
    linarith
  constructor
  · intro hb
    -- `log (b₂ / b₁) < (b₂ - b₁) / b₁ ≤ (k / h) (b₂ - b₁) / (b₁ b₂)`.
    have key : log (b₂ / b₁) < k / h * (1 / b₁ - 1 / b₂) := by
      have h1 : b₂ / b₁ - 1 ≤ k / h * (1 / b₁ - 1 / b₂) := by
        have : b₂ / b₁ - 1 = (b₂ - b₁) / b₁ := by field_simp
        rw [this]
        have : k / h * (1 / b₁ - 1 / b₂) = k / h / b₂ * ((b₂ - b₁) / b₁) := by
          field_simp
        rw [this]
        have hq : 1 ≤ k / h / b₂ := by rw [le_div_iff₀ hb₂]; linarith
        have hpos : 0 ≤ (b₂ - b₁) / b₁ := div_nonneg (by linarith) hb₁.le
        nlinarith
      linarith
    have e : log (b₂ / a) / (2 * π * k * L) + 1 / (2 * π * b₂ * L * h) -
        (log (b₁ / a) / (2 * π * k * L) + 1 / (2 * π * b₁ * L * h)) =
        (log (b₂ / b₁) - k / h * (1 / b₁ - 1 / b₂)) / (2 * π * k * L) := by
      rw [← hlog]
      field_simp
      ring
    have : (log (b₂ / b₁) - k / h * (1 / b₁ - 1 / b₂)) / (2 * π * k * L) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (by positivity)
    linarith
  · intro hb
    -- `log (b₂ / b₁) > (b₂ - b₁) / b₂ ≥ (k / h) (b₂ - b₁) / (b₁ b₂)`.
    have key : k / h * (1 / b₁ - 1 / b₂) < log (b₂ / b₁) := by
      have h1 : k / h * (1 / b₁ - 1 / b₂) ≤ 1 - b₁ / b₂ := by
        have : 1 - b₁ / b₂ = (b₂ - b₁) / b₂ := by field_simp
        rw [this]
        have : k / h * (1 / b₁ - 1 / b₂) = k / h / b₁ * ((b₂ - b₁) / b₂) := by
          field_simp
        rw [this]
        have hq : k / h / b₁ ≤ 1 := by rw [div_le_iff₀ hb₁]; linarith
        have hpos : 0 ≤ (b₂ - b₁) / b₂ := div_nonneg (by linarith) hb₂.le
        nlinarith
      linarith
    have e : log (b₂ / a) / (2 * π * k * L) + 1 / (2 * π * b₂ * L * h) -
        (log (b₁ / a) / (2 * π * k * L) + 1 / (2 * π * b₁ * L * h)) =
        (log (b₂ / b₁) - k / h * (1 / b₁ - 1 / b₂)) / (2 * π * k * L) := by
      rw [← hlog]
      field_simp
      ring
    have : 0 < (log (b₂ / b₁) - k / h * (1 / b₁ - 1 / b₂)) / (2 * π * k * L) :=
      div_pos (by linarith) (by positivity)
    linarith

/-- **Critical radius of insulation on a cylinder.** Let $a, L, k, h > 0$ be the inner radius,
the length, the conductivity of the sleeve and the outer heat transfer coefficient, and let
$T_i > T_\infty$ be the inner-surface and fluid temperatures. For an outer radius $b \ge a$, let
the steady outward heat rate be $Q(b) = (T_i - T_\infty)/R(b)$, with total resistance
$R(b) = \log(b/a)/(2\pi k L) + 1/(2\pi b L h)$, and let $b_c = k/h$. Then:

1. if $a < b_c$, $Q$ is strictly increasing on $[a, b_c]$ and strictly decreasing on
   $[b_c, \infty)$;
2. if $a \ge b_c$, $Q$ is strictly decreasing on $[a, \infty)$;
3. $\max(a, b_c)$ is the unique outer radius $b \ge a$ at which $Q$ is maximal.

Source: J. H. Lienhard V and J. H. Lienhard IV, *A Heat Transfer Textbook*, 6th ed., version 6.00,
https://ahtt.mit.edu/wp-content/uploads/2024/04/AHTTv600.pdf, Section 2.3, Example 2.6,
Eq. (2.27) and Figure 2.14, pp. 69–71. -/
theorem criticalInsulationRadius {a L k h Ti Tinf : ℝ} (ha : 0 < a) (hL : 0 < L) (hk : 0 < k)
    (hh : 0 < h) (hT : Tinf < Ti) :
    let R : ℝ → ℝ := fun b => log (b / a) / (2 * π * k * L) + 1 / (2 * π * b * L * h)
    let Q : ℝ → ℝ := fun b => (Ti - Tinf) / R b
    (a < k / h → StrictMonoOn Q (Set.Icc a (k / h)) ∧ StrictAntiOn Q (Set.Ici (k / h))) ∧
    (k / h ≤ a → StrictAntiOn Q (Set.Ici a)) ∧
    (IsGreatest (Q '' Set.Ici a) (Q (max a (k / h))) ∧
      ∀ b, a ≤ b → Q b = Q (max a (k / h)) → b = max a (k / h)) := by
  intro R Q
  have hpi := pi_pos
  have hRpos (b : ℝ) (hb : a ≤ b) : 0 < R b := by
    have hb0 : 0 < b := by linarith
    have : 0 ≤ log (b / a) := log_nonneg (by rw [le_div_iff₀ ha]; linarith)
    simp only [R]
    positivity
  have hc : 0 < Ti - Tinf := by linarith
  -- `Q` moves opposite to `R`.
  have hQlt (b₁ b₂ : ℝ) (h1 : a ≤ b₁) (h2 : a ≤ b₂) (h : R b₂ < R b₁) : Q b₁ < Q b₂ := by
    simp only [Q]
    exact div_lt_div_of_pos_left hc (hRpos b₂ h2) h
  have hmono : a < k / h → StrictMonoOn Q (Set.Icc a (k / h)) := fun _ x hx y hy hxy =>
    hQlt x y hx.1 hy.1 ((resistance_lt ha hL hk hh (by linarith [hx.1]) hxy).1 hy.2)
  have hanti (c : ℝ) (hc1 : a ≤ c) (hc2 : k / h ≤ c) : StrictAntiOn Q (Set.Ici c) :=
    fun x hx y hy hxy => hQlt y x (le_trans hc1 hy) (le_trans hc1 hx)
      ((resistance_lt ha hL hk hh (by linarith [show c ≤ x from hx]) hxy).2
        (le_trans hc2 hx))
  -- `max a b_c` is the unique maximizer on `[a, ∞)`.
  have hmax_lt (b : ℝ) (hb : a ≤ b) (hne : b ≠ max a (k / h)) : Q b < Q (max a (k / h)) := by
    rcases le_or_gt (k / h) a with hca | hac
    · rw [max_eq_left hca] at hne ⊢
      exact hanti a le_rfl hca le_rfl hb (lt_of_le_of_ne hb (Ne.symm hne))
    · rw [max_eq_right hac.le] at hne ⊢
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hmono hac ⟨hb, hlt.le⟩ ⟨hac.le, le_rfl⟩ hlt
      · exact hanti (k / h) hac.le le_rfl le_rfl hgt.le hgt
  refine ⟨fun hac => ⟨hmono hac, hanti (k / h) hac.le le_rfl⟩, fun hca => hanti a le_rfl hca,
    ⟨⟨⟨max a (k / h), le_max_left _ _, rfl⟩, ?_⟩, fun b hb hQ => ?_⟩⟩
  · rintro _ ⟨b, hb, rfl⟩
    by_cases hne : b = max a (k / h)
    · rw [hne]
    · exact (hmax_lt b hb hne).le
  · by_contra hne
    exact absurd hQ (hmax_lt b hb hne).ne

end PhyslibExt.HeatTransfer.CriticalInsulationRadius
