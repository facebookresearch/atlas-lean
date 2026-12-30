/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.SaturatedTreatmentSI
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Order.IntermediateValue

/-!
# Bifurcations of the SI model with saturated treatment

For the SI model with saturated treatment of `Domains.Biology.Epidemiology.SaturatedTreatmentSI`,
this file shows on which side of $R_0 = 1$ endemic equilibria branch from the disease-free
equilibrium as the recruitment varies, and, under the page's Hopf hypotheses, finds a transmission
rate at which the linearization at the endemic equilibrium has purely imaginary eigenvalues.
-/

public section

namespace Domains.Biology.Epidemiology.SaturatedTreatmentSI

open MathlibExt.Biology.Dynamics.PlanarStability
open Set

-- Main's Hopf theorem `MathlibExt.Analysis.ODE.HopfBifurcationFinThree.hopf_bifurcation_fin_three`
-- is stated on `ℝ³`, so it does not apply directly to this planar model.

/-- A sign change of the endemic polynomial on `[0, ρ]` gives an endemic equilibrium with
`0 < I < ρ`. -/
private theorem exists_endemic_of_sign (p : Params) {A ρ : ℝ} (hρ : 0 < ρ)
    (hsign : endemicPoly p A 0 * endemicPoly p A ρ < 0) :
    ∃ q ∈ endemicSet p A, q 1 < ρ ∧ q 0 = (p.δ + p.b / (q 1 + p.b)) / p.β := by
  have hcont : ContinuousOn (endemicPoly p A) (Icc 0 ρ) := by
    have : endemicPoly p A = fun I => p.δ * I ^ 2 + (p.b * (p.δ + 1) + p.δ * p.d / p.β - A) * I +
        p.b * p.d * (p.δ + 1) / p.β * (1 - reproductionNumber p A) := by
      funext I
      rw [endemicPoly_eq]
    rw [this]
    fun_prop
  obtain ⟨r, ⟨hr0, hrρ⟩, hr⟩ : ∃ r ∈ Ioo 0 ρ, endemicPoly p A r = 0 := by
    rcases mul_neg_iff.1 hsign with ⟨h0, hρ'⟩ | ⟨h0, hρ'⟩
    · exact intermediate_value_Ioo' hρ.le hcont ⟨hρ', h0⟩
    · exact intermediate_value_Ioo hρ.le hcont ⟨h0, hρ'⟩
  refine ⟨![(p.δ + p.b / (r + p.b)) / p.β, r], mem_endemicSet.2 ⟨?_, by simpa using hr0⟩,
    by simpa using hrρ, by simp⟩
  exact (field_eq_zero_iff p A (by simpa using hr0)).2 ⟨by simpa using hr, by simp⟩

/-- An endemic equilibrium with `0 < I < ρ`, where `ρ ≤ η` and `ρ ≤ η b β`, lies within `η` of the
disease-free equilibrium `((δ + 1) / β, 0)` at `R₀ = 1`, in the sup norm. -/
private theorem norm_sub_lt_of_lt {δ b β η ρ : ℝ} (hb : 0 < b) (hβ : 0 < β) (hη : 0 < η)
    (hρη : ρ ≤ η) (hρη' : ρ ≤ η * b * β) {q : Fin 2 → ℝ} (hI : 0 < q 1) (hIρ : q 1 < ρ)
    (hS : q 0 = (δ + b / (q 1 + b)) / β) :
    ‖q - ![(δ + 1) / β, 0]‖ < η := by
  rw [pi_norm_lt_iff hη, Fin.forall_fin_two]
  have hIb : 0 < q 1 + b := add_pos hI hb
  refine ⟨?_, ?_⟩
  · have he : q 0 - (δ + 1) / β = -(q 1 / ((q 1 + b) * β)) := by
      rw [hS]; field_simp; ring
    simp only [Pi.sub_apply, Matrix.cons_val_zero, Real.norm_eq_abs, he, abs_neg]
    rw [abs_of_pos (by positivity), div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hI hβ, mul_pos hη hβ]
  · simp only [Pi.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero,
      Real.norm_eq_abs, abs_of_pos hI]
    linarith

/-- **Forward bifurcation at $R_0 = 1$.** For parameters of the model with
$b > d / ((\delta + 1) \beta)$, let the recruitment $A$ vary, so that $R_0 = 1$ at
$A_0 = d (\delta + 1) / \beta$, where the disease-free equilibrium is
$E_0 = ((\delta + 1) / \beta, 0)$. Arbitrarily close to $R_0 = 1$ and to $E_0$ there are endemic
equilibria with $R_0 > 1$, and there are no endemic equilibria with $R_0 \le 1$. Distances are in
the sup norm. Letting the recruitment $A$ vary, and reading the page's forward bifurcation as the
statement above, is introduced here. The theorem does not require the page's assumption that
$d > 1/4$.

Source: as stated on the repository page [Backward and Hopf bifurcations in the SI model with
saturated treatment](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/fractional-spatial-and-discrete-sir-type-models/deterministic-compartmental-models/sir-model-with-saturated-treatment/backward-and-hopf-bifurcations-in-the-si-model-with-saturated-treatment.md),
which credits [Arash Roostaei, Hadi Barzegar and Fakhteh Ghanbarnejad, *Emergence of Hopf
bifurcation in an extended SIR dynamic* (system (SIHR), Theorems 3.1–3.3, Corollary 3.1, Theorems
4.1, 5.1–5.3)][roostaei2021emergence] (not read; unverified). -/
theorem bifurcation_forward (p : Params) (hfw : p.d / ((p.δ + 1) * p.β) < p.b) :
    (∀ η > 0, ∃ A, 1 < reproductionNumber p A ∧ reproductionNumber p A < 1 + η ∧
      ∃ q ∈ endemicSet p A, ‖q - ![(p.δ + 1) / p.β, 0]‖ < η) ∧
    ∀ A, reproductionNumber p A ≤ 1 → endemicSet p A = ∅ := by
  have hd := p.d_pos
  have hβ := p.β_pos
  have hδ := p.δ_pos
  have hb := p.b_pos
  set A₀ := p.d * (p.δ + 1) / p.β with hA₀def
  set κ := p.b * (p.δ + 1) - p.d / p.β with hκdef
  have hA₀ : 0 < A₀ := by positivity
  have hκ : 0 < κ := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (p.δ + 1) * p.β)).1 hfw
    rw [hκdef, sub_pos, div_lt_iff₀ hβ]
    linarith
  have hc₁ (A : ℝ) : p.b * (p.δ + 1) + p.δ * p.d / p.β - A = κ + (A₀ - A) := by
    rw [hκdef, hA₀def]; ring
  refine ⟨fun η hη => ?_, fun A hA => ?_⟩
  · set ρ := min η (η * p.b * p.β) / 2 with hρdef
    have hρ : 0 < ρ := by positivity
    set t := min (κ * ρ / (2 * (ρ + p.b))) (η * A₀ / 2) with htdef
    have ht : 0 < t := by positivity
    have ht1 : t * (2 * (ρ + p.b)) ≤ κ * ρ := (le_div_iff₀ (by positivity)).1 (min_le_left _ _)
    have ht2 : t ≤ η * A₀ / 2 := min_le_right _ _
    have hR : reproductionNumber p (A₀ + t) = 1 + t / A₀ := by
      rw [reproductionNumber_eq, hA₀def]; field_simp
    refine ⟨A₀ + t, by rw [hR]; linarith [div_pos ht hA₀], ?_, ?_⟩
    · rw [hR, add_lt_add_iff_left, div_lt_iff₀ hA₀]
      nlinarith
    · have hsign : endemicPoly p (A₀ + t) 0 * endemicPoly p (A₀ + t) ρ < 0 := by
        rw [endemicPoly_eq_sub, endemicPoly_eq_sub, hc₁]
        have h0 : p.b * (p.d * (p.δ + 1) / p.β - (A₀ + t)) = -(p.b * t) := by rw [hA₀def]; ring
        rw [h0]
        apply mul_neg_of_neg_of_pos (by linarith [mul_pos hb ht])
        nlinarith [sq_nonneg ρ]
      obtain ⟨q, hq, hqρ, hS⟩ := exists_endemic_of_sign p hρ hsign
      refine ⟨q, hq, norm_sub_lt_of_lt hb hβ hη ?_ ?_ (mem_endemicSet.1 hq).2 hqρ hS⟩
      · rw [hρdef]; linarith [min_le_left η (η * p.b * p.β)]
      · rw [hρdef]; linarith [min_le_right η (η * p.b * p.β), mul_pos (mul_pos hη hb) hβ]
  · rw [eq_empty_iff_forall_notMem]
    intro q hq
    obtain ⟨hq1, hI⟩ := mem_endemicSet.1 hq
    obtain ⟨hP, -⟩ := (field_eq_zero_iff p A hI).1 hq1
    rw [endemicPoly_eq_sub, hc₁] at hP
    have hAle : A ≤ A₀ := by
      have hmul := reproductionNumber_mul p A
      nlinarith
    nlinarith [mul_pos hI hκ, sq_nonneg (q 1), mul_nonneg hb.le (sub_nonneg.2 hAle),
      mul_nonneg hI.le (sub_nonneg.2 hAle)]

/-- **Backward bifurcation at $R_0 = 1$.** For parameters of the model with
$b < d / ((\delta + 1) \beta)$, let the recruitment $A$ vary, so that $R_0 = 1$ at
$A_0 = d (\delta + 1) / \beta$, where the disease-free equilibrium is
$E_0 = ((\delta + 1) / \beta, 0)$. Arbitrarily close to $R_0 = 1$ and to $E_0$ there are endemic
equilibria with $R_0 < 1$, while every endemic equilibrium with $R_0 \ge 1$ has
$I^* \ge \varepsilon$ for some $\varepsilon > 0$ independent of $A$. Distances are in the sup norm.
Letting the recruitment $A$ vary, and reading the page's backward bifurcation as the statement
above, is introduced here. The theorem does not require the page's assumption that $d > 1/4$.

Source: as stated on the repository page [Backward and Hopf bifurcations in the SI model with
saturated treatment](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/fractional-spatial-and-discrete-sir-type-models/deterministic-compartmental-models/sir-model-with-saturated-treatment/backward-and-hopf-bifurcations-in-the-si-model-with-saturated-treatment.md),
which credits [Arash Roostaei, Hadi Barzegar and Fakhteh Ghanbarnejad, *Emergence of Hopf
bifurcation in an extended SIR dynamic* (system (SIHR), Theorems 3.1–3.3, Corollary 3.1, Theorems
4.1, 5.1–5.3)][roostaei2021emergence] (not read; unverified). -/
theorem bifurcation_backward (p : Params) (hbw : p.b < p.d / ((p.δ + 1) * p.β)) :
    (∀ η > 0, ∃ A, 1 - η < reproductionNumber p A ∧ reproductionNumber p A < 1 ∧
      ∃ q ∈ endemicSet p A, ‖q - ![(p.δ + 1) / p.β, 0]‖ < η) ∧
    ∃ ε > 0, ∀ A, 1 ≤ reproductionNumber p A → ∀ q ∈ endemicSet p A, ε ≤ q 1 := by
  have hd := p.d_pos
  have hβ := p.β_pos
  have hδ := p.δ_pos
  have hb := p.b_pos
  set A₀ := p.d * (p.δ + 1) / p.β with hA₀def
  set κ := p.d / p.β - p.b * (p.δ + 1) with hκdef
  have hA₀ : 0 < A₀ := by positivity
  have hκ : 0 < κ := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < (p.δ + 1) * p.β)).1 hbw
    rw [hκdef, sub_pos, lt_div_iff₀ hβ]
    linarith
  have hc₁ (A : ℝ) : p.b * (p.δ + 1) + p.δ * p.d / p.β - A = -κ + (A₀ - A) := by
    rw [hκdef, hA₀def]; ring
  refine ⟨fun η hη => ?_, κ / p.δ, by positivity, fun A hA q hq => ?_⟩
  · set ρ := min (min η (η * p.b * p.β)) (κ / p.δ) / 2 with hρdef
    have hρ : 0 < ρ := by positivity
    have hρκ : p.δ * ρ ≤ κ / 2 := by
      have : ρ ≤ κ / p.δ / 2 := by
        rw [hρdef]; linarith [min_le_right (min η (η * p.b * p.β)) (κ / p.δ)]
      calc p.δ * ρ ≤ p.δ * (κ / p.δ / 2) := mul_le_mul_of_nonneg_left this hδ.le
        _ = κ / 2 := by field_simp
    set t := min (κ * ρ / (4 * (ρ + p.b))) (η * A₀ / 2) with htdef
    have ht : 0 < t := by positivity
    have ht1 : t * (4 * (ρ + p.b)) ≤ κ * ρ := (le_div_iff₀ (by positivity)).1 (min_le_left _ _)
    have ht2 : t ≤ η * A₀ / 2 := min_le_right _ _
    have hR : reproductionNumber p (A₀ - t) = 1 - t / A₀ := by
      rw [reproductionNumber_eq, hA₀def]; field_simp
    refine ⟨A₀ - t, ?_, by rw [hR]; linarith [div_pos ht hA₀], ?_⟩
    · rw [hR, sub_lt_sub_iff_left, div_lt_iff₀ hA₀]
      nlinarith
    · have hsign : endemicPoly p (A₀ - t) 0 * endemicPoly p (A₀ - t) ρ < 0 := by
        rw [endemicPoly_eq_sub, endemicPoly_eq_sub, hc₁]
        have h0 : p.b * (p.d * (p.δ + 1) / p.β - (A₀ - t)) = p.b * t := by rw [hA₀def]; ring
        rw [h0]
        apply mul_neg_of_pos_of_neg (by linarith [mul_pos hb ht])
        have : A₀ - (A₀ - t) = t := by ring
        rw [this]
        nlinarith [mul_le_mul_of_nonneg_right hρκ hρ.le]
      obtain ⟨q, hq, hqρ, hS⟩ := exists_endemic_of_sign p hρ hsign
      refine ⟨q, hq, norm_sub_lt_of_lt hb hβ hη ?_ ?_ (mem_endemicSet.1 hq).2 hqρ hS⟩
      · rw [hρdef]
        linarith [min_le_left (min η (η * p.b * p.β)) (κ / p.δ), min_le_left η (η * p.b * p.β)]
      · rw [hρdef]
        linarith [min_le_left (min η (η * p.b * p.β)) (κ / p.δ), min_le_right η (η * p.b * p.β),
          mul_pos (mul_pos hη hb) hβ]
  · obtain ⟨hq1, hI⟩ := mem_endemicSet.1 hq
    obtain ⟨hP, -⟩ := (field_eq_zero_iff p A hI).1 hq1
    rw [endemicPoly_eq_sub, hc₁] at hP
    have hAge : A₀ ≤ A := by
      have hmul := reproductionNumber_mul p A
      nlinarith
    rw [div_le_iff₀ hδ]
    nlinarith [mul_nonneg hb.le (sub_nonneg.2 hAge), mul_nonneg hI.le (sub_nonneg.2 hAge)]

/-- **Purely imaginary eigenvalues at the endemic equilibrium.** For parameters $(d, \beta, \delta,
b)$ of the model and a recruitment rate $A$, let $\Delta = A - b (2 \delta + 1) / 2 > 0$, let
$\beta_0 = d (\delta + 1) / A$ be the transmission rate with $R_0 = 1$ and
$\beta_{\max} = (\delta + 1) d / \Delta$, and suppose $A < b (\delta + 1)^2$ and
$d (1 + (\delta + 1) b / \Delta) < 1/4$. Then for some transmission rate
$\beta' \in (\beta_0, \beta_{\max})$, equivalently with $R_0 \in (1, A / \Delta)$, the parameters
$(d, \beta', \delta, b)$ give an endemic equilibrium whose linearization is a linear center: its
Jacobian matrix has trace $0$ and positive determinant, so its eigenvalues are purely imaginary.

The repository page states that the endemic equilibrium undergoes a Hopf bifurcation for some such
$\beta'$; stated here is that its linearization has purely imaginary eigenvalues there. Reading the
page's hypothesis $d / ((\delta + 1) \beta) < b$ at $\beta = \beta_0$, where it is
$A < b (\delta + 1)^2$, is introduced here.

Source: as stated on the repository page [Backward and Hopf bifurcations in the SI model with
saturated treatment](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/fractional-spatial-and-discrete-sir-type-models/deterministic-compartmental-models/sir-model-with-saturated-treatment/backward-and-hopf-bifurcations-in-the-si-model-with-saturated-treatment.md),
which credits [Arash Roostaei, Hadi Barzegar and Fakhteh Ghanbarnejad, *Emergence of Hopf
bifurcation in an extended SIR dynamic* (system (SIHR), Theorems 3.1–3.3, Corollary 3.1, Theorems
4.1, 5.1–5.3)][roostaei2021emergence] (not read; unverified). -/
theorem exists_center (p : Params) {A : ℝ} (hΔ : p.b * (2 * p.δ + 1) / 2 < A)
    (hfw : A < p.b * (p.δ + 1) ^ 2)
    (hsmall : p.d * (1 + (p.δ + 1) * p.b / (A - p.b * (2 * p.δ + 1) / 2)) < 1 / 4) :
    ∃ p' : Params, p'.d = p.d ∧ p'.δ = p.δ ∧ p'.b = p.b ∧
      p.d * (p.δ + 1) / A < p'.β ∧ p'.β < (p.δ + 1) * p.d / (A - p.b * (2 * p.δ + 1) / 2) ∧
      1 < reproductionNumber p' A ∧
      reproductionNumber p' A < A / (A - p.b * (2 * p.δ + 1) / 2) ∧
      ∃ q ∈ endemicSet p' A, ∃ J : Matrix (Fin 2) (Fin 2) ℝ,
        HasFDerivAt (field p' A) (LinearMap.toContinuousLinearMap (Matrix.toLin' J)) q ∧
          linearType J.trace J.det = .center := by
  obtain ⟨d, β₀, δ, b, hd, hβ₀, hδ, hb⟩ := p
  dsimp only at hΔ hfw hsmall ⊢
  obtain ⟨Δ, hΔdef⟩ : ∃ Δ, Δ = A - b * (2 * δ + 1) / 2 := ⟨_, rfl⟩
  rw [← hΔdef] at hsmall ⊢
  have hΔ0 : 0 < Δ := by rw [hΔdef]; linarith
  have hA : 0 < A := lt_trans (by positivity) hΔ
  have hδ1 : 0 < δ + 1 := by linarith
  -- on `[0, b]`, `A - δ I - b I / (I + b)` is at least `Δ`
  have hDge : ∀ I ∈ Icc 0 b, Δ ≤ A - δ * I - b * I / (I + b) := by
    rintro I ⟨h0, h1⟩
    have hIb : 0 < I + b := by linarith
    have : b * I / (I + b) ≤ b / 2 := by
      rw [div_le_iff₀ hIb]
      linarith [mul_nonneg hb.le (sub_nonneg.2 h1)]
    rw [hΔdef]
    linarith [mul_le_mul_of_nonneg_left h1 hδ.le]
  -- the trace at the endemic equilibrium with `I` infecteds, as a function of `I`
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℝ → ℝ, τ = fun I =>
      -d - d * (δ + b / (I + b)) / (A - δ * I - b * I / (I + b)) * I + b * I / (I + b) ^ 2 :=
    ⟨_, rfl⟩
  have hcont : ContinuousOn τ (Icc 0 b) := by
    rw [hτdef]
    have hIb : ∀ I ∈ Icc (0 : ℝ) b, I + b ≠ 0 := fun I hI => by linarith [hI.1]
    have hD : ∀ I ∈ Icc 0 b, A - δ * I - b * I / (I + b) ≠ 0 := fun I hI =>
      (hΔ0.trans_le (hDge I hI)).ne'
    have hden : ContinuousOn (fun I : ℝ => I + b) (Icc 0 b) := by fun_prop
    refine ((continuousOn_const.sub (ContinuousOn.mul ?_ continuousOn_id)).add ?_)
    · exact (continuousOn_const.mul (continuousOn_const.add (continuousOn_const.div hden hIb))).div
        ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).sub
          ((continuousOn_const.mul continuousOn_id).div hden hIb)) hD
    · exact (continuousOn_const.mul continuousOn_id).div (hden.pow 2)
        fun I hI => pow_ne_zero 2 (hIb I hI)
  have hτ0 : τ 0 < 0 := by
    simp only [hτdef, mul_zero, zero_div, sub_zero, add_zero]
    linarith
  have hτb : 0 < τ b := by
    have hτ' : τ b = 1 / 4 - d - d * (δ + 1 / 2) * b / Δ := by
      rw [hτdef, hΔdef]
      have : b + b ≠ 0 := by positivity
      have : A - δ * b - b * b / (b + b) ≠ 0 := by
        have := hDge b ⟨hb.le, le_rfl⟩
        linarith
      field_simp
      ring
    have h1 : d * (δ + 1 / 2) * b / Δ ≤ d * ((δ + 1) * b / Δ) := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hΔ0]
      linarith [mul_pos hd hb]
    have h2 : d * (1 + (δ + 1) * b / Δ) = d + d * ((δ + 1) * b / Δ) := by ring
    rw [hτ']
    linarith
  obtain ⟨I, ⟨hI0, hIb'⟩, hτI⟩ := intermediate_value_Icc hb.le hcont ⟨hτ0.le, hτb.le⟩
  have hIpos : 0 < I := lt_of_le_of_ne hI0 (by rintro rfl; linarith)
  have hIb : 0 < I + b := by linarith
  -- the transmission rate `β = d σ / D` with `σ = δ + b / (I + b)` and `D = A - σ I`
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = δ + b / (I + b) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = A - σ * I := ⟨_, rfl⟩
  have hσI : σ * I = δ * I + b * I / (I + b) := by rw [hσ]; ring
  have hDΔ : Δ ≤ D := by
    have := hDge I ⟨hI0, hIb'⟩
    rw [hD, hσI]
    linarith
  have hDpos : 0 < D := hΔ0.trans_le hDΔ
  have hσpos : 0 < σ := by rw [hσ]; positivity
  have hσ1 : σ < δ + 1 := by
    have : b / (I + b) < 1 := (div_lt_one hIb).2 (by linarith)
    rw [hσ]
    linarith
  have hσIb : σ * (I + b) = δ * (I + b) + b := by rw [hσ]; field_simp
  obtain ⟨β, hβ⟩ : ∃ β, β = d * σ / D := ⟨_, rfl⟩
  have hβpos : 0 < β := by rw [hβ]; positivity
  have hβD : β * D = d * σ := by rw [hβ]; field_simp
  have hτβ : τ I = -d - β * I + b * I / (I + b) ^ 2 := by
    rw [hτdef, hβ, hD, hσI, hσ]
    ring
  -- `β₀ < β < β_max`
  have hβ0 : d * (δ + 1) / A < β := by
    have key : ((δ + 1) * D - σ * A) * (I + b) = I * (A - (δ + 1) * (δ * (I + b) + b)) := by
      rw [hD]
      linear_combination (-((δ + 1) * I + A)) * hσIb
    have hneg : A - (δ + 1) * (δ * (I + b) + b) < 0 := by
      linarith [mul_nonneg (mul_nonneg hδ1.le hδ.le) hI0]
    have hlt : (δ + 1) * D - σ * A < 0 := by
      by_contra hc
      linarith [mul_nonneg (not_lt.1 hc) hIb.le, mul_neg_of_pos_of_neg hIpos hneg]
    rw [hβ, div_lt_div_iff₀ hA hDpos]
    linarith [mul_neg_of_pos_of_neg hd hlt]
  have hβmax : β < (δ + 1) * d / Δ := by
    have h1 : d * σ * Δ < d * (δ + 1) * Δ :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hσ1 hd) hΔ0
    have h2 : d * (δ + 1) * Δ ≤ d * (δ + 1) * D := mul_le_mul_of_nonneg_left hDΔ (by positivity)
    rw [hβ, div_lt_div_iff₀ hDpos hΔ0]
    linarith
  -- the parameters `(d, β, δ, b)`
  set p' : Params := ⟨d, β, δ, b, hd, hβpos, hδ, hb⟩ with hp'
  have hR1 : 1 < reproductionNumber p' A := by
    rw [reproductionNumber_eq, one_lt_div (by positivity)]
    have := (div_lt_iff₀ hA).1 hβ0
    linarith
  have hRmax : reproductionNumber p' A < A / Δ := by
    rw [reproductionNumber_eq, div_lt_div_iff₀ (by positivity) hΔ0]
    have := mul_lt_mul_of_pos_left ((lt_div_iff₀ hΔ0).1 hβmax) hA
    linarith
  refine ⟨p', rfl, rfl, rfl, hβ0, hβmax, hR1, hRmax, ![σ / β, I], ?_⟩
  -- the state `(σ / β, I)` is an endemic equilibrium for `p'`
  have hS : β * (σ / β) = σ := by field_simp
  have hS2 : d * (σ / β) = D := by
    rw [mul_div_assoc', ← hβD]
    field_simp
  have hq : ![σ / β, I] ∈ endemicSet p' A := by
    refine mem_endemicSet.2 ⟨?_, by simpa using hIpos⟩
    funext i
    fin_cases i
    · change field p' A ![σ / β, I] 0 = 0
      rw [field_apply_zero]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination -hS2 - I * hS - hD
    · change field p' A ![σ / β, I] 1 = 0
      rw [field_apply_one]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination I * hS + I * hσ
  have hlin := linearization_endemic p' hq
  dsimp only at hlin
  obtain ⟨hJ, htr, hdet, -⟩ := hlin
  refine ⟨hq, _, hJ, ?_⟩
  rw [linearType_eq_center_iff, htr, hdet]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨?_, by rw [← hτβ]; exact hτI⟩
  -- `P'(I) I = δ I² + b (A - A₀) > 0`, where `A₀ = d (δ + 1) / β < A` since `R₀ > 1`
  obtain ⟨hP, -⟩ := (field_eq_zero_iff p' A (by simpa using hIpos)).1 (mem_endemicSet.1 hq).1
  rw [endemicPoly_eq_sub] at hP
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hP
  have hA₀ : d * (δ + 1) / β < A := by
    rw [div_lt_iff₀ hβpos]
    have := (div_lt_iff₀ hA).1 hβ0
    linarith
  have h1 : (2 * δ * I + (b * (δ + 1) + δ * d / β - A)) * I =
      δ * I ^ 2 + b * (A - d * (δ + 1) / β) := by
    linear_combination hP
  have h2 : 0 < δ * I ^ 2 + b * (A - d * (δ + 1) / β) :=
    add_pos (by positivity) (mul_pos hb (sub_pos.2 hA₀))
  have hP' : 0 < 2 * δ * I + (b * (δ + 1) + δ * d / β - A) := by
    by_contra hc
    linarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) hIpos.le]
  exact div_pos (mul_pos (mul_pos hβpos hIpos) hP') hIb

end Domains.Biology.Epidemiology.SaturatedTreatmentSI
