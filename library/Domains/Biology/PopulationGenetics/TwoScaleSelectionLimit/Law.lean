/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.TwoScaleSelectionLimit.Square
import Mathlib.Probability.Moments.Variance

/-!
# Identification of the Fleming–Viot law

The generator applied to the square of a pairing splits into the drift contribution and
the squared jump rate. Subtracting the initial value and the integrated drift produces
the compensated martingale and its prescribed bracket.
-/

open MeasureTheory Filter Set Topology
open scoped NNReal
open WantedExt.Biology.TwoScaleSelectionFlemingViotWanted

noncomputable section

namespace Domains.Biology.PopulationGenetics.TwoScaleSelection

variable {w θ σ ρ : ℝ} {f : ℝ → ℝ} {ν₀ : State} {μ : ProbabilityMeasure CPath}

/-- The compensated process of a `C²` test on `[0,1]` is its corrected observation minus
the pairing with the prescribed initial state. -/
public lemma compensated_eq (w θ σ ρ : ℝ) (ν₀ : State) (hf : ContDiffOn ℝ 2 f (Icc 0 1))
    (t : ℝ≥0) (p : CPath) : compensated w θ σ ρ ν₀ f t p =
    corrected (pairing f) (drift w θ σ ρ f) t p - pairing f ν₀ := by
  have hc := p.continuous.comp continuous_real_toNNReal
  have ha := (continuous_pairing (continuousOn_mutation hf σ)).comp hc
  have hb := (continuous_covariance hf.continuousOn
    (show ContinuousOn groupFitness (Icc 0 1) from continuousOn_id)).comp hc
  have h₁ : Continuous (fun u : ℝ => pairing (mutation σ f) (p u.toNNReal)) := ha
  have h₂ : Continuous (fun u : ℝ => w * θ * ρ * covariance (p u.toNNReal) f groupFitness) :=
    continuous_const.mul hb
  unfold compensated corrected action drift
  rw [intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  ring

/-- The bracket is the action of the variance rate. -/
public lemma bracket_eq (w θ : ℝ) (f : ℝ → ℝ) :
    bracket w θ f = action (varianceRate w θ f) := by
  funext t p
  unfold bracket action varianceRate
  rw [intervalIntegral.integral_const_mul]

/-- The variance rate of a continuous test on `[0,1]` is nonnegative at every state
for nonnegative `w, θ`. -/
public lemma varianceRate_nonneg (hw : 0 ≤ w) (hθ : 0 ≤ θ) (hf : ContinuousOn f (Icc 0 1))
    (ν : State) : 0 ≤ varianceRate w θ f ν := by
  let F := fun x : unitInterval => f x
  have hF : Continuous F := hf.domRestrict
  have hv := ProbabilityTheory.variance_nonneg F (ν.toMeasure : Measure unitInterval)
  rw [ProbabilityTheory.variance_eq_sub (hF.memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))] at hv
  simp only [Pi.pow_apply, sq, F] at hv
  exact mul_nonneg (by positivity : 0 ≤ 2 * w * θ) hv

private lemma square_uniform {m n : ℕ → ℕ+} (w σ ρ : ℝ)
    (hm : Tendsto (fun k => (m k : ℕ)) atTop atTop)
    (hn : Tendsto (fun k => (n k : ℕ)) atTop atTop)
    (hr : Tendsto (fun k => (n k : ℝ) / (m k : ℝ)) atTop (𝓝 θ))
    (hf : ContDiffOn ℝ 2 f (Icc 0 1)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x : Configuration (m k) (n k),
      |accelerated w σ ρ (fun z => obs f z ^ 2) x -
        (2 * obs f x * drift w θ σ ρ f (empirical (m k) (n k) x) +
          varianceRate w θ f (empirical (m k) (n k) x))| ≤ ε := by
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_pairing hf.continuousOn).continuousOn
  let δ := ε / (2 * |K| + 1)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [drift_uniform w θ σ ρ hn hr hf δ hd, jumpSquare_uniform w θ σ ρ hm hn hr hf δ hd]
    with k h₁ h₂ x
  have hx : |obs f x| ≤ |K| := by
    simpa only [Real.norm_eq_abs, obs] using
      (hK (empirical (m k) (n k) x) (mem_univ _)).trans (le_abs_self _)
  have ha := accelerated_sq w σ ρ f x 0
  simp only [sub_zero] at ha
  rw [ha, show ∀ a b c d : ℝ, 2 * obs f x * a + b - (2 * obs f x * c + d) =
      2 * obs f x * (a - c) + (b - d) from fun a b c d => by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos two_pos]
  refine (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hx zero_le_two) (h₁ x)
    (abs_nonneg _) (by positivity)) (h₂ x)).trans_eq ?_
  rw [← add_one_mul]
  exact mul_div_cancel₀ ε (by positivity : 2 * |K| + 1 ≠ 0)

private lemma compensate {F B V : State → ℝ} (c : ℝ) (hf : Continuous F) (hb : Continuous B)
    (hv : Continuous V) (h : Martingale (corrected F B) history (μ : Measure CPath))
    (h₂ : Martingale (corrected (fun x => F x ^ 2) (fun x => 2 * F x * B x + V x))
      history (μ : Measure CPath)) :
    Martingale (fun t p => corrected F B t p - c) history (μ : Measure CPath) ∧
    (∀ t, Integrable (fun p => (corrected F B t p - c) ^ 2) (μ : Measure CPath)) ∧
    Martingale (fun t p => (corrected F B t p - c) ^ 2 - action V t p)
      history (μ : Measure CPath) := by
  have h₁ := h.sub (martingale_const history (μ : Measure CPath) c)
  have hs := (((corrected_square_iff hf hb history_adapted h hv).mp h₂).sub (h.smul (2 * c))).add
    (martingale_const history (μ : Measure CPath) (c ^ 2))
  refine ⟨h₁, fun t => ?_, ?_⟩
  · obtain ⟨K, _, hK⟩ := corrected_bound hf hb t
    have hi : Integrable (fun p => corrected F B t p - c) (μ : Measure CPath) := h₁.integrable t
    simp only [sq]
    exact hi.bdd_mul hi.aestronglyMeasurable (c := K + ‖c‖) (Eventually.of_forall fun p =>
      (norm_sub_le _ _).trans (add_le_add (hK t le_rfl p) le_rfl))
  · convert hs using 1
    funext t p
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Provided `w, θ` are nonnegative and both positive sizes tend to infinity with `n/m → θ`, a
continuous path law starting at `ν₀` almost surely, to which the empirical finite-dimensional
expectations converge, solves the Fleming–Viot martingale problem. -/
public theorem law_of_limit {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : (k : ℕ) → ProbabilityMeasure (Ω k)} {m n : ℕ → ℕ+}
    (e : (k : ℕ) → Evolution (m k) (n k) w σ ρ (P k : Measure (Ω k)))
    (h : FiniteLimit P (fun k t ω => empirical (m k) (n k) ((e k).X t ω)) μ)
    (hw : 0 ≤ w) (hθ : 0 ≤ θ)
    (hm : Tendsto (fun k => (m k : ℕ)) atTop atTop)
    (hn : Tendsto (fun k => (n k : ℕ)) atTop atTop)
    (hr : Tendsto (fun k => (n k : ℝ) / (m k : ℝ)) atTop (𝓝 θ))
    (h₀ : ∀ᵐ p ∂(μ : Measure CPath), p 0 = ν₀) : IsFlemingViotLaw w θ σ ρ ν₀ μ := by
  refine ⟨h₀, history, history_adapted, fun f hf => ?_⟩
  have hc := continuous_pairing hf.continuousOn
  have hb := continuous_drift w θ σ ρ hf
  have hv := continuous_varianceRate w θ hf.continuousOn
  have h₁ := limit_martingale e h hc hb (drift_uniform w θ σ ρ hn hr hf)
  have h₂ := limit_martingale e h (F := fun x => pairing f x ^ 2)
    (B := fun x => 2 * pairing f x * drift w θ σ ρ f x + varianceRate w θ f x)
    (hc.pow 2) (((continuous_const.mul hc).mul hb).add hv) (square_uniform w σ ρ hm hn hr hf)
  obtain ⟨hM, hI, hS⟩ := compensate (pairing f ν₀) hc hb hv h₁ h₂
  have he : compensated w θ σ ρ ν₀ f = fun t p =>
      corrected (pairing f) (drift w θ σ ρ f) t p - pairing f ν₀ :=
    funext fun t => funext (compensated_eq w θ σ ρ ν₀ hf t)
  rw [he, bracket_eq]
  refine ⟨hM, hI, hS, action_adapted hv history_adapted, fun p => ?_⟩
  refine ⟨((hc.comp p.continuous).sub (action_continuous hb p)).sub continuous_const,
    action_continuous hv p, ?_, by simp [action]⟩
  intro s t hst
  apply sub_nonneg.mp
  rw [action_sub hv hst]
  exact integral_nonneg fun _ => varianceRate_nonneg hw hθ hf.continuousOn _

end Domains.Biology.PopulationGenetics.TwoScaleSelection
