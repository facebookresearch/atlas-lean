/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.TwoPhaseSquare.Graph
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Selection by a level of the squared gradient

The energy deficit relative to a strict superlevel set controls an integral of a nonnegative
function. Away from the threshold, pointwise convergence of that function to zero forces the
phase labels to agree eventually.
-/

open MeasureTheory Filter Topology Set Function
open scoped RealInnerProductSpace

noncomputable section
namespace MathlibExt.Analysis.TwoPhaseSquare

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "V" => Lp E 2 (volume : Measure E)

variable {S : Set E} {g : V} {t : ℝ}

private def excess (g : V) (t : ℝ) (S : Set E) : E → ℝ :=
  S.indicator fun x => ‖g x‖ ^ 2 - t

private lemma excess_integral (g : V) (t : ℝ) (hs : MeasurableSet S) (hf : volume S ≠ ⊤) :
    Integrable (excess g t S) ∧
      (∫ x, excess g t S x) = ‖part hs g‖ ^ 2 - volume.real S * t := by
  have hi := (Lp.memLp g).norm.integrable_sq
  have hj : IntegrableOn (fun _ => t) S := integrableOn_const hf
  refine ⟨(hi.integrableOn.sub hj).integrable_indicator hs, ?_⟩
  have e : ‖part hs g‖ ^ 2 = ∫ x in S, ‖g x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards [part_ae hs g] with x hx
    rw [real_inner_self_eq_norm_sq, hx]
    by_cases h : x ∈ S <;> simp [h]
  unfold excess
  rw [integral_indicator hs, integral_sub hi.integrableOn hj, setIntegral_const, smul_eq_mul, e]

private lemma ae_subseq (d : ℕ → E → ℝ) (hi : ∀ n, Integrable (d n))
    (hp : ∀ n, 0 ≤ᵐ[volume] d n) (ht : Tendsto (fun n => ∫ x, d n x) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂volume, Tendsto (fun n => d (φ n) x) atTop (𝓝 0) := by
  have hm n := memLp_one_iff_integrable.mpr (hi n)
  let D (n) := (hm n).toLp _
  have hn : Tendsto D atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine ht.congr' (Eventually.of_forall fun n => ?_)
    change (∫ x, d n x) = ‖D n‖
    rw [L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [(hm n).coeFn_toLp, hp n] with x hx hx'
    unfold D
    rw [hx, Real.norm_of_nonneg hx']
  obtain ⟨φ, hφ, ha⟩ := (tendstoInMeasure_of_tendsto_Lp hn).exists_seq_tendsto_ae
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [ha, Lp.coeFn_zero ℝ 1 (volume : Measure E),
    ae_all_iff.mpr (fun n => (hm n).coeFn_toLp)] with x hx hz he
  rw [hz] at hx
  exact hx.congr' (Eventually.of_forall fun n => he (φ n))

private lemma labels (hs : MeasurableSet S) (hsf : volume S ≠ ⊤) (ht : 0 ≤ t)
    (he : ∀ᵐ x ∂volume, (x ∈ S ↔ t < ‖g x‖ ^ 2) ∧ ‖g x‖ ^ 2 ≠ t)
    (A : ℕ → Set E) (ha : ∀ n, MeasurableSet (A n)) (haf : ∀ n, volume (A n) ≠ ⊤)
    (hv : ∀ n, volume.real (A n) ≤ volume.real S)
    (G : ℕ → V) (hg : Tendsto G atTop (𝓝 g))
    (hm : ∀ n, ‖part hs g‖ ^ 2 ≤ ‖part (ha n) (G n)‖ ^ 2) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂volume, ∀ᶠ n in atTop, x ∈ A (φ n) ↔ x ∈ S := by
  classical
  let d (n) := excess g t S - excess g t (A n)
  obtain ⟨hS, hSi⟩ := excess_integral g t hs hsf
  have hA n := excess_integral g t (ha n) (haf n)
  have hi n : Integrable (d n) := hS.sub (hA n).1
  have ed : ∀ᵐ x ∂volume, ∀ n, d n x = if (x ∈ A n ↔ x ∈ S) then 0 else |‖g x‖ ^ 2 - t| := by
    filter_upwards [he] with x hx
    intro n
    by_cases h : x ∈ S
    · have hpos := sub_pos.mpr (hx.1.mp h)
      by_cases k : x ∈ A n <;> simp [d, excess, h, k, abs_of_pos hpos]
    · have hneg := sub_nonpos.mpr (not_lt.mp (mt hx.1.mpr h))
      by_cases k : x ∈ A n <;> simp [d, excess, h, k, abs_of_nonpos hneg]
  have hp n : 0 ≤ᵐ[volume] d n := by
    filter_upwards [ed] with x hx
    rw [hx n, Pi.zero_apply]
    split <;> simp
  have hb (n) : (∫ x, d n x) ≤ 2 * ‖g‖ * ‖G n - g‖ + ‖G n - g‖ ^ 2 := by
    unfold d
    rw [integral_sub' hS (hA n).1, hSi, (hA n).2]
    have h₁ : ‖part (ha n) (G n)‖ ≤ ‖part (ha n) g‖ + ‖G n - g‖ := by
      have e := (norm_sub_norm_le (part (ha n) (G n)) (part (ha n) g))
      rw [← map_sub] at e
      linarith [part_le (ha n) (G n - g)]
    have h₂ := (hm n).trans (pow_le_pow_left₀ (norm_nonneg _) h₁ 2)
    nlinarith only [h₂, mul_le_mul_of_nonneg_right (hv n) ht,
      mul_le_mul_of_nonneg_right (part_le (ha n) g) (norm_nonneg (G n - g))]
  have hlim := tendsto_iff_norm_sub_tendsto_zero.mp hg
  have hlim' := (hlim.const_mul (2 * ‖g‖)).add (hlim.pow 2)
  rw [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at hlim'
  obtain ⟨φ, hφ, hlim⟩ := ae_subseq d hi hp
    (squeeze_zero (fun n => integral_nonneg_of_ae (hp n)) hb hlim')
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hlim, ed, he] with x hx hd he'
  have hpos := abs_pos.mpr (sub_ne_zero.mpr he'.2)
  filter_upwards [hx.eventually (gt_mem_nhds hpos)] with n hn
  by_contra hne
  rw [hd (φ n), ite_eq_right hne] at hn
  exact lt_irrefl _ hn

private lemma fixed_field (hs : MeasurableSet S) (g : V)
    (A : ℕ → Set E) (ha : ∀ n, MeasurableSet (A n))
    (ht : ∀ᵐ x ∂volume, ∀ᶠ n in atTop, x ∈ A n ↔ x ∈ S) :
    Tendsto (fun n => part (ha n) g) atTop (𝓝 (part hs g)) := by
  let D (n) := part (ha n) g - part hs g
  have hlim : Tendsto (fun n => ∫ x, ‖D n x‖ ^ 2) atTop (𝓝 0) := by
    rw [← integral_zero E ℝ (μ := volume)]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖g x‖ ^ 2)
      (fun n => (Lp.memLp (D n)).norm.integrable_sq.aestronglyMeasurable)
      (Lp.memLp g).norm.integrable_sq (fun n => ?_) ?_
    · filter_upwards [Lp.coeFn_sub (part (ha n) g) (part hs g), part_ae (ha n) g, part_ae hs g]
        with x hx ha' hs'
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      unfold D
      rw [hx, Pi.sub_apply, ha', hs']
      by_cases h : x ∈ S <;> by_cases k : x ∈ A n <;> simp [h, k]
    · filter_upwards [ht, ae_all_iff.mpr fun n => Lp.coeFn_sub (part (ha n) g) (part hs g),
        ae_all_iff.mpr fun n => part_ae (ha n) g, part_ae hs g] with x hx hD hA hS
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hx] with n hn
      unfold D
      rw [hD n, Pi.sub_apply, hA n, hS]
      by_cases h : x ∈ S <;> simp [h, hn]
  have eq (n) : (∫ x, ‖D n x‖ ^ 2) = ‖D n‖ ^ 2 := by
    simp_rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [eq] at hlim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero, D] using hlim.sqrt

/-- Let `S` be a measurable finite-area strict superlevel set of `‖g‖²` at nonnegative level
`t`, up to a null set, with null level set. Suppose `G n → g` in `L²`, and measurable sets
`A n` of finite area at most that of `S` capture at least as much squared norm of `G n` as
`S` captures of `g`. Along a subsequence the restricted fields converge in `L²` to `g` on
`S`, extended by zero. -/
public lemma selected_limit (hs : MeasurableSet S) (hsf : volume S ≠ ⊤) (ht : 0 ≤ t)
    (he : ∀ᵐ x ∂volume, (x ∈ S ↔ t < ‖g x‖ ^ 2) ∧ ‖g x‖ ^ 2 ≠ t)
    (A : ℕ → Set E) (ha : ∀ n, MeasurableSet (A n)) (haf : ∀ n, volume (A n) ≠ ⊤)
    (hv : ∀ n, volume.real (A n) ≤ volume.real S)
    (G : ℕ → V) (hg : Tendsto G atTop (𝓝 g))
    (hm : ∀ n, ‖part hs g‖ ^ 2 ≤ ‖part (ha n) (G n)‖ ^ 2) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => part (ha (φ n)) (G (φ n))) atTop
      (𝓝 (part hs g)) := by
  obtain ⟨φ, hφ, hx⟩ := labels hs hsf ht he A ha haf hv G hg hm
  have hfix := fixed_field hs g (A ∘ φ) (fun n => ha (φ n)) hx
  have hdiff := (tendsto_iff_norm_sub_tendsto_zero.mp hg).comp hφ.tendsto_atTop
  have hsum := hdiff.add (tendsto_iff_norm_sub_tendsto_zero.mp hfix)
  rw [zero_add] at hsum
  refine ⟨φ, hφ, tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun n => ?_) hsum)⟩
  have h := norm_sub_le (part (ha (φ n)) (G (φ n)) - part (ha (φ n)) g)
    (part hs g - part (ha (φ n)) g)
  rw [sub_sub_sub_cancel_right, norm_sub_rev (part hs g), ← map_sub] at h
  exact h.trans (add_le_add (part_le _ _) le_rfl)

end MathlibExt.Analysis.TwoPhaseSquare
