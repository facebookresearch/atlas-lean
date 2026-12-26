/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import MathlibExt.MeasureTheory.Integral.SpatialMeanComparison
import MathlibExt.Analysis.ODE.ScalarLinearForcing
import MathlibExt.Analysis.ODE.ThresholdBarrier
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! # Spatial mean comparison and a component bound for the three-component TYC model

The spatial estimate uses normalized volume. The component bound is for homogeneous
solutions on their intervals of existence; in particular it assumes no global solution.
-/

@[expose] public section

open Set MeasureTheory

namespace TrojanYChromosome

/-- For real `β, K, f, m, s`, the common mating coefficient is half of `β` times
`1 - (f + m + s) / K`. The model uses `K > 0`; the formula uses totalized real division.

Sources: Parshad, Beauregard, Takyi, Griffin and Bobo, *Large and small data blow-up solutions
in the Trojan Y chromosome model*, (5)–(7), (14)–(16), https://arxiv.org/abs/1907.06079. -/
noncomputable def matingCoefficient (β K f m s : ℝ) : ℝ := β / 2 * (1 - (f + m + s) / K)

private theorem female_reaction_ge {β K δ f z s d₁ d₂ : ℝ} (hβ : 0 ≤ β) (hK : 0 < K)
    (hf : 0 ≤ f) (hs : 0 ≤ s) (h₁ : 0 ≤ d₁) (hz₁ : d₁ ≤ z) (hz₂ : z ≤ d₂) :
    β / (2 * K) * d₁ * f ^ 2 - (β / 2 * d₂ + β / (2 * K) * d₂ ^ 2 + δ) * f ≤
    matingCoefficient β K f (-z) s * f * (-z) - δ * f := by
  let a := β / (2 * K)
  have ha : 0 ≤ a := div_nonneg hβ (by positivity)
  have hz := h₁.trans hz₁
  have h1 := mul_nonneg (mul_nonneg ha (sq_nonneg f)) (sub_nonneg.mpr hz₁)
  have hhalf : 0 ≤ β / 2 := by positivity
  have h2 := mul_nonneg (mul_nonneg hhalf hf) (sub_nonneg.mpr hz₂)
  have h3 := mul_nonneg (mul_nonneg ha hf) (sub_nonneg.mpr (pow_le_pow_left₀ hz hz₂ 2))
  have h4 := mul_nonneg (mul_nonneg (mul_nonneg ha hf) hz) hs
  have he : matingCoefficient β K f (-z) s * f * (-z) =
      a * f ^ 2 * z + a * f * z * s - β / 2 * f * z - a * f * z ^ 2 := by
    dsimp [a, matingCoefficient]
    field_simp
    ring
  rw [he]
  change a * d₁ * f ^ 2 - (β / 2 * d₂ + a * d₂ ^ 2 + δ) * f ≤ _
  linarith only [h1, h2, h3, h4]

/-- At a time `t` let the spatial measure be a probability measure, the female profile
`f(t)` and its square integrable, and the female reaction integrable. Suppose `β ≥ 0`, `K > 0`,
`0 ≤ d₁`, and almost everywhere `f(t) ≥ 0`, `s ≥ 0`, and `d₁ ≤ z ≤ d₂` for the male profile
`m = -z`. Suppose the derivative of the spatial mean `F` equals the mean female reaction
(the integrated no-flux equation). Then `F' ≥ β d₁ F²/(2K) - (β d₂/2 + β d₂²/(2K) + δ)F`.
This is an estimate at that time, not a claim about how long the sign conditions persist.

Sources: Parshad et al., *Large and small data blow-up solutions in the Trojan Y chromosome
model*, (14) and the proof of Theorem 3.1, https://arxiv.org/abs/1907.06079. The normalization
and the coefficient of the death term are obtained directly from (14). -/
theorem female_mean_deriv_ge {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] {β K δ t d₁ d₂ : ℝ} {f : ℝ → X → ℝ} {z s : X → ℝ}
    (hβ : 0 ≤ β) (hK : 0 < K) (h₁ : 0 ≤ d₁)
    (h : ∀ᵐ x ∂ν, 0 ≤ f t x ∧ 0 ≤ s x ∧ d₁ ≤ z x ∧ z x ≤ d₂)
    (hf : Integrable (f t) ν) (hf₂ : Integrable (fun x => (f t x) ^ 2) ν)
    (hr : Integrable (fun x => matingCoefficient β K (f t x) (-z x) (s x) * f t x * (-z x) -
      δ * f t x) ν)
    (hd : HasDerivAt (fun τ => ∫ x, f τ x ∂ν)
      (∫ x, matingCoefficient β K (f t x) (-z x) (s x) * f t x * (-z x) - δ * f t x ∂ν) t) :
    β / (2 * K) * d₁ * (∫ x, f t x ∂ν) ^ 2 -
        (β / 2 * d₂ + β / (2 * K) * d₂ ^ 2 + δ) * (∫ x, f t x ∂ν) ≤
      deriv (fun τ => ∫ x, f τ x ∂ν) t := by
  rw [hd.deriv]
  refine quadratic_mean_le_integral_of_ae_le (mul_nonneg (div_nonneg hβ (by positivity)) h₁)
    hf hf₂ hr ?_
  filter_upwards [h] with x hx
  exact female_reaction_ge hβ hK hx.1 hx.2.1 h₁ hx.2.2.1 hx.2.2.2

/-- For real parameters `β, δ, K, μ`, a homogeneous solution on a time set `I` consists of
three real paths whose derivatives at every `t ∈ I` are `b f m - δ f`, `b f (m+2s) - δ m`,
and `μ - δ s`, respectively, with `b = β(1-(f+m+s)/K)/2`. No sign or existence-time
condition is part of this definition; derivatives are ordinary derivatives of paths on `ℝ`.

Sources: Parshad et al., *Large and small data blow-up solutions in the Trojan Y chromosome
model*, (5)–(7) and the homogeneous case of (14)–(16), https://arxiv.org/abs/1907.06079. -/
def IsHomogeneousSolutionOn (I : Set ℝ) (β δ K μ : ℝ) (f m s : ℝ → ℝ) : Prop :=
  ∀ t ∈ I,
    let b := matingCoefficient β K (f t) (m t) (s t)
    HasDerivAt f (b * f t * m t - δ * f t) t ∧
    HasDerivAt m (b * f t * (m t + 2 * s t) - δ * m t) t ∧ HasDerivAt s (μ - δ * s t) t

/-- On `[0,T]`, suppose `f,m,s` satisfy the three spatially homogeneous equations (5)–(7),
with `β ≥ 0`, `δ > 0`, `K > 0`, `μ ≥ 0` and nonnegative initial values. At every such time
`-2 max(s(0),μ/δ) ≤ m(t) ≤ max(K,m(0))`. Both bounds are independent of `T` and of the
size of `f(t)`. Thus loss of positivity of `m` does not imply divergence of its magnitude.

Sources: derived here from equations (5)–(7) of Parshad et al., *Large and small data blow-up
solutions in the Trojan Y chromosome model*, https://arxiv.org/abs/1907.06079. The bound is
not attributed to the paper. -/
theorem homogeneous_male_bounds {β δ K μ T : ℝ} {f m s : ℝ → ℝ}
    (hβ : 0 ≤ β) (hδ : 0 < δ) (hK : 0 < K) (hμ : 0 ≤ μ)
    (hf₀ : 0 ≤ f 0) (hm₀ : 0 ≤ m 0) (hs₀ : 0 ≤ s 0)
    (H : IsHomogeneousSolutionOn (Icc 0 T) β δ K μ f m s) :
    ∀ t ∈ Icc 0 T, -(2 * max (s 0) (μ / δ)) ≤ m t ∧ m t ≤ max K (m 0) := by
  let b := fun t => matingCoefficient β K (f t) (m t) (s t)
  have hf := fun t ht => (H t ht).1
  have hm := fun t ht => (H t ht).2.1
  have hs := fun t ht => (H t ht).2.2
  have fc : ContinuousOn f (Icc 0 T) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have mc : ContinuousOn m (Icc 0 T) := fun t ht => (hm t ht).continuousAt.continuousWithinAt
  have sc : ContinuousOn s (Icc 0 T) := fun t ht => (hs t ht).continuousAt.continuousWithinAt
  have bc : ContinuousOn b (Icc 0 T) := by unfold b matingCoefficient; fun_prop
  -- Apply scalar linear comparison on each subinterval [0,t]; continuity bounds its coefficient.
  have nonnegOn {u a : ℝ → ℝ} {d : ℝ} (h₀ : 0 ≤ u 0) (hd : 0 ≤ d)
      (hc : ContinuousOn a (Icc 0 T)) (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (a t * u t + d) t) :
      ∀ t ∈ Icc 0 T, 0 ≤ u t := by
    obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hc
    intro t ht
    have sub : Icc 0 t ⊆ Icc 0 T := fun _ hr => ⟨hr.1, hr.2.trans ht.2⟩
    exact MathlibExt.Analysis.ODE.ScalarLinearForcing.nonneg_of_hasDerivAt_eq_mul_add_of_nonneg
      (g := a) (h := fun _ => d) (K := B) ht.1 (fun r hr => hu r (sub hr))
      (fun _ _ _ => hd) (fun r hr _ => hB ⟨r, sub hr, rfl⟩) h₀
  have fnn := nonnegOn (a := fun t => b t * m t - δ) hf₀ (le_refl 0)
    ((bc.mul mc).sub continuousOn_const) (fun t ht => by
      convert (hf t ht) using 1
      dsimp [b]
      ring)
  have snn := nonnegOn hs₀ hμ (a := fun _ => -δ) continuousOn_const (fun t ht => by
    convert (hs t ht) using 1
    ring)
  have wn := nonnegOn (u := fun t => m t + 2 * s t) (a := fun t => b t * f t - δ)
    (show 0 ≤ m 0 + 2 * s 0 by linarith only [hm₀, hs₀])
    (show 0 ≤ 2 * μ by positivity) ((bc.mul fc).sub continuousOn_const) (fun t ht => by
      convert (hm t ht).add ((hs t ht).const_mul 2) using 1
      dsimp [b]
      ring)
  have su := MathlibExt.Analysis.ODE.ThresholdBarrier.le_of_deriv_le_mul_sub (L := 0) hs
    (le_max_left (s 0) (μ / δ)) (fun t _ ht _ => by
      have hqt := (div_lt_iff₀ hδ).mp ((le_max_right (s 0) (μ / δ)).trans_lt ht)
      linarith)
  have mu := MathlibExt.Analysis.ODE.ThresholdBarrier.le_of_deriv_le_mul_sub (L := 0) hm
    (le_max_right K (m 0)) (fun t ht hmt _ => by
      have ht' := Ico_subset_Icc_self ht
      have hk := (le_max_left K (m 0)).trans_lt hmt
      have hf' := fnn t ht'
      have hs' := snn t ht'
      have hmt' := hK.trans hk
      have hr : 1 ≤ (f t + m t + s t) / K := (le_div_iff₀ hK).mpr (by linarith)
      have hb : matingCoefficient β K (f t) (m t) (s t) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (div_nonneg hβ (by norm_num)) (sub_nonpos.mpr hr)
      have hprod := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hb hf')
        (show 0 ≤ m t + 2 * s t by linarith)
      linarith [mul_nonneg hδ.le hmt'.le])
  intro t ht
  exact ⟨by linarith [wn t ht, su t ht], mu t ht⟩

open Filter
open scoped ENNReal Topology

/-- On a finite measure space, let `T > 0` and let `f,m,s` be a homogeneous solution of
(5)–(7) on `[0,T)` with nonnegative initial values, `β ≥ 0`, `δ > 0`, `K > 0` and `μ ≥ 0`.
For every extended nonnegative exponent `p`, the spatial `Lᵖ` seminorm of the constant
profile `x ↦ m(t)` has finite limit superior as `t` tends to `T` from the left. No solution
value at `T` is used. In particular the conclusion includes `p = 1` and `p = ∞`.

Sources: derived here from Parshad et al., *Large and small data blow-up solutions in the
Trojan Y chromosome model*, equations (5)–(7) and the spatially constant solutions discussed
in §4, https://arxiv.org/abs/1907.06079. -/
theorem homogeneous_male_limsup_lt_top {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsFiniteMeasure ν] (p : ℝ≥0∞) {β δ K μ T : ℝ} {f m s : ℝ → ℝ} (hT : 0 < T)
    (hβ : 0 ≤ β) (hδ : 0 < δ) (hK : 0 < K) (hμ : 0 ≤ μ)
    (hf₀ : 0 ≤ f 0) (hm₀ : 0 ≤ m 0) (hs₀ : 0 ≤ s 0)
    (H : IsHomogeneousSolutionOn (Ico 0 T) β δ K μ f m s) :
    limsup (fun t => eLpNorm (fun _ : X => m t) p ν) (𝓝[<] T) < ⊤ := by
  let C := max (2 * max (s 0) (μ / δ)) (max K (m 0))
  refine lt_of_le_of_lt (b := eLpNorm (fun _ : X => C) p ν) (limsup_le_of_le ?_ ?_)
    (memLp_const (μ := ν) (p := p) C).eLpNorm_lt_top
  · isBoundedDefault
  filter_upwards [Ioo_mem_nhdsLT hT] with t ht
  have H' : IsHomogeneousSolutionOn (Icc 0 t) β δ K μ f m s :=
    fun r hr => H r ⟨hr.1, hr.2.trans_lt ht.2⟩
  obtain ⟨lo, hi⟩ := homogeneous_male_bounds hβ hδ hK hμ hf₀ hm₀ hs₀ H' t ⟨ht.1.le, le_rfl⟩
  apply eLpNorm_mono aestronglyMeasurable_const
  intro x
  change |m t| ≤ |C|
  refine (abs_le.mpr ⟨?_, hi.trans (le_max_right _ _)⟩).trans (le_abs_self C)
  exact (neg_le_neg (le_max_left _ _)).trans lo

end TrojanYChromosome
