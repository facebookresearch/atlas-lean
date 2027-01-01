/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import MathlibExt.Analysis.SpecialFunctions.ModifiedBesselFirstKind
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic


/-!
# The Cardy weight and its transforms

Defines the modified Bessel kernel, the Cardy weight and density, and weighted mass.
Proves the kernel Laplace transform for `α ≥ 0` and `β > 0`, independently of central charge.
For central charge at least 40, proves the density Laplace transform for `β > 0`, the quadratic
lower bound for `t ≥ 0`, vanishing of the weight at zero, strict positivity for `t > 0`, and the
comparison of weighted mass with the real integral for real or complex test functions when the
weighted norm is integrable.

Source: Claude (Anthropic), *The spinless modular bootstrap at large central charge*, version 1
(November 2026), §2.4, equations (2.11)–(2.13), p. 11, an unrefereed preprint,
https://hexagonmath.org/pdf/2611.00174v1#page=11.
-/

open MeasureTheory
open scoped ENNReal

namespace WantedExt.Physics

@[expose] public section

/-- The order-zero modified Bessel kernel $K_\alpha(t) = I_0(4\pi\sqrt{\alpha t})$, for real
$\alpha$ and $t$, with Lean's real square root (which is $0$ at negative arguments). -/
noncomputable def cardyKernel (α t : ℝ) : ℝ :=
  MetaMathlibExt.modifiedBesselI_zero (4 * Real.pi * Real.sqrt (α * t))

/-- The Cardy weight $V_c(t) = K_a(t) - 2K_{a-1}(t) + K_{a-2}(t)$ at central charge $c$, with
$a = (c - 1)/12$. -/
noncomputable def cardyWeight (c t : ℝ) : ℝ :=
  let a := (c - 1) / 12
  cardyKernel a t - 2 * cardyKernel (a - 1) t + cardyKernel (a - 2) t

/-- The Cardy density $\rho_c(t) = 2\pi V_c(t)$. -/
noncomputable def cardyDensity (c t : ℝ) : ℝ :=
  2 * Real.pi * cardyWeight c t

/-- The weighted mass of a real or complex function $g$: the extended nonnegative Lebesgue integral
over $t > 0$ of $\mathrm{ofReal}(\|g(t)\|\, V_c(t))$, which may be infinite; $\|g(t)\|$ is $|g(t)|$
for real $g$. -/
noncomputable def cardyMass {𝕜 : Type*} [RCLike 𝕜] (c : ℝ) (g : ℝ → 𝕜) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (‖g t‖ * cardyWeight c t)

private noncomputable def seriesTerm (z : ℝ) (k : ℕ) : ℝ :=
  z ^ k / (Nat.factorial k : ℝ) ^ 2

private lemma series_summable (z : ℝ) (hz : 0 ≤ z) : Summable (seriesTerm z) := by
  refine Summable.of_nonneg_of_le (fun k => by unfold seriesTerm; positivity) ?_
    (Real.summable_pow_div_factorial z)
  intro k
  have hf : (1 : ℝ) ≤ Nat.factorial k := by exact_mod_cast Nat.factorial_pos k
  dsimp [seriesTerm]
  apply div_le_div_of_nonneg_left (pow_nonneg hz k) (by positivity)
  nlinarith

private lemma kernel_series (α t : ℝ) (hα : 0 ≤ α) (ht : 0 ≤ t) :
    cardyKernel α t = ∑' k, seriesTerm (4 * Real.pi ^ 2 * α * t) k := by
  unfold cardyKernel MetaMathlibExt.modifiedBesselI_zero MetaMathlibExt.modifiedBesselI
  apply tsum_congr
  intro k
  have hs : (4 * Real.pi * Real.sqrt (α * t)) ^ 2 =
      4 * (4 * Real.pi ^ 2 * α * t) := by
    nlinarith [Real.sq_sqrt (mul_nonneg hα ht)]
  simp only [MetaMathlibExt.modifiedBesselI_term, Nat.add_zero, seriesTerm]
  rw [pow_mul, pow_mul, hs, mul_pow]
  norm_num
  field_simp

private lemma exp_series (z : ℝ) : HasSum (fun k : ℕ => z ^ k / (Nat.factorial k : ℝ))
    (Real.exp z) := by
  simpa only [← Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp z

private lemma power_second_difference (a : ℝ) (ha : 2 ≤ a) (k : ℕ) :
    0 ≤ a ^ k - 2 * (a - 1) ^ k + (a - 2) ^ k := by
  have h := (convexOn_pow (𝕜 := ℝ) k).2
    (show a ∈ Set.Ici 0 by change 0 ≤ _; linarith)
    (show a - 2 ∈ Set.Ici 0 by change 0 ≤ _; linarith)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  have hm : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • (a - 2) = a - 1 := by
    simp only [smul_eq_mul]
    ring
  rw [hm] at h
  simp only [smul_eq_mul] at h
  linarith

private lemma laplace_moment (b : ℝ) (hb : 0 < b) (k : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-(b * t))) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0 : ℝ), t ^ k * Real.exp (-(b * t))) =
      (Nat.factorial k : ℝ) / b ^ (k + 1) := by
  constructor
  · have h : IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-t)) (Set.Ioi 0) := by
      simpa only [add_sub_cancel_right, Real.rpow_natCast, mul_comm] using
        Real.GammaIntegral_convergent (show 0 < (k : ℝ) + 1 by positivity)
    have hcomp := (integrableOn_Ioi_comp_mul_left_iff
      (fun t : ℝ => t ^ k * Real.exp (-t)) 0 hb).2 (by simpa only [mul_zero] using h)
    have hc : IntegrableOn (fun t : ℝ => b⁻¹ ^ k *
        ((b * t) ^ k * Real.exp (-(b * t)))) (Set.Ioi 0) := hcomp.const_mul (b⁻¹ ^ k)
    refine hc.congr_fun (fun t _ => ?_) measurableSet_Ioi
    dsimp only
    rw [mul_pow]
    have hx : b⁻¹ ^ k * b ^ k = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hb.ne', one_pow]
    calc
      _ = (b⁻¹ ^ k * b ^ k) * (t ^ k * Real.exp (-(b * t))) := by ring
      _ = _ := by rw [hx, one_mul]
  · have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
      (show 0 < (k : ℝ) + 1 by positivity) hb
    simp only [add_sub_cancel_right, Real.rpow_natCast, Real.Gamma_nat_eq_factorial] at h
    rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by simp, Real.rpow_natCast] at h
    simpa only [one_div, mul_one, inv_pow, div_eq_mul_inv, mul_comm] using h

private lemma kernel_transform (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 < β) :
    IntegrableOn (fun t => cardyKernel α t * Real.exp (-2 * Real.pi * β * t))
      (Set.Ioi 0) ∧
    2 * Real.pi * (∫ t in Set.Ioi (0 : ℝ),
      cardyKernel α t * Real.exp (-2 * Real.pi * β * t)) =
        β⁻¹ * Real.exp (2 * Real.pi * α / β) := by
  let b := 2 * Real.pi * β
  let z := 4 * Real.pi ^ 2 * α
  let μ := volume.restrict (Set.Ioi (0 : ℝ))
  let F := fun k t => seriesTerm z k * t ^ k * Real.exp (-(b * t))
  have hb : 0 < b := by dsimp [b]; positivity
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hFi (k : ℕ) : Integrable (F k) μ := by
    simpa only [F, mul_assoc] using (laplace_moment b hb k).1.const_mul (seriesTerm z k)
  have hFn (k : ℕ) : 0 ≤ᵐ[μ] F k := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have ht₀ : 0 ≤ t := ht.le
    dsimp [F, seriesTerm]
    positivity
  have hFint (k : ℕ) : (∫ t, F k t ∂μ) =
      b⁻¹ * ((z / b) ^ k / (Nat.factorial k : ℝ)) := by
    dsimp [F, μ]
    simp_rw [mul_assoc]
    rw [integral_const_mul, (laplace_moment b hb k).2]
    dsimp [seriesTerm]
    have hk : (Nat.factorial k : ℝ) ≠ 0 := by positivity
    simp only [div_pow, pow_succ]
    field_simp
  have hsum : Summable (fun k => ∫ t, F k t ∂μ) := by
    simp_rw [hFint]
    exact (Real.summable_pow_div_factorial (z / b)).mul_left b⁻¹
  have hFs : ∀ᵐ t ∂μ, Summable (fun k => F k t) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have hs := (series_summable (z * t) (mul_nonneg hz ht.le)).mul_right
      (Real.exp (-(b * t)))
    convert hs using 1
    ext k
    simp only [F, seriesTerm, mul_pow]
    ring
  have hFeq : (fun t => ∑' k, F k t) =ᵐ[μ]
      (fun t => cardyKernel α t * Real.exp (-2 * Real.pi * β * t)) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    rw [kernel_series α t hα ht.le, ← tsum_mul_right]
    apply tsum_congr
    intro k
    dsimp [F, z, b, seriesTerm]
    rw [mul_pow]
    rw [show -(2 * Real.pi * β * t) = -2 * Real.pi * β * t by ring]
    ring
  have hFnonneg : 0 ≤ᵐ[μ] (fun t => ∑' k, F k t) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    apply tsum_nonneg
    intro k
    have ht₀ : 0 ≤ t := ht.le
    dsimp [F, seriesTerm]
    positivity
  have hFmeas : AEStronglyMeasurable (fun t => ∑' k, F k t) μ :=
    AEStronglyMeasurable.tsum (fun k => (hFi k).1)
  have hFin : Integrable (fun t => ∑' k, F k t) μ := by
    refine ⟨hFmeas, (hasFiniteIntegral_iff_ofReal hFnonneg).2 ?_⟩
    have he : (fun t => ENNReal.ofReal (∑' k, F k t)) =ᵐ[μ]
        (fun t => ∑' k, ENNReal.ofReal (F k t)) := by
      filter_upwards [hFs, self_mem_ae_restrict measurableSet_Ioi] with t hs ht
      apply ENNReal.ofReal_tsum_of_nonneg _ hs
      intro k
      have ht₀ : 0 ≤ t := ht.le
      dsimp [F, seriesTerm]
      positivity
    rw [lintegral_congr_ae he, lintegral_tsum
      (fun k => (hFi k).1.aemeasurable.ennreal_ofReal)]
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (hFi _) (hFn _)]
    exact hsum.tsum_ofReal_lt_top
  constructor
  · exact hFin.congr hFeq
  · have hn : Summable (fun k => ∫ t, ‖F k t‖ ∂μ) := by
      convert hsum using 1
      ext k
      apply integral_congr_ae
      filter_upwards [hFn k] with t ht
      exact Real.norm_of_nonneg ht
    have hi := integral_tsum_of_summable_integral_norm hFi hn
    rw [integral_congr_ae hFeq] at hi
    simp_rw [hFint] at hi
    rw [tsum_mul_left, (exp_series (z / b)).tsum_eq] at hi
    change 2 * Real.pi * _ = _
    rw [← hi]
    have he : z / b = 2 * Real.pi * α / β := by
      dsimp [z, b]
      field_simp
      ring
    rw [he]
    dsimp [b]
    field_simp

private lemma density_transform (c : ℝ) (hc : 40 ≤ c) (β : ℝ) (hβ : 0 < β) :
    IntegrableOn (fun t => cardyDensity c t * Real.exp (-2 * Real.pi * β * t))
      (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0 : ℝ), cardyDensity c t * Real.exp (-2 * Real.pi * β * t)) =
      β⁻¹ * Real.exp (2 * Real.pi * ((c - 1) / 12) / β) *
        (1 - Real.exp (-2 * Real.pi / β)) ^ 2 := by
  let a := (c - 1) / 12
  have ha : 2 ≤ a := by dsimp [a]; linarith
  have h₀ := kernel_transform a β (by linarith) hβ
  have h₁ := kernel_transform (a - 1) β (by linarith) hβ
  have h₂ := kernel_transform (a - 2) β (by linarith) hβ
  have he (t : ℝ) : cardyDensity c t * Real.exp (-2 * Real.pi * β * t) =
      2 * Real.pi * (cardyKernel a t * Real.exp (-2 * Real.pi * β * t) -
        2 * (cardyKernel (a - 1) t * Real.exp (-2 * Real.pi * β * t)) +
        cardyKernel (a - 2) t * Real.exp (-2 * Real.pi * β * t)) := by
    dsimp [cardyDensity, cardyWeight, a]
    ring
  constructor
  · have hi : IntegrableOn (fun t => 2 * Real.pi *
        (cardyKernel a t * Real.exp (-2 * Real.pi * β * t) -
          2 * (cardyKernel (a - 1) t * Real.exp (-2 * Real.pi * β * t)) +
          cardyKernel (a - 2) t * Real.exp (-2 * Real.pi * β * t))) (Set.Ioi 0) :=
      ((h₀.1.sub (h₁.1.const_mul 2)).add h₂.1).const_mul (2 * Real.pi)
    exact hi.congr_fun (fun t _ => (he t).symm) measurableSet_Ioi
  · have hscaled : IntegrableOn (fun t =>
        2 * (cardyKernel (a - 1) t * Real.exp (-2 * Real.pi * β * t))) (Set.Ioi 0) :=
      h₁.1.const_mul 2
    have hsub : IntegrableOn (fun t => cardyKernel a t * Real.exp (-2 * Real.pi * β * t) -
        2 * (cardyKernel (a - 1) t * Real.exp (-2 * Real.pi * β * t))) (Set.Ioi 0) :=
      h₀.1.sub hscaled
    simp_rw [he]
    rw [integral_const_mul, integral_add hsub h₂.1,
      integral_sub h₀.1 hscaled, integral_const_mul]
    rw [show 2 * Real.pi * ((∫ t in Set.Ioi (0 : ℝ),
        cardyKernel a t * Real.exp (-2 * Real.pi * β * t)) -
        2 * (∫ t in Set.Ioi (0 : ℝ),
          cardyKernel (a - 1) t * Real.exp (-2 * Real.pi * β * t)) +
        (∫ t in Set.Ioi (0 : ℝ),
          cardyKernel (a - 2) t * Real.exp (-2 * Real.pi * β * t))) =
      2 * Real.pi * (∫ t in Set.Ioi (0 : ℝ),
        cardyKernel a t * Real.exp (-2 * Real.pi * β * t)) -
      2 * (2 * Real.pi * (∫ t in Set.Ioi (0 : ℝ),
        cardyKernel (a - 1) t * Real.exp (-2 * Real.pi * β * t))) +
      2 * Real.pi * (∫ t in Set.Ioi (0 : ℝ),
        cardyKernel (a - 2) t * Real.exp (-2 * Real.pi * β * t)) by ring]
    rw [h₀.2, h₁.2, h₂.2]
    change _ = β⁻¹ * Real.exp (2 * Real.pi * a / β) * _
    rw [show 2 * Real.pi * (a - 1) / β =
        2 * Real.pi * a / β + -2 * Real.pi / β by ring,
      show 2 * Real.pi * (a - 2) / β =
        (2 * Real.pi * a / β + -2 * Real.pi / β) + -2 * Real.pi / β by ring]
    simp only [Real.exp_add]
    ring

private lemma weight_lower_bound (c : ℝ) (hc : 40 ≤ c) (t : ℝ) (ht : 0 ≤ t) :
    8 * Real.pi ^ 4 * t ^ 2 ≤ cardyWeight c t := by
  let a := (c - 1) / 12
  have ha : 2 ≤ a := by dsimp [a]; linarith
  have ha₀ : 0 ≤ a := by linarith
  have ha₁ : 0 ≤ a - 1 := by linarith
  have ha₂ : 0 ≤ a - 2 := by linarith
  have h₀ := series_summable (4 * Real.pi ^ 2 * a * t) (by positivity)
  have h₁ := series_summable (4 * Real.pi ^ 2 * (a - 1) * t) (by positivity)
  have h₂ := series_summable (4 * Real.pi ^ 2 * (a - 2) * t) (by positivity)
  let f := fun k => seriesTerm (4 * Real.pi ^ 2 * a * t) k -
    2 * seriesTerm (4 * Real.pi ^ 2 * (a - 1) * t) k +
    seriesTerm (4 * Real.pi ^ 2 * (a - 2) * t) k
  have hf : Summable f := (h₀.sub (h₁.mul_left 2)).add h₂
  have hf₀ (k : ℕ) : 0 ≤ f k := by
    have he : f k = (4 * Real.pi ^ 2 * t) ^ k / (Nat.factorial k : ℝ) ^ 2 *
        (a ^ k - 2 * (a - 1) ^ k + (a - 2) ^ k) := by
      dsimp [f, seriesTerm]
      rw [show 4 * Real.pi ^ 2 * a * t = (4 * Real.pi ^ 2 * t) * a by ring,
        show 4 * Real.pi ^ 2 * (a - 1) * t = (4 * Real.pi ^ 2 * t) * (a - 1) by ring,
        show 4 * Real.pi ^ 2 * (a - 2) * t = (4 * Real.pi ^ 2 * t) * (a - 2) by ring]
      simp only [mul_pow]
      ring
    rw [he]
    exact mul_nonneg (by positivity) (power_second_difference a ha k)
  have hw : cardyWeight c t = ∑' k, f k := by
    change cardyKernel a t - 2 * cardyKernel (a - 1) t + cardyKernel (a - 2) t = _
    rw [kernel_series a t ha₀ ht, kernel_series (a - 1) t ha₁ ht,
      kernel_series (a - 2) t ha₂ ht, ← tsum_mul_left,
      ← h₀.tsum_sub (h₁.mul_left 2), ← (h₀.sub (h₁.mul_left 2)).tsum_add h₂]
  have hquad : f 2 = 8 * Real.pi ^ 4 * t ^ 2 := by
    norm_num [f, seriesTerm]
    ring
  rw [hw, ← hquad]
  exact hf.le_tsum 2 (fun k _ => hf₀ k)

private lemma kernel_zero (α : ℝ) : cardyKernel α 0 = 1 := by
  unfold cardyKernel MetaMathlibExt.modifiedBesselI_zero MetaMathlibExt.modifiedBesselI
  rw [tsum_eq_single 0]
  · simp [MetaMathlibExt.modifiedBesselI_term]
  · intro k hk
    have h : 2 * k ≠ 0 := Nat.mul_ne_zero (by decide) hk
    simp [MetaMathlibExt.modifiedBesselI_term, h]

private lemma weight_zero (c : ℝ) : cardyWeight c 0 = 0 := by
  norm_num [cardyWeight, kernel_zero]

private lemma weight_positive (c : ℝ) (hc : 40 ≤ c) (t : ℝ) (ht : 0 < t) :
    0 < cardyWeight c t := by
  have h : 0 < 8 * Real.pi ^ 4 * t ^ 2 := by positivity
  exact h.trans_le (weight_lower_bound c hc t ht.le)

private lemma mass_eq {𝕜 : Type*} [RCLike 𝕜] (c : ℝ) (hc : 40 ≤ c) (g : ℝ → 𝕜)
    (hg : IntegrableOn (fun t => ‖g t‖ * cardyWeight c t) (Set.Ioi 0)) :
    cardyMass c g = ENNReal.ofReal (∫ t in Set.Ioi (0 : ℝ), ‖g t‖ * cardyWeight c t) := by
  apply (ofReal_integral_eq_lintegral_ofReal hg _).symm
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
  exact mul_nonneg (norm_nonneg _) (weight_positive c hc t ht).le

/-- **The Cardy weight and its transforms.** For `c ≥ 40`, put `a = (c - 1) / 12`. The Bessel kernel
has Laplace transform `β⁻¹ exp (2π α / β)` with normalization `2π`, and the Cardy density has
transform `β⁻¹ exp (2π a / β) (1 - exp (-2π / β))²`, without another normalization factor. For
`β > 0`, the functions `t ↦ K_α(t) exp (−2πβt)` (for `α ≥ 0`) and `t ↦ ρ_c(t) exp (−2πβt)` are
absolutely integrable on `(0, ∞)`. Their integrals there, multiplied by `2π` for the kernel only,
have the values above. The weight is at least `8π⁴t²` on the nonnegative half-line, vanishes at
zero, and is strictly positive for `t > 0`.

For real or complex test functions, the weighted mass is the nonnegative extended integral of
`‖g(t)‖ V(t)`; when this integrand is integrable, it equals the corresponding real integral.
Half-line integrals use `(0, ∞)`.

Equations (2.11)–(2.13) give the transform formulas and the weight bound. The cited passage does not
prove the extended-integral comparison for real or complex test functions; that is an additional
target here.

Source: Claude (Anthropic), *The spinless modular bootstrap at large central charge*, version 1
(November 2026), §2.4, equations (2.11)–(2.13), p. 11, an unrefereed preprint,
https://hexagonmath.org/pdf/2611.00174v1#page=11. -/
public theorem cardyWeight_laplaceTransforms {𝕜 : Type*} [RCLike 𝕜]
    (c : ℝ) (hc : 40 ≤ c) :
    let a := (c - 1) / 12
    (∀ (α β : ℝ), 0 ≤ α → 0 < β →
      IntegrableOn (fun t => cardyKernel α t * Real.exp (-2 * Real.pi * β * t))
        (Set.Ioi 0) ∧
      2 * Real.pi * (∫ t in Set.Ioi (0 : ℝ),
        cardyKernel α t * Real.exp (-2 * Real.pi * β * t)) =
          β⁻¹ * Real.exp (2 * Real.pi * α / β)) ∧
    (∀ (β : ℝ), 0 < β →
      IntegrableOn (fun t => cardyDensity c t * Real.exp (-2 * Real.pi * β * t))
        (Set.Ioi 0) ∧
      (∫ t in Set.Ioi (0 : ℝ), cardyDensity c t * Real.exp (-2 * Real.pi * β * t)) =
        β⁻¹ * Real.exp (2 * Real.pi * a / β) * (1 - Real.exp (-2 * Real.pi / β)) ^ 2) ∧
    (∀ (t : ℝ), 0 ≤ t → 8 * Real.pi ^ 4 * t ^ 2 ≤ cardyWeight c t) ∧
    cardyWeight c 0 = 0 ∧
    (∀ (t : ℝ), 0 < t → 0 < cardyWeight c t) ∧
    (∀ (g : ℝ → 𝕜), IntegrableOn (fun t => ‖g t‖ * cardyWeight c t) (Set.Ioi 0) →
      cardyMass c g = ENNReal.ofReal (∫ t in Set.Ioi (0 : ℝ), ‖g t‖ * cardyWeight c t))
    := by
  exact ⟨kernel_transform, density_transform c hc, weight_lower_bound c hc,
    weight_zero c, weight_positive c hc, mass_eq c hc⟩

end

end WantedExt.Physics
