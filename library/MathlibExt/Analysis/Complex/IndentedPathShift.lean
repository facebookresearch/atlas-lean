/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.RectilinearCycle

/-!
# Shifting a vertical line integral to an indented path

Let `c < σ` and `η, η' > 0`. The *indented path* `Δ` with apex `c` runs up the line `Re s = c` from
`c - i∞` to `c - iη'`, then along the segments `c - iη' → c - η - iη' → c - η + iη' → c + iη'`, and
then up the line from `c + iη'` to `c + i∞`. For `f` holomorphic on the region
`c ≤ Re s ≤ σ, |Im s| ≥ η'`, continuous on the boundary of `R₀ = [c - η, σ] × [-η', η']`,
integrable on the line `Re s = σ` and on the two half-lines of `Δ`, and tending to `0` uniformly on
the horizontal segments `[c, σ] ± iT` as `T → ∞`, the integral over the line `Re s = σ` equals the
integral over `Δ` plus the boundary integral over `R₀`
(`RectilinearRectangle.integral_vertical_eq_indentedPathIntegral_add_boundaryIntegral`).
-/

@[expose] public section

open Complex Set Filter MeasureTheory intervalIntegral
open scoped Interval Topology

namespace RectilinearRectangle

/-- The integral `∫_Δ f(s) ds` over the indented path `Δ` with apex `c`: the two half-lines
`{c + it : t ≤ -η'}` and `{c + it : t ≥ η'}` (where `ds = i dt`) and the segments
`c - iη' → c - η - iη'`, `c - η - iη' → c - η + iη'` and `c - η + iη' → c + iη'`. -/
noncomputable def indentedPathIntegral (f : ℂ → ℂ) (c η η' : ℝ) : ℂ :=
  I * ((∫ t in Iic (-η'), f (c + t * I)) + ∫ t in Ici η', f (c + t * I)) +
    (-(∫ x in (c - η)..c, f (x + ((-η' : ℝ) : ℂ) * I)) +
      I * (∫ y in (-η')..η', f (((c - η : ℝ) : ℂ) + y * I)) +
      ∫ x in (c - η)..c, f (x + η' * I))

-- Membership in the carrier of `ofBounds x₀ x₁ y₀ y₁` for `x₀ ≤ x₁`, `y₀ ≤ y₁`.
private lemma mem_carrier_ofBounds {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) {z : ℂ}
    (hz : z ∈ (ofBounds x₀ x₁ y₀ y₁).carrier) :
    x₀ ≤ z.re ∧ z.re ≤ x₁ ∧ y₀ ≤ z.im ∧ z.im ≤ y₁ := by
  rw [carrier, Complex.Rectangle, Complex.mem_reProdIm] at hz
  simp only [ofBounds_first_re, ofBounds_first_im, ofBounds_second_re, ofBounds_second_im,
    uIcc_of_le hx, uIcc_of_le hy, mem_Icc] at hz
  exact ⟨hz.1.1, hz.1.2, hz.2.1, hz.2.2⟩

/-- **Shifting a vertical line to an indented path.** Let `c < σ` and `η, η' > 0` be real numbers,
let `Δ` be the indented path with apex `c` (oriented upwards: the half-line from `c - i∞` to
`c - iη'`, the segments `c - iη' → c - η - iη' → c - η + iη' → c + iη'`, and the half-line from
`c + iη'` to `c + i∞`), and let `R₀ = [c - η, σ] × [-η', η']`. Let `f` be complex differentiable on
the region `{c ≤ Re s ≤ σ, |Im s| ≥ η'}` (for instance holomorphic on an open set containing it),
continuous on the boundary of `R₀`, integrable on the line `Re s = σ` and on the half-lines
`{c + it : |t| ≥ η'}`, and such that `sup_{c ≤ x ≤ σ} |f(x ± iT)| → 0` as `T → ∞`. Then
`(2πi)⁻¹ ∫_{(σ)} f(s) ds = (2πi)⁻¹ ∫_Δ f(s) ds + (2πi)⁻¹ ∮_{∂R₀} f(s) ds`.

The integral over the line `Re s = σ` is `∫ f(σ + it) i dt`; `∫_Δ` is
`RectilinearRectangle.indentedPathIntegral` and `∮_{∂R₀}` is the boundary integral over the
rectangle with corners `c - η - iη'` and `σ + iη'`.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.2, p. 315 (the path `Δ` and the shift of the
line of integration in the evaluation of `J(U)`). -/
theorem integral_vertical_eq_indentedPathIntegral_add_boundaryIntegral {f : ℂ → ℂ}
    {c σ η η' : ℝ} (hcσ : c < σ) (hη : 0 < η) (hη' : 0 < η')
    (hf : DifferentiableOn ℂ f {s : ℂ | c ≤ s.re ∧ s.re ≤ σ ∧ η' ≤ |s.im|})
    (hcont : ContinuousOn f ((Icc (c - η) σ ×ℂ {-η', η'}) ∪ ({c - η, σ} ×ℂ Icc (-η') η')))
    (hσ : Integrable fun t : ℝ => f (σ + t * I))
    (hc₁ : IntegrableOn (fun t : ℝ => f (c + t * I)) (Iic (-η')))
    (hc₂ : IntegrableOn (fun t : ℝ => f (c + t * I)) (Ici η'))
    (hdec : ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ x ∈ Icc c σ,
      ‖f (x + T * I)‖ ≤ ε ∧ ‖f (x + ((-T : ℝ) : ℂ) * I)‖ ≤ ε) :
    (2 * Real.pi * I)⁻¹ * (I * ∫ t : ℝ, f (σ + t * I)) =
      (2 * Real.pi * I)⁻¹ * indentedPathIntegral f c η η' +
        (2 * Real.pi * I)⁻¹ * (ofBounds (c - η) σ (-η') η').boundaryIntegral f := by
  rw [← mul_add]
  congr 1
  -- interval integrability on the pieces
  have hhor : ∀ y ∈ ({-η', η'} : Set ℝ), ∀ a b : ℝ, c - η ≤ a → a ≤ b → b ≤ σ →
      IntervalIntegrable (fun x : ℝ => f (x + y * I)) volume a b := by
    intro y hy a b ha hab hb
    refine (hcont.comp (by fun_prop) ?_).intervalIntegrable
    intro x hx
    left
    rw [Complex.mem_reProdIm]
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    refine ⟨?_, hy⟩
    rw [uIcc_of_le hab] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hσi : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ => f (σ + t * I)) volume a b :=
    fun a b => hσ.intervalIntegrable
  have hc₂i : ∀ T, η' ≤ T → IntervalIntegrable (fun t : ℝ => f (c + t * I)) volume η' T :=
    fun T hT => (hc₂.mono_set (by rw [uIcc_of_le hT]; exact Icc_subset_Ici_self)).intervalIntegrable
  have hc₁i : ∀ T, η' ≤ T → IntervalIntegrable (fun t : ℝ => f (c + t * I)) volume (-T) (-η') :=
    fun T hT => (hc₁.mono_set (by rw [uIcc_of_le (by linarith)]; exact Icc_subset_Iic_self)
      ).intervalIntegrable
  unfold indentedPathIntegral
  set SEG : ℂ := -(∫ x in (c - η)..c, f (x + ((-η' : ℝ) : ℂ) * I)) +
    I * (∫ y in (-η')..η', f (((c - η : ℝ) : ℂ) + y * I)) +
    ∫ x in (c - η)..c, f (x + η' * I) with hSEG
  set R0 : ℂ := (ofBounds (c - η) σ (-η') η').boundaryIntegral f with hR0
  -- the identity for a finite height `T`
  have key : ∀ T, η' ≤ T → I * ∫ t in (-T)..T, f (σ + t * I) =
      I * ((∫ t in (-T)..(-η'), f (c + t * I)) + ∫ t in η'..T, f (c + t * I)) + SEG + R0 +
        ((∫ x in c..σ, f (x + T * I)) - ∫ x in c..σ, f (x + ((-T : ℝ) : ℂ) * I)) := by
    intro T hT
    rw [hSEG, hR0]
    have hp : DifferentiableOn ℂ f (ofBounds c σ η' T).carrier := hf.mono fun z hz => by
      obtain ⟨h1, h2, h3, h4⟩ := mem_carrier_ofBounds hcσ.le hT hz
      exact ⟨h1, h2, h3.trans (le_abs_self _)⟩
    have hm : DifferentiableOn ℂ f (ofBounds c σ (-T) (-η')).carrier := hf.mono fun z hz => by
      obtain ⟨h1, h2, h3, h4⟩ := mem_carrier_ofBounds hcσ.le (by linarith) hz
      exact ⟨h1, h2, by rw [abs_of_neg (by linarith)]; linarith⟩
    have Bp := boundaryIntegral_eq_zero _ hp
    have Bm := boundaryIntegral_eq_zero _ hm
    simp only [boundaryIntegral, ofBounds_first_re, ofBounds_first_im, ofBounds_second_re,
      ofBounds_second_im, smul_eq_mul] at Bp Bm ⊢
    have s1 := integral_add_adjacent_intervals (hσi (-T) (-η')) (hσi (-η') T)
    have s2 := integral_add_adjacent_intervals (hσi (-η') η') (hσi η' T)
    have s3 := integral_add_adjacent_intervals
      (hhor (-η') (by simp) (c - η) c le_rfl (by linarith) hcσ.le)
      (hhor (-η') (by simp) c σ (by linarith) hcσ.le le_rfl)
    have s4 := integral_add_adjacent_intervals
      (hhor η' (by simp) (c - η) c le_rfl (by linarith) hcσ.le)
      (hhor η' (by simp) c σ (by linarith) hcσ.le le_rfl)
    rw [← s1, ← s2, ← s3, ← s4]
    linear_combination Bp + Bm
  -- the limit `T → ∞`
  have h1 : Tendsto (fun T : ℝ => I * ∫ t in (-T)..T, f (σ + t * I)) atTop
      (𝓝 (I * ∫ t : ℝ, f (σ + t * I))) :=
    (intervalIntegral_tendsto_integral hσ tendsto_neg_atTop_atBot tendsto_id).const_mul I
  have h2 : Tendsto (fun T : ℝ => ∫ t in (-T)..(-η'), f (c + t * I)) atTop
      (𝓝 (∫ t in Iic (-η'), f (c + t * I))) :=
    intervalIntegral_tendsto_integral_Iic (-η') hc₁ tendsto_neg_atTop_atBot
  have h3 : Tendsto (fun T : ℝ => ∫ t in η'..T, f (c + t * I)) atTop
      (𝓝 (∫ t in Ici η', f (c + t * I))) := by
    rw [integral_Ici_eq_integral_Ioi]
    exact intervalIntegral_tendsto_integral_Ioi η' (hc₂.mono_set Ioi_subset_Ici_self) tendsto_id
  have h4 : Tendsto (fun T : ℝ => (∫ x in c..σ, f (x + T * I)) -
      ∫ x in c..σ, f (x + ((-T : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpos : 0 < 2 * (σ - c) + 2 := by linarith
    obtain ⟨T₀, hT₀⟩ := hdec (ε / (2 * (σ - c) + 2)) (div_pos hε hpos)
    refine ⟨T₀, fun T hT => ?_⟩
    have hb : ∀ g : ℝ → ℂ, (∀ x ∈ Icc c σ, ‖g x‖ ≤ ε / (2 * (σ - c) + 2)) →
        ‖∫ x in c..σ, g x‖ ≤ ε / (2 * (σ - c) + 2) * (σ - c) := fun g hg => by
      have := norm_integral_le_of_norm_le_const (a := c) (b := σ)
        (C := ε / (2 * (σ - c) + 2)) (f := g)
        (fun x hx => hg x (by rw [uIoc_of_le hcσ.le] at hx; exact ⟨hx.1.le, hx.2⟩))
      rwa [abs_of_pos (by linarith)] at this
    have e1 := hb _ fun x hx => (hT₀ T hT x hx).1
    have e2 := hb _ fun x hx => (hT₀ T hT x hx).2
    rw [dist_zero_right]
    calc _ ≤ ‖∫ x in c..σ, f (x + T * I)‖ + ‖∫ x in c..σ, f (x + ((-T : ℝ) : ℂ) * I)‖ :=
          norm_sub_le _ _
      _ ≤ 2 * (ε / (2 * (σ - c) + 2) * (σ - c)) := by linarith
      _ < ε := by
          rw [div_mul_eq_mul_div, mul_div_assoc', div_lt_iff₀ hpos]
          nlinarith
  have hR : Tendsto (fun T : ℝ =>
      I * ((∫ t in (-T)..(-η'), f (c + t * I)) + ∫ t in η'..T, f (c + t * I)) + SEG + R0 +
        ((∫ x in c..σ, f (x + T * I)) - ∫ x in c..σ, f (x + ((-T : ℝ) : ℂ) * I))) atTop
      (𝓝 (I * ((∫ t in Iic (-η'), f (c + t * I)) + ∫ t in Ici η', f (c + t * I)) + SEG + R0 + 0)) :=
    ((((h2.add h3).const_mul I).add tendsto_const_nhds).add tendsto_const_nhds).add h4
  rw [add_zero] at hR
  exact tendsto_nhds_unique (h1.congr' (eventually_ge_atTop η' |>.mono fun T hT => key T hT)) hR

end RectilinearRectangle
