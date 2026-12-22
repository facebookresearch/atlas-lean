/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.StieltjesTransform
public import Mathlib.Probability.Distributions.Cauchy
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Tactic

/-!
# Stieltjes inversion

At height $e>0$ the normalized imaginary part is the density of the original measure
smoothed by independent Cauchy noise of scale $e$. Coupling all scales with the same
standard Cauchy variable gives the inversion formula, without any moment assumption.
-/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology ComplexConjugate

namespace MeasureTheory

variable (μ : Measure ℝ) [IsFiniteMeasure μ]

private lemma im_kernel {e : ℝ} (he : 0 < e) (t : ℝ) :
    π⁻¹ * (resolventTransform μ ((t : ℂ) + e * Complex.I)).im =
      ∫ x, cauchyPDFReal x e.toNNReal t ∂μ := by
  let z := (t : ℂ) + e * Complex.I
  have hz : z ∉ (algebraMap ℝ ℂ) '' μ.support := by
    rintro ⟨x, _, hx⟩
    have := congrArg Complex.im hx
    simp [z] at this; linarith
  have hres (x : ℝ) : resolvent z x = ((x : ℂ) - z)⁻¹ := by simp [resolvent, Ring.inverse_eq_inv']
  have hi := integrable_resolvent (μ := μ) hz
  calc
    _ = ∫ x : ℝ, π⁻¹ * (resolvent z x).im ∂μ := by
      rw [integral_const_mul, resolventTransform_apply]
      exact congrArg (π⁻¹ * ·) (integral_im hi).symm
    _ = _ := by
      apply integral_congr_ae; filter_upwards with x
      rw [hres, Complex.inv_im, Complex.normSq_apply, cauchyPDFReal_def]
      simp [z, Real.coe_toNNReal e he.le, div_eq_mul_inv, pow_two]
      ring_nf

private lemma cauchy_affine {e : ℝ} (he : 0 < e) (x : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    (∫ t in s, cauchyPDFReal x e.toNNReal t) =
      ∫ y, s.indicator (1 : ℝ → ℝ) (x + e * y) ∂cauchyMeasure 0 1 := by
  let F := s.indicator (cauchyPDFReal x e.toNNReal)
  have hf (y : ℝ) : cauchyPDFReal 0 1 y * s.indicator (1 : ℝ → ℝ) (x + e * y) =
      e * F (x + e * y) := by
    classical
    by_cases h : x + e * y ∈ s
    · simp only [F, indicator_of_mem h, Pi.one_apply, mul_one, cauchyPDFReal_def',
        NNReal.coe_inv, Real.coe_toNNReal e he.le, NNReal.coe_one, sub_zero, inv_one, div_one,
        add_sub_cancel_left]
      field_simp
    · simp [F, h]
  rw [cauchyMeasure_of_scale_ne_zero 0 one_ne_zero, integral_withDensity_eq_integral_toReal_smul
    (measurable_cauchyPDF 0 1) (by exact .of_forall fun y ↦ ENNReal.ofReal_lt_top) _,
    ← integral_indicator hs]
  change (∫ t, F t) = ∫ y, (cauchyPDF 0 1 y).toReal * s.indicator 1 (x + e * y)
  simp_rw [cauchyPDF_def, ENNReal.toReal_ofReal (cauchyPDF_pos 0 one_ne_zero _).le, hf]
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun u ↦ F (x + u)) e,
    integral_add_left_eq_self, abs_of_pos (inv_pos.2 he), smul_eq_mul, mul_inv_cancel_left₀ he.ne']

private lemma joint_kernel {e : ℝ} (he : 0 < e) :
    Integrable (fun p : ℝ × ℝ ↦ cauchyPDFReal p.1 e.toNNReal p.2) (μ.prod volume) := by
  have he' : e.toNNReal ≠ 0 := (Real.toNNReal_pos.2 he).ne'
  have hm : Measurable (fun p : ℝ × ℝ ↦ cauchyPDFReal p.1 e.toNNReal p.2) := by
    simp only [cauchyPDFReal_def]; fun_prop
  apply (integrable_prod_iff hm.aestronglyMeasurable).2
  refine ⟨.of_forall fun x ↦ integrable_cauchyPDFReal x, ?_⟩
  simp only [Real.norm_eq_abs, abs_of_pos (cauchyPDF_pos _ he' _),
    integral_cauchyPDFReal_eq_one _ he']
  exact integrable_const 1

/-- **Cauchy smoothing of a finite measure.**
Let $\mu$ be a finite positive measure on $\mathbb R$ with Stieltjes transform
$S_\mu(z)=\int (x-z)^{-1}\,d\mu(x)$ for $z\notin\mathbb R$. For $e>0$, the function
$t\mapsto\pi^{-1}\Im S_\mu(t+ie)$ is integrable on $\mathbb R$. Its integral over any Borel set
is the mass of that set under the image of $\mu\otimes\mathrm{Cauchy}(0,1)$ by $(x,y)\mapsto x+ey$.

Source: Anderson, Guionnet and Zeitouni, *An Introduction to Random Matrices*,
[§2.4, proof of Theorem 2.4.3, (2.4.2), p. 44](https://cims.nyu.edu/~zeitouni/cupbook.pdf#page=58).
The independent-noise representation is written for a finite measure without normalization. -/
public theorem resolventTransform_cauchy_smoothing {e : ℝ} (he : 0 < e) (s : Set ℝ)
    (hs : MeasurableSet s) :
    Integrable (fun t : ℝ ↦ π⁻¹ * (resolventTransform μ ((t : ℂ) + e * Complex.I)).im) ∧
      π⁻¹ * (∫ t in s, (resolventTransform μ ((t : ℂ) + e * Complex.I)).im) =
        ((μ.prod (cauchyMeasure 0 1)).map (fun p ↦ p.1 + e * p.2)).real s := by
  let k (x t : ℝ) := cauchyPDFReal x e.toNNReal t
  have hint := joint_kernel μ he
  have hm : Integrable (fun t ↦ ∫ x, k x t ∂μ) := hint.integral_prod_right
  have hF : Integrable (fun p : ℝ × ℝ ↦ s.indicator (k p.1) p.2) (μ.prod volume) := by
    convert hint.indicator (hs.preimage measurable_snd) using 1
    funext p; by_cases h : p.2 ∈ s <;> simp [k, h]
  refine ⟨by simpa only [im_kernel μ he] using hm, ?_⟩
  let f := s.indicator (1 : ℝ → ℝ)
  have hf : Measurable f := measurable_const.indicator hs
  let g (p : ℝ × ℝ) := p.1 + e * p.2
  have hg : Measurable g := measurable_fst.add (measurable_const.mul measurable_snd)
  have hi : Integrable (fun p ↦ f (g p)) (μ.prod (cauchyMeasure 0 1)) := by
    simpa [f, ← Set.indicator_comp_right, Pi.one_def, Function.comp_def] using
      (integrable_const (1 : ℝ)).indicator (hs.preimage hg)
  calc
    _ = ∫ t in s, ∫ x, k x t ∂μ := by rw [← integral_const_mul]; simp only [im_kernel μ he, k]
    _ = ∫ t, ∫ x, s.indicator (k x) t ∂μ := by
      rw [← integral_indicator hs]; apply integral_congr_ae; filter_upwards with t
      by_cases h : t ∈ s <;> simp [h]
    _ = ∫ x, (∫ t : ℝ, s.indicator (k x) t) ∂μ :=
      (integral_integral_swap (f := fun x t ↦ s.indicator (k x) t) hF).symm
    _ = ∫ x, ∫ y, f (x + e * y) ∂cauchyMeasure 0 1 ∂μ := by
      simp only [k, integral_indicator hs, cauchy_affine he _ hs, f]
    _ = ∫ z, f (g z) ∂μ.prod (cauchyMeasure 0 1) := (integral_prod _ hi).symm
    _ = _ := by
      rw [← integral_map hg.aemeasurable hf.aestronglyMeasurable]
      exact integral_indicator_one hs

private lemma tendsto_smoothed_mass {s : Set ℝ} (hs : MeasurableSet s) (hbd : μ (frontier s) = 0) :
    Tendsto (fun e : ℝ ↦ ((μ.prod (cauchyMeasure 0 1)).map
      (fun p ↦ p.1 + e * p.2)).real s) (𝓝 0) (𝓝 (μ.real s)) := by
  let ν := cauchyMeasure 0 1
  let g (e : ℝ) (p : ℝ × ℝ) := p.1 + e * p.2
  have hg (e : ℝ) : Measurable (g e) := by dsimp [g]; fun_prop
  have hx : ∀ᵐ x ∂μ, x ∉ frontier s := by simpa only [ae_iff, not_not, ofPred_mem_eq] using hbd
  change Tendsto (fun e ↦ (((μ.prod ν).map (g e)) s).toReal) (𝓝 0) (𝓝 (μ s).toReal)
  simp_rw [Measure.map_apply (hg _) hs]
  apply (ENNReal.tendsto_toReal (measure_ne_top μ s)).comp
  rw [← (measurePreserving_fst (μ := μ) (ν := ν)).measure_preimage hs.nullMeasurableSet]
  apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (𝓝 0)
    (hs.preimage measurable_fst) (fun e ↦ hs.preimage (hg e))
  filter_upwards [Measure.quasiMeasurePreserving_fst (ν := ν) |>.ae hx] with p hp
  change ∀ᶠ e in 𝓝 (0 : ℝ), g e p ∈ s ↔ p.1 ∈ s
  have ht : Tendsto (fun e ↦ g e p) (𝓝 0) (𝓝 p.1) := by
    have hc : Continuous fun e ↦ g e p := by dsimp [g]; fun_prop
    simpa [g] using hc.tendsto 0
  rw [← Set.mem_compl_iff, compl_frontier_eq_union_interior] at hp
  rcases hp with hp | hp
  · exact (ht.eventually (mem_interior_iff_mem_nhds.mp hp)).mono fun _ he ↦
      iff_of_true he (interior_subset hp)
  · exact (ht.eventually (mem_interior_iff_mem_nhds.mp hp)).mono fun _ he ↦
      iff_of_false he (interior_subset hp)

omit [IsFiniteMeasure μ] in
private lemma boundary_jump (t e : ℝ) :
    (resolventTransform μ ((t : ℂ) + e * Complex.I) - resolventTransform μ
      ((t : ℂ) - e * Complex.I)) / (2 * Complex.I) =
        ((resolventTransform μ ((t : ℂ) + e * Complex.I)).im : ℂ) := by
  have hconj : resolventTransform μ ((t : ℂ) - e * Complex.I) =
      conj (resolventTransform μ ((t : ℂ) + e * Complex.I)) := by
    rw [resolventTransform_apply, resolventTransform_apply, ← integral_conj]
    apply integral_congr_ae; filter_upwards with x
    simp [resolvent, Ring.inverse_eq_inv', sub_eq_add_neg]
  rw [hconj, Complex.sub_conj]; push_cast; field_simp

/-- **Stieltjes inversion on continuity sets.** If $\mu$ is a finite positive measure on the
real line and $E$ is Borel with $\mu(\partial E)=0$, then $\mu(E)$ is the limit, as
$e\downarrow0$, of both $\pi^{-1}\int_E \Im S_\mu(t+ie)\,dt$ and
$\pi^{-1}\int_E (S_\mu(t+ie)-S_\mu(t-ie))/(2i)\,dt$, where
$S_\mu(z)=\int (x-z)^{-1}\,d\mu(x)$.

Source: Anderson, Guionnet and Zeitouni, *An Introduction to Random Matrices*,
[§2.4, Theorem 2.4.3, (2.4.1), p. 44](https://cims.nyu.edu/~zeitouni/cupbook.pdf#page=58).
The source states the formula for open intervals with atom-free endpoints; here the same two
limits hold on Borel sets with null boundary. -/
public theorem stieltjes_inversion {s : Set ℝ} (hs : MeasurableSet s) (hbd : μ (frontier s) = 0) :
    Tendsto (fun e : ℝ ↦ π⁻¹ * ∫ t : ℝ in s, (resolventTransform μ ((t : ℂ) + e * Complex.I)).im)
        (𝓝[>] 0) (𝓝 (μ.real s)) ∧
      Tendsto (fun e : ℝ ↦ (π : ℂ)⁻¹ * ∫ t : ℝ in s,
        (resolventTransform μ ((t : ℂ) + e * Complex.I) -
          resolventTransform μ ((t : ℂ) - e * Complex.I)) / (2 * Complex.I))
        (𝓝[>] 0) (𝓝 (μ.real s : ℂ)) := by
  have h := (tendsto_smoothed_mass μ hs hbd).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have him : Tendsto (fun e : ℝ ↦ π⁻¹ * ∫ t : ℝ in s,
      (resolventTransform μ ((t : ℂ) + e * Complex.I)).im) (𝓝[>] 0) (𝓝 (μ.real s)) := by
    apply h.congr'; filter_upwards [self_mem_nhdsWithin] with e he using
      ((resolventTransform_cauchy_smoothing μ he s hs).2).symm
  refine ⟨him, ?_⟩
  have hc := (Complex.continuous_ofReal.tendsto (μ.real s)).comp him
  simpa only [boundary_jump, integral_complex_ofReal, Function.comp_def, Complex.ofReal_mul,
    Complex.ofReal_inv] using hc

/-- **Stieltjes inversion on an open interval.**
Let $\mu$ be a finite positive measure on $\mathbb R$ with Stieltjes transform
$S_\mu(z)=\int (x-z)^{-1}\,d\mu(x)$ for $z\notin\mathbb R$. Let $a<b$ be real numbers with
$\mu(\{a\})=\mu(\{b\})=0$. As $e\downarrow0$, both
$\pi^{-1}\int_a^b \Im S_\mu(t+ie)\,dt$ and
$(2\pi i)^{-1}\int_a^b (S_\mu(t+ie)-S_\mu(t-ie))\,dt$ tend to $\mu((a,b))$.

Source: Anderson, Guionnet and Zeitouni, *An Introduction to Random Matrices*,
[§2.4, Theorem 2.4.3, (2.4.1), p. 44](https://cims.nyu.edu/~zeitouni/cupbook.pdf#page=58). -/
public theorem stieltjes_inversion_Ioo {a b : ℝ} (hab : a < b) (ha : μ {a} = 0) (hb : μ {b} = 0) :
    Tendsto (fun e : ℝ ↦ π⁻¹ * ∫ t : ℝ in Ioo a b,
      (resolventTransform μ ((t : ℂ) + e * Complex.I)).im) (𝓝[>] 0) (𝓝 (μ.real (Ioo a b))) ∧
    Tendsto (fun e : ℝ ↦ (π : ℂ)⁻¹ * ∫ t : ℝ in Ioo a b,
      (resolventTransform μ ((t : ℂ) + e * Complex.I) -
        resolventTransform μ ((t : ℂ) - e * Complex.I)) / (2 * Complex.I))
      (𝓝[>] 0) (𝓝 (μ.real (Ioo a b) : ℂ)) := by
  apply stieltjes_inversion μ measurableSet_Ioo
  rw [frontier_Ioo hab, ← singleton_union]; exact measure_union_null ha hb

end MeasureTheory
