/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Moments.Basic
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import MathlibExt.MeasureTheory.Measure.MomentDeterminacy

/-! # Scale functions after an exponential change of measure -/

open MeasureTheory Set Filter Real
open scoped Topology

namespace ProbabilityTheory

private noncomputable abbrev halfLine : Measure ℝ := volume.restrict (Ici 0)

-- Turn the Laplace transform on an arithmetic progression into ordinary moments on [0,1].
private lemma damped_eq {f g : ℝ → ℝ} (hf : Integrable f halfLine) (hg : Integrable g halfLine)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x)
    (h : ∀ n : ℕ, (∫ x, exp (-(n : ℝ) * x) * f x ∂halfLine) =
      ∫ x, exp (-(n : ℝ) * x) * g x ∂halfLine) : f =ᵐ[halfLine] g := by
  let e := fun x : ℝ ↦ exp (-x)
  let μ := fun (u : ℝ → ℝ) ↦ halfLine.withDensity fun x ↦ ENNReal.ofReal (u x)
  have he : Measurable e := by dsimp [e]; fun_prop
  have supp (u : ℝ → ℝ) : (μ u).map e (Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.map_apply he measurableSet_Icc.compl]
    apply (withDensity_absolutelyContinuous ..)
    rw [Measure.restrict_apply (he measurableSet_Icc.compl)]
    convert measure_empty (μ := (volume : Measure ℝ)) using 1
    congr 1
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx, hx₀⟩; exact hx ⟨(exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr hx₀)⟩
  have moments (u : ℝ → ℝ) (hu : Integrable u halfLine) (hu₀ : ∀ x, 0 ≤ u x) (n : ℕ) :
      (∫ y, y ^ n ∂(μ u).map e) = ∫ x, exp (-(n : ℝ) * x) * u x ∂halfLine := by
    rw [integral_map he.aemeasurable (by fun_prop)]
    dsimp only [μ]
    rw [integral_withDensity_eq_integral_toReal_smul₀ hu.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]; apply integral_congr_ae
    filter_upwards with x
    simp only [e, ENNReal.toReal_ofReal (hu₀ x), smul_eq_mul, ← Real.exp_nat_mul]
    rw [mul_neg, neg_mul, mul_comm]
  let : IsFiniteMeasure (μ f) := isFiniteMeasure_withDensity_ofReal hf.2
  let : IsFiniteMeasure (μ g) := isFiniteMeasure_withDensity_ofReal hg.2
  have pushed := ext_of_forall_integral_pow_eq_of_compl_Icc (supp f) (supp g)
    (fun n ↦ (moments f hf hf₀ n).trans ((h n).trans (moments g hg hg₀ n).symm))
  have back (u : ℝ → ℝ) : ((μ u).map e).map (fun y ↦ -Real.log y) = μ u := by
    rw [Measure.map_map (by fun_prop) he]; simp [e, Function.comp_def]
  have equal : μ f = μ g := by rw [← back f, pushed, back]
  have hd := (withDensity_eq_iff_of_sigmaFinite hf.aemeasurable.ennreal_ofReal
    hg.aemeasurable.ennreal_ofReal).mp equal
  filter_upwards [hd] with x hx using (ENNReal.ofReal_eq_ofReal_iff (hf₀ x) (hg₀ x)).mp hx

private lemma right_eq {f g : ℝ → ℝ} (h : f =ᵐ[halfLine] g) {x : ℝ} (hx : 0 ≤ x)
    (hf : ContinuousWithinAt f (Ici x) x) (hg : ContinuousWithinAt g (Ici x) x) : f x = g x := by
  apply tendsto_nhds_unique_of_frequently_eq hf hg
  refine frequently_iff.mpr fun {U} hU ↦ ?_
  obtain ⟨b, hb, sub⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp hU
  by_contra! hn
  have zero : volume (Ioo x b) = 0 := by
    apply measure_mono_null _ (ae_iff.mp ((ae_restrict_iff' measurableSet_Ici).mp h))
    intro y hy; exact fun p ↦ hn y (sub (Ioo_subset_Ico_self hy)) (p (hx.trans hy.1.le))
  exact (isOpen_Ioo.measure_ne_zero _ (Set.nonempty_Ioo.mpr hb)) zero

/-- **Identification from shifted scale transforms.** Suppose $\psi(c)=q$. If $W$ is the
$q$-scale function for $\psi$ and $V$ the zero-scale function for
$\psi_c(\theta)=\psi(\theta+c)-\psi(c)$, then $W(x)=e^{cx}V(x)$ on the whole real line.
The defining transforms are taken for $\beta>c$ and $\gamma>0$, respectively. Both functions
are nonnegative, vanish below zero and are right-continuous on the nonnegative half-line.

Source: A. Kuznetsov, A. E. Kyprianou and V. Rivero, *The theory of scale functions for
spectrally negative Lévy processes*, [Definition 1.1, (2.11)–(2.12), and Lemma 3.7](https://arxiv.org/pdf/1104.1280v1),
pp. 4–5, 16 and 36–37. The source treats Lévy exponents; the transform implication
also applies to abstract real exponent data and is proved here. -/
public theorem scaleFunction_eq_exp_mul_of_tilt {ψ W V : ℝ → ℝ} {q c : ℝ} (hc : ψ c = q)
    (hW₀ : ∀ x, 0 ≤ W x) (hV₀ : ∀ x, 0 ≤ V x)
    (hneg : ∀ x < 0, W x = 0 ∧ V x = 0)
    (hr : ∀ x, 0 ≤ x → ContinuousWithinAt W (Ici x) x ∧ ContinuousWithinAt V (Ici x) x)
    (hW : ∀ β > c, IntegrableOn (fun x ↦ exp (-β * x) * W x) (Ici 0) ∧
      (∫ x in Ici (0 : ℝ), exp (-β * x) * W x) = (ψ β - q)⁻¹)
    (hV : ∀ γ > 0, IntegrableOn (fun x ↦ exp (-γ * x) * V x) (Ici 0) ∧
      (∫ x in Ici (0 : ℝ), exp (-γ * x) * V x) = (ψ (γ + c) - ψ c)⁻¹) :
    ∀ x : ℝ, W x = exp (c * x) * V x := by
  let f := fun x ↦ exp (-(c + 1) * x) * W x
  let g := fun x ↦ exp (-(1 : ℝ) * x) * V x
  have eqn : f =ᵐ[halfLine] g := by
    apply damped_eq (hW (c + 1) (by linarith)).1 (hV 1 zero_lt_one).1
      (fun x ↦ mul_nonneg (exp_pos _).le (hW₀ x)) (fun x ↦ mul_nonneg (exp_pos _).le (hV₀ x))
    intro n
    have comb (a b : ℝ) (u : ℝ → ℝ) (x : ℝ) :
        exp (-a * x) * (exp (-b * x) * u x) = exp (-(a + b) * x) * u x := by
      rw [← mul_assoc, ← exp_add]; congr 2; ring
    simp only [comb]
    rw [(hW ((n : ℝ) + (c + 1)) (by linarith [Nat.cast_nonneg (α := ℝ) n])).2,
      (hV ((n : ℝ) + 1) (by positivity)).2, hc,
      show (n : ℝ) + (c + 1) = n + 1 + c by ring]
  intro x; by_cases hx : 0 ≤ x
  · obtain ⟨h₁, h₂⟩ := hr x hx
    have cf : Continuous (fun y : ℝ ↦ exp (-(c + 1) * y)) := by fun_prop
    have cg : Continuous (fun y : ℝ ↦ exp (-(1 : ℝ) * y)) := by fun_prop
    have e := right_eq eqn hx (cf.continuousWithinAt.mul h₁) (cg.continuousWithinAt.mul h₂)
    have split : exp (-(1 : ℝ) * x) = exp (-(c + 1) * x) * exp (c * x) := by
      rw [← exp_add]; congr 1; ring
    dsimp only [f, g] at e; rw [split, mul_assoc] at e
    exact mul_left_cancel₀ (exp_pos _).ne' e
  · obtain ⟨hw, hv⟩ := hneg x (lt_of_not_ge hx); rw [hw, hv, mul_zero]

/-- **The $q$-scale function under exponential tilting.** Let $P$ be the law of a unit-time
increment with log moment-generating function $\psi$ finite on $[c,\infty)$ and $\psi(c)=q$.
Tilt $P$ by the weight $e^{cx}$ to obtain $P^c$. If $W$ has scale transform
$1/(\psi(\beta)-q)$ for $\beta>c$ and $V$
has zero-scale transform $1/\psi_c(\gamma)$ for $\gamma>0$ under $P^c$, then
$W(x)=e^{cx}V(x)$ everywhere, including at zero. Both scale functions vanish below zero and
are nonnegative and right-continuous on the nonnegative half-line.

Source: A. Kuznetsov, A. E. Kyprianou and V. Rivero, *The theory of scale functions for
spectrally negative Lévy processes*, [§2, (2.2)–(2.3) and (2.11)–(2.12)](https://arxiv.org/pdf/1104.1280v1#page=14),
pp. 14 and 16, for the change of measure and scale identity with $c=\Phi(q)$; see also Lemma 3.7,
(3.9), pp. 36–37. The implication for arbitrary unit-time laws with the indicated transforms
is proved here. -/
public theorem scaleFunction_esscher_tilt (P : Measure ℝ) [IsProbabilityMeasure P]
    {W V : ℝ → ℝ} {q c : ℝ} (hc : cgf id P c = q)
    (hm : ∀ β ≥ c, Integrable (fun x ↦ exp (β * x)) P)
    (hW₀ : ∀ x, 0 ≤ W x) (hV₀ : ∀ x, 0 ≤ V x)
    (hneg : ∀ x < 0, W x = 0 ∧ V x = 0)
    (hr : ∀ x, 0 ≤ x → ContinuousWithinAt W (Ici x) x ∧ ContinuousWithinAt V (Ici x) x)
    (hW : ∀ β > c, IntegrableOn (fun x ↦ exp (-β * x) * W x) (Ici 0) ∧
      (∫ x in Ici (0 : ℝ), exp (-β * x) * W x) = (cgf id P β - q)⁻¹)
    (hV : ∀ γ > 0, IntegrableOn (fun x ↦ exp (-γ * x) * V x) (Ici 0) ∧
      (∫ x in Ici (0 : ℝ), exp (-γ * x) * V x) = (cgf id (P.tilted (c * ·)) γ)⁻¹) :
    ∀ x : ℝ, W x = exp (c * x) * V x := by
  apply scaleFunction_eq_exp_mul_of_tilt hc hW₀ hV₀ hneg hr hW
  intro γ hγ
  obtain ⟨hi, h⟩ := hV γ hγ; refine ⟨hi, h.trans ?_⟩
  have shift : mgf id (P.tilted (c * ·)) γ = mgf id P (γ + c) / mgf id P c := by
    unfold mgf; rw [integral_tilted, ← integral_div]; apply integral_congr_ae
    filter_upwards with x; simp only [id_eq, smul_eq_mul, add_mul, exp_add]; ring
  have h₁ : 0 < mgf id P (γ + c) := mgf_pos (hm _ (by linarith))
  have h₂ : 0 < mgf id P c := mgf_pos (hm _ le_rfl)
  simp only [cgf, shift, log_div h₁.ne' h₂.ne']

end ProbabilityTheory
