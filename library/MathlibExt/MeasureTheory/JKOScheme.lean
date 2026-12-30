/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Diffusion.JKOStep
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Measure.TightNormed
import MathlibExt.InformationTheory.DonskerVaradhan
import MathlibExt.InformationTheory.DonskerVaradhanBoundedContinuous
import MathlibExt.InformationTheory.DonskerVaradhanSubgaussian
import MathlibExt.MeasureTheory.OptimalTransport.Existence

/-!
# Convergence of the JKO scheme to the Fokker–Planck equation

`MathlibExt.Probability.Diffusion.JKOSchemeWanted.tendsto_jko_fokkerPlanck` proves that the
piecewise-constant interpolations of the Jordan–Kinderlehrer–Otto scheme converge, as the time step
tends to zero, to a smooth solution of the Fokker–Planck equation
`∂ₜρ = div(ρ ∇Ψ) + β⁻¹ Δρ`.

The assumptions on the potential are: `Ψ` is `C^∞`, `Ψ ≥ 0`, and `|∇Ψ(x)| ≤ C (Ψ(x) + 1)` for some
constant `C`. The inverse temperature satisfies `β > 0`, and the initial law is admissible with
finite free energy. The space `E` is any finite-dimensional real inner product space with its
Lebesgue measure.

## Structure of the proof

* *Bounds.* Comparing consecutive steps and using that the relative entropy with respect to a
  Gaussian law is nonnegative bounds the second moments, the potential energies and the sum of the
  squared Wasserstein costs, on every bounded time interval.
* *Weak equation.* Pushing a step forward by `y ↦ y + ε f(y) v` gives its Euler–Lagrange equation.
  A Taylor expansion then shows that each step solves the weak equation up to its squared cost.
* *Limits.* By Prokhorov's theorem the interpolations converge narrowly along every ultrafilter
  finer than `h ↓ 0`, at all times at once, and the limit solves the weak equation. A bound on the
  relative entropy upgrades narrow convergence to convergence against bounded measurable functions.
* *Regularity.* The space-time Fourier transform of the limit, localized by smooth cutoffs, decays
  faster than every power, by induction on the order of decay. Fourier inversion gives a smooth
  density.
* *Initial value.* As `t ↓ 0`, the relative entropy of the limit with respect to a reference law is
  asymptotically at most that of the initial law, so Pinsker's inequality for a tilted reference
  law gives convergence in `L¹`.
* *Uniqueness.* Two such solutions with the same initial value agree: a smooth approximation of the
  absolute value of their difference, multiplied by a large cutoff, has an integral which grows
  arbitrarily slowly. All ultrafilter limits therefore coincide, which gives convergence.

## Main results

* `MathlibExt.Probability.Diffusion.JKOSchemeWanted.tendsto_jko_fokkerPlanck`: convergence of the
  JKO scheme to the Fokker–Planck equation.

Source: proof derived here for the convergence theorem stated in
`MathlibExt.Probability.Diffusion.JKOSchemeWanted` (R. Jordan, D. Kinderlehrer and F. Otto,
"The variational formulation of the Fokker–Planck equation", SIAM J. Math. Anal. 29 (1998),
1–17, Theorem 5.1 (not read; unverified)).
-/

open MeasureTheory Filter Topology InnerProductSpace InformationTheory ProbabilityTheory
open FourierTransform Laplacian
open scoped ENNReal NNReal ContDiff SchwartzMap BoundedContinuousFunction

open MathlibExt.InformationTheory.DonskerVaradhan
open MathlibExt.InformationTheory.DonskerVaradhanSubgaussian
open MathlibExt.MeasureTheory.OptimalTransport.Existence
open MathlibExt.MeasureTheory.OptimalTransport.KantorovichWanted (IsCoupling)
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open MathlibExt.Probability.Diffusion.JKOScheme

namespace MathlibExt.Probability.Diffusion.JKOSchemeWanted

section

/-! ### Test functions and the Fokker–Planck operators in coordinates -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smooth compactly supported functions. -/
private def IsTest (φ : E → F) : Prop := ContDiff ℝ ∞ φ ∧ HasCompactSupport φ

/-- Directional derivative. -/
private noncomputable def dd (v : E) (f : E → F) : E → F := fun x => fderiv ℝ f x v

private theorem dd_contDiff {f : E → F} (hf : ContDiff ℝ ∞ f) (v : E) : ContDiff ℝ ∞ (dd v f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem IsTest.dd {φ : E → F} (hφ : IsTest φ) (v : E) : IsTest (dd v φ) :=
  ⟨dd_contDiff hφ.1 v, hφ.2.fderiv_apply ℝ v⟩

private theorem IsTest.smul {φ : E → F} (hφ : IsTest φ) {g : E → ℝ} (hg : ContDiff ℝ ∞ g) :
    IsTest (fun x => g x • φ x) :=
  ⟨hg.smul hφ.1, hφ.2.smul_left⟩

private theorem IsTest.const_smul {φ : E → F} (hφ : IsTest φ) (c : ℝ) : IsTest (fun x => c • φ x) :=
  hφ.smul contDiff_const

private theorem IsTest.add {φ ψ : E → F} (hφ : IsTest φ) (hψ : IsTest ψ) :
    IsTest (fun x => φ x + ψ x) :=
  ⟨hφ.1.add hψ.1, hφ.2.add hψ.2⟩

private theorem IsTest.sub {φ ψ : E → F} (hφ : IsTest φ) (hψ : IsTest ψ) :
    IsTest (fun x => φ x - ψ x) := by
  have h := hφ.add (hψ.const_smul (-1))
  simpa [sub_eq_add_neg] using h

private theorem isTest_zero : IsTest (fun _ : E => (0 : F)) :=
  ⟨contDiff_const, HasCompactSupport.zero⟩

private theorem IsTest.sum {ι : Type*} (s : Finset ι) {φ : ι → E → F} (hφ : ∀ i ∈ s, IsTest (φ i)) :
    IsTest (fun x => ∑ i ∈ s, φ i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isTest_zero (E := E) (F := F)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hφ a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hφ i (Finset.mem_insert_of_mem hi))

private theorem IsTest.bdd {φ : E → F} (hφ : IsTest φ) : ∃ C, 0 ≤ C ∧ ∀ x, ‖φ x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hφ.2.exists_bound_of_continuous hφ.1.continuous
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

private theorem IsTest.lip {φ : E → F} (hφ : IsTest φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ‖φ x - φ y‖ ≤ C * ‖x - y‖ := by
  obtain ⟨C, hC⟩ := hφ.1.lipschitzWith_of_hasCompactSupport hφ.2 (by simp)
  exact ⟨C, C.2, fun x y => by simpa [dist_eq_norm] using hC.dist_le_mul x y⟩

section meas
variable [MeasurableSpace E] [BorelSpace E]

private theorem IsTest.integrable [FiniteDimensional ℝ E] {φ : E → F} (hφ : IsTest φ)
    (μ : Measure E)
    [IsFiniteMeasureOnCompacts μ] : Integrable φ μ :=
  hφ.1.continuous.integrable_of_hasCompactSupport hφ.2

end meas

variable [FiniteDimensional ℝ E]

/-- The orthonormal basis used for all coordinate computations. -/
private noncomputable abbrev ob (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E :=
  stdOrthonormalBasis ℝ E

/-- The backward operator `κ Δφ - ⟨∇Ψ, ∇φ⟩`, in coordinates. -/
private noncomputable def Ls (κ : ℝ) (Ψ : E → ℝ) (φ : E → F) : E → F := fun x =>
  ∑ i, (κ • dd (ob E i) (dd (ob E i) φ) x - dd (ob E i) Ψ x • dd (ob E i) φ x)

/-- The forward operator `κ Δf + div (f ∇Ψ)`, in coordinates. -/
private noncomputable def Lf (κ : ℝ) (Ψ : E → ℝ) (f : E → ℝ) : E → ℝ := fun x =>
  ∑ i, (κ * dd (ob E i) (dd (ob E i) f) x + dd (ob E i) (fun y => dd (ob E i) Ψ y * f y) x)

private theorem IsTest.Ls {κ : ℝ} {Ψ : E → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) {φ : E → F} (hφ : IsTest φ) :
    IsTest (Ls κ Ψ φ) :=
  IsTest.sum _ fun _ _ => (((hφ.dd _).dd _).const_smul κ).sub ((hφ.dd _).smul (dd_contDiff hΨ _))

private theorem Lf_contDiff {κ : ℝ} {Ψ : E → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (Lf κ Ψ f) :=
  ContDiff.sum fun _ _ => (contDiff_const.mul (dd_contDiff (dd_contDiff hf _) _)).add
    (dd_contDiff ((dd_contDiff hΨ _).mul hf) _)

omit [FiniteDimensional ℝ E] in
private theorem dd_mul {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A] {f g : E → A}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (v x : E) :
    dd v (fun y => f y * g y) x = f x * dd v g x + dd v f x * g x := by
  have h := ((hf.differentiable (by simp) x).hasFDerivAt.mul
    (hg.differentiable (by simp) x).hasFDerivAt).fderiv
  have h' : fderiv ℝ (fun y => f y * g y) x = _ := h
  simp only [dd]
  rw [h']
  simp [mul_comm]

omit [FiniteDimensional ℝ E] in
private theorem dd_clm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G)
    {f : E → F} (hf : ContDiff ℝ ∞ f) (v : E) :
    dd v (fun x => L (f x)) = fun x => L (dd v f x) := by
  ext x
  have h := (L.hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt).fderiv
  simp only [dd]
  rw [show (fun x => L (f x)) = L ∘ f from rfl, h]
  rfl

private theorem Ls_clm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G)
    {κ : ℝ} {Ψ : E → ℝ} {f : E → F} (hf : ContDiff ℝ ∞ f) :
    Ls κ Ψ (fun x => L (f x)) = fun x => L (Ls κ Ψ f x) := by
  ext x
  simp only [Ls, map_sum, map_sub, map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dd_clm L hf, dd_clm L (dd_contDiff hf _)]

omit [FiniteDimensional ℝ E] in
private theorem IsTest.clm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G)
    {f : E → F} (hf : IsTest f) : IsTest (fun x => L (f x)) :=
  ⟨L.contDiff.comp hf.1, hf.2.comp_left (map_zero L)⟩

end

section

/-! ### Real-valued free energy and Gaussian reference laws -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem gauss_int {a : ℝ} (ha : 0 < a) : Integrable (fun x : E => Real.exp (-a * ‖x‖ ^ 2))
    := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E) (b := (a : ℂ))
    (by simpa using ha) 0 0).norm
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [zero_mul, add_zero, Complex.norm_exp]
  norm_cast

/-- Gaussian reference law. -/
private noncomputable def gaussLaw (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (a : ℝ) : Measure E :=
  (volume : Measure E).tilted (fun x => -a * ‖x‖ ^ 2)

/-- log partition function -/
private noncomputable def logMass (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (a : ℝ) : ℝ :=
  Real.log (∫ x : E, Real.exp (-a * ‖x‖ ^ 2))

/-- Laws with finite second moment, potential energy and entropy. -/
private structure FinEnergy (Ψ : E → ℝ) (ρ : Measure E) : Prop where
  ac : ρ ≪ volume
  mom : Integrable (fun x => ‖x‖ ^ 2) ρ
  pot : Integrable Ψ ρ
  ent : Integrable (llr ρ volume) ρ

/-- The real-valued free energy. -/
private noncomputable def FE (Ψ : E → ℝ) (β : ℝ) (ρ : Measure E) : ℝ :=
  ∫ x, Ψ x ∂ρ + β⁻¹ * ∫ x, llr ρ volume x ∂ρ

private theorem mom_int {ρ : Measure E} (h : ∫⁻ x, ‖x‖ₑ ^ 2 ∂ρ < ⊤) : Integrable (fun x => ‖x‖ ^ 2)
    ρ := by
  refine ⟨by fun_prop, ?_⟩
  simpa [HasFiniteIntegral, eNorm_pow] using h

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem mom_lt {ρ : Measure E} (h : Integrable (fun x => ‖x‖ ^ 2) ρ) :
    ∫⁻ x, ‖x‖ₑ ^ 2 ∂ρ < ⊤ := by
  simpa [HasFiniteIntegral, eNorm_pow] using h.2

/-- Relative entropy with respect to a tilted Lebesgue measure. -/
private theorem kl_tilt {ρ : Measure E} [IsProbabilityMeasure ρ] (hac : ρ ≪ volume) {w : E → ℝ}
    (hw : Integrable w ρ) (hew : Integrable (fun x => Real.exp (w x)) (volume : Measure E))
    (he : Integrable (llr ρ volume) ρ) :
    klDiv ρ (volume.tilted w) ≠ ⊤ ∧ (klDiv ρ (volume.tilted w)).toReal =
      ∫ x, llr ρ volume x ∂ρ - ∫ x, w x ∂ρ + Real.log (∫ x, Real.exp (w x)) := by
  have := isProbabilityMeasure_tilted hew
  have hac' : ρ ≪ volume.tilted w := hac.trans (absolutelyContinuous_tilted hew)
  have ht : Integrable (llr ρ (volume.tilted w)) ρ := integrable_llr_tilted_right hac hw he hew
  refine ⟨klDiv_ne_top hac' ht, ?_⟩
  rw [toReal_klDiv_of_measure_eq hac' (by simp)]
  have h := integral_llr_tilted_right hac hw hew he
  rw [h]

/-- The entropy relative to the Gaussian reference law. -/
private theorem kl_gaussLaw {ρ : Measure E} [IsProbabilityMeasure ρ] (hac : ρ ≪ volume)
    (hm : Integrable (fun x => ‖x‖ ^ 2) ρ) (he : Integrable (llr ρ volume) ρ) {a : ℝ}
    (ha : 0 < a) : (klDiv ρ (gaussLaw E a)).toReal =
      ∫ x, llr ρ volume x ∂ρ + a * ∫ x, ‖x‖ ^ 2 ∂ρ + logMass E a := by
  rw [gaussLaw, (kl_tilt hac (hm.const_mul (-a)) (gauss_int ha) he).2, integral_const_mul, logMass]
  ring

/-- The entropy is bounded below through the second moment. -/
private theorem ent_lower {Ψ : E → ℝ} {ρ : Measure E} [IsProbabilityMeasure ρ] (h : FinEnergy Ψ ρ)
    {a : ℝ}
    (ha : 0 < a) : -(a * ∫ x, ‖x‖ ^ 2 ∂ρ + logMass E a) ≤ ∫ x, llr ρ volume x ∂ρ := by
  have h1 := kl_gaussLaw h.ac h.mom h.ent ha
  have h2 : 0 ≤ (klDiv ρ (gaussLaw E a)).toReal := ENNReal.toReal_nonneg
  linarith

private theorem negEnt_neg_ne_top {ρ : Measure E} [IsProbabilityMeasure ρ] (hac : ρ ≪ volume)
    (hm : Integrable (fun x => ‖x‖ ^ 2) ρ) :
    (∫⁻ x, ENNReal.ofReal (-((ρ.rnDeriv volume x).toReal *
      Real.log (ρ.rnDeriv volume x).toReal))) ≠ ⊤ := by
  set f : E → ℝ := fun x => (ρ.rnDeriv volume x).toReal
  have hf : Integrable (fun x => ‖x‖ ^ 2 * f x) volume := by
    have := (integrable_rnDeriv_smul_iff hac (f := fun x => ‖x‖ ^ 2)).mpr hm
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp [f, mul_comm]
  have hb : ∀ x, -(f x * Real.log (f x)) ≤ ‖x‖ ^ 2 * f x + Real.exp (-1 * ‖x‖ ^ 2) := by
    intro x
    have h0 : 0 ≤ f x := ENNReal.toReal_nonneg
    rcases h0.eq_or_lt with h | h
    · rw [← h]; simpa using (Real.exp_pos _).le
    · have h1 := Real.add_one_le_exp (-1 * ‖x‖ ^ 2 - Real.log (f x))
      rw [Real.exp_sub, Real.exp_log h, le_div_iff₀ h] at h1
      nlinarith
  refine ((hf.add (gauss_int (E := E) one_pos)).lintegral_lt_top.trans_le' ?_).ne
  exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hb x)

private theorem negEntropy_eq {ρ : Measure E} [IsProbabilityMeasure ρ] (hac : ρ ≪ volume)
    (he : Integrable (llr ρ volume) ρ) :
    negEntropy ρ = ((∫ x, llr ρ volume x ∂ρ : ℝ) : EReal) := by
  have hf : Integrable (fun x => (ρ.rnDeriv volume x).toReal *
      Real.log (ρ.rnDeriv volume x).toReal) volume := (integrable_rnDeriv_mul_log_iff hac).mpr he
  have h2 := hf.neg.lintegral_lt_top.ne
  simp only [Pi.neg_apply] at h2
  rw [negEntropy, ← EReal.coe_ennreal_toReal hf.lintegral_lt_top.ne,
    ← EReal.coe_ennreal_toReal h2, ← EReal.coe_sub,
    ← integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf, integral_rnDeriv_mul_log hac]

private theorem freeEnergy_eq {Ψ : E → ℝ} (h0 : ∀ x, 0 ≤ Ψ x) {β : ℝ} {ρ : Measure E}
    [IsProbabilityMeasure ρ] (h : FinEnergy Ψ ρ) : freeEnergy Ψ β ρ = ((FE Ψ β ρ : ℝ) : EReal) := by
  rw [freeEnergy, negEntropy_eq h.ac h.ent, potentialEnergy,
    ← ofReal_integral_eq_lintegral_ofReal h.pot (Eventually.of_forall h0),
    EReal.coe_ennreal_ofReal, max_eq_left (integral_nonneg h0), FE]
  norm_cast

private theorem fin_of_ne_top {Ψ : E → ℝ} (hc : Continuous Ψ) (h0 : ∀ x, 0 ≤ Ψ x) {β : ℝ}
    (hβ : 0 < β)
    {ρ : ProbabilityMeasure E} (hρ : IsAdmissible ρ)
    (hF : freeEnergy Ψ β (ρ : Measure E) ≠ ⊤) : FinEnergy Ψ (ρ : Measure E) := by
  have hm := mom_int hρ.2
  have hneg := negEnt_neg_ne_top hρ.1 hm
  set μ : Measure E := (ρ : Measure E) with hμ
  set f : E → ℝ := fun x => (μ.rnDeriv volume x).toReal * Real.log (μ.rnDeriv volume x).toReal
    with hfdef
  have hfm : Measurable f := (Measure.measurable_rnDeriv μ volume).ennreal_toReal.mul
    (Real.measurable_log.comp (Measure.measurable_rnDeriv μ volume).ennreal_toReal)
  have hSbot : negEntropy μ ≠ ⊥ := by
    rw [negEntropy, ← EReal.coe_ennreal_toReal hneg, sub_eq_add_neg, ← EReal.coe_neg]
    simp [EReal.add_eq_bot_iff]
  have hβ' : (0 : EReal) < ((β⁻¹ : ℝ) : EReal) := by exact_mod_cast inv_pos.mpr hβ
  have hmulbot : ((β⁻¹ : ℝ) : EReal) * negEntropy μ ≠ ⊥ := by
    intro h
    rcases (EReal.mul_eq_bot _ _).mp h with h | h | h | h
    · exact absurd h.1 (EReal.coe_ne_bot _)
    · exact hSbot h.2
    · exact absurd h.1 (EReal.coe_ne_top _)
    · exact absurd h.1 (not_lt.mpr hβ'.le)
  have hpos : (∫⁻ x, ENNReal.ofReal (f x)) ≠ ⊤ := by
    intro htop
    apply hF
    have hS : negEntropy μ = ⊤ := by
      rw [negEntropy]
      change (((∫⁻ x, ENNReal.ofReal (f x)) : ℝ≥0∞) : EReal) - _ = ⊤
      rw [htop, ← EReal.coe_ennreal_toReal hneg]
      rfl
    rw [freeEnergy, hS, EReal.mul_top_of_pos hβ']
    exact EReal.add_top_of_ne_bot (EReal.coe_ennreal_ne_bot _)
  have hpot : potentialEnergy Ψ μ ≠ ⊤ := by
    intro htop
    apply hF
    rw [freeEnergy, htop]
    exact EReal.top_add_of_ne_bot hmulbot
  have hfi : Integrable f volume := by
    refine ⟨hfm.aestronglyMeasurable, ?_⟩
    have : ∀ x, ‖f x‖ₑ ≤ ENNReal.ofReal (f x) + ENNReal.ofReal (-f x) := by
      intro x
      rw [← ofReal_norm, Real.norm_eq_abs]
      rcases le_total 0 (f x) with h | h
      · rw [abs_of_nonneg h]; exact le_self_add
      · rw [abs_of_nonpos h]; exact le_add_self
    refine (lintegral_mono this).trans_lt ?_
    rw [lintegral_add_left hfm.ennreal_ofReal]
    exact ENNReal.add_lt_top.mpr ⟨hpos.lt_top, hneg.lt_top⟩
  refine ⟨hρ.1, hm, ?_, (integrable_rnDeriv_mul_log_iff hρ.1).mp hfi⟩
  refine ⟨hc.aestronglyMeasurable, ?_⟩
  have : ∀ x, ‖Ψ x‖ₑ = ENNReal.ofReal (Ψ x) := fun x => by
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (h0 x)]
  have h2 := hpot.lt_top
  rw [potentialEnergy] at h2
  simpa [HasFiniteIntegral, this] using h2

/-- A step of the scheme together with an optimal plan, in real terms. -/
private structure StepData (Ψ : E → ℝ) (β h : ℝ) (ρ₀ ρ : ProbabilityMeasure E)
    (π : ProbabilityMeasure (E × E)) : Prop where
  cpl : MathlibExt.MeasureTheory.OptimalTransport.KantorovichWanted.IsCoupling ρ₀ ρ π
  fin0 : FinEnergy Ψ (ρ₀ : Measure E)
  fin : FinEnergy Ψ (ρ : Measure E)
  int : Integrable (fun z : E × E => ‖z.1 - z.2‖ ^ 2) (π : Measure (E × E))
  opt : ∀ (ν : ProbabilityMeasure E) (π' : ProbabilityMeasure (E × E)),
    MathlibExt.MeasureTheory.OptimalTransport.KantorovichWanted.IsCoupling ρ₀ ν π' →
    FinEnergy Ψ (ν : Measure E) →
    Integrable (fun z : E × E => ‖z.1 - z.2‖ ^ 2) (π' : Measure (E × E)) →
    (∫ z, ‖z.1 - z.2‖ ^ 2 ∂(π : Measure (E × E))) / 2 + h * FE Ψ β (ρ : Measure E) ≤
      (∫ z, ‖z.1 - z.2‖ ^ 2 ∂(π' : Measure (E × E))) / 2 + h * FE Ψ β (ν : Measure E)

end

section

/-! ### One step of the scheme in real terms -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem cost_eq {π : Measure (E × E)} (h : Integrable (fun z : E × E => ‖z.1 - z.2‖ ^ 2) π)
    :
    ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂π = ENNReal.ofReal (∫ z, ‖z.1 - z.2‖ ^ 2 ∂π) := by
  rw [ofReal_integral_eq_lintegral_ofReal h (Eventually.of_forall fun z => by positivity)]
  refine lintegral_congr fun z => ?_
  rw [eDist_eq_eNorm_sub, ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem cost_int {π : Measure (E × E)} (h : ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂π < ⊤) :
    Integrable (fun z : E × E => ‖z.1 - z.2‖ ^ 2) π := by
  refine ⟨by fun_prop, ?_⟩
  refine lt_of_eq_of_lt (lintegral_congr fun z => ?_) h
  rw [eDist_eq_eNorm_sub, ENNReal.rpow_two, eNorm_pow, eNorm_norm]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem wass_sq (μ ν : ProbabilityMeasure E) :
    wasserstein 2 μ ν ^ (2 : ℝ) = transportCost 2 μ ν := by
  rw [wasserstein, ← ENNReal.rpow_mul]
  norm_num

private theorem half_ofReal {D : ℝ} : ENNReal.ofReal D / 2 = ENNReal.ofReal (D / 2) := by
  rw [ENNReal.ofReal_div_of_pos two_pos]; norm_num

/-- Every step of the scheme from a law of finite energy carries the real step data. -/
private theorem exists_stepData {Ψ : E → ℝ} (hc : Continuous Ψ) (h0 : ∀ x, 0 ≤ Ψ x) {β h : ℝ}
    (hβ : 0 < β) (hh : 0 < h) {ρ₀ ρ : ProbabilityMeasure E} (hf0 : FinEnergy Ψ (ρ₀ : Measure E))
    (hs : IsJKOStep Ψ β h ρ₀ ρ) : ∃ π, StepData Ψ β h ρ₀ ρ π := by
  have hadm : ∀ ν : ProbabilityMeasure E, FinEnergy Ψ (ν : Measure E) → IsAdmissible ν :=
    fun ν hν => ⟨hν.ac, mom_lt hν.mom⟩
  have hle := hs.jkoObjective_le (hadm _ hf0)
  rw [freeEnergy_eq h0 hf0, ← EReal.coe_mul] at hle
  have hh' : (0 : EReal) < (h : EReal) := by exact_mod_cast hh
  -- finiteness of the free energy
  have hF : freeEnergy Ψ β (ρ : Measure E) ≠ ⊤ := by
    intro htop
    rw [jkoObjective, htop, EReal.mul_top_of_pos hh',
      EReal.add_top_of_ne_bot (EReal.coe_ennreal_ne_bot _)] at hle
    exact absurd hle (not_le.mpr (EReal.coe_lt_top _))
  have hfin := fin_of_ne_top hc h0 hβ hs.1 hF
  have hW : wasserstein 2 ρ₀ ρ ^ (2 : ℝ) / 2 ≠ ⊤ := by
    intro htop
    rw [jkoObjective, htop, freeEnergy_eq h0 hfin, ← EReal.coe_mul, EReal.coe_ennreal_top,
      EReal.top_add_coe] at hle
    exact absurd hle (not_le.mpr (EReal.coe_lt_top _))
  obtain ⟨π, hπ, hπopt⟩ := exists_isCoupling_lintegral_eq_transportCost (X := E) 2 ρ₀ ρ
  have hcost : ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂(π : Measure (E × E)) < ⊤ := by
    rw [hπopt, ← wass_sq]
    rw [ne_eq, ENNReal.div_eq_top] at hW
    push Not at hW
    exact lt_top_iff_ne_top.mpr fun htop => absurd (hW.2 htop) (by norm_num)
  have hint := cost_int hcost
  refine ⟨π, hπ, hf0, hfin, hint, fun ν π' hπ' hν hint' => ?_⟩
  have hopt := hs.2 ν (hadm ν hν)
  have e1 : jkoObjective Ψ β h ρ₀ ρ = (((∫ z, ‖z.1 - z.2‖ ^ 2 ∂(π : Measure (E × E))) / 2 +
      h * FE Ψ β (ρ : Measure E) : ℝ) : EReal) := by
    rw [jkoObjective, freeEnergy_eq h0 hfin, wass_sq, ← hπopt, cost_eq hint, half_ofReal,
      EReal.coe_ennreal_ofReal, max_eq_left (by positivity), EReal.coe_add, EReal.coe_mul]
  have e2 : jkoObjective Ψ β h ρ₀ ν ≤ (((∫ z, ‖z.1 - z.2‖ ^ 2 ∂(π' : Measure (E × E))) / 2 +
      h * FE Ψ β (ν : Measure E) : ℝ) : EReal) := by
    have a1 : wasserstein 2 ρ₀ ν ^ (2 : ℝ) / 2 ≤
        ENNReal.ofReal ((∫ z, ‖z.1 - z.2‖ ^ 2 ∂(π' : Measure (E × E))) / 2) := by
      rw [wass_sq, ← half_ofReal, ← cost_eq hint']
      exact ENNReal.div_le_div_right (transportCost_le_of_isCoupling hπ') _
    rw [jkoObjective, freeEnergy_eq h0 hν, EReal.coe_add, EReal.coe_mul]
    refine add_le_add_left ?_ _
    refine (EReal.coe_ennreal_le_coe_ennreal_iff.mpr a1).trans_eq ?_
    rw [EReal.coe_ennreal_ofReal, max_eq_left (by positivity)]
  rw [e1] at hopt
  exact_mod_cast hopt.trans e2

section
variable {Ψ : E → ℝ} {β h : ℝ} {ρ₀ ρ : ProbabilityMeasure E} {π : ProbabilityMeasure (E × E)}

/-- squared cost of a plan -/
private noncomputable def planCost (π : ProbabilityMeasure (E × E)) : ℝ :=
  ∫ z, ‖z.1 - z.2‖ ^ 2 ∂(π : Measure (E × E))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem planCost_nonneg (π : ProbabilityMeasure (E × E)) : 0 ≤ planCost π :=
  integral_nonneg fun z => by positivity

private theorem StepData.energy (d : StepData Ψ β h ρ₀ ρ π) :
    planCost π / 2 + h * FE Ψ β (ρ : Measure E) ≤ h * FE Ψ β (ρ₀ : Measure E) := by
  have hd : Measurable (fun x : E => (x, x)) := by fun_prop
  have e : ((ρ₀.map (fun x => (x, x)) : ProbabilityMeasure (E × E)) : Measure (E × E)) =
      (ρ₀ : Measure E).map fun x => (x, x) := ProbabilityMeasure.toMeasure_map _
  have hm : AEStronglyMeasurable (fun z : E × E => ‖z.1 - z.2‖ ^ 2)
      ((ρ₀ : Measure E).map fun x => (x, x)) := by fun_prop
  have h1 := d.opt ρ₀ _ (isCoupling_diag ρ₀) d.fin0 (by
    rw [e, integrable_map_measure hm hd.aemeasurable]
    simp [Function.comp_def])
  rw [e, integral_map hd.aemeasurable hm] at h1
  simpa [planCost] using h1

private theorem StepData.int_fst (d : StepData Ψ β h ρ₀ ρ π) {φ : E → ℝ} (hφ : Measurable φ) :
    ∫ x, φ x ∂(ρ₀ : Measure E) = ∫ z, φ z.1 ∂(π : Measure (E × E)) ∧
      (Integrable φ (ρ₀ : Measure E) ↔
        Integrable (fun z : E × E => φ z.1) (π : Measure (E × E))) := by
  rw [d.cpl.1]
  exact ⟨integral_map measurable_fst.aemeasurable hφ.aestronglyMeasurable,
    integrable_map_measure hφ.aestronglyMeasurable measurable_fst.aemeasurable⟩

private theorem StepData.int_snd (d : StepData Ψ β h ρ₀ ρ π) {φ : E → ℝ} (hφ : Measurable φ) :
    ∫ x, φ x ∂(ρ : Measure E) = ∫ z, φ z.2 ∂(π : Measure (E × E)) ∧
      (Integrable φ (ρ : Measure E) ↔
        Integrable (fun z : E × E => φ z.2) (π : Measure (E × E))) := by
  rw [d.cpl.2]
  exact ⟨integral_map measurable_snd.aemeasurable hφ.aestronglyMeasurable,
    integrable_map_measure hφ.aestronglyMeasurable measurable_snd.aemeasurable⟩

private theorem StepData.int_norm (d : StepData Ψ β h ρ₀ ρ π) :
    Integrable (fun z : E × E => ‖z.1 - z.2‖) (π : Measure (E × E)) ∧
      ∫ z, ‖z.1 - z.2‖ ∂(π : Measure (E × E)) ≤ Real.sqrt (planCost π) := by
  have hi : Integrable (fun z : E × E => ‖z.1 - z.2‖) (π : Measure (E × E)) := by
    refine (d.int.add (integrable_const 1)).mono' (by fun_prop) (Eventually.of_forall fun z => ?_)
    simp only [norm_norm, Pi.add_apply]
    nlinarith [sq_nonneg (‖z.1 - z.2‖ - 1)]
  refine ⟨hi, Real.le_sqrt_of_sq_le ?_⟩
  set c := ∫ z, ‖z.1 - z.2‖ ∂(π : Measure (E × E)) with hc
  have h1 : 0 ≤ ∫ z, (‖z.1 - z.2‖ - c) ^ 2 ∂(π : Measure (E × E)) :=
    integral_nonneg fun z => sq_nonneg _
  have h2 : ∫ z, (‖z.1 - z.2‖ - c) ^ 2 ∂(π : Measure (E × E)) = planCost π - 2 * c * c + c ^ 2 := by
    have : ∀ z : E × E, (‖z.1 - z.2‖ - c) ^ 2 = ‖z.1 - z.2‖ ^ 2 - 2 * c * ‖z.1 - z.2‖ + c ^ 2 :=
      fun z => by ring
    simp_rw [this]
    rw [integral_add (f := fun z : E × E => ‖z.1 - z.2‖ ^ 2 - 2 * c * ‖z.1 - z.2‖)
      (d.int.sub (hi.const_mul _)) (integrable_const _),
      integral_sub d.int (hi.const_mul _), integral_const_mul, ← hc]
    simp [planCost]
  nlinarith

/-- Observables with Lipschitz constant `L` move by at most `L * √cost`. -/
private theorem StepData.lip (d : StepData Ψ β h ρ₀ ρ π) {φ : E → ℝ} (hφ : Measurable φ) {L : ℝ}
    (hL0 : 0 ≤ L) (hL : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) (h1 : Integrable φ (ρ₀ : Measure E))
    (h2 : Integrable φ (ρ : Measure E)) :
    |∫ x, φ x ∂(ρ : Measure E) - ∫ x, φ x ∂(ρ₀ : Measure E)| ≤ L * Real.sqrt (planCost π) := by
  have i1 := (d.int_fst hφ).2.mp h1
  have i2 := (d.int_snd hφ).2.mp h2
  rw [(d.int_fst hφ).1, (d.int_snd hφ).1, ← integral_sub i2 i1]
  calc _ ≤ ∫ z, |φ z.2 - φ z.1| ∂(π : Measure (E × E)) := abs_integral_le_integral_abs
    _ ≤ ∫ z, L * ‖z.1 - z.2‖ ∂(π : Measure (E × E)) := by
        refine integral_mono (i2.sub i1).abs (d.int_norm.1.const_mul L) fun z => ?_
        simp only
        rw [norm_sub_rev]; exact hL _ _
    _ = L * ∫ z, ‖z.1 - z.2‖ ∂(π : Measure (E × E)) := integral_const_mul _ _
    _ ≤ _ := by gcongr; exact d.int_norm.2

private theorem sqrt_tri {m' m D : ℝ} (hm : 0 ≤ m) (hD : 0 ≤ D)
    (h : ∀ s > 0, m' ≤ (1 + s) * m + (1 + s⁻¹) * D) : Real.sqrt m' ≤ Real.sqrt m + Real.sqrt D := by
  rw [Real.sqrt_le_left (by positivity)]
  have e : (Real.sqrt m + Real.sqrt D) ^ 2 = m + 2 * Real.sqrt m * Real.sqrt D + D := by
    rw [add_sq, Real.sq_sqrt hm, Real.sq_sqrt hD]
  rw [e]
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  -- use `s = (√D + a) / (√m + a)` for small `a`
  set p := Real.sqrt m
  set q := Real.sqrt D
  have hp : 0 ≤ p := Real.sqrt_nonneg _
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hpm : p ^ 2 = m := Real.sq_sqrt hm
  have hqD : q ^ 2 = D := Real.sq_sqrt hD
  set a := δ / (p + q + 1) with ha
  have ha0 : 0 < a := by positivity
  have h1 := h ((q + a) / (p + a)) (by positivity)
  have h2 : (q + a) / (p + a) * m ≤ p * (q + a) := by
    rw [← hpm, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hp ha0.le) (add_nonneg hq ha0.le)]
  have h3 : ((q + a) / (p + a))⁻¹ * D ≤ q * (p + a) := by
    rw [← hqD, inv_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hq ha0.le) (add_nonneg hp ha0.le)]
  have h4 : a * (p + q) ≤ δ := by
    rw [ha, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  nlinarith

/-- Second moments grow by at most `√cost` (in root). -/
private theorem StepData.mom (d : StepData Ψ β h ρ₀ ρ π) :
    Real.sqrt (∫ x, ‖x‖ ^ 2 ∂(ρ : Measure E)) ≤
      Real.sqrt (∫ x, ‖x‖ ^ 2 ∂(ρ₀ : Measure E)) + Real.sqrt (planCost π) := by
  have hφ : Measurable (fun x : E => ‖x‖ ^ 2) := by fun_prop
  have i1 := (d.int_fst hφ).2.mp d.fin0.mom
  have i2 := (d.int_snd hφ).2.mp d.fin.mom
  refine sqrt_tri (integral_nonneg fun x => by positivity) (planCost_nonneg π) fun s hs => ?_
  rw [(d.int_fst hφ).1, (d.int_snd hφ).1, planCost, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (i1.const_mul _) (d.int.const_mul _)]
  refine integral_mono i2 ((i1.const_mul _).add (d.int.const_mul _)) fun z => ?_
  simp only
  have h1 : ‖z.2‖ ≤ ‖z.1‖ + ‖z.1 - z.2‖ := by
    calc ‖z.2‖ = ‖z.1 - (z.1 - z.2)‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  have h2 : 2 * ‖z.1‖ * ‖z.1 - z.2‖ ≤ s * ‖z.1‖ ^ 2 + s⁻¹ * ‖z.1 - z.2‖ ^ 2 := by
    have h3 : 0 ≤ s⁻¹ * (s * ‖z.1‖ - ‖z.1 - z.2‖) ^ 2 := by positivity
    have h4 : s⁻¹ * (s * ‖z.1‖ - ‖z.1 - z.2‖) ^ 2 =
        s * ‖z.1‖ ^ 2 - 2 * ‖z.1‖ * ‖z.1 - z.2‖ + s⁻¹ * ‖z.1 - z.2‖ ^ 2 := by
      field_simp
      ring
    linarith
  nlinarith [norm_nonneg z.2, norm_nonneg z.1, norm_nonneg (z.1 - z.2)]

end

end

section

/-! ### Perturbing a law in one direction -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Determinant of a rank-one perturbation of the identity. -/
private theorem det_rank_one (L : E →L[ℝ] ℝ) (v : E) :
    (ContinuousLinearMap.id ℝ E + L.smulRight v).det = 1 + L v := by
  classical
  let b := (stdOrthonormalBasis ℝ E).toBasis
  change LinearMap.det ((ContinuousLinearMap.id ℝ E + L.smulRight v : E →L[ℝ] E) : E →ₗ[ℝ] E) = _
  rw [← LinearMap.det_toMatrix b]
  have : LinearMap.toMatrix b b ((ContinuousLinearMap.id ℝ E + L.smulRight v : E →L[ℝ] E) :
      E →ₗ[ℝ] E) = 1 + Matrix.replicateCol Unit (b.repr v) *
        Matrix.replicateRow Unit (fun j => L (b j)) := by
    ext i j
    simp [LinearMap.toMatrix_apply, Matrix.mul_apply, Matrix.one_apply, Finsupp.single_apply,
      mul_comm, eq_comm]
  rw [this, Matrix.det_one_add_replicateCol_mul_replicateRow]
  congr 1
  have h2 := congrArg L (b.sum_repr v)
  rw [map_sum] at h2
  rw [← h2]
  exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]

/-- one-directional perturbation of the identity -/
private def shf (f : E → ℝ) (v : E) (ε : ℝ) (y : E) : E := y + (ε * f y) • v

omit [FiniteDimensional ℝ E] in
private theorem shf_cont {f : E → ℝ} (hf : IsTest f) (v : E) (ε : ℝ) : Continuous (shf f v ε) :=
  continuous_id.add ((continuous_const.mul hf.1.continuous).smul continuous_const)

omit [FiniteDimensional ℝ E] in
private theorem shf_deriv {f : E → ℝ} (hf : IsTest f) (v : E) (ε : ℝ) (y : E) :
    HasFDerivAt (shf f v ε) (ContinuousLinearMap.id ℝ E + (ε • fderiv ℝ f y).smulRight v) y := by
  have h1 := (hf.1.differentiable (by simp) y).hasFDerivAt.const_mul ε
  exact (hasFDerivAt_id y).add (h1.smul_const v)

omit [FiniteDimensional ℝ E] in
private theorem shf_small {f : E → ℝ} (hf : IsTest f) (v : E) :
    ∃ ε₀ > 0, ∀ ε : ℝ, |ε| < ε₀ → Function.Injective (shf f v ε) ∧
      Function.Surjective (shf f v ε) ∧ ∀ y, 1 / 2 ≤ 1 + ε * dd v f y := by
  obtain ⟨L, hL0, hL⟩ := hf.lip
  obtain ⟨M, hM0, hM⟩ := hf.bdd
  obtain ⟨G, hG0, hG⟩ := (hf.dd v).bdd
  refine ⟨1 / (2 * (L * ‖v‖ + G + 1)), by positivity, fun ε hε => ⟨?_, ?_, ?_⟩⟩
  all_goals rw [lt_div_iff₀ (by positivity)] at hε
  · intro y y' h
    have h1 : y - y' = (ε * (f y' - f y)) • v := by
      simp only [shf] at h
      have := sub_eq_zero.mpr h
      rw [← sub_eq_zero, ← this, mul_sub, sub_smul]
      abel
    have h2 : ‖y - y'‖ ≤ |ε| * (L * ‖v‖) * ‖y - y'‖ := by
      calc ‖y - y'‖ = |ε| * ‖f y' - f y‖ * ‖v‖ := by
            rw [h1, norm_smul, norm_mul, Real.norm_eq_abs ε]
        _ ≤ |ε| * (L * ‖y' - y‖) * ‖v‖ := by gcongr; exact hL _ _
        _ = _ := by rw [norm_sub_rev]; ring
    have h3 : |ε| * (L * ‖v‖) ≤ 1 / 2 := by nlinarith [abs_nonneg ε]
    have h4 : ‖y - y'‖ ≤ 0 := by nlinarith [norm_nonneg (y - y')]
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h4)
  · intro z
    obtain ⟨s, hs⟩ : (0 : ℝ) ∈ Set.range (fun s : ℝ => s - f (z - (ε * s) • v)) := by
      refine mem_range_of_exists_le_of_exists_ge ?_ ⟨-M, ?_⟩ ⟨M, ?_⟩
      · exact continuous_id.sub (hf.1.continuous.comp (by fun_prop))
      · have := (abs_le.mp (hM (z - (ε * -M) • v))).1
        linarith
      · have := (abs_le.mp (hM (z - (ε * M) • v))).2
        linarith
    refine ⟨z - (ε * s) • v, ?_⟩
    have : f (z - (ε * s) • v) = s := by simp only at hs; linarith
    rw [shf, this]; abel
  · intro y
    have h1 : |ε * dd v f y| ≤ |ε| * G := by
      rw [abs_mul]; gcongr; exact hG y
    have h2 : |ε| * G ≤ 1 / 2 := by
      have : 0 ≤ |ε| * (L * ‖v‖) := by positivity
      nlinarith [abs_nonneg ε]
    have := (abs_le.mp (h1.trans h2)).1
    linarith

variable [MeasurableSpace E] [BorelSpace E]

/-- Change of the density under the perturbation. -/
private theorem shf_llr {f : E → ℝ} (hf : IsTest f) (v : E) {ε : ℝ}
    (hinj : Function.Injective (shf f v ε)) (hsur : Function.Surjective (shf f v ε))
    (hJ : ∀ y, 1 / 2 ≤ 1 + ε * dd v f y) {ρ : Measure E} [IsProbabilityMeasure ρ]
    (hac : ρ ≪ volume) :
    ρ.map (shf f v ε) ≪ volume ∧
      ∀ᵐ y ∂ρ, llr (ρ.map (shf f v ε)) volume (shf f v ε y) =
        llr ρ volume y - Real.log (1 + ε * dd v f y) := by
  set Φ := shf f v ε with hΦ
  have hΦc : Continuous Φ := shf_cont hf v ε
  have hem : MeasurableEmbedding Φ := hΦc.measurableEmbedding hinj
  set J : E → ℝ≥0∞ := fun y => ENNReal.ofReal (1 + ε * dd v f y) with hJdef
  have hJm : Measurable J := by
    have := (hf.dd v).1.continuous
    exact (by fun_prop : Continuous fun y => 1 + ε * dd v f y).measurable.ennreal_ofReal
  have hJ0 : ∀ y, J y ≠ 0 := fun y => by
    simp only [J, ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith [hJ y]
  have hJt : ∀ y, J y ≠ ⊤ := fun y => ENNReal.ofReal_ne_top
  have hvol : (volume.withDensity J).map Φ = volume := by
    have h := map_withDensity_abs_det_fderiv_eq_addHaar (volume : Measure E) (s := Set.univ)
      MeasurableSet.univ.nullMeasurableSet (fun y _ => (shf_deriv hf v ε y).hasFDerivWithinAt)
      hinj.injOn
    rw [Set.image_univ, hsur.range_eq, Measure.restrict_univ] at h
    refine Eq.trans ?_ h
    congr 1
    refine withDensity_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [J]
    rw [det_rank_one]
    have e : (ε • fderiv ℝ f y) v = ε * dd v f y := rfl
    rw [e, abs_of_nonneg (by linarith [hJ y])]
  have hsf : SigmaFinite (volume.withDensity J) :=
    SigmaFinite.withDensity_of_ne_top (Eventually.of_forall hJt)
  have hac2 : ρ ≪ volume.withDensity J := hac.trans
    (withDensity_absolutelyContinuous' hJm.aemeasurable (Eventually.of_forall hJ0))
  have hacν : ρ.map Φ ≪ volume := by
    conv_rhs => rw [← hvol]
    exact hac2.map hΦc.measurable
  refine ⟨hacν, ?_⟩
  have h1 := hem.rnDeriv_map ρ (volume.withDensity J)
  rw [hvol] at h1
  have h2 := hac (Measure.rnDeriv_withDensity_right ρ volume hJm.aemeasurable
    (Eventually.of_forall hJ0) (Eventually.of_forall hJt))
  have h1' : ∀ᵐ y ∂ρ, (ρ.map Φ).rnDeriv volume (Φ y) = ρ.rnDeriv (volume.withDensity J) y :=
    hac2 h1
  have h2' : ∀ᵐ y ∂ρ, ρ.rnDeriv (volume.withDensity J) y = (J y)⁻¹ * ρ.rnDeriv volume y := h2
  filter_upwards [h1', h2', Measure.rnDeriv_pos hac, hac (ρ.rnDeriv_lt_top volume)]
    with y k1 k2 k3 k4
  have hJy : 0 < 1 + ε * dd v f y := by linarith [hJ y]
  rw [llr, llr, k1, k2, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hJy.le,
    Real.log_mul (inv_ne_zero hJy.ne') (ENNReal.toReal_pos k3.ne' k4.ne).ne', Real.log_inv]
  ring

end

section

/-! ### The Euler–Lagrange equation of a step -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
private theorem pot_deriv {Ψ : E → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) {f : E → ℝ} (hf : IsTest f) (v : E)
    {ρ : Measure E} [IsProbabilityMeasure ρ] (hi : Integrable Ψ ρ) :
    HasDerivAt (fun ε => ∫ y, Ψ (shf f v ε y) ∂ρ) (∫ y, f y * dd v Ψ y ∂ρ) 0 := by
  set F' : ℝ → E → ℝ := fun ε y => f y * dd v Ψ (shf f v ε y) with hF'
  have hjc : Continuous fun p : ℝ × E => F' p.1 p.2 := by
    have h1 := hf.1.continuous
    have h2 := (dd_contDiff hΨ v).continuous
    simp only [hF', shf]
    fun_prop
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod hf.2
    |>.exists_bound_of_continuousOn hjc.continuousOn
  have hM' : ∀ ε ∈ Set.Icc (-1 : ℝ) 1, ∀ y, ‖F' ε y‖ ≤ max M 0 := by
    intro ε hε y
    by_cases hy : y ∈ tsupport f
    · exact (hM (ε, y) ⟨hε, hy⟩).trans (le_max_left _ _)
    · simp [hF', image_eq_zero_of_notMem_tsupport hy]
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ρ) (bound := fun _ => max M 0)
    (F := fun ε y => Ψ (shf f v ε y)) (F' := F') (x₀ := (0 : ℝ))
    (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos)
    (Eventually.of_forall fun ε => (hΨ.continuous.comp (shf_cont hf v ε)).aestronglyMeasurable)
    (by simpa [shf] using hi) (hjc.comp (by fun_prop : Continuous fun y : E => ((0 : ℝ), y))
      |>.aestronglyMeasurable)
    (Eventually.of_forall fun y ε hε => hM' ε hε y) (integrable_const _)
    (Eventually.of_forall fun y ε _ => ?_)).2
  · simpa [hF', shf] using h
  · have h1 : HasDerivAt (fun ε : ℝ => shf f v ε y) (f y • v) ε := by
      have := (((hasDerivAt_id ε).mul_const (f y)).smul_const v).const_add y
      simpa [shf] using this
    have h2 := ((hΨ.differentiable (by simp) (shf f v ε y)).hasFDerivAt).comp_hasDerivAt ε h1
    convert! h2 using 1
    simp [hF', dd]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem log_deriv {g : E → ℝ} (hg : Continuous g) {G : ℝ} (hG : ∀ y, |g y| ≤ G) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hpos : ∀ ε : ℝ, |ε| < ε₀ → ∀ y, 1 / 2 ≤ 1 + ε * g y)
    {ρ : Measure E} [IsProbabilityMeasure ρ] :
    HasDerivAt (fun ε => ∫ y, Real.log (1 + ε * g y) ∂ρ) (∫ y, g y ∂ρ) 0 := by
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ρ) (bound := fun _ => 2 * G)
    (F := fun ε y => Real.log (1 + ε * g y)) (F' := fun ε y => g y / (1 + ε * g y))
    (x₀ := (0 : ℝ)) (Metric.ball_mem_nhds (0 : ℝ) hε₀)
    (Eventually.of_forall fun ε => ?_) (by simp) ?_
    (Eventually.of_forall fun y ε hε => ?_) (integrable_const _)
    (Eventually.of_forall fun y ε hε => ?_)).2
  · simpa using h
  · exact (Real.measurable_log.comp (by fun_prop : Continuous fun y => 1 + ε * g y).measurable)
      |>.aestronglyMeasurable
  · simpa using hg.aestronglyMeasurable
  · have hε' : |ε| < ε₀ := by simpa using hε
    have h1 := hpos ε hε' y
    rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 1 + ε * g y),
      div_le_iff₀ (by linarith)]
    have := hG y
    nlinarith [abs_nonneg (g y)]
  · have hε' : |ε| < ε₀ := by simpa using hε
    have h1 := hpos ε hε' y
    have h2 : HasDerivAt (fun ε : ℝ => 1 + ε * g y) (g y) ε := by
      simpa using ((hasDerivAt_id ε).mul_const (g y)).const_add 1
    exact h2.log (by linarith)

/-- **Euler–Lagrange equation of a step**, in one direction. -/
private theorem el_dir {Ψ : E → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) {β h : ℝ} {ρ₀ ρ : ProbabilityMeasure E}
    {π : ProbabilityMeasure (E × E)} (d : StepData Ψ β h ρ₀ ρ π) {f : E → ℝ} (hf : IsTest f)
    (v : E) :
    ∫ z, inner ℝ (z.2 - z.1) v * f z.2 ∂(π : Measure (E × E)) +
      h * ∫ y, (f y * dd v Ψ y - β⁻¹ * dd v f y) ∂(ρ : Measure E) = 0 := by
  obtain ⟨ε₀, hε₀, hsm⟩ := shf_small hf v
  obtain ⟨M, hM0, hM⟩ := hf.bdd
  obtain ⟨G, hG0, hG⟩ := (hf.dd v).bdd
  have hfc := hf.1.continuous
  have hgc := (hf.dd v).1.continuous
  set I1 := ∫ z, inner ℝ (z.1 - z.2) v * f z.2 ∂(π : Measure (E × E)) with hI1
  set I2 := ∫ z, (‖v‖ * f z.2) ^ 2 ∂(π : Measure (E × E)) with hI2
  set P : ℝ → ℝ := fun ε => ∫ y, Ψ (shf f v ε y) ∂(ρ : Measure E) with hP
  set Q : ℝ → ℝ := fun ε => ∫ y, Real.log (1 + ε * dd v f y) ∂(ρ : Measure E) with hQ
  have i1 : Integrable (fun z : E × E => inner ℝ (z.1 - z.2) v * f z.2) (π : Measure (E × E)) := by
    refine ((d.int.add (integrable_const 1)).const_mul (‖v‖ * M)).mono'
      (by fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [norm_mul]
    have a1 := norm_inner_le_norm (𝕜 := ℝ) (z.1 - z.2) v
    have a2 := hM z.2
    simp only [Pi.add_apply]
    calc _ ≤ (‖z.1 - z.2‖ * ‖v‖) * M := by gcongr
      _ = (‖v‖ * M) * ‖z.1 - z.2‖ := by ring
      _ ≤ _ := by gcongr; nlinarith [sq_nonneg (‖z.1 - z.2‖ - 1)]
  have i2 : Integrable (fun z : E × E => (‖v‖ * f z.2) ^ 2) (π : Measure (E × E)) := by
    refine Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable ((‖v‖ * M) ^ 2)
      (Eventually.of_forall fun z => ?_)
    rw [norm_pow, norm_mul, norm_norm]
    gcongr
    exact hM _
  -- minimality along the perturbation
  have hmin : ∀ ε : ℝ, |ε| < ε₀ →
      0 ≤ -ε * I1 + ε ^ 2 * (I2 / 2) + h * (P ε - P 0) - h * β⁻¹ * Q ε := by
    intro ε hε
    obtain ⟨hinj, hsur, hJ⟩ := hsm ε hε
    set Φ := shf f v ε with hΦ
    have hΦc : Continuous Φ := shf_cont hf v ε
    have hΦm := hΦc.measurable
    obtain ⟨hac, hllr⟩ := shf_llr hf v hinj hsur hJ (ρ := (ρ : Measure E)) d.fin.ac
    let ν : ProbabilityMeasure E :=
      ⟨(ρ : Measure E).map Φ, inferInstance⟩
    have hTm : Measurable fun z : E × E => (z.1, Φ z.2) := by fun_prop
    let π' : ProbabilityMeasure (E × E) :=
      ⟨(π : Measure (E × E)).map fun z => (z.1, Φ z.2),
        inferInstance⟩
    have hν : (ν : Measure E) = (ρ : Measure E).map Φ := rfl
    have hπ' : (π' : Measure (E × E)) = (π : Measure (E × E)).map fun z => (z.1, Φ z.2) := rfl
    have hc : MathlibExt.MeasureTheory.OptimalTransport.KantorovichWanted.IsCoupling ρ₀ ν π' := by
      refine ⟨?_, ?_⟩
      · rw [hπ', Measure.map_map measurable_fst hTm, d.cpl.1]
        rfl
      · rw [hπ', hν, Measure.map_map measurable_snd hTm, d.cpl.2,
          Measure.map_map hΦm measurable_snd]
        rfl
    have hlogb : Integrable (fun y => Real.log (1 + ε * dd v f y)) (ρ : Measure E) := by
      refine Integrable.of_bound ((Real.measurable_log.comp (by fun_prop :
        Continuous fun y => 1 + ε * dd v f y).measurable).aestronglyMeasurable) (1 + |ε| * G)
        (Eventually.of_forall fun y => ?_)
      have p1 := hJ y
      have p2 : |ε * dd v f y| ≤ |ε| * G := by rw [abs_mul]; gcongr; exact hG y
      have p3 := abs_le.mp p2
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · have := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + ε * dd v f y)
        have q : (1 + ε * dd v f y)⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (by linarith) two_pos]; linarith
        have : 0 ≤ |ε| * G := by positivity
        linarith
      · have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + ε * dd v f y)
        linarith
    have hnormΦ : ∀ y, ‖Φ y - y‖ ≤ |ε| * M * ‖v‖ := by
      intro y
      simp only [hΦ, shf, add_sub_cancel_left, norm_smul, norm_mul, Real.norm_eq_abs]
      gcongr
      exact hM y
    have hPint : Integrable (fun y => Ψ (Φ y)) (ρ : Measure E) := by
      have h1 : HasCompactSupport (fun y => Ψ (Φ y) - Ψ y) := by
        refine hf.2.mono fun y hy => ?_
        contrapose hy
        simp only [Function.mem_support, not_not] at hy ⊢
        simp [hΦ, shf, hy]
      have h2 := ((hΨ.continuous.comp hΦc).sub hΨ.continuous).integrable_of_hasCompactSupport
        (μ := (ρ : Measure E)) h1
      exact (h2.add d.fin.pot).congr (Eventually.of_forall fun y => by simp)
    have hFν : FinEnergy Ψ (ν : Measure E) := by
      refine ⟨hac, ?_, ?_, ?_⟩
      · rw [hν, integrable_map_measure (by fun_prop) hΦm.aemeasurable]
        refine (((d.fin.mom.const_mul 2).add (integrable_const (2 * (|ε| * M * ‖v‖) ^ 2)))).mono'
          (by simp only [Function.comp_def]; fun_prop) (Eventually.of_forall fun y => ?_)
        simp only [Function.comp_apply, norm_pow, norm_norm, Pi.add_apply]
        have : ‖Φ y‖ ≤ ‖y‖ + |ε| * M * ‖v‖ := by
          calc ‖Φ y‖ = ‖y + (Φ y - y)‖ := by congr 1; abel
            _ ≤ _ := (norm_add_le _ _).trans (by gcongr; exact hnormΦ y)
        have h0 := norm_nonneg (Φ y)
        nlinarith [sq_nonneg (‖y‖ - |ε| * M * ‖v‖)]
      · rw [hν, integrable_map_measure hΨ.continuous.aestronglyMeasurable hΦm.aemeasurable]
        exact hPint
      · rw [hν, integrable_map_measure (measurable_llr _ _).aestronglyMeasurable hΦm.aemeasurable]
        exact (d.fin.ent.sub hlogb).congr (hllr.mono fun y hy => hy.symm)
    have hD : ∫ z, ‖z.1 - z.2‖ ^ 2 ∂(π' : Measure (E × E)) =
        ∫ z, ‖z.1 - z.2‖ ^ 2 ∂(π : Measure (E × E)) - 2 * ε * I1 + ε ^ 2 * I2 ∧
        Integrable (fun z : E × E => ‖z.1 - z.2‖ ^ 2) (π' : Measure (E × E)) := by
      have e : ∀ z : E × E, ‖z.1 - Φ z.2‖ ^ 2 = ‖z.1 - z.2‖ ^ 2 -
          2 * ε * (inner ℝ (z.1 - z.2) v * f z.2) + ε ^ 2 * (‖v‖ * f z.2) ^ 2 := by
        intro z
        have : z.1 - Φ z.2 = (z.1 - z.2) - (ε * f z.2) • v := by simp only [hΦ, shf]; abel
        rw [this, norm_sub_sq_real, inner_smul_right, norm_smul, norm_mul, mul_pow, mul_pow,
          Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
        ring
      have hm : AEStronglyMeasurable (fun z : E × E => ‖z.1 - z.2‖ ^ 2)
          ((π : Measure (E × E)).map fun z => (z.1, Φ z.2)) := by fun_prop
      constructor
      · rw [hπ', integral_map hTm.aemeasurable hm]
        simp only
        simp_rw [e]
        rw [integral_add (f := fun z : E × E => ‖z.1 - z.2‖ ^ 2 -
          2 * ε * (inner ℝ (z.1 - z.2) v * f z.2)) (d.int.sub (i1.const_mul _)) (i2.const_mul _),
          integral_sub d.int (i1.const_mul _), integral_const_mul, integral_const_mul]
      · rw [hπ', integrable_map_measure hm hTm.aemeasurable]
        exact ((d.int.sub (i1.const_mul (2 * ε))).add (i2.const_mul (ε ^ 2))).congr
          (Eventually.of_forall fun z => (e z).symm)
    have hFE : FE Ψ β (ν : Measure E) = P ε +
        β⁻¹ * (∫ y, llr (ρ : Measure E) volume y ∂(ρ : Measure E) - Q ε) := by
      rw [FE, hν, integral_map hΦm.aemeasurable hΨ.continuous.aestronglyMeasurable,
        integral_map hΦm.aemeasurable (measurable_llr _ _).aestronglyMeasurable,
        integral_congr_ae hllr, integral_sub d.fin.ent hlogb]
    have hopt := d.opt ν π' hc hFν hD.2
    rw [hD.1, hFE, FE] at hopt
    have hP0 : P 0 = ∫ y, Ψ y ∂(ρ : Measure E) := by simp [hP, shf]
    rw [hP0]
    nlinarith
  have hP' := pot_deriv hΨ hf v d.fin.pot
  have hQ' := log_deriv hgc (G := G) (fun y => by simpa using hG y) hε₀
    (fun ε hε y => (hsm ε hε).2.2 y) (ρ := (ρ : Measure E))
  have hder : HasDerivAt (fun ε : ℝ => -ε * I1 + ε ^ 2 * (I2 / 2) + h * (P ε - P 0) -
      h * β⁻¹ * Q ε) (-1 * I1 + (2 * (0 : ℝ) ^ (2 - 1) * 1) * (I2 / 2) +
        h * (∫ y, f y * dd v Ψ y ∂(ρ : Measure E)) - h * β⁻¹ * ∫ y, dd v f y ∂(ρ : Measure E)) 0 :=
    ((((hasDerivAt_id (0 : ℝ)).neg.mul_const I1).add (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const
      (I2 / 2))).add ((hP'.sub_const (P 0)).const_mul h)).sub (hQ'.const_mul (h * β⁻¹))
  have hloc : IsLocalMin (fun ε : ℝ => -ε * I1 + ε ^ 2 * (I2 / 2) + h * (P ε - P 0) -
      h * β⁻¹ * Q ε) 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε₀] with ε hε
    have := hmin ε (by simpa using hε)
    simpa [hQ] using this
  have h0 := hloc.hasDerivAt_eq_zero hder
  have j1 : Integrable (fun y => f y * dd v Ψ y) (ρ : Measure E) :=
    (hf.1.continuous.mul (dd_contDiff hΨ v).continuous).integrable_of_hasCompactSupport
      hf.2.mul_right
  have j2 := (hf.dd v).integrable (ρ : Measure E)
  have hneg : ∫ z, inner ℝ (z.2 - z.1) v * f z.2 ∂(π : Measure (E × E)) = -I1 := by
    rw [hI1, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [← neg_sub z.1 z.2, inner_neg_left]; ring
  rw [hneg, integral_sub j1 (j2.const_mul _), integral_const_mul]
  simp at h0
  linarith

end

section

/-! ### A priori bounds and the weak equation along the scheme -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- the exponent of the reference law -/
private noncomputable def wt (Ψ : E → ℝ) (β : ℝ) (x : E) : ℝ := -(β * Ψ x) - ‖x‖ ^ 2

/-- the reference law `∝ exp (-β Ψ - |x|²)` -/
private noncomputable def refLaw (Ψ : E → ℝ) (β : ℝ) : Measure E := (volume : Measure E).tilted
    (wt Ψ β)

private theorem wt_int {Ψ : E → ℝ} (hc : Continuous Ψ) (h0 : ∀ x, 0 ≤ Ψ x) {β : ℝ} (hβ : 0 < β) :
    Integrable (fun x : E => Real.exp (wt Ψ β x)) := by
  refine (gauss_int (E := E) one_pos).mono' ?_ (Eventually.of_forall fun x => ?_)
  · unfold wt; fun_prop
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le, wt]
    refine Real.exp_le_exp.mpr ?_
    have := mul_nonneg hβ.le (h0 x)
    linarith

private theorem refLaw_prob {Ψ : E → ℝ} (hc : Continuous Ψ) (h0 : ∀ x, 0 ≤ Ψ x) {β : ℝ} (hβ : 0 < β)
    :
    IsProbabilityMeasure (refLaw Ψ β) := isProbabilityMeasure_tilted (wt_int hc h0 hβ)

private theorem kl_refLaw {Ψ : E → ℝ} (hc : Continuous Ψ) (h0 : ∀ x, 0 ≤ Ψ x) {β : ℝ} (hβ : 0 < β)
    {ρ : Measure E} [IsProbabilityMeasure ρ] (h : FinEnergy Ψ ρ) :
    klDiv ρ (refLaw Ψ β) ≠ ⊤ ∧ (klDiv ρ (refLaw Ψ β)).toReal =
      β * FE Ψ β ρ + ∫ x, ‖x‖ ^ 2 ∂ρ + Real.log (∫ x, Real.exp (wt Ψ β x)) := by
  have hw : Integrable (wt Ψ β) ρ := (h.pot.const_mul β).neg.sub h.mom
  obtain ⟨h1, h2⟩ := kl_tilt h.ac hw (wt_int hc h0 hβ) h.ent
  refine ⟨h1, h2.trans ?_⟩
  have e : ∫ x, wt Ψ β x ∂ρ = -(β * ∫ x, Ψ x ∂ρ) - ∫ x, ‖x‖ ^ 2 ∂ρ := by
    simp only [wt]
    rw [integral_sub (f := fun x => -(β * Ψ x)) (h.pot.const_mul β).neg h.mom, integral_neg,
      integral_const_mul]
  rw [e, FE, mul_add, mul_inv_cancel_left₀ hβ.ne']
  ring

/-- A trajectory of the scheme together with optimal plans. -/
private structure Tr (Ψ : E → ℝ) (β h : ℝ) (r : ℕ → ProbabilityMeasure E)
    (p : ℕ → ProbabilityMeasure (E × E)) : Prop where
  step : ∀ k, StepData Ψ β h (r k) (r (k + 1)) (p k)

private theorem exists_tr {Ψ : E → ℝ} (hc : Continuous Ψ) (h0 : ∀ x, 0 ≤ Ψ x) {β h : ℝ} (hβ : 0 < β)
    (hh : 0 < h) {r : ℕ → ProbabilityMeasure E} (hr0 : FinEnergy Ψ (r 0 : Measure E))
    (hs : IsJKOSequence Ψ β h r) : ∃ p, Tr Ψ β h r p := by
  have hf : ∀ k, FinEnergy Ψ (r k : Measure E) := by
    intro k
    induction k with
    | zero => exact hr0
    | succ k ih =>
      obtain ⟨π, hπ⟩ := exists_stepData hc h0 hβ hh ih (hs k)
      exact hπ.fin
  choose p hp using fun k => exists_stepData hc h0 hβ hh (hf k) (hs k)
  exact ⟨p, ⟨hp⟩⟩

section
variable {Ψ : E → ℝ} {β h : ℝ} {r : ℕ → ProbabilityMeasure E} {p : ℕ → ProbabilityMeasure (E × E)}

private theorem Tr.fin (d : Tr Ψ β h r p) (k : ℕ) : FinEnergy Ψ (r k : Measure E) := (d.step k).fin0

private theorem Tr.energy (d : Tr Ψ β h r p) (n : ℕ) : (∑ k ∈ Finset.range n, planCost (p k)) / 2 +
    h * FE Ψ β (r n : Measure E) ≤ h * FE Ψ β (r 0 : Measure E) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have := (d.step n).energy
    linarith

private theorem Tr.sqrt_mom (d : Tr Ψ β h r p) (n : ℕ) :
    Real.sqrt (∫ x, ‖x‖ ^ 2 ∂(r n : Measure E)) ≤ Real.sqrt (∫ x, ‖x‖ ^ 2 ∂(r 0 : Measure E)) +
      ∑ k ∈ Finset.Ico 0 n, Real.sqrt (planCost (p k)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Ico_succ_top (Nat.zero_le n)]
    have := (d.step n).mom
    linarith

private theorem Tr.lip (d : Tr Ψ β h r p) {φ : E → ℝ} (hφ : Measurable φ) {L : ℝ}
    (hL0 : 0 ≤ L) (hL : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖)
    (hi : ∀ k, Integrable φ (r k : Measure E)) {j n : ℕ} (hjn : j ≤ n) :
    |∫ x, φ x ∂(r n : Measure E) - ∫ x, φ x ∂(r j : Measure E)| ≤
      L * ∑ k ∈ Finset.Ico j n, Real.sqrt (planCost (p k)) := by
  induction n, hjn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn, mul_add]
    have h1 := (d.step n).lip hφ hL0 hL (hi _) (hi _)
    refine (abs_sub_le _ (∫ x, φ x ∂(r n : Measure E)) _).trans ?_
    linarith

private theorem cs_sum {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k) {j n : ℕ} (hjn : j ≤ n) {S : ℝ}
    (hS : ∑ k ∈ Finset.range n, c k ≤ S) :
    ∑ k ∈ Finset.Ico j n, Real.sqrt (c k) ≤ Real.sqrt (((n : ℝ) - j) * S) := by
  refine Real.le_sqrt_of_sq_le (sq_sum_le_card_mul_sum_sq.trans ?_)
  rw [Nat.card_Ico, Nat.cast_sub hjn]
  have h0 : (0 : ℝ) ≤ (n : ℝ) - j := sub_nonneg.mpr (Nat.cast_le.mpr hjn)
  refine mul_le_mul_of_nonneg_left ?_ h0
  simp only [Real.sq_sqrt (hc _)]
  refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => hc i).trans hS
  intro i hi
  exact Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2

/-- **A priori bounds** on a finite time horizon. -/
private theorem apriori (hβ : 0 < β) (h0 : ∀ x, 0 ≤ Ψ x) (ρ₀ : ProbabilityMeasure E) {T : ℝ}
    (hT : 0 < T) : ∃ K, 0 ≤ K ∧ ∀ (h : ℝ), 0 < h → ∀ r p, Tr Ψ β h r p → r 0 = ρ₀ →
      ∀ n : ℕ, n * h ≤ T → ∫ x, ‖x‖ ^ 2 ∂(r n : Measure E) ≤ K ∧
        ∫ x, Ψ x ∂(r n : Measure E) ≤ K ∧ ∑ k ∈ Finset.range n, planCost (p k) ≤ K * h := by
  set a := β / (8 * T) with ha
  have ha0 : 0 < a := by positivity
  set M0 := ∫ x, ‖x‖ ^ 2 ∂(ρ₀ : Measure E) with hM0
  have hM00 : 0 ≤ M0 := integral_nonneg fun x => by positivity
  set G := FE Ψ β (ρ₀ : Measure E) + β⁻¹ * logMass E a with hG
  set K1 := 4 * M0 + 8 * T * |G| with hK1
  have hK10 : 0 ≤ K1 := by positivity
  refine ⟨K1 + 2 * (|G| + K1 / (8 * T)), by positivity, fun h hh r p d hr n hn => ?_⟩
  set M := ∫ x, ‖x‖ ^ 2 ∂(r n : Measure E) with hM
  have hMn : 0 ≤ M := integral_nonneg fun x => by positivity
  set S := ∑ k ∈ Finset.range n, planCost (p k) with hS
  have hSn : 0 ≤ S := Finset.sum_nonneg fun k _ => planCost_nonneg _
  set P := ∫ x, Ψ x ∂(r n : Measure E) with hP
  have hPn : 0 ≤ P := integral_nonneg h0
  have e1 := d.energy n
  rw [hr] at e1
  have e2 : P - (M / (8 * T) + β⁻¹ * logMass E a) ≤ FE Ψ β (r n : Measure E) := by
    have h1 := mul_le_mul_of_nonneg_left (ent_lower (d.fin n) ha0) (inv_pos.mpr hβ).le
    have h2 : β⁻¹ * (a * M) = M / (8 * T) := by rw [ha]; field_simp
    rw [FE]
    calc _ = P + β⁻¹ * -(a * M + logMass E a) := by rw [← h2]; ring
      _ ≤ _ := by linarith
  have e3 : S ≤ 2 * h * (|G| + M / (8 * T)) := by
    have h1 := mul_le_mul_of_nonneg_left e2 hh.le
    have h2 := mul_le_mul_of_nonneg_left (le_abs_self G) hh.le
    have h3 := mul_nonneg hh.le hPn
    rw [hG] at h2 ⊢
    nlinarith
  have e4 : M ≤ 2 * M0 + 2 * (n * S) := by
    have h1 := d.sqrt_mom n
    have h2 := cs_sum (c := fun k => planCost (p k)) (fun k => planCost_nonneg _)
      (Nat.zero_le n) hS.ge
    rw [hr] at h1
    have h3 : Real.sqrt M ≤ Real.sqrt M0 + Real.sqrt (n * S) := by
      refine h1.trans (add_le_add le_rfl (h2.trans_eq ?_))
      simp
    have h4 := Real.sq_sqrt hMn
    have h5 := Real.sq_sqrt hM00
    have h6 := Real.sq_sqrt (by positivity : 0 ≤ n * S)
    have h7 := Real.sqrt_nonneg M
    nlinarith [sq_nonneg (Real.sqrt M0 - Real.sqrt (n * S))]
  have e5 : M ≤ K1 := by
    have h1 : n * S ≤ 2 * T * (|G| + M / (8 * T)) := by
      calc n * S ≤ n * (2 * h * (|G| + M / (8 * T))) := by gcongr
        _ = 2 * (n * h) * (|G| + M / (8 * T)) := by ring
        _ ≤ _ := by gcongr
    have h2 : 2 * T * (|G| + M / (8 * T)) = 2 * T * |G| + M / 4 := by field_simp; ring
    rw [hK1]; linarith
  have e6 : M / (8 * T) ≤ K1 / (8 * T) := by gcongr
  have e7 : FE Ψ β (r n : Measure E) ≤ FE Ψ β (ρ₀ : Measure E) :=
    le_of_mul_le_mul_left (by linarith) hh
  have e8 : 0 ≤ |G| + K1 / (8 * T) := by positivity
  refine ⟨by linarith, ?_, ?_⟩
  · have := le_abs_self G
    linarith
  · calc S ≤ 2 * h * (|G| + M / (8 * T)) := e3
      _ ≤ 2 * h * (|G| + K1 / (8 * T)) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hK10 hh.le]

/-- Relative entropy along the scheme. -/
private theorem Tr.kl (hc : Continuous Ψ) (h0 : ∀ x, 0 ≤ Ψ x) (hβ : 0 < β) (hh : 0 < h)
    (d : Tr Ψ β h r p) (n : ℕ) {S : ℝ} (hS : ∑ k ∈ Finset.range n, planCost (p k) ≤ S) :
    klDiv (r n : Measure E) (refLaw Ψ β) ≤ ENNReal.ofReal
      ((klDiv (r 0 : Measure E) (refLaw Ψ β)).toReal +
      (2 * Real.sqrt (∫ x, ‖x‖ ^ 2 ∂(r 0 : Measure E)) * Real.sqrt (n * S) + n * S)) := by
  obtain ⟨a1, a2⟩ := kl_refLaw hc h0 hβ (d.fin n)
  obtain ⟨b1, b2⟩ := kl_refLaw hc h0 hβ (d.fin 0)
  rw [← ENNReal.ofReal_toReal a1]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [a2, b2]
  have e7 : FE Ψ β (r n : Measure E) ≤ FE Ψ β (r 0 : Measure E) := by
    have := d.energy n
    have hSn : 0 ≤ ∑ k ∈ Finset.range n, planCost (p k) :=
      Finset.sum_nonneg fun k _ => planCost_nonneg _
    exact le_of_mul_le_mul_left (by linarith) hh
  have e8 := mul_le_mul_of_nonneg_left e7 hβ.le
  have hS0 : 0 ≤ S := (Finset.sum_nonneg fun k _ => planCost_nonneg _).trans hS
  have h1 := d.sqrt_mom n
  have h2 := cs_sum (c := fun k => planCost (p k)) (fun k => planCost_nonneg _) (Nat.zero_le n) hS
  simp only [Nat.cast_zero, sub_zero] at h2
  have h3 := h1.trans (add_le_add le_rfl h2)
  set M := ∫ x, ‖x‖ ^ 2 ∂(r n : Measure E)
  set M0 := ∫ x, ‖x‖ ^ 2 ∂(r 0 : Measure E)
  have h4 := Real.sq_sqrt (integral_nonneg (fun x => by positivity) : 0 ≤ M)
  have h5 := Real.sq_sqrt (integral_nonneg (fun x => by positivity) : 0 ≤ M0)
  have h6 := Real.sq_sqrt (by positivity : 0 ≤ n * S)
  have h7 : Real.sqrt M ^ 2 ≤ (Real.sqrt M0 + Real.sqrt (n * S)) ^ 2 := by gcongr
  nlinarith

end

/-! ### The weak equation along the scheme -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem taylor {ζ : E → ℝ} (hζ : IsTest ζ) :
    ∃ C, 0 ≤ C ∧ ∀ x y, |ζ y - ζ x - fderiv ℝ ζ y (y - x)| ≤ C * ‖x - y‖ ^ 2 := by
  have h1 : IsTest (fderiv ℝ ζ) := ⟨hζ.1.fderiv_right (m := ∞) (by simp), hζ.2.fderiv ℝ⟩
  obtain ⟨L, hL0, hL⟩ := h1.lip
  refine ⟨L, hL0, fun x y => ?_⟩
  have h := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := ζ)
    (f' := fderiv ℝ ζ) (φ := fderiv ℝ ζ y) (C := L * ‖x - y‖)
    (fun z _ => (hζ.1.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt)
    (fun z hz => (hL z y).trans ?_) (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  · rw [Real.norm_eq_abs] at h
    refine h.trans_eq ?_
    rw [norm_sub_rev y x]; ring
  · refine mul_le_mul_of_nonneg_left ?_ hL0
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    have : a • x + b • y - y = a • (x - y) := by
      have : b = 1 - a := by linarith
      rw [this]; module
    rw [this, norm_smul, Real.norm_of_nonneg ha]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem fderiv_basis (ζ : E → ℝ) (y w : E) :
    fderiv ℝ ζ y w = ∑ i, inner ℝ w (ob E i) * dd (ob E i) ζ y := by
  conv_lhs => rw [← (ob E).sum_repr w]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, (ob E).repr_apply_apply, real_inner_comm, smul_eq_mul, dd]

/-- One step solves the weak equation up to its squared cost. -/
private theorem step_weak {Ψ : E → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) {ζ : E → ℝ} (hζ : IsTest ζ) :
    ∃ C, 0 ≤ C ∧ ∀ (β h : ℝ) (ρ₀ ρ : ProbabilityMeasure E) (π : ProbabilityMeasure (E × E)),
      StepData Ψ β h ρ₀ ρ π → |∫ x, ζ x ∂(ρ : Measure E) - ∫ x, ζ x ∂(ρ₀ : Measure E) -
        h * ∫ x, Ls β⁻¹ Ψ ζ x ∂(ρ : Measure E)| ≤ C * planCost π := by
  obtain ⟨C, hC0, hC⟩ := taylor hζ
  refine ⟨C, hC0, fun β h ρ₀ ρ π d => ?_⟩
  have hζm := hζ.1.continuous.measurable
  have i1 := (d.int_fst hζm).2.mp (hζ.integrable _)
  have i2 := (d.int_snd hζm).2.mp (hζ.integrable _)
  have j : ∀ i, Integrable (fun z : E × E => inner ℝ (z.2 - z.1) (ob E i) * dd (ob E i) ζ z.2)
      (π : Measure (E × E)) := by
    intro i
    obtain ⟨M, hM0, hM⟩ := (hζ.dd (ob E i)).bdd
    have hdc := (hζ.dd (ob E i)).1.continuous
    refine (d.int_norm.1.mul_const M).mono'
      (by fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [norm_mul]
    refine mul_le_mul ?_ (hM _) (norm_nonneg _) (norm_nonneg _)
    refine (norm_inner_le_norm _ _).trans ?_
    rw [(ob E).norm_eq_one, mul_one, norm_sub_rev]
  have e1 : ∫ z, fderiv ℝ ζ z.2 (z.2 - z.1) ∂(π : Measure (E × E)) =
      h * ∫ x, Ls β⁻¹ Ψ ζ x ∂(ρ : Measure E) := by
    simp_rw [fderiv_basis ζ]
    rw [integral_finsetSum _ fun i _ => j i]
    simp only [Ls]
    rw [integral_finsetSum _ fun i _ => ((((hζ.dd (ob E i)).dd (ob E i)).const_smul β⁻¹).sub
      ((hζ.dd (ob E i)).smul (dd_contDiff hΨ _))).integrable _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := el_dir hΨ d (hζ.dd (ob E i)) (ob E i)
    rw [eq_neg_of_add_eq_zero_left h1, ← mul_neg, ← integral_neg]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [smul_eq_mul]
    ring
  have i3 : Integrable (fun z : E × E => fderiv ℝ ζ z.2 (z.2 - z.1)) (π : Measure (E × E)) := by
    simp_rw [fderiv_basis ζ]
    exact integrable_finsetSum _ fun i _ => j i
  rw [← e1, (d.int_fst hζm).1, (d.int_snd hζm).1, ← integral_sub i2 i1,
    ← integral_sub (by exact i2.sub i1) i3, planCost, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans ?_
  refine integral_mono ((i2.sub i1).sub i3).abs (d.int.const_mul C) fun z => hC _ _

/-- The weak equation over many steps. -/
private theorem Tr.weak {Ψ : E → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) {β h : ℝ} {r : ℕ → ProbabilityMeasure E}
    {p : ℕ → ProbabilityMeasure (E × E)} (d : Tr Ψ β h r p) (hh : 0 ≤ h) {ζ : E → ℝ}
    (hζ : IsTest ζ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (β h : ℝ) (ρ₀ ρ : ProbabilityMeasure E) (π : ProbabilityMeasure (E × E)),
      StepData Ψ β h ρ₀ ρ π → |∫ x, ζ x ∂(ρ : Measure E) - ∫ x, ζ x ∂(ρ₀ : Measure E) -
        h * ∫ x, Ls β⁻¹ Ψ ζ x ∂(ρ : Measure E)| ≤ C * planCost π) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ x y, |Ls β⁻¹ Ψ ζ x - Ls β⁻¹ Ψ ζ y| ≤ L * ‖x - y‖) {j n m : ℕ} (hjm : j ≤ m)
    (hmn : m ≤ n) {S : ℝ} (hS : ∑ k ∈ Finset.range n, planCost (p k) ≤ S) :
    |∫ x, ζ x ∂(r n : Measure E) - ∫ x, ζ x ∂(r j : Measure E) -
      ((n : ℝ) - j) * h * ∫ x, Ls β⁻¹ Ψ ζ x ∂(r m : Measure E)| ≤
      C * S + ((n : ℝ) - j) * h * (L * Real.sqrt (((n : ℝ) - j) * S)) := by
  have hjn := hjm.trans hmn
  have hLt := hζ.Ls (κ := β⁻¹) hΨ
  set A := ∑ k ∈ Finset.Ico j n, Real.sqrt (planCost (p k)) with hA
  have hA' := cs_sum (c := fun k => planCost (p k)) (fun k => planCost_nonneg _) hjn hS
  have hpair : ∀ u v, j ≤ u → u ≤ v → v ≤ n → |∫ x, Ls β⁻¹ Ψ ζ x ∂(r v : Measure E) -
      ∫ x, Ls β⁻¹ Ψ ζ x ∂(r u : Measure E)| ≤ L * A := by
    intro u v hu huv hv
    refine (d.lip hLt.1.continuous.measurable hL0 hL (fun k => hLt.integrable _) huv).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hL0
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hu hv)
      fun _ _ _ => Real.sqrt_nonneg _
  have hterm : ∀ k ∈ Finset.Ico j n, |∫ x, ζ x ∂(r (k + 1) : Measure E) -
      ∫ x, ζ x ∂(r k : Measure E) - h * ∫ x, Ls β⁻¹ Ψ ζ x ∂(r m : Measure E)| ≤
        C * planCost (p k) + h * (L * A) := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
    have h1 := hC _ _ _ _ _ (d.step k)
    have h2 : |∫ x, Ls β⁻¹ Ψ ζ x ∂(r (k + 1) : Measure E) -
        ∫ x, Ls β⁻¹ Ψ ζ x ∂(r m : Measure E)| ≤ L * A := by
      rcases le_total (k + 1) m with h | h
      · rw [abs_sub_comm]; exact hpair _ _ (by lia) h hmn
      · exact hpair _ _ hjm h (by lia)
    have h3 := mul_le_mul_of_nonneg_left h2 hh
    rw [← abs_of_nonneg hh, ← abs_mul, abs_of_nonneg hh] at h3
    refine le_trans ?_ (add_le_add h1 h3)
    refine le_trans (le_of_eq ?_) (abs_add_le _ _)
    congr 1; ring
  have hsum : ∑ k ∈ Finset.Ico j n, (∫ x, ζ x ∂(r (k + 1) : Measure E) -
      ∫ x, ζ x ∂(r k : Measure E) - h * ∫ x, Ls β⁻¹ Ψ ζ x ∂(r m : Measure E)) =
      ∫ x, ζ x ∂(r n : Measure E) - ∫ x, ζ x ∂(r j : Measure E) -
      ((n : ℝ) - j) * h * ∫ x, Ls β⁻¹ Ψ ζ x ∂(r m : Measure E) := by
    rw [Finset.sum_sub_distrib, Finset.sum_Ico_sub (fun k => ∫ x, ζ x ∂(r k : Measure E)) hjn,
      Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hjn]
    ring
  rw [← hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
    Nat.cast_sub hjn]
  have h0 : (0 : ℝ) ≤ (n : ℝ) - j := sub_nonneg.mpr (Nat.cast_le.mpr hjn)
  have h5 : ∑ k ∈ Finset.Ico j n, planCost (p k) ≤ S :=
    (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => Finset.mem_range.mpr
      (Finset.mem_Ico.mp hi).2) fun i _ _ => planCost_nonneg _).trans hS
  calc _ = C * ∑ k ∈ Finset.Ico j n, planCost (p k) + ((n : ℝ) - j) * h * (L * A) := by ring
    _ ≤ _ := by gcongr

end

section

/-! ### Relative entropy and convergence of integrals -/

variable {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]

omit [TopologicalSpace X] [PolishSpace X] [BorelSpace X] in
/-- Entropy controls uniform integrability. -/
private theorem ui {γ ν : Measure X} [IsProbabilityMeasure γ] [IsProbabilityMeasure ν] {K : ℝ}
    (hK0 : 0 ≤ K) (hK : klDiv ν γ ≤ ENNReal.ofReal K) {u : X → ℝ} (hu : Measurable u)
    (hu0 : ∀ x, 0 ≤ u x) {B : ℝ} (hB : ∀ x, u x ≤ B) {l : ℝ} (hl : 0 < l) :
    ∫ x, u x ∂ν ≤ K / l + Real.exp (l * B) * ∫ x, u x ∂γ := by
  have hne : klDiv ν γ ≠ ⊤ := (hK.trans_lt ENNReal.ofReal_lt_top).ne
  have hb : ∀ x, |l * u x| ≤ l * B := fun x => by
    rw [abs_of_nonneg (mul_nonneg hl.le (hu0 x))]; gcongr; exact hB x
  have hum : Measurable fun x => l * u x := hu.const_mul l
  have h1 := integral_sub_log_integral_exp_le_toReal_klDiv hne hum hb
  have h2 : (klDiv ν γ).toReal ≤ K := ENNReal.toReal_le_of_le_ofReal hK0 hK
  have huγ : Integrable u γ := (integrable_of_bounded hu (C := B) fun x => by
    rw [abs_of_nonneg (hu0 x)]; exact hB x).1
  obtain ⟨-, he⟩ := integrable_of_bounded (μ := γ) hum hb
  have h3 : ∫ x, Real.exp (l * u x) ∂γ ≤ 1 + l * Real.exp (l * B) * ∫ x, u x ∂γ := by
    rw [← integral_const_mul]
    calc _ ≤ ∫ x, (1 + l * Real.exp (l * B) * u x) ∂γ := by
          refine integral_mono he ((integrable_const 1).add (huγ.const_mul _)) fun x => ?_
          have a1 := Real.add_one_le_exp (-(l * u x))
          have a2 : Real.exp (l * u x) * Real.exp (-(l * u x)) = 1 := by
            rw [← Real.exp_add]; simp
          have a3 : Real.exp (l * u x) ≤ Real.exp (l * B) :=
            Real.exp_le_exp.mpr ((le_abs_self _).trans (hb x))
          have a4 := mul_le_mul_of_nonneg_left a1 (Real.exp_pos (l * u x)).le
          have a5 := mul_le_mul_of_nonneg_left a3 (mul_nonneg hl.le (hu0 x))
          simp only
          nlinarith
      _ = _ := by
          rw [integral_add (integrable_const 1) (huγ.const_mul _)]
          simp
  have h4 : Real.log (∫ x, Real.exp (l * u x) ∂γ) ≤ l * Real.exp (l * B) * ∫ x, u x ∂γ := by
    have hpos : 0 < ∫ x, Real.exp (l * u x) ∂γ := integral_exp_pos he
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  rw [integral_const_mul] at h1
  have h5 : l * ∫ x, u x ∂ν ≤ l * (K / l + Real.exp (l * B) * ∫ x, u x ∂γ) := by
    rw [mul_add, mul_div_cancel₀ _ hl.ne']
    nlinarith
  exact le_of_mul_le_mul_left h5 hl

/-- With an entropy bound, narrow convergence tests against bounded measurable functions. -/
private theorem upgrade {γ : Measure X} [IsProbabilityMeasure γ] {ι : Type*} {l : Filter ι}
    {ν : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X} (h : Tendsto ν l (𝓝 μ)) {K : ℝ}
    (hK0 : 0 ≤ K) (hK : ∀ᶠ i in l, klDiv (ν i : Measure X) γ ≤ ENNReal.ofReal K)
    (hKμ : klDiv (μ : Measure X) γ ≤ ENNReal.ofReal K) {g : X → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) :
    Tendsto (fun i => ∫ x, g x ∂(ν i : Measure X)) l (𝓝 (∫ x, g x ∂(μ : Measure X))) := by
  have hC0 : 0 ≤ C := by
    have := μ.nonempty
    exact (abs_nonneg _).trans (hC (Classical.arbitrary X))
  rw [Metric.tendsto_nhds]
  intro δ hδ
  set lam := 8 * K / δ + 1 with hlam
  have hlam0 : 0 < lam := by positivity
  have hq : K / lam ≤ δ / 8 := by
    rw [div_le_iff₀ hlam0, hlam]
    have : δ / 8 * (8 * K / δ + 1) = K + δ / 8 := by field_simp
    rw [this]; linarith
  set ε := δ / 8 * Real.exp (-(lam * (2 * C))) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨f, hf, hfi⟩ := (integrable_of_bounded (μ := γ) hg hC).1
    |>.exists_boundedContinuous_integral_sub_le hε0
  set F : X → ℝ := fun x => max (-C) (min (f x) C) with hF
  have hFc : Continuous F := continuous_const.max (f.continuous.min continuous_const)
  have hFb : ∀ x, |F x| ≤ C := fun x => abs_le.mpr
    ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  let F' : X →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup F hFc C hFb
  set u : X → ℝ := fun x => |g x - F x| with hu
  have hum : Measurable u := _root_.continuous_abs.measurable.comp (hg.sub hFc.measurable)
  have hub : ∀ x, u x ≤ 2 * C := fun x => by
    have := abs_sub (g x) (F x); have := hC x; have := hFb x; simp only [hu]; linarith
  have hug : ∫ x, u x ∂γ ≤ ε := by
    refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _)
      ((integrable_of_bounded (μ := γ) hg hC).1.sub hfi).norm (Eventually.of_forall fun x => ?_)) hf
    simp only [hu, hF, Pi.sub_apply, Real.norm_eq_abs]
    obtain ⟨c1, c2⟩ := abs_le.mp (hC x)
    have e : g x = max (-C) (min (g x) C) := by rw [min_eq_left c2, max_eq_right c1]
    calc |g x - max (-C) (min (f x) C)|
        = |max (-C) (min (g x) C) - max (-C) (min (f x) C)| := by rw [← e]
      _ ≤ |min (g x) C - min (f x) C| := by
          simpa using abs_max_sub_max_le_max (-C) (min (g x) C) (-C) (min (f x) C)
      _ ≤ _ := by simpa using abs_min_sub_min_le_max (g x) C (f x) C
  have hclose : ∀ ν : ProbabilityMeasure X, klDiv (ν : Measure X) γ ≤ ENNReal.ofReal K →
      |∫ x, g x ∂(ν : Measure X) - ∫ x, F x ∂(ν : Measure X)| ≤ δ / 4 := by
    intro ν hν
    rw [← integral_sub (integrable_of_bounded hg hC).1
      (integrable_of_bounded hFc.measurable hFb).1]
    refine abs_integral_le_integral_abs.trans ((ui hK0 hν hum (fun x => abs_nonneg _) hub
      hlam0).trans ?_)
    have : Real.exp (lam * (2 * C)) * ∫ x, u x ∂γ ≤ δ / 8 := by
      calc _ ≤ Real.exp (lam * (2 * C)) * ε := by gcongr
        _ = δ / 8 * (Real.exp (lam * (2 * C)) * Real.exp (-(lam * (2 * C)))) := by rw [hε]; ring
        _ = _ := by rw [← Real.exp_add]; simp
    linarith
  have hFt := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h) F'
  filter_upwards [hK, (Metric.tendsto_nhds.mp hFt) (δ / 4) (by positivity)] with i h1 h2
  have h3 := hclose _ h1
  have h4 := hclose _ hKμ
  rw [Real.dist_eq] at h2 ⊢
  change |∫ x, F x ∂(ν i : Measure X) - ∫ x, F x ∂(μ : Measure X)| < _ at h2
  rw [abs_le] at h3 h4
  rw [abs_lt] at h2 ⊢
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2, h2.1, h2.2]

/-- Lower semicontinuity of the relative entropy. -/
private theorem kl_lsc {γ : Measure X} [IsProbabilityMeasure γ] {ι : Type*} {l : Filter ι} [l.NeBot]
    {ν : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X} (h : Tendsto ν l (𝓝 μ)) {K : ι → ℝ}
    {K₀ : ℝ} (hK0 : ∀ᶠ i in l, 0 ≤ K i) (hKl : Tendsto K l (𝓝 K₀))
    (hK : ∀ᶠ i in l, klDiv (ν i : Measure X) γ ≤ ENNReal.ofReal (K i)) :
    klDiv (μ : Measure X) γ ≤ ENNReal.ofReal K₀ := by
  have hK₀ : 0 ≤ K₀ := ge_of_tendsto hKl hK0
  have h1 : (klDiv (μ : Measure X) γ : EReal) ≤ ((K₀ : ℝ) : EReal) := by
    rw [klDiv_eq_iSup_boundedContinuous]
    refine iSup_le fun f => ?_
    rw [EReal.coe_le_coe_iff]
    refine le_of_tendsto_of_tendsto
      ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h f).sub_const _) hKl ?_
    filter_upwards [hK, hK0] with i hi hi0
    refine (integral_sub_log_integral_exp_le_toReal_klDiv (hi.trans_lt ENNReal.ofReal_lt_top).ne
      f.continuous.measurable (C := ‖f‖) fun x => f.norm_coe_le_norm x).trans
      (ENNReal.toReal_le_of_le_ofReal hi0 hi)
  rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hK₀]
  exact h1

/-- Pinsker's inequality for the tilted reference law. -/
private theorem pinsker_tilt {Q ν : Measure X} [IsProbabilityMeasure Q] [IsProbabilityMeasure ν]
    (hne : klDiv ν Q ≠ ⊤) (f : X →ᵇ ℝ) {g : X → ℝ} (hg : Measurable g) (hg1 : ∀ x, |g x| ≤ 1) :
    |∫ x, g x ∂ν - ∫ x, g x ∂(Q.tilted f)| ≤ √(2 * ((klDiv ν Q).toReal -
      (∫ x, f x ∂ν - Real.log (∫ x, Real.exp (f x) ∂Q)))) := by
  have hb : ∀ x, |f x| ≤ ‖f‖ := fun x => f.norm_coe_le_norm x
  have hfν := (integrable_of_bounded (μ := ν) f.continuous.measurable hb).1
  have hfQ := (integrable_of_bounded (μ := Q) f.continuous.measurable hb).2
  have := isProbabilityMeasure_tilted hfQ
  obtain ⟨hac, hllr⟩ := klDiv_ne_top_iff.mp hne
  have hac' : ν ≪ Q.tilted f := hac.trans (absolutelyContinuous_tilted hfQ)
  have ht := integrable_llr_tilted_right hac hfν hllr hfQ
  have hne' : klDiv ν (Q.tilted f) ≠ ⊤ := klDiv_ne_top hac' ht
  have e : (klDiv ν (Q.tilted f)).toReal =
      (klDiv ν Q).toReal - (∫ x, f x ∂ν - Real.log (∫ x, Real.exp (f x) ∂Q)) := by
    rw [toReal_klDiv_of_measure_eq hac' (by simp), toReal_klDiv_of_measure_eq hac (by simp),
      integral_llr_tilted_right hac hfν hfQ hllr]
    ring
  have hsub : HasSubgaussianMGF (fun x => g x - ∫ y, g y ∂(Q.tilted f)) 1 (Q.tilted f) := by
    have := hasSubgaussianMGF_of_mem_Icc (μ := Q.tilted f) (X := g) (a := -1) (b := 1)
      hg.aemeasurable (Eventually.of_forall fun x => abs_le.mp (hg1 x))
    convert this using 1
    ext
    norm_num
  have h := (abs_integral_sub_integral_le_sqrt hne' hg hsub).2
  rw [e] at h
  simpa using h

/-- Narrow convergence together with convergence of entropies gives strong convergence. -/
private theorem strong {Q : Measure X} [IsProbabilityMeasure Q] {P : ProbabilityMeasure X}
    (hP : klDiv (P : Measure X) Q ≠ ⊤) {ι : Type*} {l : Filter ι} {m : ι → ProbabilityMeasure X}
    (hw : Tendsto m l (𝓝 P)) {err : ι → ℝ} (herr0 : ∀ᶠ i in l, 0 ≤ err i)
    (herr : Tendsto err l (𝓝 0))
    (hk : ∀ᶠ i in l, klDiv (m i : Measure X) Q ≤
      ENNReal.ofReal ((klDiv (P : Measure X) Q).toReal + err i)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in l, ∀ g : X → ℝ, Measurable g → (∀ x, |g x| ≤ 1) →
      |∫ x, g x ∂(m i : Measure X) - ∫ x, g x ∂(P : Measure X)| ≤ δ := by
  set k0 := (klDiv (P : Measure X) Q).toReal with hk0
  set δ' := δ ^ 2 / 16 with hδ'
  have hδ'0 : 0 < δ' := by positivity
  have hsq : √(4 * δ') = δ / 2 := by
    rw [show 4 * δ' = (δ / 2) ^ 2 by rw [hδ']; ring, Real.sqrt_sq (by positivity)]
  obtain ⟨f, hf⟩ : ∃ f : X →ᵇ ℝ, k0 - δ' <
      ∫ x, f x ∂(P : Measure X) - Real.log (∫ x, Real.exp (f x) ∂Q) := by
    have h1 := klDiv_eq_iSup_boundedContinuous (P : Measure X) Q
    have h2 : ((k0 - δ' : ℝ) : EReal) < (klDiv (P : Measure X) Q : EReal) := by
      rw [← EReal.coe_ennreal_toReal hP, EReal.coe_lt_coe_iff]; linarith
    rw [h1, lt_iSup_iff] at h2
    obtain ⟨f, hf⟩ := h2
    exact ⟨f, EReal.coe_lt_coe_iff.mp hf⟩
  have hft := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw f
  have hlim : Tendsto (fun i => k0 + err i - (∫ x, f x ∂(m i : Measure X) -
      Real.log (∫ x, Real.exp (f x) ∂Q))) l
      (𝓝 (k0 + 0 - (∫ x, f x ∂(P : Measure X) - Real.log (∫ x, Real.exp (f x) ∂Q)))) :=
    (herr.const_add k0).sub (hft.sub_const _)
  filter_upwards [hk, herr0, hlim.eventually (gt_mem_nhds (by linarith :
    k0 + 0 - (∫ x, f x ∂(P : Measure X) - Real.log (∫ x, Real.exp (f x) ∂Q)) < 2 * δ'))]
    with i hi1 hi0 hi2 g hg hg1
  have hne : klDiv (m i : Measure X) Q ≠ ⊤ := (hi1.trans_lt ENNReal.ofReal_lt_top).ne
  have a1 := pinsker_tilt hne f hg hg1
  have a2 := pinsker_tilt hP f hg hg1
  have b1 : (klDiv (m i : Measure X) Q).toReal ≤ k0 + err i :=
    ENNReal.toReal_le_of_le_ofReal (add_nonneg ENNReal.toReal_nonneg hi0) hi1
  have a1' := a1.trans (Real.sqrt_le_sqrt (by linarith : _ ≤ 4 * δ'))
  have a2' := a2.trans (Real.sqrt_le_sqrt (by linarith : _ ≤ 4 * δ'))
  rw [hsq] at a1' a2'
  rw [abs_sub_comm] at a2'
  calc _ ≤ _ := abs_sub_le _ (∫ x, g x ∂(Q.tilted f)) _
    _ ≤ δ := by linarith

end

section

/-! ### Fourier inversion almost everywhere -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem inv_eq_vec (H : E → ℂ) :
    𝓕⁻ H = VectorFourier.fourierIntegral Real.fourierChar volume (-innerₗ E) H := by
  ext x
  rw [Real.fourierInv_eq]
  simp [VectorFourier.fourierIntegral]

private theorem four_eq_vec (H : E → ℂ) :
    𝓕 H = VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ E) H := rfl

private theorem inv_continuous {H : E → ℂ} (hH : Integrable H) : Continuous (𝓕⁻ H) := by
  rw [inv_eq_vec]
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by simpa using (continuous_inner (𝕜 := ℝ) (E := E)).neg) hH

/-- Fourier inversion almost everywhere for integrable functions with integrable transform. -/
private theorem ae_inv {f : E → ℂ} (hf : Integrable f) (hf' : Integrable (𝓕 f)) :
    ∀ᵐ x, f x = 𝓕⁻ (𝓕 f) x := by
  have hc : Continuous (𝓕⁻ (𝓕 f)) := inv_continuous hf'
  refine ae_eq_of_integral_contDiff_smul_eq hf.locallyIntegrable hc.locallyIntegrable
    fun g hg hgc => ?_
  have hG1 : HasCompactSupport (fun x => (g x : ℂ)) := hgc.comp_left Complex.ofReal_zero
  have hG2 : ContDiff ℝ ∞ (fun x => (g x : ℂ)) := Complex.ofRealCLM.contDiff.comp hg
  let G : 𝓢(E, ℂ) := hG1.toSchwartzMap hG2
  have hGc : (G : E → ℂ) = fun x => (g x : ℂ) := rfl
  let K : 𝓢(E, ℂ) := 𝓕⁻ G
  have hK1 : (K : E → ℂ) = 𝓕⁻ (G : E → ℂ) := SchwartzMap.fourierInv_coe G
  have hK2 : 𝓕 (K : E → ℂ) = (G : E → ℂ) := by
    rw [← SchwartzMap.fourier_coe]
    simp [K]
  have hLc : Continuous fun p : E × E => (innerₗ E) p.1 p.2 := by
    simpa using continuous_inner (𝕜 := ℝ) (E := E)
  have hLc' : Continuous fun p : E × E => (-innerₗ E) p.1 p.2 := by
    simpa using (continuous_inner (𝕜 := ℝ) (E := E)).neg
  have hfl : (innerₗ E).flip = innerₗ E := by
    ext x y; simp
  have hfl' : (-innerₗ E).flip = -innerₗ E := by
    ext x y; simp [real_inner_comm]
  have e1 := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume)
    Real.continuous_fourierChar hLc' hf' G.integrable
  have e2 := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume)
    Real.continuous_fourierChar hLc hf K.integrable
  rw [hfl', ← inv_eq_vec, ← inv_eq_vec, ← hK1] at e1
  rw [hfl, ← four_eq_vec, ← four_eq_vec, hK2] at e2
  rw [e2] at e1
  simp only [hGc, smul_eq_mul] at e1
  simp only [Complex.real_smul]
  simp_rw [mul_comm ((g _ : ℝ) : ℂ)]
  exact e1.symm

end

section

/-! ### The Fourier transform of a localized weak solution -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- the plane wave `exp (-2πi⟪ξ, x⟫)`. -/
private noncomputable def wv {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ξ x : V) :
    ℂ :=
  Complex.exp (((-(2 * Real.pi * inner ℝ ξ x) : ℝ) : ℂ) * Complex.I)

private theorem norm_wv {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ξ x : V) :
    ‖wv ξ x‖ = 1 := by
  rw [wv, Complex.norm_exp_ofReal_mul_I]

private theorem wv_contDiff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ξ : V) :
    ContDiff ℝ ∞ (wv ξ) := by
  unfold wv
  have h1 : ContDiff ℝ ∞ (fun x : V => -(2 * Real.pi * inner ℝ ξ x)) :=
    (contDiff_const.mul (innerSL ℝ ξ).contDiff).neg
  exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp h1).mul contDiff_const)

private theorem wv_continuous {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    Continuous (fun p : V × V => wv p.1 p.2) := by
  unfold wv
  fun_prop

private theorem dd_wv {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ξ v x : V) :
    dd v (wv ξ) x = (((-(2 * Real.pi * inner ℝ ξ v) : ℝ) : ℂ) * Complex.I) * wv ξ x := by
  have h1 : HasFDerivAt (fun x : V => -(2 * Real.pi * inner ℝ ξ x))
      (-((2 * Real.pi) • (innerSL ℝ ξ))) x :=
    (((innerSL ℝ ξ).hasFDerivAt).const_mul (2 * Real.pi)).neg
  have h2 : HasFDerivAt (fun x : V => ((-(2 * Real.pi * inner ℝ ξ x) : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (-((2 * Real.pi) • (innerSL ℝ ξ)))) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x h1
  have h3 := (h2.mul_const Complex.I).cexp
  have h4 : fderiv ℝ (wv ξ) x = _ := h3.fderiv
  rw [dd, h4]
  simp [wv, mul_comm]

/-- the first-order coefficient -/
private noncomputable def co (κ : ℝ) (Ψ : E → ℝ) (φ : E → ℂ) (i : Fin (Module.finrank ℝ E)) : E → ℂ
    :=
  fun x => (2 * κ) • dd (ob E i) φ x - dd (ob E i) Ψ x • φ x

omit [MeasurableSpace E] [BorelSpace E] in
private theorem IsTest.co {κ : ℝ} {Ψ : E → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) {φ : E → ℂ} (hφ : IsTest φ)
    (i : Fin (Module.finrank ℝ E)) : IsTest (co κ Ψ φ i) :=
  ((hφ.dd _).const_smul _).sub (hφ.smul (dd_contDiff hΨ _))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem IsTest.mul_wv {φ : E → ℂ} (hφ : IsTest φ) (ξ : E) : IsTest (fun x => φ x * wv ξ x)
    :=
  ⟨hφ.1.mul (wv_contDiff ξ), hφ.2.mul_right⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- the symbol computation -/
private theorem Ls_mul_wv {κ : ℝ} {Ψ : E → ℝ} {φ : E → ℂ} (hφ : IsTest φ) (ξ x : E) :
    Ls κ Ψ (fun x => φ x * wv ξ x) x =
      Ls κ Ψ φ x * wv ξ x +
      ∑ i, (((-(2 * Real.pi * inner ℝ ξ (ob E i)) : ℝ) : ℂ) * Complex.I) * (co κ Ψ φ i x * wv ξ x)
      - ((κ * (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * (φ x * wv ξ x) := by
  have hn : ‖ξ‖ ^ 2 = ∑ i, (inner ℝ ξ (ob E i)) ^ 2 := by
    rw [← (ob E).sum_sq_norm_inner_right ξ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs, real_inner_comm]
  rw [hn, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
  simp only [Ls]
  rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  set v := ob E i
  have h1 : dd v (fun x => φ x * wv ξ x) = fun x =>
      φ x * ((((-(2 * Real.pi * inner ℝ ξ v) : ℝ) : ℂ) * Complex.I) * wv ξ x)
        + dd v φ x * wv ξ x := by
    ext y
    rw [dd_mul hφ.1 (wv_contDiff ξ), dd_wv]
  set z : ℂ := ((-(2 * Real.pi * inner ℝ ξ v) : ℝ) : ℂ) * Complex.I with hz
  have h2 : dd v (dd v (fun x => φ x * wv ξ x)) x =
      z * (φ x * (z * wv ξ x) + dd v φ x * wv ξ x)
        + (dd v φ x * (z * wv ξ x) + dd v (dd v φ) x * wv ξ x) := by
    rw [h1]
    have e1 : (fun x => φ x * (z * wv ξ x) + dd v φ x * wv ξ x) =
        fun x => (z * φ x + dd v φ x) * wv ξ x := by
      ext y; ring
    rw [e1, dd_mul ((contDiff_const.mul hφ.1).add (hφ.dd v).1) (wv_contDiff ξ), dd_wv, ← hz]
    have e2 : dd v (fun y => z * φ y + dd v φ y) x = z * dd v φ x + dd v (dd v φ) x := by
      have := (((hφ.1.differentiable (by simp) x).hasFDerivAt.const_mul z).add
        (((hφ.dd v).1).differentiable (by simp) x).hasFDerivAt).fderiv
      have h' : fderiv ℝ (fun y => z * φ y + dd v φ y) x = _ := this
      rw [dd, h']
      simp [dd]
    rw [e2]
    ring
  rw [h2, h1]
  have hz2 : z * z = -(((2 * Real.pi) ^ 2 * inner ℝ ξ v ^ 2 : ℝ) : ℂ) := by
    rw [hz]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  simp only [co, Complex.real_smul]
  have e3 : ((κ * (2 * Real.pi) ^ 2 * inner ℝ ξ v ^ 2 : ℝ) : ℂ) = -(κ : ℂ) * (z * z) := by
    rw [hz2]; push_cast; ring
  change _ = _ - ((κ * (2 * Real.pi) ^ 2 * inner ℝ ξ v ^ 2 : ℝ) : ℂ) * _
  rw [e3]
  push_cast
  ring

/-- A curve of probability measures solving the equation weakly for `t > 0`. -/
private structure WeakSol (κ : ℝ) (Ψ : E → ℝ) (μ : ℝ → Measure E) : Prop where
  prob : ∀ t, IsProbabilityMeasure (μ t)
  deriv : ∀ φ : E → ℝ, IsTest φ → ∀ t > 0,
    HasDerivAt (fun s => ∫ x, φ x ∂(μ s)) (∫ x, Ls κ Ψ φ x ∂(μ t)) t

variable {κ : ℝ} {Ψ : E → ℝ} {μ : ℝ → Measure E}

private theorem WeakSol.derivC (h : WeakSol κ Ψ μ) (hΨ : ContDiff ℝ ∞ Ψ) {φ : E → ℂ} (hφ : IsTest φ)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => ∫ x, φ x ∂(μ s)) (∫ x, Ls κ Ψ φ x ∂(μ t)) t := by
  have := h.prob
  have key : ∀ (ψ : E → ℂ), IsTest ψ → ∀ s, ∫ x, ψ x ∂(μ s) =
      ((∫ x, Complex.reCLM (ψ x) ∂(μ s) : ℝ) : ℂ) +
        ((∫ x, Complex.imCLM (ψ x) ∂(μ s) : ℝ) : ℂ) * Complex.I := by
    intro ψ hψ s
    have := integral_re_add_im (hψ.integrable (μ s))
    simpa using this.symm
  have h1 := (h.deriv _ (hφ.clm Complex.reCLM) t ht).ofReal_comp
  have h2 := (h.deriv _ (hφ.clm Complex.imCLM) t ht).ofReal_comp
  have h3 := h1.add (h2.mul_const Complex.I)
  rw [key _ (hφ.Ls hΨ) t]
  rw [Ls_clm _ hφ.1, Ls_clm _ hφ.1] at h3
  refine h3.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simpa using key φ hφ s

/-- time cutoffs supported in `(0, ∞)` -/
private def IsCut (χ : ℝ → ℝ) : Prop := IsTest χ ∧ tsupport χ ⊆ Set.Ioi 0

private theorem IsCut.deriv {χ : ℝ → ℝ} (h : IsCut χ) : IsCut (deriv χ) :=
  ⟨⟨(contDiff_infty_iff_deriv.mp h.1.1).2, h.1.2.deriv⟩,
    (tsupport_deriv_subset (𝕜 := ℝ)).trans h.2⟩

/-- pairing of a test function with the curve, cut off in time -/
private noncomputable def pr (μ : ℝ → Measure E) (χ : ℝ → ℝ) (φ : E → ℂ) (t : ℝ) : ℂ :=
  (χ t : ℂ) * ∫ x, φ x ∂(μ t)

private theorem pr_continuous (h : WeakSol κ Ψ μ) (hΨ : ContDiff ℝ ∞ Ψ) {χ : ℝ → ℝ} (hχ : IsCut χ)
    {φ : E → ℂ} (hφ : IsTest φ) : Continuous (pr μ χ φ) := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t ∈ tsupport χ
  · exact (Complex.continuous_ofReal.continuousAt.comp hχ.1.1.continuous.continuousAt).mul
      (h.derivC hΨ hφ (hχ.2 ht)).continuousAt
  · have h0 : pr μ χ φ =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp ht] with s hs
      simp [pr, hs]
    exact continuousAt_const.congr h0.symm

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem pr_compact {χ : ℝ → ℝ} (hχ : IsCut χ) (φ : E → ℂ) : HasCompactSupport (pr μ χ φ) :=
    by
  have : HasCompactSupport (fun t => (χ t : ℂ)) := hχ.1.2.comp_left Complex.ofReal_zero
  exact this.mul_right

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem norm_integral_le {φ : E → ℂ} {C : ℝ} (hC : ∀ x, ‖φ x‖ ≤ C) (ν : Measure E)
    [IsProbabilityMeasure ν] : ‖∫ x, φ x ∂ν‖ ≤ C := by
  simpa using norm_integral_le_of_norm_le_const (μ := ν) (Eventually.of_forall hC)

/-- The space-time Fourier transform of the localized solution. -/
private noncomputable def FT (μ : ℝ → Measure E) (χ : ℝ → ℝ) (φ : E → ℂ) (p : ℝ × E) : ℂ :=
  ∫ t, wv p.1 t * pr μ χ (fun x => φ x * wv p.2 x) t

private theorem wv_pr_integrable (h : WeakSol κ Ψ μ) (hΨ : ContDiff ℝ ∞ Ψ) {χ : ℝ → ℝ}
    (hχ : IsCut χ)
    {φ : E → ℂ} (hφ : IsTest φ) (τ : ℝ) : Integrable (fun t => wv τ t * pr μ χ φ t) :=
  ((wv_contDiff τ).continuous.mul (pr_continuous h hΨ hχ hφ)).integrable_of_hasCompactSupport
    (pr_compact hχ φ).mul_left

private theorem FT_sum_eq (h : WeakSol κ Ψ μ) (hΨ : ContDiff ℝ ∞ Ψ) {χ : ℝ → ℝ} (hχ : IsCut χ)
    {φ : E → ℂ} (hφ : IsTest φ) (p : ℝ × E) :
    ((2 * Real.pi * p.1 : ℝ) * Complex.I + ((κ * (2 * Real.pi) ^ 2 * ‖p.2‖ ^ 2 : ℝ) : ℂ))
        * FT μ χ φ p =
      FT μ (deriv χ) φ p + FT μ χ (Ls κ Ψ φ) p +
        ∑ i, (((-(2 * Real.pi * inner ℝ p.2 (ob E i)) : ℝ) : ℂ) * Complex.I) *
          FT μ χ (co κ Ψ φ i) p := by
  have hprob := h.prob
  obtain ⟨τ, ξ⟩ := p
  set ζ : E → ℂ := fun x => φ x * wv ξ x with hζdef
  have hζ : IsTest ζ := hφ.mul_wv ξ
  -- derivative of the time integrand
  have hder : ∀ t, HasDerivAt (fun t => wv τ t * pr μ χ ζ t)
      ((((-(2 * Real.pi * τ) : ℝ) : ℂ) * Complex.I) * (wv τ t * pr μ χ ζ t) +
        wv τ t * pr μ (deriv χ) ζ t + wv τ t * pr μ χ (Ls κ Ψ ζ) t) t := by
    intro t
    have hw : HasDerivAt (wv τ) ((((-(2 * Real.pi * τ) : ℝ) : ℂ) * Complex.I) * wv τ t) t := by
      have h1 := ((wv_contDiff τ).differentiable (by simp) t).hasDerivAt
      have h2 : deriv (wv τ) t = dd (1 : ℝ) (wv τ) t := by simp [dd]
      rw [h2, dd_wv] at h1
      simpa using h1
    by_cases ht : t ∈ tsupport χ
    · have hc : HasDerivAt (fun t => (χ t : ℂ)) ((deriv χ t : ℝ) : ℂ) t :=
        (hχ.1.1.differentiable (by simp) t).hasDerivAt.ofReal_comp
      have h2 := hw.mul (hc.mul (h.derivC hΨ hζ (hχ.2 ht)))
      convert! h2 using 1
      simp only [pr, Pi.mul_apply]
      ring
    · have e0 := notMem_tsupport_iff_eventuallyEq.mp ht
      have e1 : χ t = 0 := e0.self_of_nhds
      have e2 : deriv χ t = 0 := by rw [e0.deriv_eq]; simp
      have h0 : (fun t => wv τ t * pr μ χ ζ t) =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [e0] with s hs
        simp [pr, hs]
      have := (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq h0
      simpa [pr, e1, e2] using this
  have i1 := wv_pr_integrable h hΨ hχ hζ τ
  have i2 := wv_pr_integrable h hΨ hχ.deriv hζ τ
  have i3 := wv_pr_integrable h hΨ hχ (hζ.Ls (κ := κ) hΨ) τ
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hder
    (((i1.const_mul _).add i2).add i3) i1
  rw [integral_add (by exact (i1.const_mul _).add i2) i3,
    integral_add (i1.const_mul _) i2, integral_const_mul] at hzero
  -- expand the generator
  have hexp : ∀ t, pr μ χ (Ls κ Ψ ζ) t = pr μ χ (fun x => Ls κ Ψ φ x * wv ξ x) t +
      ∑ i, (((-(2 * Real.pi * inner ℝ ξ (ob E i)) : ℝ) : ℂ) * Complex.I) *
        pr μ χ (fun x => co κ Ψ φ i x * wv ξ x) t
      - ((κ * (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * pr μ χ ζ t := by
    intro t
    have := hprob t
    have e : ∫ x, Ls κ Ψ ζ x ∂(μ t) = ∫ x, (Ls κ Ψ φ x * wv ξ x +
      ∑ i, (((-(2 * Real.pi * inner ℝ ξ (ob E i)) : ℝ) : ℂ) * Complex.I) * (co κ Ψ φ i x * wv ξ x)
      - ((κ * (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * (φ x * wv ξ x)) ∂(μ t) :=
      integral_congr_ae (Eventually.of_forall fun x => Ls_mul_wv hφ ξ x)
    have j1 := ((hφ.Ls (κ := κ) hΨ).mul_wv ξ).integrable (μ t)
    have j2 : ∀ i, Integrable (fun x => (((-(2 * Real.pi * inner ℝ ξ (ob E i)) : ℝ) : ℂ) *
        Complex.I) * (co κ Ψ φ i x * wv ξ x)) (μ t) :=
      fun i => (((hφ.co hΨ i).mul_wv ξ).integrable (μ t)).const_mul _
    have j3 := (hζ.integrable (μ t)).const_mul ((κ * (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ)
    have j4 := integrable_finsetSum Finset.univ fun i _ => j2 i
    simp only [pr]
    rw [e, integral_sub (by exact j1.add j4) j3, integral_add j1 j4,
      integral_finsetSum _ fun i _ => j2 i, integral_const_mul]
    simp only [integral_const_mul]
    rw [mul_sub, mul_add, Finset.mul_sum]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    · ring
  have k1 := wv_pr_integrable h hΨ hχ ((hφ.Ls (κ := κ) hΨ).mul_wv ξ) τ
  have k2 : ∀ i, Integrable (fun t => (((-(2 * Real.pi * inner ℝ ξ (ob E i)) : ℝ) : ℂ) *
      Complex.I) * (wv τ t * pr μ χ (fun x => co κ Ψ φ i x * wv ξ x) t)) :=
    fun i => (wv_pr_integrable h hΨ hχ ((hφ.co hΨ i).mul_wv ξ) τ).const_mul _
  have k4 := integrable_finsetSum Finset.univ fun i _ => k2 i
  have hlast : ∫ t, wv τ t * pr μ χ (Ls κ Ψ ζ) t = FT μ χ (Ls κ Ψ φ) (τ, ξ) +
        ∑ i, (((-(2 * Real.pi * inner ℝ ξ (ob E i)) : ℝ) : ℂ) * Complex.I) *
          FT μ χ (co κ Ψ φ i) (τ, ξ)
        - ((κ * (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * FT μ χ φ (τ, ξ) := by
    have e : ∀ t, wv τ t * pr μ χ (Ls κ Ψ ζ) t =
        wv τ t * pr μ χ (fun x => Ls κ Ψ φ x * wv ξ x) t +
        ∑ i, (((-(2 * Real.pi * inner ℝ ξ (ob E i)) : ℝ) : ℂ) * Complex.I) *
          (wv τ t * pr μ χ (fun x => co κ Ψ φ i x * wv ξ x) t)
        - ((κ * (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * (wv τ t * pr μ χ ζ t) := by
      intro t
      rw [hexp, mul_sub, mul_add, Finset.mul_sum]
      congr 1
      · congr 1
        exact Finset.sum_congr rfl fun i _ => by ring
      · ring
    simp_rw [e]
    rw [integral_sub (by exact k1.add k4) (i1.const_mul _), integral_add k1 k4,
      integral_finsetSum _ fun i _ => k2 i, integral_const_mul]
    simp only [integral_const_mul]
    rfl
  rw [hlast] at hzero
  have e1 : (∫ t, wv τ t * pr μ χ ζ t) = FT μ χ φ (τ, ξ) := rfl
  have e2 : (∫ t, wv τ t * pr μ (deriv χ) ζ t) = FT μ (deriv χ) φ (τ, ξ) := rfl
  rw [e1, e2] at hzero
  push_cast at hzero ⊢
  linear_combination -hzero

end

section

/-! ### Decay of the localized transform -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {κ : ℝ} {Ψ : E → ℝ} {μ : ℝ → Measure E}

/-- parabolic weight -/
private noncomputable def pwt (p : ℝ × E) : ℝ := Real.sqrt (1 + |p.1| + ‖p.2‖ ^ 2)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem pwt_sq (p : ℝ × E) : pwt p ^ 2 = 1 + |p.1| + ‖p.2‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem one_le_pwt (p : ℝ × E) : 1 ≤ pwt p := by
  rw [pwt, Real.one_le_sqrt]
  nlinarith [abs_nonneg p.1, sq_nonneg ‖p.2‖]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_le_pwt (p : ℝ × E) : ‖p.2‖ ≤ pwt p :=
  Real.le_sqrt_of_sq_le (by nlinarith [abs_nonneg p.1])

omit [BorelSpace E] in
private theorem FT_bdd (h : WeakSol κ Ψ μ) {χ : ℝ → ℝ} (hχ : IsCut χ)
    {φ : E → ℂ} (hφ : IsTest φ) : ∃ C, 0 ≤ C ∧ ∀ p, ‖FT μ χ φ p‖ ≤ C := by
  have := h.prob
  obtain ⟨C, hC0, hC⟩ := hφ.bdd
  refine ⟨∫ t, ‖χ t‖ * C, integral_nonneg fun t => by positivity, fun p => ?_⟩
  refine norm_integral_le_of_norm_le ((hχ.1.integrable volume).norm.mul_const C)
    (Eventually.of_forall fun t => ?_)
  rw [norm_mul, norm_wv, one_mul, pr, norm_mul, Complex.norm_real]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact norm_integral_le (fun x => by rw [norm_mul, norm_wv, mul_one]; exact hC x) _

/-- Fourier decay of every order. -/
private theorem FT_decay (h : WeakSol κ Ψ μ) (hκ : 0 < κ) (hΨ : ContDiff ℝ ∞ Ψ) (m : ℕ) :
    ∀ (χ : ℝ → ℝ) (φ : E → ℂ), IsCut χ → IsTest φ →
      ∃ C, 0 ≤ C ∧ ∀ p, pwt p ^ m * ‖FT μ χ φ p‖ ≤ C := by
  induction m with
  | zero =>
    intro χ φ hχ hφ
    simpa using FT_bdd h hχ hφ
  | succ m ih =>
    intro χ φ hχ hφ
    obtain ⟨C0, hC0, h0⟩ := ih χ φ hχ hφ
    obtain ⟨C1, hC1, h1⟩ := ih _ φ hχ.deriv hφ
    obtain ⟨C2, hC2, h2⟩ := ih χ _ hχ (hφ.Ls (κ := κ) hΨ)
    choose C3 hC3 h3 using fun i => ih χ _ hχ (hφ.co (κ := κ) hΨ i)
    set π2 := 2 * Real.pi with hπ2
    have hπ : 0 < π2 := by positivity
    set c := min π2 (κ * π2 ^ 2) with hc
    have hc0 : 0 < c := lt_min hπ (by positivity)
    set S := ∑ i, π2 * C3 i with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => mul_nonneg hπ.le (hC3 i)
    refine ⟨C0 + 2 * c⁻¹ * (C1 + C2 + S), by positivity, fun p => ?_⟩
    have hq1 := one_le_pwt p
    have hq0 : 0 < pwt p := by linarith
    have hqm : 0 < pwt p ^ m := by positivity
    set z : ℂ := ((π2 * p.1 : ℝ) * Complex.I + ((κ * π2 ^ 2 * ‖p.2‖ ^ 2 : ℝ) : ℂ)) with hz
    have hzre : z.re = κ * π2 ^ 2 * ‖p.2‖ ^ 2 := by
      simp [hz, -Complex.ofReal_pow, -Complex.ofReal_mul]
    have hzim : z.im = π2 * p.1 := by simp [hz, -Complex.ofReal_pow, -Complex.ofReal_mul]
    have hzlow : c * (|p.1| + ‖p.2‖ ^ 2) ≤ 2 * ‖z‖ := by
      have a1 := Complex.abs_re_le_norm z
      have a2 := Complex.abs_im_le_norm z
      rw [hzre, abs_of_nonneg (by positivity)] at a1
      rw [hzim, abs_mul, abs_of_pos hπ] at a2
      have b1 : c * |p.1| ≤ π2 * |p.1| :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)
      have b2 : c * ‖p.2‖ ^ 2 ≤ κ * π2 ^ 2 * ‖p.2‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      linarith
    have heq := FT_sum_eq h hΨ hχ hφ p
    rw [← hπ2, ← hz] at heq
    have hbig : pwt p ^ m * (‖z‖ * ‖FT μ χ φ p‖) ≤ (C1 + C2 + S) * pwt p := by
      rw [← norm_mul, heq]
      have n1 : ‖FT μ (deriv χ) φ p + FT μ χ (Ls κ Ψ φ) p +
          ∑ i, (((-(π2 * inner ℝ p.2 (ob E i)) : ℝ) : ℂ) * Complex.I) * FT μ χ (co κ Ψ φ i) p‖ ≤
          ‖FT μ (deriv χ) φ p‖ + ‖FT μ χ (Ls κ Ψ φ) p‖ +
            ∑ i, π2 * pwt p * ‖FT μ χ (co κ Ψ φ i) p‖ := by
        refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun i _ => ?_)))
        rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, norm_neg, norm_mul,
          Real.norm_of_nonneg hπ.le]
        gcongr
        refine (norm_inner_le_norm _ _).trans ?_
        rw [(ob E).norm_eq_one, mul_one]
        exact norm_le_pwt p
      refine (mul_le_mul_of_nonneg_left n1 hqm.le).trans ?_
      rw [mul_add, mul_add, Finset.mul_sum]
      have n2 : ∑ i, pwt p ^ m * (π2 * pwt p * ‖FT μ χ (co κ Ψ φ i) p‖) ≤ S * pwt p := by
        rw [hS, Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ => ?_
        have := mul_le_mul_of_nonneg_left (h3 i p) (by positivity : 0 ≤ π2 * pwt p)
        nlinarith
      have n3 : C1 ≤ C1 * pwt p := le_mul_of_one_le_right hC1 hq1
      have n4 : C2 ≤ C2 * pwt p := le_mul_of_one_le_right hC2 hq1
      nlinarith [h1 p, h2 p]
    -- multiply up
    have hfin : pwt p ^ (m + 1) * ‖FT μ χ φ p‖ * pwt p ≤
        (C0 + 2 * c⁻¹ * (C1 + C2 + S)) * pwt p := by
      have e : pwt p ^ (m + 1) * ‖FT μ χ φ p‖ * pwt p =
          pwt p ^ m * ‖FT μ χ φ p‖ + (|p.1| + ‖p.2‖ ^ 2) * (pwt p ^ m * ‖FT μ χ φ p‖) := by
        have := pwt_sq p
        calc _ = pwt p ^ 2 * (pwt p ^ m * ‖FT μ χ φ p‖) := by ring
          _ = _ := by rw [this]; ring
      have f1 : (|p.1| + ‖p.2‖ ^ 2) * (pwt p ^ m * ‖FT μ χ φ p‖) ≤
          2 * c⁻¹ * ((C1 + C2 + S) * pwt p) := by
        have g1 : (|p.1| + ‖p.2‖ ^ 2) ≤ c⁻¹ * (2 * ‖z‖) := by
          rw [inv_mul_eq_div, le_div_iff₀ hc0]; linarith
        calc _ ≤ c⁻¹ * (2 * ‖z‖) * (pwt p ^ m * ‖FT μ χ φ p‖) := by gcongr
          _ = 2 * c⁻¹ * (pwt p ^ m * (‖z‖ * ‖FT μ χ φ p‖)) := by ring
          _ ≤ _ := by gcongr
      have f2 : C0 ≤ C0 * pwt p := le_mul_of_one_le_right hC0 hq1
      rw [e]
      nlinarith [h0 p]
    exact le_of_mul_le_mul_right hfin hq0

private theorem FT_continuous (h : WeakSol κ Ψ μ) (hΨ : ContDiff ℝ ∞ Ψ) {χ : ℝ → ℝ}
    (hχ : IsCut χ) {φ : E → ℂ} (hφ : IsTest φ) : Continuous (FT μ χ φ) := by
  have := h.prob
  obtain ⟨C, hC0, hC⟩ := hφ.bdd
  refine continuous_of_dominated (bound := fun t => ‖χ t‖ * C) (fun p => ?_) (fun p => ?_)
    ((hχ.1.integrable volume).norm.mul_const C) (Eventually.of_forall fun t => ?_)
  · exact (wv_pr_integrable h hΨ hχ (hφ.mul_wv p.2) p.1).1
  · refine Eventually.of_forall fun t => ?_
    rw [norm_mul, norm_wv, one_mul, pr, norm_mul, Complex.norm_real]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact norm_integral_le (fun x => by rw [norm_mul, norm_wv, mul_one]; exact hC x) _
  · have c1 : Continuous fun p : ℝ × E => wv p.1 t :=
      wv_continuous.comp (continuous_fst.prodMk continuous_const)
    have c2 : Continuous fun p : ℝ × E => ∫ x, φ x * wv p.2 x ∂(μ t) := by
      refine continuous_of_dominated (bound := fun _ => C) (fun p => ?_) (fun p => ?_)
        (integrable_const _) (Eventually.of_forall fun x => ?_)
      · exact ((hφ.mul_wv p.2).integrable (μ t)).1
      · exact Eventually.of_forall fun x => by rw [norm_mul, norm_wv, mul_one]; exact hC x
      · exact continuous_const.mul (wv_continuous.comp (continuous_snd.prodMk continuous_const))
    exact c1.mul (continuous_const.mul c2)

/-- Polynomially weighted integrability of the transform. -/
private theorem FT_integrable (h : WeakSol κ Ψ μ) (hκ : 0 < κ) (hΨ : ContDiff ℝ ∞ Ψ) {χ : ℝ → ℝ}
    (hχ : IsCut χ) {φ : E → ℂ} (hφ : IsTest φ) (n : ℕ) :
    Integrable (fun p : ℝ × E => ‖p‖ ^ n * ‖FT μ χ φ p‖) := by
  set d := Module.finrank ℝ (ℝ × E) with hd
  obtain ⟨C, hC0, hC⟩ := FT_decay h hκ hΨ (2 * (n + (d + 1))) χ φ hχ hφ
  have hhaar : (volume : Measure (ℝ × E)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hb : Integrable (fun p : ℝ × E => 2 ^ (n + (d + 1)) * C *
      (1 + ‖p‖) ^ (-((d + 1 : ℕ) : ℝ))) :=
    (integrable_one_add_norm (by rw [← hd]; push_cast; linarith)).const_mul _
  have hcont := FT_continuous h hΨ hχ hφ
  refine hb.mono' (by fun_prop) (Eventually.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (by positivity), Real.rpow_natCast,
    ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h1 : 1 + ‖p‖ ≤ 2 * pwt p ^ 2 := by
    rw [pwt_sq, Prod.norm_def, Real.norm_eq_abs]
    have : max |p.1| ‖p.2‖ ≤ |p.1| + ‖p.2‖ := max_le_add_of_nonneg (abs_nonneg _) (norm_nonneg _)
    nlinarith [sq_nonneg (‖p.2‖ - 1), abs_nonneg p.1]
  have h2 : ‖p‖ ^ n * (1 + ‖p‖) ^ (d + 1) ≤ 2 ^ (n + (d + 1)) * pwt p ^ (2 * (n + (d + 1))) := by
    calc _ ≤ (1 + ‖p‖) ^ n * (1 + ‖p‖) ^ (d + 1) := by gcongr; linarith
      _ = (1 + ‖p‖) ^ (n + (d + 1)) := by rw [← pow_add]
      _ ≤ (2 * pwt p ^ 2) ^ (n + (d + 1)) := by gcongr
      _ = _ := by rw [mul_pow, ← pow_mul]
  calc _ = (‖p‖ ^ n * (1 + ‖p‖) ^ (d + 1)) * ‖FT μ χ φ p‖ := by ring
    _ ≤ (2 ^ (n + (d + 1)) * pwt p ^ (2 * (n + (d + 1)))) * ‖FT μ χ φ p‖ := by gcongr
    _ = 2 ^ (n + (d + 1)) * (pwt p ^ (2 * (n + (d + 1))) * ‖FT μ χ φ p‖) := by ring
    _ ≤ _ := by gcongr; exact hC p

private theorem FT_slice (h : WeakSol κ Ψ μ) (hκ : 0 < κ) (hΨ : ContDiff ℝ ∞ Ψ) {χ : ℝ → ℝ}
    (hχ : IsCut χ) {φ : E → ℂ} (hφ : IsTest φ) (ξ : E) :
    Integrable (fun τ : ℝ => FT μ χ φ (τ, ξ)) := by
  obtain ⟨C, hC0, hC⟩ := FT_decay h hκ hΨ 4 χ φ hχ hφ
  have hb : Integrable (fun τ : ℝ => C * (1 + ‖τ‖) ^ (-((2 : ℕ) : ℝ))) :=
    (integrable_one_add_norm (by simp)).const_mul _
  have hcont := FT_continuous h hΨ hχ hφ
  refine hb.mono' (hcont.comp (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun τ => ?_)
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  have h1 : 1 + ‖τ‖ ≤ pwt (τ, ξ) ^ 2 := by
    rw [pwt_sq, Real.norm_eq_abs]; nlinarith [sq_nonneg ‖ξ‖]
  calc _ ≤ ‖FT μ χ φ (τ, ξ)‖ * (pwt (τ, ξ) ^ 2) ^ 2 := by gcongr
    _ = pwt (τ, ξ) ^ 4 * ‖FT μ χ φ (τ, ξ)‖ := by ring
    _ ≤ C := hC _

end

section

/-! ### Integration by parts and smooth solutions -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem ibp {η f : E → ℝ} (hη : IsTest η) (hf : ContDiff ℝ ∞ f) (v : E) :
    ∫ x, η x * dd v f x = - ∫ x, dd v η x * f x := by
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℝ) ?_ ?_ ?_
    (fun x _ => hη.1.differentiable (by simp) x) (fun x _ => hf.differentiable (by simp) x)
  · exact ((hη.dd v).1.continuous.mul hf.continuous).integrable_of_hasCompactSupport
      (hη.dd v).2.mul_right
  · exact (hη.1.continuous.mul (dd_contDiff hf v).continuous).integrable_of_hasCompactSupport
      hη.2.mul_right
  · exact (hη.1.continuous.mul hf.continuous).integrable_of_hasCompactSupport hη.2.mul_right

private theorem test_mul_int {η f : E → ℝ} (hη : IsTest η) (hf : Continuous f) :
    Integrable (fun x => η x * f x) :=
  (hη.1.continuous.mul hf).integrable_of_hasCompactSupport hη.2.mul_right

/-- Integration by parts against the generator. -/
private theorem int_Lf {κ : ℝ} {Ψ : E → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) {η f : E → ℝ} (hη : IsTest η)
    (hf : ContDiff ℝ ∞ f) : ∫ x, η x * Lf κ Ψ f x = ∫ x, Ls κ Ψ η x * f x := by
  simp only [Lf, Ls, Finset.mul_sum, Finset.sum_mul]
  have hg : ∀ i, ContDiff ℝ ∞ (fun y => dd (ob E i) Ψ y * f y) :=
    fun i => (dd_contDiff hΨ _).mul hf
  have a1 : ∀ i, Integrable (fun x => η x * dd (ob E i) (dd (ob E i) f) x) :=
    fun i => test_mul_int hη (dd_contDiff (dd_contDiff hf _) _).continuous
  have a2 : ∀ i, Integrable (fun x => η x * dd (ob E i) (fun y => dd (ob E i) Ψ y * f y) x) :=
    fun i => test_mul_int hη (dd_contDiff (hg i) _).continuous
  have b1 : ∀ i, Integrable (fun x => dd (ob E i) (dd (ob E i) η) x * f x) :=
    fun i => test_mul_int ((hη.dd _).dd _) hf.continuous
  have b2 : ∀ i, Integrable (fun x => dd (ob E i) η x * (dd (ob E i) Ψ x * f x)) :=
    fun i => test_mul_int (hη.dd _) (hg i).continuous
  rw [integral_finsetSum, integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : ∀ x, η x * (κ * dd (ob E i) (dd (ob E i) f) x +
        dd (ob E i) (fun y => dd (ob E i) Ψ y * f y) x) =
        κ * (η x * dd (ob E i) (dd (ob E i) f) x) +
          η x * dd (ob E i) (fun y => dd (ob E i) Ψ y * f y) x := fun x => by ring
    have e2 : ∀ x, (κ • dd (ob E i) (dd (ob E i) η) x - dd (ob E i) Ψ x • dd (ob E i) η x) * f x =
        κ * (dd (ob E i) (dd (ob E i) η) x * f x) -
          dd (ob E i) η x * (dd (ob E i) Ψ x * f x) := fun x => by
      simp only [smul_eq_mul]; ring
    simp_rw [e1, e2]
    rw [integral_add ((a1 i).const_mul _) (a2 i), integral_sub ((b1 i).const_mul _) (b2 i),
      integral_const_mul, integral_const_mul, ibp hη (dd_contDiff hf _), ibp (hη.dd _) hf,
      ibp hη (hg i)]
    ring
  · intro i _
    have : ∀ x, (κ • dd (ob E i) (dd (ob E i) η) x - dd (ob E i) Ψ x • dd (ob E i) η x) * f x =
        κ * (dd (ob E i) (dd (ob E i) η) x * f x) -
          dd (ob E i) η x * (dd (ob E i) Ψ x * f x) := fun x => by
      simp only [smul_eq_mul]; ring
    simp_rw [this]
    exact ((b1 i).const_mul _).sub (b2 i)
  · intro i _
    have : ∀ x, η x * (κ * dd (ob E i) (dd (ob E i) f) x +
        dd (ob E i) (fun y => dd (ob E i) Ψ y * f y) x) =
        κ * (η x * dd (ob E i) (dd (ob E i) f) x) +
          η x * dd (ob E i) (fun y => dd (ob E i) Ψ y * f y) x := fun x => by ring
    simp_rw [this]
    exact ((a1 i).const_mul _).add (a2 i)

/-- joint smoothness on `(0, ∞) × E` -/
private def Smooth (ρ : ℝ → E → ℝ) : Prop :=
  ContDiffOn ℝ ∞ (Function.uncurry ρ) (Set.Ioi 0 ×ˢ Set.univ)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem isOpen_dom : IsOpen (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E)) := isOpen_Ioi.prod
    isOpen_univ

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem Smooth.slice {ρ : ℝ → E → ℝ} (h : Smooth ρ) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (ρ t) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have h1 : ContDiffAt ℝ ∞ (Function.uncurry ρ) (t, x) :=
    h.contDiffAt (isOpen_dom.mem_nhds ⟨ht, trivial⟩)
  exact h1.comp x (contDiffAt_const.prodMk contDiffAt_id)

/-- the time derivative -/
private noncomputable def dt (ρ : ℝ → E → ℝ) (t : ℝ) (x : E) : ℝ :=
  fderiv ℝ (Function.uncurry ρ) (t, x) (1, 0)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem Smooth.hasDerivAt {ρ : ℝ → E → ℝ} (h : Smooth ρ) {t : ℝ} (ht : 0 < t) (x : E) :
    HasDerivAt (fun s => ρ s x) (dt ρ t x) t := by
  have h1 : ContDiffAt ℝ ∞ (Function.uncurry ρ) (t, x) :=
    h.contDiffAt (isOpen_dom.mem_nhds ⟨ht, trivial⟩)
  have h2 := (h1.differentiableAt (by simp)).hasFDerivAt
  have h3 : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : E)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact h2.comp_hasDerivAt t h3

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem Smooth.dt_cont {ρ : ℝ → E → ℝ} (h : Smooth ρ) :
    ContinuousOn (Function.uncurry (dt ρ)) (Set.Ioi 0 ×ˢ Set.univ) := by
  have h1 := h.continuousOn_fderiv_of_isOpen isOpen_dom (by simp)
  exact h1.clm_apply continuousOn_const

/-- Differentiation under the integral against a compactly supported weight. -/
private theorem hasDerivAt_int {η : E → ℝ} (hη : IsTest η) {F F' : ℝ → E → ℝ}
    (hF : ∀ t > 0, Continuous (F t))
    (hF' : ContinuousOn (Function.uncurry F') (Set.Ioi 0 ×ˢ Set.univ))
    (hd : ∀ t > 0, ∀ x, HasDerivAt (fun s => F s x) (F' t x) t) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => ∫ x, η x * F s x) (∫ x, η x * F' t x) t := by
  set K : Set (ℝ × E) := Set.Icc (t / 2) (2 * t) ×ˢ tsupport η with hK
  have hKc : IsCompact K := isCompact_Icc.prod hη.2
  have hKs : K ⊆ Set.Ioi 0 ×ˢ Set.univ := fun p hp =>
    ⟨lt_of_lt_of_le (by positivity) hp.1.1, trivial⟩
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (hF'.mono hKs)
  have hF'c : ∀ s > 0, Continuous (F' s) := fun s hs => by
    rw [← continuousOn_univ]
    exact hF'.comp (f := fun x : E => (s, x)) (t := Set.Ioi 0 ×ˢ Set.univ)
      (Continuous.continuousOn (by fun_prop)) fun x _ => ⟨hs, trivial⟩
  have hs : Set.Icc (t / 2) (2 * t) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun x => ‖η x‖ * M)
    (F := fun s x => η x * F s x) (F' := fun s x => η x * F' s x) hs
    ?_ (test_mul_int hη (hF t ht)) (test_mul_int hη (hF'c t ht)).1 ?_
    ((hη.integrable volume).norm.mul_const M) ?_).2
  · filter_upwards [lt_mem_nhds ht] with s hs
    exact (test_mul_int hη (hF s hs)).1
  · refine Eventually.of_forall fun x s hs => ?_
    rw [norm_mul]
    by_cases hx : x ∈ tsupport η
    · exact mul_le_mul_of_nonneg_left (hM (s, x) ⟨hs, hx⟩) (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  · refine Eventually.of_forall fun x s hs => ?_
    exact (hd s (lt_of_lt_of_le (by positivity) hs.1) x).const_mul (η x)

/-- The weak equation gives the pointwise equation. -/
private theorem pde_of_weak {κ : ℝ} {Ψ : E → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) {ρ : ℝ → E → ℝ} (h : Smooth ρ)
    (hw : ∀ φ : E → ℝ, IsTest φ → ∀ t > 0,
      HasDerivAt (fun s => ∫ x, φ x * ρ s x) (∫ x, Ls κ Ψ φ x * ρ t x) t)
    {t : ℝ} (ht : 0 < t) (x : E) : dt ρ t x = Lf κ Ψ (ρ t) x := by
  have hc1 : Continuous (dt ρ t) := by
    rw [← continuousOn_univ]
    exact h.dt_cont.comp (f := fun x : E => (t, x)) (t := Set.Ioi 0 ×ˢ Set.univ)
      (Continuous.continuousOn (by fun_prop)) fun x _ => ⟨ht, trivial⟩
  have hc2 : Continuous (Lf κ Ψ (ρ t)) := (Lf_contDiff hΨ (h.slice ht)).continuous
  have hae : ∀ᵐ x, dt ρ t x = Lf κ Ψ (ρ t) x := by
    refine ae_eq_of_integral_contDiff_smul_eq hc1.locallyIntegrable hc2.locallyIntegrable
      fun g hg hgc => ?_
    have h1 := hasDerivAt_int ⟨hg, hgc⟩ (fun t ht => (h.slice ht).continuous) h.dt_cont
      (fun t ht x => h.hasDerivAt ht x) ht
    have h2 := h1.unique (hw g ⟨hg, hgc⟩ t ht)
    simp only [smul_eq_mul]
    rw [h2, int_Lf hΨ ⟨hg, hgc⟩ (h.slice ht)]
  exact congrFun ((hc1.ae_eq_iff_eq volume hc2).mp hae) x

end

section

/-! ### Smooth densities of weak solutions -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {κ : ℝ} {Ψ : E → ℝ} {μ : ℝ → Measure E}

private theorem four_wv {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (f : V → ℂ) (w : V) : 𝓕 f w = ∫ v, wv w v * f v := by
  rw [Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [wv, smul_eq_mul]
  rw [real_inner_comm]
  congr 4
  ring

private theorem inv_wv {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (f : V → ℂ) (w : V) :
    𝓕⁻ f w = ∫ v, wv (-w) v * f v := by
  rw [Real.fourierInv_eq']
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [wv, smul_eq_mul]
  rw [real_inner_comm, inner_neg_left]
  congr 4
  ring

/-- the candidate smooth function -/
private noncomputable def invFT (μ : ℝ → Measure E) (χ : ℝ → ℝ) (φ : E → ℂ) (q : ℝ × E) : ℂ :=
  ∫ p : ℝ × E, wv (-q.1) p.1 * (wv (-q.2) p.2 * FT μ χ φ p)

private theorem invFT_contDiff (h : WeakSol κ Ψ μ) (hκ : 0 < κ) (hΨ : ContDiff ℝ ∞ Ψ) {χ : ℝ → ℝ}
    (hχ : IsCut χ) {φ : E → ℂ} (hφ : IsTest φ) : ContDiff ℝ ∞ (invFT μ χ φ) := by
  let L : (ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ :=
    -((innerSL ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).bilinearComp (ContinuousLinearMap.fst ℝ ℝ E)
        (ContinuousLinearMap.fst ℝ ℝ E) +
      (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).bilinearComp (ContinuousLinearMap.snd ℝ ℝ E)
        (ContinuousLinearMap.snd ℝ ℝ E))
  have hL : ∀ p q, L p q = -(inner ℝ p.1 q.1 + inner ℝ p.2 q.2) := fun p q => rfl
  have h1 := VectorFourier.contDiff_fourierIntegral (μ := (volume : Measure (ℝ × E))) L
    (f := FT μ χ φ) (N := ⊤) (fun n _ => FT_integrable h hκ hΨ hχ hφ n)
  have h2 : VectorFourier.fourierIntegral Real.fourierChar volume L.toLinearMap₁₂ (FT μ χ φ) =
      invFT μ χ φ := by
    ext q
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    have : L.toLinearMap₁₂ p q = -(inner ℝ p.1 q.1 + inner ℝ p.2 q.2) := hL p q
    simp only [this, wv, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    rw [inner_neg_left, inner_neg_left, real_inner_comm p.1, real_inner_comm p.2]
    push_cast
    ring
  rw [← h2]
  exact h1

private theorem invFT_spec (h : WeakSol κ Ψ μ) (hκ : 0 < κ) (hΨ : ContDiff ℝ ∞ Ψ) {χ : ℝ → ℝ}
    (hχ : IsCut χ) {φ : E → ℂ} (hφ : IsTest φ) {t : ℝ} (hac : μ t ≪ volume) :
    ∀ᵐ x, (χ t : ℂ) * (φ x * (((μ t).rnDeriv volume x).toReal : ℂ)) = invFT μ χ φ (t, x) := by
  have hprob := h.prob
  set f : E → ℂ := fun x => (χ t : ℂ) * (φ x * (((μ t).rnDeriv volume x).toReal : ℂ)) with hf
  have hfi : Integrable f := by
    have h1 := (integrable_rnDeriv_smul_iff hac (f := φ)).mpr (hφ.integrable (μ t))
    refine (h1.const_mul (χ t : ℂ)).congr (Eventually.of_forall fun x => ?_)
    simp only [f, Complex.real_smul]
    ring
  -- inversion in time
  have hA : ∀ ξ : E, ∫ τ : ℝ, wv (-t) τ * FT μ χ φ (τ, ξ) = pr μ χ (fun x => φ x * wv ξ x) t := by
    intro ξ
    set g := pr μ χ (fun x => φ x * wv ξ x) with hg
    have hgc : Continuous g := pr_continuous h hΨ hχ (hφ.mul_wv ξ)
    have hgi : Integrable g := hgc.integrable_of_hasCompactSupport (pr_compact hχ _)
    have hFg : 𝓕 g = fun τ => FT μ χ φ (τ, ξ) := by
      ext τ; rw [four_wv]; rfl
    have h1 := hgi.fourierInv_fourier_eq (v := t) (by rw [hFg]; exact FT_slice h hκ hΨ hχ hφ ξ)
      hgc.continuousAt
    rw [inv_wv, hFg] at h1
    exact h1
  -- the transform of the slice
  have hB : ∀ ξ : E, 𝓕 f ξ = pr μ χ (fun x => φ x * wv ξ x) t := by
    intro ξ
    rw [four_wv, pr, ← integral_rnDeriv_smul hac, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [f, Complex.real_smul]
    ring
  have hint : ∀ x : E, Integrable (fun p : ℝ × E => wv (-t) p.1 * (wv (-x) p.2 * FT μ χ φ p)) := by
    intro x
    have h0 := FT_integrable h hκ hΨ hχ hφ 0
    simp only [pow_zero, one_mul] at h0
    have hc : Continuous (fun p : ℝ × E => wv (-t) p.1 * (wv (-x) p.2 * FT μ χ φ p)) :=
      ((wv_contDiff _).continuous.comp continuous_fst).mul
        (((wv_contDiff _).continuous.comp continuous_snd).mul (FT_continuous h hΨ hχ hφ))
    refine h0.mono' hc.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [norm_mul, norm_mul, norm_wv, norm_wv, one_mul, one_mul]
  have hFi : Integrable (𝓕 f) := by
    have h1 := (hint 0).integral_prod_right (μ := (volume : Measure ℝ)) (ν := (volume : Measure E))
    refine h1.congr (Eventually.of_forall fun ξ => ?_)
    simp only
    rw [hB, ← hA]
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    simp [wv]
  filter_upwards [ae_inv hfi hFi] with x hx
  change f x = _
  rw [hx, inv_wv, invFT]
  have hfub := integral_prod_symm (μ := (volume : Measure ℝ)) (ν := (volume : Measure E)) _ (hint x)
  rw [← Measure.volume_eq_prod] at hfub
  rw [hfub]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only
  rw [hB, ← hA, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
  simp only
  ring

/-- Smooth local representatives of the densities. -/
private theorem local_rep (h : WeakSol κ Ψ μ) (hκ : 0 < κ) (hΨ : ContDiff ℝ ∞ Ψ)
    (hac : ∀ t > 0, μ t ≪ volume) (t₀ : ℝ) (x₀ : E) (ht₀ : 0 < t₀) :
    ∃ w : ℝ × E → ℝ, ContDiff ℝ ∞ w ∧ ∀ t ∈ Metric.ball t₀ (t₀ / 4),
      ∀ᵐ x, x ∈ Metric.ball x₀ 1 → ((μ t).rnDeriv volume x).toReal = w (t, x) := by
  let χ : ContDiffBump t₀ := ⟨t₀ / 4, t₀ / 2, by positivity, by linarith⟩
  let φ : ContDiffBump x₀ := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ : IsCut (χ : ℝ → ℝ) := by
    refine ⟨⟨χ.contDiff, χ.hasCompactSupport⟩, ?_⟩
    rw [χ.tsupport_eq]
    intro s hs
    have hs' : |s - t₀| ≤ t₀ / 2 := by simpa [Real.dist_eq] using hs
    have := (abs_le.mp hs').1
    simp only [Set.mem_Ioi]; linarith
  have hφ : IsTest (fun x => ((φ x : ℝ) : ℂ)) :=
    IsTest.clm Complex.ofRealCLM (f := (φ : E → ℝ)) ⟨φ.contDiff, φ.hasCompactSupport⟩
  refine ⟨fun p => (invFT μ χ (fun x => ((φ x : ℝ) : ℂ)) p).re,
    Complex.reCLM.contDiff.comp (invFT_contDiff h hκ hΨ hχ hφ), fun t ht => ?_⟩
  have ht0 : 0 < t := by
    have hs' : |t - t₀| < t₀ / 4 := by simpa [Real.dist_eq] using ht
    have := (abs_lt.mp hs').1
    linarith
  filter_upwards [invFT_spec h hκ hΨ hχ hφ (hac t ht0)] with x hx hxb
  have h1 : χ t = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall ht)
  have h2 : φ x = 1 := φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hxb)
  rw [← hx, h1, h2]
  simp

/-- **Regularity.** Weak solutions with positive diffusivity that are absolutely continuous at
every positive time have smooth densities for positive times. -/
private theorem regularity (h : WeakSol κ Ψ μ) (hκ : 0 < κ) (hΨ : ContDiff ℝ ∞ Ψ)
    (hac : ∀ t > 0, μ t ≪ volume) :
    ∃ ρ : ℝ → E → ℝ, Smooth ρ ∧ (∀ t > 0, ∀ x, 0 ≤ ρ t x) ∧
      ∀ t > 0, μ t = volume.withDensity (fun x => ENNReal.ofReal (ρ t x)) := by
  have hprob := h.prob
  choose! W hW1 hW2 using local_rep h hκ hΨ hac
  set ρ : ℝ → E → ℝ := fun t x => W t x (t, x) with hρ
  have hloc : ∀ t₀ > 0, ∀ x₀ : E, ∀ t ∈ Metric.ball t₀ (t₀ / 4), ∀ x ∈ Metric.ball x₀ 1,
      0 < t ∧ ρ t x = W t₀ x₀ (t, x) := by
    intro t₀ ht₀ x₀ t ht x hx
    have ht0 : 0 < t := by
      have hs' : |t - t₀| < t₀ / 4 := by simpa [Real.dist_eq] using ht
      have := (abs_lt.mp hs').1
      linarith
    refine ⟨ht0, ?_⟩
    have a1 := hW2 t₀ x₀ ht₀ t ht
    have a2 := hW2 t x ht0 t (Metric.mem_ball_self (by positivity))
    set U := Metric.ball x₀ 1 ∩ Metric.ball x 1 with hU
    have hUo : IsOpen U := Metric.isOpen_ball.inter Metric.isOpen_ball
    have hae : (fun y => W t x (t, y)) =ᵐ[volume.restrict U] fun y => W t₀ x₀ (t, y) := by
      rw [Filter.EventuallyEq, ae_restrict_iff' hUo.measurableSet]
      filter_upwards [a1, a2] with y h1 h2 hy
      rw [← h1 hy.1, ← h2 hy.2]
    have c1 : Continuous fun y : E => W t x (t, y) :=
      (hW1 t x ht0).continuous.comp (by fun_prop)
    have c2 : Continuous fun y : E => W t₀ x₀ (t, y) :=
      (hW1 t₀ x₀ ht₀).continuous.comp (by fun_prop)
    exact Measure.eqOn_open_of_ae_eq hae hUo c1.continuousOn c2.continuousOn
      ⟨hx, Metric.mem_ball_self one_pos⟩
  have hsm : Smooth ρ := by
    rintro ⟨t₀, x₀⟩ ⟨ht₀, -⟩
    have ht₀' : 0 < t₀ := ht₀
    have hnb : Metric.ball t₀ (t₀ / 4) ×ˢ Metric.ball x₀ 1 ∈ 𝓝 (t₀, x₀) :=
      prod_mem_nhds (Metric.ball_mem_nhds _ (by positivity)) (Metric.ball_mem_nhds _ one_pos)
    refine ContDiffAt.contDiffWithinAt ?_
    refine (hW1 t₀ x₀ ht₀').contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hnb] with p hp
    exact (hloc t₀ ht₀' x₀ p.1 hp.1 p.2 hp.2).2
  have hae : ∀ t > 0, ∀ᵐ x, ((μ t).rnDeriv volume x).toReal = ρ t x := by
    intro t ht
    rw [ae_iff]
    refine measure_null_of_locally_null _ fun x₀ _ => ?_
    refine ⟨Metric.ball x₀ 1 ∩ {x | ¬ ((μ t).rnDeriv volume x).toReal = ρ t x}, ?_, ?_⟩
    · rw [Set.inter_comm]
      exact inter_mem_nhdsWithin _ (Metric.ball_mem_nhds _ one_pos)
    · have a1 := hW2 t x₀ ht t (Metric.mem_ball_self (by positivity))
      rw [ae_iff] at a1
      refine measure_mono_null ?_ a1
      rintro x ⟨hx1, hx2⟩
      simp only [Set.mem_ofPred_eq, Classical.not_imp]
      refine ⟨hx1, fun h3 => hx2 ?_⟩
      rw [h3, (hloc t ht x₀ t (Metric.mem_ball_self (by positivity)) x hx1).2]
  refine ⟨ρ, hsm, fun t ht x => ?_, fun t ht => ?_⟩
  · have hc := (hsm.slice ht).continuous
    have h1 : (fun x => max (ρ t x) 0) = ρ t := by
      refine (hc.max continuous_const).ae_eq_iff_eq volume hc |>.mp ?_
      filter_upwards [hae t ht] with x hx
      rw [← hx, max_eq_left ENNReal.toReal_nonneg]
    rw [← congrFun h1 x]
    exact le_max_right _ _
  · have := hprob t
    rw [← Measure.withDensity_rnDeriv_eq _ _ (hac t ht)]
    refine withDensity_congr_ae ?_
    filter_upwards [hae t ht, (μ t).rnDeriv_lt_top volume] with x hx hx2
    rw [← hx, ENNReal.ofReal_toReal hx2.ne]

end

section

/-! ### Cutoffs and the convexity inequality -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem dd_scale {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (c : ℝ) (v x : E) :
    dd v (fun y => η (c • y)) x = c * dd v η (c • x) := by
  have h1 : HasFDerivAt (fun y : E => c • y) (c • ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).const_smul c
  have h2 := ((hη.differentiable (by simp) (c • x)).hasFDerivAt.comp x h1).fderiv
  have h3 : fderiv ℝ (fun y => η (c • y)) x = _ := h2
  rw [dd, h3]
  simp [dd]

/-- Large cutoffs on which the generator is small relative to `Ψ + 1`. -/
private theorem cutoff {κ : ℝ} (hκ : 0 < κ) {Ψ : E → ℝ} (hΨ0 : ∀ x, 0 ≤ Ψ x) {C : ℝ}
    (hC : ∀ x, ‖fderiv ℝ Ψ x‖ ≤ C * (Ψ x + 1)) :
    ∃ C₁, 0 ≤ C₁ ∧ ∀ R : ℝ, 1 ≤ R → ∃ η : E → ℝ, IsTest η ∧ (∀ x, 0 ≤ η x) ∧ (∀ x, η x ≤ 1) ∧
      (∀ x, ‖x‖ ≤ R → η x = 1) ∧ ∀ x, |Ls κ Ψ η x| ≤ C₁ / R * (Ψ x + 1) := by
  let b : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hb : IsTest (b : E → ℝ) := ⟨b.contDiff, b.hasCompactSupport⟩
  choose M1 hM10 hM1 using fun i => (hb.dd (ob E i)).bdd
  choose M2 hM20 hM2 using fun i => ((hb.dd (ob E i)).dd (ob E i)).bdd
  have hC0 : 0 ≤ C := by
    have h1 := (norm_nonneg _).trans (hC 0)
    have h2 := hΨ0 0
    by_contra hneg
    push Not at hneg
    nlinarith
  refine ⟨∑ i, (κ * M2 i + C * M1 i), Finset.sum_nonneg fun i _ => by
    have := hM10 i; have := hM20 i; positivity, fun R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  have hs : ContDiff ℝ ∞ (fun x : E => R⁻¹ • x) := contDiff_const_smul _
  refine ⟨fun x => b (R⁻¹ • x), ⟨hb.1.comp hs, ?_⟩, fun x => b.nonneg, fun x => b.le_one,
    fun x hx => ?_, fun x => ?_⟩
  · exact hb.2.comp_smul (inv_ne_zero hR0.ne')
  · refine b.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hR0.le]
    change R⁻¹ * ‖x‖ ≤ 1
    rw [inv_mul_le_iff₀ hR0]; linarith
  · rw [Ls, Finset.sum_div, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have e1 : dd (ob E i) (fun x => b (R⁻¹ • x)) = fun x => R⁻¹ * dd (ob E i) b (R⁻¹ • x) :=
      funext fun x => dd_scale hb.1 _ _ _
    have e2 : dd (ob E i) (dd (ob E i) (fun x => b (R⁻¹ • x))) x =
        R⁻¹ * (R⁻¹ * dd (ob E i) (dd (ob E i) b) (R⁻¹ • x)) := by
      rw [e1]
      have h := dd_scale (η := fun y => R⁻¹ * dd (ob E i) b y)
        (contDiff_const.mul (hb.dd (ob E i)).1) R⁻¹ (ob E i) x
      rw [h]
      congr 1
      have h3 := (((hb.dd (ob E i)).1.differentiable (by simp) (R⁻¹ • x)).hasFDerivAt.const_mul
        R⁻¹).fderiv
      have h4 : fderiv ℝ (fun y => R⁻¹ * dd (ob E i) b y) (R⁻¹ • x) = _ := h3
      rw [dd, h4]
      simp [dd]
    rw [e2, e1]
    have hΨ1 : 0 ≤ Ψ x := hΨ0 x
    have hRi : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
    have hRp : 0 < R⁻¹ := inv_pos.mpr hR0
    have a1 : |dd (ob E i) (dd (ob E i) b) (R⁻¹ • x)| ≤ M2 i := by
      simpa [Real.norm_eq_abs] using hM2 i (R⁻¹ • x)
    have a2 : |dd (ob E i) b (R⁻¹ • x)| ≤ M1 i := by
      simpa [Real.norm_eq_abs] using hM1 i (R⁻¹ • x)
    have a3 : |dd (ob E i) Ψ x| ≤ C * (Ψ x + 1) := by
      refine le_trans ?_ (hC x)
      have := (fderiv ℝ Ψ x).le_opNorm (ob E i)
      rwa [(ob E).norm_eq_one, mul_one, Real.norm_eq_abs] at this
    simp only [smul_eq_mul]
    calc _ ≤ |κ * (R⁻¹ * (R⁻¹ * dd (ob E i) (dd (ob E i) b) (R⁻¹ • x)))| +
          |dd (ob E i) Ψ x * (R⁻¹ * dd (ob E i) b (R⁻¹ • x))| := abs_sub _ _
      _ = κ * (R⁻¹ * (R⁻¹ * |dd (ob E i) (dd (ob E i) b) (R⁻¹ • x)|)) +
          |dd (ob E i) Ψ x| * (R⁻¹ * |dd (ob E i) b (R⁻¹ • x)|) := by
        simp only [abs_mul, abs_of_pos hκ, abs_of_pos hRp]
      _ ≤ κ * (R⁻¹ * (1 * M2 i)) + (C * (Ψ x + 1)) * (R⁻¹ * M1 i) := by
        have := hM20 i
        gcongr
      _ ≤ κ * (R⁻¹ * (1 * M2 i)) * (Ψ x + 1) + (C * (Ψ x + 1)) * (R⁻¹ * M1 i) := by
        have : 0 ≤ κ * (R⁻¹ * (1 * M2 i)) := by have := hM20 i; positivity
        nlinarith
      _ = _ := by field_simp

/-- smoothed absolute value -/
private noncomputable def th (ε s : ℝ) : ℝ := Real.sqrt (s ^ 2 + ε ^ 2)

private theorem th_pos {ε : ℝ} (hε : 0 < ε) (s : ℝ) : 0 < th ε s := Real.sqrt_pos.mpr
    (by positivity)

private theorem th_sq {ε : ℝ} (s : ℝ) : th ε s ^ 2 = s ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)

private theorem th_contDiff {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (th ε) := by
  unfold th
  exact ((contDiff_id.pow 2).add contDiff_const).sqrt fun x => by
    have : 0 < x ^ 2 + ε ^ 2 := by positivity
    exact this.ne'

private theorem th_deriv {ε : ℝ} (hε : 0 < ε) (s : ℝ) : HasDerivAt (th ε) (s / th ε s) s := by
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2 + ε ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s).add_const (ε ^ 2)
  have h2 := h1.sqrt (by have : 0 < s ^ 2 + ε ^ 2 := by positivity
                         exact this.ne')
  convert! h2 using 1
  rw [th]; field_simp

private theorem abs_le_th (ε s : ℝ) : |s| ≤ th ε s := Real.abs_le_sqrt (by nlinarith [sq_nonneg ε])

private theorem th_le {ε : ℝ} (hε : 0 < ε) (s : ℝ) : th ε s ≤ |s| + ε := by
  rw [th, Real.sqrt_le_left (by positivity)]
  nlinarith [sq_abs s, abs_nonneg s]

omit [FiniteDimensional ℝ E] in
private theorem dd_th {ε : ℝ} (hε : 0 < ε) {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (v x : E) :
    dd v (fun y => th ε (f y)) x = f x / th ε (f x) * dd v f x := by
  have h := ((th_deriv hε (f x)).comp_hasFDerivAt x
    (hf.differentiable (by simp) x).hasFDerivAt).fderiv
  have h' : fderiv ℝ (fun y => th ε (f y)) x = _ := h
  rw [dd, h']
  simp [dd]

/-- The convex-function inequality for the generator. -/
private theorem kato {ε : ℝ} (hε : 0 < ε) {κ : ℝ} (hκ : 0 < κ) {Ψ : E → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (x : E) :
    f x / th ε (f x) * Lf κ Ψ f x ≤ Lf κ Ψ (fun y => th ε (f y)) x +
      ε * ∑ i, |dd (ob E i) (dd (ob E i) Ψ) x| := by
  rw [Lf, Lf, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  set v := ob E i
  have hθ : ContDiff ℝ ∞ (fun y => th ε (f y)) := (th_contDiff hε).comp hf
  have hθi : ContDiff ℝ ∞ (fun y => (th ε (f y))⁻¹) := hθ.inv fun y => (th_pos hε _).ne'
  set T := th ε (f x) with hT
  have hTp : 0 < T := th_pos hε _
  have hTs : T ^ 2 = f x ^ 2 + ε ^ 2 := th_sq _
  have e1 : dd v (fun y => th ε (f y)) = fun y => (th ε (f y))⁻¹ * (f y * dd v f y) := by
    ext y; rw [dd_th hε hf]; ring
  have e0 : dd v (fun y => (th ε (f y))⁻¹) x = - (f x * dd v f x) / T ^ 3 := by
    have h := ((hasDerivAt_inv hTp.ne').comp_hasFDerivAt x
      (hθ.differentiable (by simp) x).hasFDerivAt).fderiv
    have h' : fderiv ℝ (fun y => (th ε (f y))⁻¹) x = _ := h
    have h2 := dd_th hε hf v x
    rw [dd] at h2 ⊢
    rw [h']
    simp only [_root_.smul_apply, smul_eq_mul]
    rw [h2, ← hT]
    field_simp
  have e2 : dd v (dd v (fun y => th ε (f y))) x =
      T⁻¹ * (f x * dd v (dd v f) x + dd v f x * dd v f x) - (f x * dd v f x) ^ 2 / T ^ 3 := by
    rw [e1, dd_mul hθi (hf.mul (dd_contDiff hf v)), dd_mul hf (dd_contDiff hf v), e0]
    ring
  have e3 : dd v (fun y => dd v Ψ y * th ε (f y)) x =
      dd v Ψ x * (f x / T * dd v f x) + dd v (dd v Ψ) x * T := by
    rw [dd_mul (dd_contDiff hΨ v) hθ, dd_th hε hf]
  have e4 : dd v (fun y => dd v Ψ y * f y) x = dd v Ψ x * dd v f x + dd v (dd v Ψ) x * f x := by
    rw [dd_mul (dd_contDiff hΨ v) hf]
  rw [e2, e3, e4]
  set p := dd v f x
  set q := dd v (dd v Ψ) x
  have k1 : 0 ≤ κ * (T⁻¹ * (p * p) - (f x * p) ^ 2 / T ^ 3) := by
    have : T⁻¹ * (p * p) - (f x * p) ^ 2 / T ^ 3 = p ^ 2 * ε ^ 2 / T ^ 3 := by
      field_simp
      rw [hTs]; ring
    rw [this]; positivity
  have k2 : q * (f x) ^ 2 / T - q * T ≤ ε * |q| := by
    have h1 : q * (f x) ^ 2 / T - q * T = -q * (ε ^ 2 / T) := by
      field_simp
      rw [hTs]; ring
    have hεT : ε ≤ T := by
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith [sq_nonneg (f x)]
    have h2 : ε ^ 2 / T ≤ ε := by rw [div_le_iff₀ hTp]; nlinarith
    have h3 : 0 ≤ ε ^ 2 / T := by positivity
    rw [h1]
    calc _ ≤ |q| * (ε ^ 2 / T) := by gcongr; exact neg_le_abs q
      _ ≤ |q| * ε := by gcongr
      _ = _ := by ring
  have k3 : f x / T * (κ * dd v (dd v f) x + (dd v Ψ x * p + q * f x)) =
      κ * (T⁻¹ * (f x * dd v (dd v f) x + p * p) - (f x * p) ^ 2 / T ^ 3) +
        (dd v Ψ x * (f x / T * p) + q * T) -
        κ * (T⁻¹ * (p * p) - (f x * p) ^ 2 / T ^ 3) + (q * (f x) ^ 2 / T - q * T) := by
    ring
  rw [k3]
  linarith

end

section

/-! ### Uniqueness of smooth solutions -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Smooth nonnegative solutions with locally bounded mass and potential energy. -/
private structure Sol (κ : ℝ) (Ψ : E → ℝ) (ρ : ℝ → E → ℝ) : Prop where
  sm : Smooth ρ
  nn : ∀ t > 0, ∀ x, 0 ≤ ρ t x
  pde : ∀ t > 0, ∀ x, dt ρ t x = Lf κ Ψ (ρ t) x
  bd : ∀ T > 0, ∃ B, 0 ≤ B ∧ ∀ t, 0 < t → t ≤ T → Integrable (ρ t) ∧
    Integrable (fun x => Ψ x * ρ t x) ∧ ∫ x, (Ψ x + 1) * ρ t x ≤ B

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem dd_sub {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (v : E) :
    dd v (fun y => f y - g y) = fun x => dd v f x - dd v g x := by
  ext x
  have h := ((hf.differentiable (by simp) x).hasFDerivAt.sub
    (hg.differentiable (by simp) x).hasFDerivAt).fderiv
  have h' : fderiv ℝ (fun y => f y - g y) x = _ := h
  simp only [dd]
  rw [h']
  simp

omit [MeasurableSpace E] [BorelSpace E] in
private theorem Lf_sub {κ : ℝ} {Ψ : E → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) {f g : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (x : E) :
    Lf κ Ψ (fun y => f y - g y) x = Lf κ Ψ f x - Lf κ Ψ g x := by
  simp only [Lf]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dd_sub hf hg, dd_sub (dd_contDiff hf _) (dd_contDiff hg _)]
  have : (fun y => dd (ob E i) Ψ y * (f y - g y)) =
      fun y => dd (ob E i) Ψ y * f y - dd (ob E i) Ψ y * g y := by ext y; ring
  rw [this, dd_sub ((dd_contDiff hΨ _).mul hf) ((dd_contDiff hΨ _).mul hg)]
  ring

variable {κ : ℝ} {Ψ : E → ℝ} {ρ₁ ρ₂ : ℝ → E → ℝ}

/-- One cutoff, one time step: growth of the localized `L¹` distance. -/
private theorem contraction (hκ : 0 < κ) (hΨ : ContDiff ℝ ∞ Ψ) (hΨ0 : ∀ x, 0 ≤ Ψ x)
    (h1 : Sol κ Ψ ρ₁) (h2 : Sol κ Ψ ρ₂) {η : E → ℝ} (hη : IsTest η) (hη0 : ∀ x, 0 ≤ η x)
    {a : ℝ} (ha : 0 ≤ a) (hηa : ∀ x, |Ls κ Ψ η x| ≤ a * (Ψ x + 1)) {T B₁ B₂ : ℝ}
    (hB1 : ∀ t, 0 < t → t ≤ T → Integrable (ρ₁ t) ∧
      Integrable (fun x => Ψ x * ρ₁ t x) ∧ ∫ x, (Ψ x + 1) * ρ₁ t x ≤ B₁)
    (hB2 : ∀ t, 0 < t → t ≤ T → Integrable (ρ₂ t) ∧
      Integrable (fun x => Ψ x * ρ₂ t x) ∧ ∫ x, (Ψ x + 1) * ρ₂ t x ≤ B₂)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (htT : t ≤ T) :
    (∫ x, η x * |ρ₁ t x - ρ₂ t x|) ≤
      (∫ x, η x * |ρ₁ s x - ρ₂ s x|) + a * (B₁ + B₂) * (t - s) := by
  set u : ℝ → E → ℝ := fun t x => ρ₁ t x - ρ₂ t x with hu
  have husm : Smooth u := h1.sm.sub h2.sm
  have hupde : ∀ t > 0, ∀ x, dt u t x = Lf κ Ψ (u t) x := by
    intro t ht x
    have e1 := husm.hasDerivAt ht x
    have e2 := (h1.sm.hasDerivAt ht x).sub (h2.sm.hasDerivAt ht x)
    have e3 := e1.unique e2
    rw [e3, h1.pde t ht, h2.pde t ht]
    exact (Lf_sub hΨ (h1.sm.slice ht) (h2.sm.slice ht) x).symm
  set G : E → ℝ := fun x => ∑ i, |dd (ob E i) (dd (ob E i) Ψ) x| with hG
  have hGc : Continuous G := continuous_finsetSum _ fun i _ =>
    (dd_contDiff (dd_contDiff hΨ _) _).continuous.abs
  have hG0 : ∀ x, 0 ≤ G x := fun x => Finset.sum_nonneg fun i _ => abs_nonneg _
  have hLη := hη.Ls (κ := κ) hΨ
  set D := (∫ x, |Ls κ Ψ η x|) + ∫ x, η x * G x with hD
  have hint1 : Integrable (fun x => |Ls κ Ψ η x|) := (hLη.integrable volume).abs
  have hD0 : 0 ≤ D := add_nonneg (integral_nonneg fun x => abs_nonneg _)
    (integral_nonneg fun x => mul_nonneg (hη0 x) (hG0 x))
  have huc : ∀ t > 0, Continuous (u t) := fun t ht => (husm.slice ht).continuous
  -- pointwise potential bound
  have hpot : ∀ r, 0 < r → r ≤ T → (∫ x, |Ls κ Ψ η x| * |u r x|) ≤ a * (B₁ + B₂) := by
    intro r hr hrT
    obtain ⟨i1, i2, i3⟩ := hB1 r hr hrT
    obtain ⟨j1, j2, j3⟩ := hB2 r hr hrT
    have k1 : Integrable (fun x => (Ψ x + 1) * ρ₁ r x) := (i2.add i1).congr
      (Eventually.of_forall fun x => by simp only [Pi.add_apply]; ring)
    have k2 : Integrable (fun x => (Ψ x + 1) * ρ₂ r x) := (j2.add j1).congr
      (Eventually.of_forall fun x => by simp only [Pi.add_apply]; ring)
    calc _ ≤ ∫ x, a * ((Ψ x + 1) * ρ₁ r x + (Ψ x + 1) * ρ₂ r x) := by
          refine integral_mono ?_ ((k1.add k2).const_mul a) fun x => ?_
          · refine (test_mul_int hLη (huc r hr)).abs.congr (Eventually.of_forall fun x => ?_)
            simp only [abs_mul]
          · have n1 := h1.nn r hr x
            have n2 := h2.nn r hr x
            have n3 : |u r x| ≤ ρ₁ r x + ρ₂ r x := by
              rw [abs_le]; constructor <;> simp only [hu] <;> linarith
            have n4 := hΨ0 x
            calc _ ≤ a * (Ψ x + 1) * (ρ₁ r x + ρ₂ r x) := by
                  gcongr
                  exact hηa x
              _ = _ := by ring
      _ = a * ((∫ x, (Ψ x + 1) * ρ₁ r x) + ∫ x, (Ψ x + 1) * ρ₂ r x) := by
          rw [integral_const_mul, integral_add k1 k2]
      _ ≤ _ := by gcongr
  -- the regularized inequality
  have hreg : ∀ ε > 0, (∫ x, η x * |u t x|) ≤ (∫ x, η x * |u s x|) + a * (B₁ + B₂) * (t - s) +
      ε * ((∫ x, η x) + D * (t - s)) := by
    intro ε hε
    set A : ℝ → ℝ := fun r => ∫ x, η x * th ε (u r x) with hA
    have hthc : ∀ r > 0, Continuous fun x => th ε (u r x) := fun r hr =>
      (th_contDiff hε).continuous.comp (huc r hr)
    have hAd : ∀ r > 0, HasDerivAt A (∫ x, η x * (u r x / th ε (u r x) * dt u r x)) r := by
      intro r hr
      refine hasDerivAt_int hη (F := fun r x => th ε (u r x))
        (F' := fun r x => u r x / th ε (u r x) * dt u r x) hthc ?_ ?_ hr
      · have c1 : ContinuousOn (Function.uncurry u) (Set.Ioi 0 ×ˢ Set.univ) := husm.continuousOn
        have c2 : ContinuousOn (fun p : ℝ × E => th ε (Function.uncurry u p))
            (Set.Ioi 0 ×ˢ Set.univ) := (th_contDiff hε).continuous.comp_continuousOn c1
        exact (c1.div c2 fun p _ => (th_pos hε _).ne').mul husm.dt_cont
      · intro r hr x
        exact (th_deriv hε _).comp r (husm.hasDerivAt hr x)
    have hAle : ∀ r, 0 < r → r ≤ T → deriv A r ≤ a * (B₁ + B₂) + ε * D := by
      intro r hr hrT
      rw [(hAd r hr).deriv]
      have husl := husm.slice hr
      have hthsm : ContDiff ℝ ∞ (fun x => th ε (u r x)) := (th_contDiff hε).comp husl
      have hLc := (Lf_contDiff (κ := κ) hΨ hthsm).continuous
      have hdtc : Continuous (dt u r) := by
        have : dt u r = Lf κ Ψ (u r) := funext fun x => hupde r hr x
        rw [this]; exact (Lf_contDiff hΨ husl).continuous
      calc ∫ x, η x * (u r x / th ε (u r x) * dt u r x)
          ≤ ∫ x, (η x * Lf κ Ψ (fun y => th ε (u r y)) x + ε * (η x * G x)) := by
            refine integral_mono ?_ ?_ fun x => ?_
            · exact test_mul_int hη (((huc r hr).div (hthc r hr)
                fun x => (th_pos hε _).ne').mul hdtc)
            · exact (test_mul_int hη hLc).add ((test_mul_int hη hGc).const_mul ε)
            · have hk := kato hε hκ hΨ husl x
              rw [← hupde r hr] at hk
              have := mul_le_mul_of_nonneg_left hk (hη0 x)
              simp only
              calc _ ≤ _ := this
                _ = _ := by ring
        _ = (∫ x, Ls κ Ψ η x * th ε (u r x)) + ε * ∫ x, η x * G x := by
            rw [integral_add (test_mul_int hη hLc) ((test_mul_int hη hGc).const_mul ε),
              integral_const_mul, int_Lf hΨ hη hthsm]
        _ ≤ (∫ x, (|Ls κ Ψ η x| * |u r x| + ε * |Ls κ Ψ η x|)) + ε * ∫ x, η x * G x := by
            have i1 : Integrable (fun x => |Ls κ Ψ η x| * |u r x|) :=
              (test_mul_int hLη (huc r hr)).abs.congr (Eventually.of_forall fun x => abs_mul _ _)
            gcongr ?_ + _
            refine integral_mono (test_mul_int hLη (hthc r hr)) (i1.add (hint1.const_mul ε))
              fun x => ?_
            simp only
            calc _ ≤ |Ls κ Ψ η x| * th ε (u r x) := by
                  gcongr
                  · exact (th_pos hε _).le
                  · exact le_abs_self _
              _ ≤ |Ls κ Ψ η x| * (|u r x| + ε) := by gcongr; exact th_le hε _
              _ = _ := by ring
        _ = (∫ x, |Ls κ Ψ η x| * |u r x|) + ε * D := by
            have i1 : Integrable (fun x => |Ls κ Ψ η x| * |u r x|) :=
              (test_mul_int hLη (huc r hr)).abs.congr (Eventually.of_forall fun x => abs_mul _ _)
            rw [integral_add i1 (hint1.const_mul ε), integral_const_mul, hD]
            ring
        _ ≤ _ := by gcongr; exact hpot r hr hrT
    have hmv := (convex_Icc s t).image_sub_le_mul_sub_of_deriv_le (f := A)
      (C := a * (B₁ + B₂) + ε * D)
      (fun r hr => (hAd r (hs.trans_le hr.1)).continuousAt.continuousWithinAt)
      (fun r hr =>
        (hAd r (hs.trans_le (interior_subset hr).1)).differentiableAt.differentiableWithinAt)
      (fun r hr => hAle r (hs.trans_le (interior_subset hr).1)
        ((interior_subset hr).2.trans htT)) s (Set.left_mem_Icc.mpr hst) t
      (Set.right_mem_Icc.mpr hst) hst
    have ht : 0 < t := hs.trans_le hst
    have b1 : (∫ x, η x * |u t x|) ≤ A t :=
      integral_mono (test_mul_int hη (huc t ht).abs) (test_mul_int hη (hthc t ht)) fun x =>
        mul_le_mul_of_nonneg_left (abs_le_th _ _) (hη0 x)
    have b2 : A s ≤ (∫ x, η x * |u s x|) + ε * ∫ x, η x := by
      rw [← integral_const_mul, ← integral_add (test_mul_int hη (huc s hs).abs)
        ((hη.integrable volume).const_mul ε)]
      refine integral_mono (test_mul_int hη (hthc s hs)) ((test_mul_int hη (huc s hs).abs).add
        ((hη.integrable volume).const_mul ε)) fun x => ?_
      simp only
      calc _ ≤ η x * (|u s x| + ε) := mul_le_mul_of_nonneg_left (th_le hε _) (hη0 x)
        _ = _ := by ring
    calc _ ≤ A t := b1
      _ ≤ A s + (a * (B₁ + B₂) + ε * D) * (t - s) := by linarith
      _ ≤ ((∫ x, η x * |u s x|) + ε * ∫ x, η x) + (a * (B₁ + B₂) + ε * D) * (t - s) := by gcongr
      _ = _ := by ring
  set Z := (∫ x, η x) + D * (t - s) with hZ
  have hZ0 : 0 ≤ Z := add_nonneg (integral_nonneg hη0) (mul_nonneg hD0 (by linarith))
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  refine (hreg (δ / (Z + 1)) (by positivity)).trans ?_
  gcongr
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- **Uniqueness.** -/
private theorem uniq (hκ : 0 < κ) (hΨ : ContDiff ℝ ∞ Ψ) (hΨ0 : ∀ x, 0 ≤ Ψ x)
    (hgrad : ∃ C : ℝ, ∀ x, ‖fderiv ℝ Ψ x‖ ≤ C * (Ψ x + 1))
    (h1 : Sol κ Ψ ρ₁) (h2 : Sol κ Ψ ρ₂)
    (h0 : Tendsto (fun s => ∫ x, |ρ₁ s x - ρ₂ s x|) (𝓝[>] 0) (𝓝 0)) :
    ∀ t > 0, ∀ x, ρ₁ t x = ρ₂ t x := by
  intro t ht x₀
  obtain ⟨C, hC⟩ := hgrad
  obtain ⟨C₁, hC₁, hcut⟩ := cutoff hκ hΨ0 hC
  obtain ⟨B₁, hB₁, hB1⟩ := h1.bd t ht
  obtain ⟨B₂, hB₂, hB2⟩ := h2.bd t ht
  have hc : Continuous fun x => |ρ₁ t x - ρ₂ t x| :=
    ((h1.sm.slice ht).continuous.sub (h2.sm.slice ht).continuous).abs
  set r := ‖x₀‖ + 1 with hr
  set I := ∫ x in Metric.ball (0 : E) r, |ρ₁ t x - ρ₂ t x| with hI
  have hbound : ∀ R : ℝ, max 1 r ≤ R → I ≤ C₁ / R * (B₁ + B₂) * t := by
    intro R hR
    have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
    have hRr : r ≤ R := (le_max_right _ _).trans hR
    obtain ⟨η, hη, hη0, hη1, hηR, hηL⟩ := hcut R hR1
    have ha : 0 ≤ C₁ / R := by positivity
    have e1 : I ≤ ∫ x, η x * |ρ₁ t x - ρ₂ t x| := by
      have i1 := test_mul_int hη hc
      refine le_trans ?_ (setIntegral_le_integral (s := Metric.ball (0 : E) r) i1
        (Eventually.of_forall fun x => mul_nonneg (hη0 x) (abs_nonneg _)))
      refine (setIntegral_congr_fun measurableSet_ball fun x hx => ?_).le
      have hx' : ‖x‖ < r := by simpa using hx
      rw [hηR x (hx'.le.trans hRr), one_mul]
    have e2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), (∫ x, η x * |ρ₁ t x - ρ₂ t x|) ≤
        (∫ x, |ρ₁ s x - ρ₂ s x|) + C₁ / R * (B₁ + B₂) * t := by
      filter_upwards [Ioo_mem_nhdsGT ht] with s hs
      refine (contraction hκ hΨ hΨ0 h1 h2 hη hη0 ha hηL hB1 hB2 hs.1 hs.2.le le_rfl).trans ?_
      have hsc : Continuous fun x => |ρ₁ s x - ρ₂ s x| :=
        ((h1.sm.slice hs.1).continuous.sub (h2.sm.slice hs.1).continuous).abs
      have hsi : Integrable fun x => |ρ₁ s x - ρ₂ s x| :=
        ((hB1 s hs.1 hs.2.le).1.sub (hB2 s hs.1 hs.2.le).1).abs
      refine add_le_add (integral_mono (test_mul_int hη hsc) hsi fun x =>
        mul_le_of_le_one_left (abs_nonneg _) (hη1 x)) ?_
      exact mul_le_mul_of_nonneg_left (by linarith [hs.1]) (by positivity)
    have e3 := ge_of_tendsto (h0.add_const (C₁ / R * (B₁ + B₂) * t)) e2
    linarith
  have hI0 : I ≤ 0 := by
    have hlim : Tendsto (fun R : ℝ => C₁ / R * (B₁ + B₂) * t) atTop (𝓝 0) := by
      have := ((tendsto_const_nhds (x := C₁)).div_atTop tendsto_id).mul_const ((B₁ + B₂) * t)
      simpa [mul_assoc] using this
    exact ge_of_tendsto hlim ((eventually_ge_atTop _).mono hbound)
  have hIi : IntegrableOn (fun x => |ρ₁ t x - ρ₂ t x|) (Metric.ball (0 : E) r) :=
    ((hB1 t ht le_rfl).1.sub (hB2 t ht le_rfl).1).abs.integrableOn
  have hI1 : I = 0 := le_antisymm hI0 (integral_nonneg fun x => abs_nonneg _)
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun x => abs_nonneg _) hIi).mp hI1
  have := Measure.eqOn_open_of_ae_eq hae Metric.isOpen_ball hc.continuousOn continuousOn_const
    (show x₀ ∈ Metric.ball (0 : E) r by simp [hr])
  simp only [Pi.zero_apply, abs_eq_zero] at this
  linarith

end

section

/-! ### The operator in terms of the gradient and the Laplacian -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem lap_eq {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (x : E) :
    Δ f x = ∑ i, dd (ob E i) (dd (ob E i) f) x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (ob E)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have h2 := (h1.hasFDerivAt.clm_apply (hasFDerivAt_const (ob E i) x)).fderiv
  have h3 : fderiv ℝ (dd (ob E i) f) x = _ := h2
  rw [dd, h3]
  simp

private theorem inner_grad (f g : E → ℝ) (x : E) :
    inner ℝ (gradient f x) (gradient g x) = ∑ i, dd (ob E i) f x * dd (ob E i) g x := by
  rw [← (ob E).sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm (gradient g x) (ob E i), gradient, gradient, toDual_symm_apply,
    toDual_symm_apply, dd, dd]

private theorem Lf_eq {κ : ℝ} {Ψ f : E → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hf : ContDiff ℝ ∞ f) (x : E) :
    Lf κ Ψ f x = inner ℝ (gradient f x) (gradient Ψ x) + f x * Δ Ψ x + κ * Δ f x := by
  rw [lap_eq hf, lap_eq hΨ, inner_grad, Lf, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := (((dd_contDiff hΨ (ob E i)).differentiable (by simp) x).hasFDerivAt.mul
    (hf.differentiable (by simp) x).hasFDerivAt).fderiv
  have h' : fderiv ℝ (fun y => dd (ob E i) Ψ y * f y) x = _ := h
  have e : dd (ob E i) (fun y => dd (ob E i) Ψ y * f y) x =
      dd (ob E i) Ψ x * dd (ob E i) f x + f x * dd (ob E i) (dd (ob E i) Ψ) x := by
    rw [dd, h']
    simp [dd]
  rw [e]
  ring

end

section

/-! ### Limits of the scheme along ultrafilters -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A family of trajectories started from one law. -/
private structure Fam (Ψ : E → ℝ) (β : ℝ) (ρ₀ : ProbabilityMeasure E)
    (ρh : ℝ → ℕ → ProbabilityMeasure E) : Prop where
  zero : ∀ h > 0, ρh h 0 = ρ₀
  tr : ∀ h > 0, ∃ p, Tr Ψ β h (ρh h) p

private theorem floor_mul_le {h t T : ℝ} (hh : 0 < h) (htT : t ≤ T) (hT : 0 ≤ T) :
    (⌊t / h⌋₊ : ℝ) * h ≤ T := by
  rcases le_total 0 t with ht | ht
  · have h1 := Nat.floor_le (div_nonneg ht hh.le)
    calc _ ≤ t / h * h := by gcongr
      _ = t := div_mul_cancel₀ _ hh.ne'
      _ ≤ T := htT
  · rw [Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht hh.le)]
    simpa using hT

private theorem floor_tendsto {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun h : ℝ => (⌊t / h⌋₊ : ℝ) * h) (𝓝[>] 0) (𝓝 t) := by
  have h1 : Tendsto (fun h : ℝ => t - h) (𝓝[>] 0) (𝓝 t) := by
    have : Tendsto (fun h : ℝ => t - h) (𝓝 0) (𝓝 (t - 0)) := tendsto_const_nhds.sub tendsto_id
    rw [sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have hh : 0 < h := hh
    have h2 := (Nat.lt_floor_add_one (t / h)).le
    rw [div_le_iff₀ hh] at h2
    linarith
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact floor_mul_le hh le_rfl ht

private theorem tight_mom {K : ℝ≥0∞} (hK : K ≠ ⊤) :
    IsTightMeasureSet {((ν : ProbabilityMeasure E) : Measure E) |
      ν ∈ {ν : ProbabilityMeasure E | ∫⁻ x, ‖x‖ₑ ^ 2 ∂(ν : Measure E) ≤ K}} := by
  refine isTightMeasureSet_of_tendsto_measure_norm_gt ?_
  have h1 : Tendsto (fun r : ℝ => K / ENNReal.ofReal (r ^ 2)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun r : ℝ => ENNReal.ofReal (r ^ 2)) atTop (𝓝 ⊤) :=
      ENNReal.tendsto_ofReal_nhds_top.mpr (tendsto_pow_atTop two_ne_zero)
    simpa using ENNReal.Tendsto.const_div h2 (Or.inr hK)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  refine iSup₂_le ?_
  rintro _ ⟨ν, hν, rfl⟩
  have h3 : {x : E | r < ‖x‖} ⊆ {x | ENNReal.ofReal (r ^ 2) ≤ ‖x‖ₑ ^ 2} := by
    intro x hx
    have hx : r < ‖x‖ := hx
    simp only [Set.mem_ofPred_eq]
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by gcongr)
  refine (measure_mono h3).trans ((meas_ge_le_lintegral_div (by fun_prop) (by simpa using hr.ne')
    ENNReal.ofReal_ne_top).trans ?_)
  exact ENNReal.div_le_div_right hν _

private theorem lsc_bound {c : E → ℝ≥0∞} (hc : Continuous c) {ι : Type*} {l : Filter ι} [l.NeBot]
    {ν : ι → ProbabilityMeasure E} {μ : ProbabilityMeasure E} (h : Tendsto ν l (𝓝 μ)) {K : ℝ≥0∞}
    (hK : ∀ᶠ i in l, ∫⁻ x, c x ∂(ν i : Measure E) ≤ K) : ∫⁻ x, c x ∂(μ : Measure E) ≤ K := by
  by_contra hlt
  push Not at hlt
  have h1 := h.eventually (lowerSemicontinuous_lintegral hc μ K hlt)
  obtain ⟨i, hi, hi'⟩ := (h1.and hK).exists
  exact absurd hi' (not_le.mpr hi)

omit [FiniteDimensional ℝ E] in
private theorem test_tendsto {ζ : E → ℝ} (hζ : IsTest ζ) {ι : Type*} {l : Filter ι}
    {ν : ι → ProbabilityMeasure E} {μ : ProbabilityMeasure E} (h : Tendsto ν l (𝓝 μ)) :
    Tendsto (fun i => ∫ x, ζ x ∂(ν i : Measure E)) l (𝓝 (∫ x, ζ x ∂(μ : Measure E))) := by
  obtain ⟨C, -, hC⟩ := hζ.bdd
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h
    (BoundedContinuousFunction.ofNormedAddCommGroup ζ hζ.1.continuous C hC)

section
variable {Ψ : E → ℝ} {β : ℝ} {ρ₀ : ProbabilityMeasure E} {ρh : ℝ → ℕ → ProbabilityMeasure E}

private theorem Fam.unif (F : Fam Ψ β ρ₀ ρh) (hβ : 0 < β) (h0 : ∀ x, 0 ≤ Ψ x) {T : ℝ} (hT : 0 < T) :
    ∃ K, 0 ≤ K ∧ ∀ h > 0, ∃ p, Tr Ψ β h (ρh h) p ∧ ∀ n : ℕ, n * h ≤ T →
      ∫ x, ‖x‖ ^ 2 ∂(ρh h n : Measure E) ≤ K ∧
        ∫ x, Ψ x ∂(ρh h n : Measure E) ≤ K ∧ ∑ k ∈ Finset.range n, planCost (p k) ≤ K * h := by
  obtain ⟨K, hK0, hK⟩ := apriori hβ h0 ρ₀ hT
  refine ⟨K, hK0, fun h hh => ?_⟩
  obtain ⟨p, hp⟩ := F.tr h hh
  exact ⟨p, hp, hK h hh _ p hp (F.zero h hh)⟩

private theorem mom_le {ν : ProbabilityMeasure E} (h : FinEnergy Ψ (ν : Measure E)) {K : ℝ}
    (hK : ∫ x, ‖x‖ ^ 2 ∂(ν : Measure E) ≤ K) :
    ∫⁻ x, ‖x‖ₑ ^ 2 ∂(ν : Measure E) ≤ ENNReal.ofReal K := by
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal hK)
  rw [ofReal_integral_eq_lintegral_ofReal h.mom (Eventually.of_forall fun x => by positivity)]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem pot_le (h0 : ∀ x, 0 ≤ Ψ x) {ν : ProbabilityMeasure E}
    (h : FinEnergy Ψ (ν : Measure E)) {K : ℝ}
    (hK : ∫ x, Ψ x ∂(ν : Measure E) ≤ K) :
    ∫⁻ x, ENNReal.ofReal (Ψ x) ∂(ν : Measure E) ≤ ENNReal.ofReal K := by
  rw [← ofReal_integral_eq_lintegral_ofReal h.pot (Eventually.of_forall h0)]
  exact ENNReal.ofReal_le_ofReal hK

/-- Limits along an ultrafilter exist at all times at once. -/
private theorem Fam.exists_lim (F : Fam Ψ β ρ₀ ρh) (hβ : 0 < β) (h0 : ∀ x, 0 ≤ Ψ x)
    {U : Ultrafilter ℝ}
    (hU : (U : Filter ℝ) ≤ 𝓝[>] 0) :
    ∃ μ : ℝ → ProbabilityMeasure E, ∀ t, Tendsto (fun h => ρh h ⌊t / h⌋₊) U (𝓝 (μ t)) := by
  suffices h : ∀ t, ∃ μ : ProbabilityMeasure E, Tendsto (fun h => ρh h ⌊t / h⌋₊) U (𝓝 μ) by
    choose μ hμ using h
    exact ⟨μ, hμ⟩
  intro t
  obtain ⟨K, hK0, hK⟩ := F.unif hβ h0 (T := max t 1) (by positivity)
  have hcomp := isCompact_closure_of_isTightMeasureSet
    (tight_mom (E := E) (K := ENNReal.ofReal K) ENNReal.ofReal_ne_top)
  have hmem : ∀ᶠ h in (U : Filter ℝ), ρh h ⌊t / h⌋₊ ∈
      closure {ν : ProbabilityMeasure E | ∫⁻ x, ‖x‖ₑ ^ 2 ∂(ν : Measure E) ≤ ENNReal.ofReal K} := by
    filter_upwards [hU self_mem_nhdsWithin] with h hh
    obtain ⟨p, hp, hb⟩ := hK h hh
    exact subset_closure (mem_le hp hb hh)
  obtain ⟨μ, -, hμ⟩ := hcomp.ultrafilter_le_nhds' (U.map fun h => ρh h ⌊t / h⌋₊) hmem
  exact ⟨μ, hμ⟩
where
  mem_le {t K h : ℝ} {p : ℕ → ProbabilityMeasure (E × E)} (hp : Tr Ψ β h (ρh h) p)
      (hb : ∀ n : ℕ, n * h ≤ max t 1 → ∫ x, ‖x‖ ^ 2 ∂(ρh h n : Measure E) ≤ K ∧
        ∫ x, Ψ x ∂(ρh h n : Measure E) ≤ K ∧ ∑ k ∈ Finset.range n, planCost (p k) ≤ K * h)
      (hh : 0 < h) : ∫⁻ x, ‖x‖ₑ ^ 2 ∂(ρh h ⌊t / h⌋₊ : Measure E) ≤ ENNReal.ofReal K :=
    mom_le (hp.fin _) (hb _ (floor_mul_le hh (le_max_left _ _) (by positivity))).1

/-- All quantitative facts that survive in the limit. -/
private theorem lim_props (F : Fam Ψ β ρ₀ ρh) (hβ : 0 < β) (hΨ : ContDiff ℝ ∞ Ψ) (h0 : ∀ x, 0 ≤ Ψ x)
    {U : Ultrafilter ℝ} (hU : (U : Filter ℝ) ≤ 𝓝[>] 0) {μ : ℝ → ProbabilityMeasure E}
    (hμ : ∀ t, Tendsto (fun h => ρh h ⌊t / h⌋₊) U (𝓝 (μ t))) {T : ℝ} (hT : 0 < T) :
    ∃ K, 0 ≤ K ∧
      (∀ t ≤ T, ∫⁻ x, ‖x‖ₑ ^ 2 ∂(μ t : Measure E) ≤ ENNReal.ofReal K ∧
        ∫⁻ x, ENNReal.ofReal (Ψ x) ∂(μ t : Measure E) ≤ ENNReal.ofReal K) ∧
      (∀ t, 0 ≤ t → t ≤ T → klDiv (μ t : Measure E) (refLaw Ψ β) ≤
        ENNReal.ofReal ((klDiv (ρ₀ : Measure E) (refLaw Ψ β)).toReal +
          (2 * Real.sqrt (∫ x, ‖x‖ ^ 2 ∂(ρ₀ : Measure E)) * Real.sqrt (t * K) + t * K))) ∧
      (∀ t ≤ T, ∀ᶠ h in (U : Filter ℝ), klDiv (ρh h ⌊t / h⌋₊ : Measure E) (refLaw Ψ β) ≤
        ENNReal.ofReal ((klDiv (ρ₀ : Measure E) (refLaw Ψ β)).toReal +
          (2 * Real.sqrt (∫ x, ‖x‖ ^ 2 ∂(ρ₀ : Measure E)) * Real.sqrt (T * K) + T * K))) ∧
      (∀ (φ : E →ᵇ ℝ) (L : ℝ), 0 ≤ L → (∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) → ∀ t, 0 ≤ t → t ≤ T →
        |∫ x, φ x ∂(μ t : Measure E) - ∫ x, φ x ∂(ρ₀ : Measure E)| ≤ L * Real.sqrt (t * K)) ∧
      (∀ ζ : E → ℝ, IsTest ζ → ∃ L, 0 ≤ L ∧ ∀ s u t, 0 ≤ s → s ≤ u → u ≤ t → t ≤ T →
        |∫ x, ζ x ∂(μ t : Measure E) - ∫ x, ζ x ∂(μ s : Measure E) -
          (t - s) * ∫ x, Ls β⁻¹ Ψ ζ x ∂(μ u : Measure E)| ≤
            (t - s) * (L * Real.sqrt ((t - s) * K))) := by
  have hc := hΨ.continuous
  have hprob := refLaw_prob hc h0 hβ
  obtain ⟨K, hK0, hK⟩ := F.unif hβ h0 hT
  have hpos : ∀ᶠ h in (U : Filter ℝ), 0 < h := hU self_mem_nhdsWithin
  have hfl : ∀ t, 0 ≤ t → Tendsto (fun h : ℝ => (⌊t / h⌋₊ : ℝ) * h) U (𝓝 t) :=
    fun t ht => (floor_tendsto ht).mono_left hU
  have hid : Tendsto (fun h : ℝ => h) U (𝓝 0) := hU.trans nhdsWithin_le_nhds
  refine ⟨K, hK0, fun t ht => ⟨?_, ?_⟩, fun t ht htT => ?_, fun t ht => ?_,
    fun φ L hL0 hL t ht htT => ?_, fun ζ hζ => ?_⟩
  · refine lsc_bound (by fun_prop) (hμ t) ?_
    filter_upwards [hpos] with h hh
    obtain ⟨p, hp, hb⟩ := hK h hh
    exact mom_le (hp.fin _) (hb _ (floor_mul_le hh ht hT.le)).1
  · refine lsc_bound (ENNReal.continuous_ofReal.comp hc) (hμ t) ?_
    filter_upwards [hpos] with h hh
    obtain ⟨p, hp, hb⟩ := hK h hh
    exact pot_le h0 (hp.fin _) (hb _ (floor_mul_le hh ht hT.le)).2.1
  · refine kl_lsc (hμ t) (K := fun h => (klDiv (ρ₀ : Measure E) (refLaw Ψ β)).toReal +
      (2 * Real.sqrt (∫ x, ‖x‖ ^ 2 ∂(ρ₀ : Measure E)) * Real.sqrt ((⌊t / h⌋₊ : ℝ) * h * K) +
        (⌊t / h⌋₊ : ℝ) * h * K)) ?_ ?_ ?_
    · filter_upwards [hpos] with h hh
      positivity
    · have h1 := (hfl t ht).mul_const K
      exact ((((Real.continuous_sqrt.tendsto _).comp h1).const_mul _).add h1).const_add _
    · filter_upwards [hpos] with h hh
      obtain ⟨p, hp, hb⟩ := hK h hh
      have h1 := hp.kl hc h0 hβ hh _ (hb _ (floor_mul_le hh htT hT.le)).2.2
      rw [F.zero h hh] at h1
      have e : (⌊t / h⌋₊ : ℝ) * (K * h) = (⌊t / h⌋₊ : ℝ) * h * K := by ring
      rwa [e] at h1
  · filter_upwards [hpos] with h hh
    obtain ⟨p, hp, hb⟩ := hK h hh
    have hn := floor_mul_le hh ht hT.le
    have h1 := hp.kl hc h0 hβ hh _ (hb _ hn).2.2
    rw [F.zero h hh] at h1
    have e : (⌊t / h⌋₊ : ℝ) * (K * h) = (⌊t / h⌋₊ : ℝ) * h * K := by ring
    rw [e] at h1
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
  · have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hμ t) φ).sub_const
      (∫ x, φ x ∂(ρ₀ : Measure E))
    have h2 := ((Real.continuous_sqrt.tendsto _).comp ((hfl t ht).mul_const K)).const_mul L
    refine le_of_tendsto_of_tendsto h1.abs h2 ?_
    filter_upwards [hpos] with h hh
    obtain ⟨p, hp, hb⟩ := hK h hh
    have h3 := hp.lip φ.continuous.measurable hL0 hL (fun k => φ.integrable _)
      (Nat.zero_le ⌊t / h⌋₊)
    have h4 := cs_sum (c := fun k => planCost (p k)) (fun k => planCost_nonneg _) (Nat.zero_le _)
      (hb _ (floor_mul_le hh htT hT.le)).2.2
    rw [F.zero h hh] at h3
    refine h3.trans (mul_le_mul_of_nonneg_left (h4.trans_eq ?_) hL0)
    simp only [Function.comp_apply, Nat.cast_zero, sub_zero]
    congr 1; ring
  · obtain ⟨C, hC0, hC⟩ := step_weak hΨ hζ
    have hLt := hζ.Ls (κ := β⁻¹) hΨ
    obtain ⟨L, hL0, hL⟩ := hLt.lip
    refine ⟨L, hL0, fun s u t hs hsu hut htT => ?_⟩
    have ht : 0 ≤ t := hs.trans (hsu.trans hut)
    have hd : Tendsto (fun h : ℝ => (⌊t / h⌋₊ : ℝ) * h - (⌊s / h⌋₊ : ℝ) * h) U (𝓝 (t - s)) :=
      (hfl t ht).sub (hfl s hs)
    have h1 := ((test_tendsto hζ (hμ t)).sub (test_tendsto hζ (hμ s))).sub
      (hd.mul (test_tendsto hLt (hμ u)))
    have h2 : Tendsto (fun h : ℝ => C * (K * h) + ((⌊t / h⌋₊ : ℝ) * h - (⌊s / h⌋₊ : ℝ) * h) *
        (L * Real.sqrt (((⌊t / h⌋₊ : ℝ) * h - (⌊s / h⌋₊ : ℝ) * h) * K))) U
        (𝓝 (C * (K * 0) + (t - s) * (L * Real.sqrt ((t - s) * K)))) :=
      ((hid.const_mul K).const_mul C).add
        (hd.mul (((Real.continuous_sqrt.tendsto _).comp (hd.mul_const K)).const_mul L))
    rw [mul_zero, mul_zero, zero_add] at h2
    refine le_of_tendsto_of_tendsto h1.abs h2 ?_
    filter_upwards [hpos] with h hh
    obtain ⟨p, hp, hb⟩ := hK h hh
    have h3 := hp.weak hΨ hh.le hζ hC0 hC hL0 hL
      (Nat.floor_mono (by gcongr : s / h ≤ u / h)) (Nat.floor_mono (by gcongr : u / h ≤ t / h))
      (hb _ (floor_mul_le hh htT hT.le)).2.2
    have e1 : ((⌊t / h⌋₊ : ℝ) - ⌊s / h⌋₊) * h = (⌊t / h⌋₊ : ℝ) * h - (⌊s / h⌋₊ : ℝ) * h := by ring
    have e2 : ((⌊t / h⌋₊ : ℝ) - ⌊s / h⌋₊) * (K * h) =
        ((⌊t / h⌋₊ : ℝ) * h - (⌊s / h⌋₊ : ℝ) * h) * K := by ring
    rw [e1, e2] at h3
    exact h3

/-- The limit solves the equation weakly. -/
private theorem lim_weakSol (F : Fam Ψ β ρ₀ ρh) (hβ : 0 < β) (hΨ : ContDiff ℝ ∞ Ψ)
    (h0 : ∀ x, 0 ≤ Ψ x)
    {U : Ultrafilter ℝ} (hU : (U : Filter ℝ) ≤ 𝓝[>] 0) {μ : ℝ → ProbabilityMeasure E}
    (hμ : ∀ t, Tendsto (fun h => ρh h ⌊t / h⌋₊) U (𝓝 (μ t))) :
    WeakSol β⁻¹ Ψ (fun t => (μ t : Measure E)) := by
  refine ⟨fun t => inferInstance, fun φ hφ t ht => ?_⟩
  obtain ⟨K, hK0, -, -, -, -, hw⟩ := lim_props F hβ hΨ h0 hU hμ (T := 2 * t) (by positivity)
  obtain ⟨L, hL0, hL⟩ := hw φ hφ
  rw [hasDerivAt_iff_tendsto]
  have hlim : Tendsto (fun s : ℝ => L * Real.sqrt (|s - t| * K)) (𝓝 t) (𝓝 0) := by
    have h1 : Continuous fun s : ℝ => L * Real.sqrt (|s - t| * K) := by fun_prop
    simpa using h1.tendsto t
  refine squeeze_zero' (Eventually.of_forall fun s => by positivity) ?_ hlim
  filter_upwards [Ioo_mem_nhds (by linarith : (0 : ℝ) < t) (by linarith : t < 2 * t)] with s hs
  have key : ‖(∫ x, φ x ∂(μ s : Measure E)) - ∫ x, φ x ∂(μ t : Measure E) -
      (s - t) • ∫ x, Ls β⁻¹ Ψ φ x ∂(μ t : Measure E)‖ ≤
      ‖s - t‖ * (L * Real.sqrt (|s - t| * K)) := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul]
    rcases le_total s t with h | h
    · have h1 := hL s t t hs.1.le h le_rfl (by linarith)
      rw [abs_of_nonpos (by linarith : s - t ≤ 0), neg_sub]
      rw [← abs_neg]
      refine le_trans (le_of_eq ?_) h1
      congr 1; ring
    · have h1 := hL t t s ht.le le_rfl h hs.2.le
      rwa [abs_of_nonneg (by linarith : 0 ≤ s - t)]
  rcases eq_or_ne s t with rfl | hne
  · simp
  · have hn : 0 < ‖s - t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    rw [inv_mul_le_iff₀ hn]
    exact key

end

end

section

/-! ### Identification of the limit -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem int_wd {r : E → ℝ} (hr : Continuous r) (h0 : ∀ x, 0 ≤ r x) (g : E → ℝ) :
    ∫ x, g x ∂(volume.withDensity fun x => ENNReal.ofReal (r x)) = ∫ x, g x * r x := by
  rw [integral_withDensity_eq_integral_toReal_smul hr.measurable.ennreal_ofReal
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [ENNReal.toReal_ofReal (h0 x), smul_eq_mul]
  ring

private theorem integrable_wd {r : E → ℝ} (hr : Continuous r) (h0 : ∀ x, 0 ≤ r x) {g : E → ℝ}
    (hg : Integrable g (volume.withDensity fun x => ENNReal.ofReal (r x))) :
    Integrable fun x => g x * r x := by
  rw [integrable_withDensity_iff_integrable_smul' hr.measurable.ennreal_ofReal
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)] at hg
  refine hg.congr (Eventually.of_forall fun x => ?_)
  simp only [ENNReal.toReal_ofReal (h0 x), smul_eq_mul]
  ring

private theorem lint_wd {r : E → ℝ} (hr : Continuous r) {g : E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂(volume.withDensity fun x => ENNReal.ofReal (r x)) =
      ∫⁻ x, g x * ENNReal.ofReal (r x) := by
  rw [lintegral_withDensity_eq_lintegral_mul _ hr.measurable.ennreal_ofReal hg]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply]
  ring

variable {Ψ : E → ℝ} {β : ℝ} {ρ₀ : ProbabilityMeasure E} {ρh : ℝ → ℕ → ProbabilityMeasure E}

/-- Every ultrafilter limit of the scheme is a smooth solution with the required properties. -/
private theorem master (F : Fam Ψ β ρ₀ ρh) (hf0 : FinEnergy Ψ (ρ₀ : Measure E)) (hβ : 0 < β)
    (hΨ : ContDiff ℝ ∞ Ψ) (h0 : ∀ x, 0 ≤ Ψ x) {U : Ultrafilter ℝ}
    (hU : (U : Filter ℝ) ≤ 𝓝[>] 0) :
    ∃ ρ : ℝ → E → ℝ, Sol β⁻¹ Ψ ρ ∧
      Tendsto (fun t => ∫ x, |ρ t x - ((ρ₀ : Measure E).rnDeriv volume x).toReal|)
        (𝓝[>] 0) (𝓝 0) ∧
      (∀ T > 0, ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ t, 0 < t → t < T →
        ∫⁻ x, ‖x‖ₑ ^ 2 * ENNReal.ofReal (ρ t x) ≤ M ∧
          ∫⁻ x, ENNReal.ofReal (Ψ x) * ENNReal.ofReal (ρ t x) ≤ M) ∧
      ∀ t > 0, ∀ g : E → ℝ, Measurable g → (∃ C, ∀ x, |g x| ≤ C) →
        Tendsto (fun h => ∫ x, g x ∂(ρh h ⌊t / h⌋₊ : Measure E)) U (𝓝 (∫ x, g x * ρ t x)) := by
  have hc := hΨ.continuous
  have hprob := refLaw_prob hc h0 hβ
  have hκ : 0 < β⁻¹ := inv_pos.mpr hβ
  obtain ⟨μ, hμ⟩ := F.exists_lim hβ h0 hU
  have hws := lim_weakSol F hβ hΨ h0 hU hμ
  have hac : ∀ t > 0, (μ t : Measure E) ≪ volume := by
    intro t ht
    obtain ⟨K, -, -, hkl, -⟩ := lim_props F hβ hΨ h0 hU hμ ht
    have h1 := (klDiv_ne_top_iff.mp ((hkl t ht.le le_rfl).trans_lt ENNReal.ofReal_lt_top).ne).1
    exact h1.trans (tilted_absolutelyContinuous _ _)
  obtain ⟨ρ, hsm, hnn, hρ⟩ := regularity hws hκ hΨ hac
  have hρc : ∀ t > 0, Continuous (ρ t) := fun t ht => (hsm.slice ht).continuous
  have hint : ∀ t > 0, ∀ g : E → ℝ, ∫ x, g x ∂(μ t : Measure E) = ∫ x, g x * ρ t x :=
    fun t ht g => by rw [hρ t ht]; exact int_wd (hρc t ht) (hnn t ht) g
  have hintb : ∀ t > 0, ∀ g : E → ℝ, Integrable g (μ t : Measure E) →
      Integrable fun x => g x * ρ t x :=
    fun t ht g hg => by rw [hρ t ht] at hg; exact integrable_wd (hρc t ht) (hnn t ht) hg
  have hρi : ∀ t > 0, Integrable (ρ t) := fun t ht => by
    simpa using hintb t ht (fun _ => 1) (integrable_const _)
  have hpi : Integrable (fun x => ((ρ₀ : Measure E).rnDeriv volume x).toReal) :=
    Measure.integrable_toReal_rnDeriv
  refine ⟨ρ, ⟨hsm, hnn, fun t ht x => ?_, fun T hT => ?_⟩, ?_, fun T hT => ?_,
    fun t ht g hg ⟨C, hC⟩ => ?_⟩
  · refine pde_of_weak hΨ hsm (fun φ hφ t ht => ?_) ht x
    have h1 := hws.deriv φ hφ t ht
    rw [hint t ht] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht] with s hs
    exact (hint s hs φ).symm
  · obtain ⟨K, hK0, hmp, -⟩ := lim_props F hβ hΨ h0 hU hμ hT
    refine ⟨K + 1, by positivity, fun t ht htT => ?_⟩
    have hpot : Integrable Ψ (μ t : Measure E) := by
      refine ⟨hc.aestronglyMeasurable, ?_⟩
      have e : ∀ x, ‖Ψ x‖ₑ = ENNReal.ofReal (Ψ x) := fun x => by
        rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (h0 x)]
      simp only [HasFiniteIntegral, e]
      exact (hmp t htT).2.trans_lt ENNReal.ofReal_lt_top
    refine ⟨hρi t ht, hintb t ht Ψ hpot, ?_⟩
    rw [← hint t ht fun x => Ψ x + 1, integral_add hpot (integrable_const _)]
    have h1 : ∫ x, Ψ x ∂(μ t : Measure E) ≤ K := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0) hc.aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal hK0 (hmp t htT).2
    simpa using h1
  · -- strong convergence at time zero
    obtain ⟨K, hK0, -, hkl, -, hlip, -⟩ := lim_props F hβ hΨ h0 hU hμ one_pos
    set M0 := ∫ x, ‖x‖ ^ 2 ∂(ρ₀ : Measure E)
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
    have hsq : Tendsto (fun t : ℝ => Real.sqrt (t * K)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Continuous fun t : ℝ => Real.sqrt (t * K) := by fun_prop
      have h2 := h1.tendsto 0
      simp only [zero_mul, Real.sqrt_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    have hω : Tendsto (fun t : ℝ => 2 * Real.sqrt M0 * Real.sqrt (t * K) + t * K) (𝓝[>] 0)
        (𝓝 0) := by
      have h1 : Continuous fun t : ℝ => 2 * Real.sqrt M0 * Real.sqrt (t * K) + t * K := by
        fun_prop
      have h2 := h1.tendsto 0
      simp only [zero_mul, Real.sqrt_zero, mul_zero, add_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    have hnar : Tendsto μ (𝓝[>] 0) (𝓝 ρ₀) := by
      rw [tendsto_iff_forall_lipschitz_integral_tendsto]
      rintro φ ⟨C, hC⟩ ⟨L, hL⟩
      let φ' : E →ᵇ ℝ := ⟨⟨φ, hL.continuous⟩, C, hC⟩
      have h1 := hlip φ' L L.2 fun x y => by
        have := hL.dist_le_mul x y
        rwa [Real.dist_eq, dist_eq_norm] at this
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h2 := hsq.const_mul (L : ℝ)
      rw [mul_zero] at h2
      refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ h2
      filter_upwards [hev] with t ht
      exact h1 t ht.1.le ht.2.le
    have hkl0 := (kl_refLaw hc h0 hβ hf0).1
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hst := strong (Q := refLaw Ψ β) hkl0 hnar
      (hev.mono fun t ht => by have := ht.1.le; positivity) hω
      (hev.mono fun t ht => hkl t ht.1.le ht.2.le) (half_pos hδ)
    filter_upwards [hev, hst] with t ht hg
    set p : E → ℝ := fun x => ((ρ₀ : Measure E).rnDeriv volume x).toReal
    have hpm : Measurable p := (Measure.measurable_rnDeriv _ _).ennreal_toReal
    set g : E → ℝ := fun x => if 0 ≤ ρ t x - p x then 1 else -1 with hgdef
    have hgm : Measurable g := Measurable.ite
      (measurableSet_le measurable_const ((hρc t ht.1).measurable.sub hpm)) measurable_const
      measurable_const
    have hg1 : ∀ x, |g x| ≤ 1 := fun x => by simp only [hgdef]; split_ifs <;> simp
    have h1 := hg g hgm hg1
    rw [hint t ht.1 g, ← integral_rnDeriv_smul hf0.ac] at h1
    have hgi : Integrable g (ρ₀ : Measure E) :=
      Integrable.of_bound hgm.aestronglyMeasurable 1 (Eventually.of_forall hg1)
    have i1 : Integrable fun x => g x * ρ t x := hintb t ht.1 g
      (Integrable.of_bound hgm.aestronglyMeasurable 1 (Eventually.of_forall hg1))
    have i2 : Integrable fun x => ((ρ₀ : Measure E).rnDeriv volume x).toReal • g x :=
      (integrable_rnDeriv_smul_iff hf0.ac).mpr hgi
    rw [← integral_sub i1 i2] at h1
    have e : ∀ x, g x * ρ t x - ((ρ₀ : Measure E).rnDeriv volume x).toReal • g x =
        |ρ t x - p x| := by
      intro x
      simp only [hgdef, smul_eq_mul]
      split_ifs with h
      · rw [abs_of_nonneg h]; ring
      · rw [abs_of_neg (not_le.mp h)]; ring
    simp_rw [e] at h1
    rw [Real.dist_eq, sub_zero]
    linarith
  · obtain ⟨K, hK0, hmp, -⟩ := lim_props F hβ hΨ h0 hU hμ hT
    refine ⟨ENNReal.ofReal K, ENNReal.ofReal_ne_top, fun t ht htT => ?_⟩
    have h1 := hmp t htT.le
    rw [hρ t ht, lint_wd (hρc t ht) (by fun_prop),
      lint_wd (hρc t ht) hc.measurable.ennreal_ofReal] at h1
    exact h1
  · obtain ⟨K, hK0, -, hkl, hkh, -⟩ := lim_props F hβ hΨ h0 hU hμ ht
    rw [← hint t ht g]
    exact upgrade (hμ t) (by positivity) (hkh t le_rfl) (hkl t ht.le le_rfl) hg hC

/-- Existence of a scheme for every step size. -/
private theorem exists_fam (hβ : 0 < β) (hΨ : ContDiff ℝ ∞ Ψ) (h0 : ∀ x, 0 ≤ Ψ x)
    (hgrad : ∃ C : ℝ, ∀ x, ‖fderiv ℝ Ψ x‖ ≤ C * (Ψ x + 1)) (hρ₀ : IsAdmissible ρ₀) :
    ∃ ρh : ℝ → ℕ → ProbabilityMeasure E, (∀ h > 0, ρh h 0 = ρ₀) ∧
      ∀ h > 0, IsJKOSequence Ψ β h (ρh h) := by
  have hstep : ∀ (h : ℝ) (ν : {ν : ProbabilityMeasure E // IsAdmissible ν}),
      ∃ ν' : {ν : ProbabilityMeasure E // IsAdmissible ν}, 0 < h →
        IsJKOStep Ψ β h ν.1 ν'.1 := by
    intro h ν
    by_cases hh : 0 < h
    · obtain ⟨ν', hν', -⟩ :=
        MathlibExt.Probability.Diffusion.JKOSchemeWanted.existsUnique_isJKOStep hΨ h0 hgrad hβ hh
          ν.1 ν.2
      exact ⟨⟨ν', hν'.1⟩, fun _ => hν'⟩
    · exact ⟨ν, fun h' => absurd h' hh⟩
  choose nxt hnxt using hstep
  refine ⟨fun h k => (Nat.rec (motive := fun _ => {ν : ProbabilityMeasure E // IsAdmissible ν})
    ⟨ρ₀, hρ₀⟩ (fun _ ν => nxt h ν) k).1, fun h _ => rfl, fun h hh k => hnxt h _ hh⟩

private theorem fam_of (hβ : 0 < β) (hΨ : ContDiff ℝ ∞ Ψ) (h0 : ∀ x, 0 ≤ Ψ x)
    (hf0 : FinEnergy Ψ (ρ₀ : Measure E)) (h1 : ∀ h > 0, ρh h 0 = ρ₀)
    (h2 : ∀ h > 0, IsJKOSequence Ψ β h (ρh h)) : Fam Ψ β ρ₀ ρh :=
  ⟨h1, fun h hh => exists_tr hΨ.continuous h0 hβ hh (by rw [h1 h hh]; exact hf0) (h2 h hh)⟩

end

/-- **Convergence of the JKO scheme to the Fokker–Planck equation.** Under the assumptions of
Section 4 on `Ψ`, let `β > 0` and let `ρ₀` be admissible with finite free energy. Then there is a
function `ρ : ℝ → E → ℝ`, `C^∞` on `(0, ∞) × E`, solving
`∂ₜρ = div(ρ ∇Ψ) + β⁻¹ Δρ` (written as `⟪∇ρ, ∇Ψ⟫ + ρ ΔΨ + β⁻¹ Δρ`) on `(0, ∞) × E`, with
`ρ(t) → dρ₀/dx` in `L¹` as `t ↓ 0`, with second moment and potential energy in `L^∞(0, T)`
for every `T`, and such that for every family of JKO sequences `ρ_h` started at `ρ₀`, the
piecewise-constant interpolation `ρ_h(t) = ρ_h(⌊t/h⌋)` converges to `ρ(t)` weakly in `L¹`
for every `t > 0`: `∫ g dρ_h(t) → ∫ g ρ(t) dx` as `h ↓ 0` for every bounded measurable `g`
(R. Jordan, D. Kinderlehrer and F. Otto, *The variational formulation of the Fokker–Planck
equation*, SIAM J. Math. Anal. 29 (1998), Theorem 5.1 with (31), (32) and (33)). JKO also assert
that `ρ` is the unique smooth solution with these properties; that uniqueness clause is not part
of this statement. -/
public theorem tendsto_jko_fokkerPlanck {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ψ : E → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hΨ0 : ∀ x, 0 ≤ Ψ x)
    (hΨgrad : ∃ C : ℝ, ∀ x, ‖fderiv ℝ Ψ x‖ ≤ C * (Ψ x + 1))
    {β : ℝ} (hβ : 0 < β) (ρ₀ : ProbabilityMeasure E) (hρ₀ : IsAdmissible ρ₀)
    (hF : freeEnergy Ψ β (ρ₀ : Measure E) ≠ ⊤) :
    ∃ ρ : ℝ → E → ℝ,
      ContDiffOn ℝ ∞ (Function.uncurry ρ) (Set.Ioi 0 ×ˢ Set.univ) ∧
      (∀ t > 0, ∀ x, deriv (fun s => ρ s x) t =
        inner ℝ (gradient (ρ t) x) (gradient Ψ x) + ρ t x * Δ Ψ x + β⁻¹ * Δ (ρ t) x) ∧
      Tendsto (fun t => ∫⁻ x, ‖ρ t x - ((ρ₀ : Measure E).rnDeriv volume x).toReal‖ₑ)
        (𝓝[>] 0) (𝓝 0) ∧
      (∀ T > 0, ∃ M : ℝ≥0∞, M ≠ (∞ : ℝ≥0∞) ∧ ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) T)),
        ∫⁻ x, ‖x‖ₑ ^ 2 * ENNReal.ofReal (ρ t x) ≤ M ∧
          ∫⁻ x, ENNReal.ofReal (Ψ x) * ENNReal.ofReal (ρ t x) ≤ M) ∧
      ∀ (ρh : ℝ → ℕ → ProbabilityMeasure E), (∀ h > 0, ρh h 0 = ρ₀) →
        (∀ h > 0, IsJKOSequence Ψ β h (ρh h)) →
        ∀ t > 0, ∀ g : E → ℝ, Measurable g → (∃ C, ∀ x, |g x| ≤ C) →
          Tendsto (fun h => ∫ x, g x ∂(ρh h ⌊t / h⌋₊ : Measure E)) (𝓝[>] 0)
            (𝓝 (∫ x, g x * ρ t x)) := by
  have hf0 := fin_of_ne_top hΨ.continuous hΨ0 hβ hρ₀ hF
  have hκ : 0 < β⁻¹ := inv_pos.mpr hβ
  obtain ⟨r, hr0, hrs⟩ := exists_fam hβ hΨ hΨ0 hΨgrad hρ₀
  obtain ⟨ρ, hS, hL, hB, -⟩ := master (fam_of hβ hΨ hΨ0 hf0 hr0 hrs) hf0 hβ hΨ hΨ0
    (U := Ultrafilter.of (𝓝[>] (0 : ℝ))) (Ultrafilter.of_le _)
  have hpi : Integrable (fun x => ((ρ₀ : Measure E).rnDeriv volume x).toReal) :=
    Measure.integrable_toReal_rnDeriv
  have hint : ∀ {ρ' : ℝ → E → ℝ}, Sol β⁻¹ Ψ ρ' → ∀ t > 0, Integrable (ρ' t) := by
    intro ρ' h t ht
    obtain ⟨B, -, hB⟩ := h.bd t ht
    exact (hB t ht le_rfl).1
  refine ⟨ρ, hS.sm, fun t ht x => ?_, ?_, fun T hT => ?_, fun ρh h1 h2 t ht g hg hgb => ?_⟩
  · rw [(hS.sm.hasDerivAt ht x).deriv, hS.pde t ht x, Lf_eq hΨ (hS.sm.slice ht)]
  · have h1 := ENNReal.tendsto_ofReal hL
    rw [ENNReal.ofReal_zero] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ofReal_integral_norm_eq_lintegral_eNorm ((hint hS t ht).sub hpi)
  · obtain ⟨M, hM, h⟩ := hB T hT
    refine ⟨M, hM, ?_⟩
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun t ht => h t ht.1 ht.2
  · rw [tendsto_iff_ultrafilter]
    intro U hU
    obtain ⟨ρ', hS', hL', -, hT'⟩ := master (fam_of hβ hΨ hΨ0 hf0 h1 h2) hf0 hβ hΨ hΨ0 hU
    have hd : Tendsto (fun s => ∫ x, |ρ' s x - ρ s x|) (𝓝[>] 0) (𝓝 0) := by
      have h3 := hL'.add hL
      rw [add_zero] at h3
      refine squeeze_zero' (Eventually.of_forall fun s => integral_nonneg fun x => abs_nonneg _)
        ?_ h3
      filter_upwards [self_mem_nhdsWithin] with s hs
      have a1 := ((hint hS' s hs).sub hpi).abs
      have a2 := ((hint hS s hs).sub hpi).abs
      refine (integral_mono ((hint hS' s hs).sub (hint hS s hs)).abs (a1.add a2)
        fun x => ?_).trans_eq (integral_add a1 a2)
      simp only [Pi.add_apply, Pi.sub_apply]
      rw [abs_sub_comm (ρ s x)]
      exact abs_sub_le _ _ _
    have he := uniq hκ hΨ hΨ0 hΨgrad hS' hS hd t ht
    have h4 := hT' t ht g hg hgb
    simp_rw [he] at h4
    exact h4

end MathlibExt.Probability.Diffusion.JKOSchemeWanted
