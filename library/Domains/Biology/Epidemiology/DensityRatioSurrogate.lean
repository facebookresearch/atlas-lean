/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.FisherInformation
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Data.List.OfFn

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Density-ratio-tilted surrogate efficient score

This module proves `densityRatioSurrogate_exists`.
-/

@[expose] public section

namespace WantedExt.Biology.DensityRatioSurrogateWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.FisherInformation (lawOf)
open scoped Matrix.Norms.Elementwise

abbrev Vec (m : ℕ) := EuclideanSpace ℝ (Fin m)
abbrev Score (p : ℕ) := Fin p → ℝ
abbrev Parameter (d p : ℕ) := Vec p × Vec (d - p)
abbrev Hessian (d p : ℕ) := Matrix (Fin p ⊕ Fin (d - p)) (Fin p ⊕ Fin (d - p)) ℝ

/-- Coordinate directions in the shared and nuisance parameter blocks. -/
noncomputable def coordinate (d p : ℕ) : Fin p ⊕ Fin (d - p) → Parameter d p
  | .inl a => (WithLp.toLp 2 (Pi.single a 1), 0)
  | .inr a => (0, WithLp.toLp 2 (Pi.single a 1))

/-- The Hessian in the standard coordinates of the two parameter blocks. -/
noncomputable def hessian {d p : ℕ} (ℓ : Parameter d p → ℝ)
    (θ : Parameter d p) : Hessian d p :=
  fun a b => iteratedFDeriv ℝ 2 ℓ θ ![coordinate d p a, coordinate d p b]

noncomputable def betaScore {d p : ℕ} (ℓ : Parameter d p → ℝ)
    (θ : Parameter d p) : Score p :=
  (gradient (fun β => ℓ (β, θ.2)) θ.1).ofLp

noncomputable def gammaScore {d p : ℕ} (ℓ : Parameter d p → ℝ)
    (θ : Parameter d p) : Score (d - p) :=
  (gradient (fun γ => ℓ (θ.1, γ)) θ.2).ofLp

def betaGamma {d p : ℕ} (H : Hessian d p) : Matrix (Fin p) (Fin (d - p)) ℝ :=
  H.submatrix Sum.inl Sum.inr

def gammaGamma {d p : ℕ} (H : Hessian d p) : Matrix (Fin (d - p)) (Fin (d - p)) ℝ :=
  H.submatrix Sum.inr Sum.inr

noncomputable def localLogLikelihood {Y : Type*} {n d p : ℕ}
    (f : Parameter d p → Y → ℝ) (x : Fin n → Y) (θ : Parameter d p) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, Real.log (f θ (x i))

/-- Number of real scalars in a transcript of vector messages. -/
def scalarCount (messages : List (List ℝ)) : ℕ :=
  (messages.map List.length).sum

/-- Data for the surrogate-score construction with `K` sites of `n` observations in `Y`, parameter
dimension `d` and shared dimension `p`; no constraints are imposed here. It consists of: a
pooled log-likelihood and a pooled score of all sites' data, as functions of the shared
parameter and the site nuisance parameters; for each site, an information matrix and an
efficient score; a tilted score; for each site, a tilted Hessian built from reference-site data;
a local score of one site's data; a plug-in score, its empirical mean, and a surrogate score
built from reference-site data, initial estimates and uploaded site scores; an initial shared
vector; initial-estimate, upload and broadcast messages, each a list of reals, and a round
transcript, a list of lists of reals; and a predicate on algorithm traces. -/
structure SurrogateSystem (Y : Type*) (K n d p : ℕ) where
  pooledLikelihood : (Fin K → Fin n → Y) → Vec p → (Fin K → Vec (d - p)) → ℝ
  information : Fin K → Hessian d p
  efficient : Fin K → Y → Parameter d p → Score p
  pooled : (Fin K → Fin n → Y) → Vec p → (Fin K → Vec (d - p)) → Score p
  tilted : Y → Vec p → Score p
  tiltedHessian : (Fin n → Y) → Vec p → (Fin K → Vec (d - p)) → Fin K → Hessian d p
  localScore : (Fin n → Y) → Parameter d p → Score p
  plugin : (Fin n → Y) → Vec p → (Fin K → Vec (d - p)) → Y → Vec p → Score p
  empirical : (Fin n → Y) → Vec p → (Fin K → Vec (d - p)) → Vec p → Score p
  surrogate : (Fin n → Y) → Vec p → (Fin K → Vec (d - p)) →
    (Fin K → Score p) → Vec p → Score p
  initial : Vec p
  estimates : Fin K → List ℝ
  upload : Bool → Fin K → Vec p → (Fin K → Vec (d - p)) → List ℝ
  broadcast : Fin K → Vec p → List ℝ
  transcript : Bool → Vec p → (Fin K → Vec (d - p)) → List (List ℝ)
  trace : ℕ → (ℕ → Vec p) → (ℕ → Fin K → Vec (d - p)) → (ℕ → Vec p) → Prop

section Helpers

open ContinuousLinearMap

variable {Y Ω E F : Type*} [MeasurableSpace Y] [MeasurableSpace Ω]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {μ : Measure Y} {P : Measure Ω} {K n d p : ℕ}

private theorem ae_observation {ν : Measure Y} {X : Ω → Y} (hX : HasLaw X ν P)
    {q : Y → Prop} (hq : ∀ᵐ y ∂ν, q y) : ∀ᵐ ω ∂P, q (X ω) :=
  ae_of_ae_map hX.aemeasurable (hX.map_eq.symm ▸ hq)

private theorem iteratedFDeriv_average {m k : ℕ} {g : Fin m → E → F} {b : E} (r : ℝ)
    (hg : ∀ j, ContDiffAt ℝ k (g j) b) :
    iteratedFDeriv ℝ k (fun a => r • ∑ j, g j a) b =
      r • ∑ j, iteratedFDeriv ℝ k (g j) b := by
  rw [iteratedFDeriv_const_smul_apply' (ContDiffAt.sum fun j _ => hg j)]
  rw [iteratedFDeriv_fun_sum_apply fun j _ => hg j]

omit [MeasurableSpace Y] in
private theorem hessian_average {f : Parameter d p → Y → ℝ} {θ : Parameter d p}
    {z : Fin n → Y} (hz : ∀ i, ContDiffAt ℝ 2 (fun a => Real.log (f a (z i))) θ) :
    hessian (localLogLikelihood f z) θ =
      (n : ℝ)⁻¹ • ∑ i, hessian (fun a => Real.log (f a (z i))) θ := by
  ext a b
  change iteratedFDeriv ℝ 2 (fun a => (n : ℝ)⁻¹ • ∑ i, Real.log (f a (z i))) θ
    ![coordinate d p a, coordinate d p b] = _
  rw [iteratedFDeriv_average _ hz]
  simp [Matrix.sum_apply, hessian]

private theorem information_average {f : Parameter d p → Y → ℝ} {θ : Parameter d p}
    {z : Ω → Fin n → Y} (hn : 0 < n)
    (hz : ∀ i, HasLaw (fun ω => z ω i) (lawOf μ f θ) P)
    (hlog : ∀ᵐ y ∂μ, ContDiffAt ℝ 2 (fun a => Real.log (f a y)) θ)
    (hH : ∀ a b, Integrable (fun y => hessian (fun a' => Real.log (f a' y)) θ a b)
      (lawOf μ f θ)) :
    (∫ y, -hessian (fun a => Real.log (f a y)) θ ∂lawOf μ f θ) =
      ∫ ω, -hessian (localLogLikelihood f (z ω)) θ ∂P := by
  let H := fun y => -hessian (fun a => Real.log (f a y)) θ
  let : ContinuousENorm (Hessian d p) :=
    inferInstanceAs (ContinuousENorm ((Fin p ⊕ Fin (d - p)) → (Fin p ⊕ Fin (d - p)) → ℝ))
  have hI : Integrable H (lawOf μ f θ) :=
    Integrable.of_eval fun a => Integrable.of_eval fun b => (hH a b).neg
  have hs : ∀ᵐ ω ∂P, ∀ i, ContDiffAt ℝ 2 (fun a => Real.log (f a (z ω i))) θ := by
    rw [ae_all_iff]
    exact fun i => ae_observation (hz i) (hlog.filter_mono
      (withDensity_absolutelyContinuous _ _).ae_le)
  have hEq : (fun ω => -hessian (localLogLikelihood f (z ω)) θ) =ᵐ[P]
      (fun ω => (n : ℝ)⁻¹ • ∑ i, H (z ω i)) := by
    filter_upwards [hs] with ω hω
    rw [hessian_average hω, ← smul_neg, ← Finset.sum_neg_distrib]
  have hi (i : Fin n) : Integrable (fun ω => H (z ω i)) P := (hz i).integrable_comp hI
  rw [integral_congr_ae hEq, integral_smul, integral_finsetSum _ (fun i _ => hi i)]
  have hl (i : Fin n) : (∫ ω, H (z ω i) ∂P) = ∫ y, H y ∂lawOf μ f θ :=
    (hz i).integral_comp hI.aestronglyMeasurable
  rw [show (∑ i, ∫ ω, H (z ω i) ∂P) = ∑ _i : Fin n, ∫ y, H y ∂lawOf μ f θ from
    Finset.sum_congr rfl fun i _ => hl i]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ (by exact_mod_cast hn.ne'), one_smul]

private noncomputable def efficientScore (A : Matrix (Fin p) (Fin (d - p)) ℝ)
    (ℓ : Parameter d p → ℝ) (θ : Parameter d p) : Score p :=
  betaScore ℓ θ - A.mulVec (gammaScore ℓ θ)

private noncomputable def scoreProjection (A : Matrix (Fin p) (Fin (d - p)) ℝ) :
    (Parameter d p →L[ℝ] ℝ) →L[ℝ] Score p :=
  pi (fun a => apply ℝ ℝ (coordinate d p (Sum.inl a))) -
    A.mulVecLin.toContinuousLinearMap.comp (pi fun a => apply ℝ ℝ (coordinate d p (Sum.inr a)))

private theorem efficientScore_eq_projection {A : Matrix (Fin p) (Fin (d - p)) ℝ}
    {ℓ : Parameter d p → ℝ} {θ : Parameter d p} (hℓ : DifferentiableAt ℝ ℓ θ) :
    efficientScore A ℓ θ = scoreProjection A (fderiv ℝ ℓ θ) := by
  have hb : betaScore ℓ θ = fun a => fderiv ℝ ℓ θ (coordinate d p (Sum.inl a)) := by
    funext a
    have h := (hℓ.hasFDerivAt.comp θ.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) θ.1 θ.2)).fderiv
    rw [betaScore, ← EuclideanSpace.inner_basisFun_real (i := a), inner_gradient_left,
      show fderiv ℝ (fun b => ℓ (b, θ.2)) θ.1 = _ from h, EuclideanSpace.basisFun_apply]
    rfl
  have hg : gammaScore ℓ θ = fun a => fderiv ℝ ℓ θ (coordinate d p (Sum.inr a)) := by
    funext a
    have h := (hℓ.hasFDerivAt.comp θ.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) θ.1 θ.2)).fderiv
    rw [gammaScore, ← EuclideanSpace.inner_basisFun_real (i := a), inner_gradient_left,
      show fderiv ℝ (fun g => ℓ (θ.1, g)) θ.2 = _ from h, EuclideanSpace.basisFun_apply]
    rfl
  rw [efficientScore, hb, hg]
  rfl

private noncomputable def nuisanceEntries :
    (Vec (d - p) →L[ℝ] Score p) →L[ℝ] (Fin p → Fin (d - p) → ℝ) :=
  pi fun a => pi fun b => (proj a).comp
    (apply ℝ (Score p) (EuclideanSpace.basisFun (Fin (d - p)) ℝ b))

private theorem nuisanceEntries_injective :
    Function.Injective (nuisanceEntries (d := d) (p := p)) := by
  intro L M h
  apply coe_injective
  apply (EuclideanSpace.basisFun (Fin (d - p)) ℝ).toBasis.ext
  intro b
  funext a
  exact congrFun (congrFun h a) b

private theorem nuisanceEntries_fderiv {ℓ : Parameter d p → ℝ}
    {β : Vec p} {γ : Vec (d - p)} (hℓ : ContDiffAt ℝ 2 ℓ (β, γ))
    (A : Matrix (Fin p) (Fin (d - p)) ℝ) :
    nuisanceEntries (fderiv ℝ (fun g => efficientScore A ℓ (β, g)) γ) =
      betaGamma (hessian ℓ (β, γ)) - A * gammaGamma (hessian ℓ (β, γ)) := by
  have hD : DifferentiableAt ℝ (fderiv ℝ ℓ) (β, γ) :=
    (hℓ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hnear : ∀ᶠ θ in nhds (β, γ), DifferentiableAt ℝ ℓ θ :=
    (hℓ.eventually (by norm_num)).mono
      fun _ h => h.differentiableAt (by norm_num)
  have hEq : (fun g => efficientScore A ℓ (β, g)) =ᶠ[nhds γ]
      (fun g => scoreProjection A (fderiv ℝ ℓ (β, g))) :=
    ((continuous_const.prodMk continuous_id).continuousAt.eventually hnear).mono
      fun _ h => efficientScore_eq_projection h
  rw [hEq.fderiv_eq]
  have hComp := ((scoreProjection A).hasFDerivAt.comp γ
    (hD.hasFDerivAt.comp γ (hasFDerivAt_prodMk_right β γ))).fderiv
  rw [show fderiv ℝ (fun g => scoreProjection A (fderiv ℝ ℓ (β, g))) γ = _ from hComp]
  have hsymm := hℓ.isSymmSndFDerivAt (by simp)
  let D := fderiv ℝ (fderiv ℝ ℓ) (β, γ)
  have hEntry (b : Fin (d - p)) (i : Fin p ⊕ Fin (d - p)) :
      D (0, EuclideanSpace.basisFun (Fin (d - p)) ℝ b) (coordinate d p i) =
        hessian ℓ (β, γ) i (Sum.inr b) := by
    rw [hessian, iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply]
    exact hsymm _ _
  funext a b
  let v : Parameter d p := (0, EuclideanSpace.basisFun (Fin (d - p)) ℝ b)
  change D v (coordinate d p (Sum.inl a)) -
    (∑ g, A a g * D v (coordinate d p (Sum.inr g))) =
    hessian ℓ (β, γ) (Sum.inl a) (Sum.inr b) -
      ∑ g, A a g * hessian ℓ (β, γ) (Sum.inr g) (Sum.inr b)
  dsimp only [v]
  simp_rw [hEntry]

private theorem integral_nuisanceScore {ν : Measure Y} {ℓ : Y → Parameter d p → ℝ}
    {β : Vec p} {γ : Vec (d - p)}
    (hs : ∀ᵐ y ∂ν, ContDiffAt ℝ 2 (ℓ y) (β, γ))
    (hH : ∀ a b, Integrable (fun y => hessian (ℓ y) (β, γ) a b) ν)
    (hI : (∫ y, -hessian (ℓ y) (β, γ) ∂ν).PosDef) :
    let I := ∫ y, -hessian (ℓ y) (β, γ) ∂ν
    let A := betaGamma I * (gammaGamma I)⁻¹
    (∫ y, fderiv ℝ (fun g => efficientScore A (ℓ y) (β, g)) γ ∂ν) = 0 := by
  intro I A
  let H := fun y => hessian (ℓ y) (β, γ)
  let D := fun y => fderiv ℝ (fun g => efficientScore A (ℓ y) (β, g)) γ
  have hEq : (fun y => nuisanceEntries (D y)) =ᵐ[ν]
      (fun y => betaGamma (H y) - A * gammaGamma (H y)) := by
    filter_upwards [hs] with y hy
    exact nuisanceEntries_fderiv hy A
  have hsum (a : Fin p) (b : Fin (d - p)) :
      Integrable (fun y => ∑ g, A a g * H y (Sum.inr g) (Sum.inr b)) ν :=
    integrable_finsetSum _ fun g _ => (hH _ _).const_mul _
  have hRow (a : Fin p) (b : Fin (d - p)) :
      Integrable (fun y => (betaGamma (H y) - A * gammaGamma (H y)) a b) ν :=
    (hH (Sum.inl a) (Sum.inr b)).sub (hsum a b)
  have hInt : Integrable (nuisanceEntries ∘ D) ν :=
    (integrable_congr hEq).2 (Integrable.of_eval fun a => Integrable.of_eval (hRow a))
  obtain ⟨C, _, hC⟩ := (nuisanceEntries (d := d) (p := p)).toLinearMap
    |>.injective_iff_antilipschitz.1 nuisanceEntries_injective
  have hD : Integrable D ν :=
    (nuisanceEntries.lipschitzWith.integrable_comp_iff_of_antilipschitz
      (K' := C) hC nuisanceEntries.map_zero).1 hInt
  have hcancel : A * gammaGamma I = betaGamma I := by
    apply Matrix.nonsing_inv_mul_cancel_right
    exact (Matrix.isUnit_iff_isUnit_det _).1 (hI.submatrix Sum.inr_injective).isUnit
  change (∫ y, D y ∂ν) = 0
  apply nuisanceEntries_injective
  rw [map_zero, ← (nuisanceEntries (d := d) (p := p)).integral_comp_comm hD,
    integral_congr_ae hEq]
  funext a b
  rw [eval_integral (fun a => Integrable.of_eval (hRow a)), eval_integral (hRow a)]
  change (∫ y, H y (Sum.inl a) (Sum.inr b) - ∑ g, A a g * H y (Sum.inr g) (Sum.inr b) ∂ν) = 0
  rw [integral_sub (hH _ _) (hsum a b), integral_finsetSum _ (fun g _ => (hH _ _).const_mul _)]
  simp_rw [integral_const_mul]
  have hentry (i j) : I i j = -(∫ y, H y i j ∂ν) := by
    rw [show I = ∫ y, -H y ∂ν from rfl, integral_neg]
    change -((∫ y, (fun a b => H y a b) ∂ν) i j) = _
    rw [eval_integral (fun a => Integrable.of_eval fun b => hH a b), eval_integral (hH i)]
  have hc := congrArg (fun M : Matrix (Fin p) (Fin (d - p)) ℝ => M a b) hcancel
  change (∑ g, A a g * I (Sum.inr g) (Sum.inr b)) = I (Sum.inl a) (Sum.inr b) at hc
  have hneg (i j) : -(I i j) = ∫ y, H y i j ∂ν :=
    (congrArg Neg.neg (hentry i j)).trans (neg_neg _)
  rw [← hneg (Sum.inl a) (Sum.inr b), ← hc, ← Finset.sum_neg_distrib]
  apply sub_eq_zero.mpr
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← mul_neg, hneg (Sum.inr g) (Sum.inr b)]

private theorem reweight {Θ : Type*} {f : Θ → Y → ℝ} {θ₀ θ : Θ}
    {g : Y → F} (hm₀ : Measurable (f θ₀)) (hm : Measurable (f θ))
    (hp₀ : ∀ y, 0 ≤ f θ₀ y) (hp : ∀ y, 0 ≤ f θ y)
    (hs : ∀ᵐ y ∂μ, f θ₀ y = 0 → f θ y = 0) (hg : Integrable g (lawOf μ f θ)) :
    Integrable (fun y => (f θ y / f θ₀ y) • g y) (lawOf μ f θ₀) ∧
      (∫ y, (f θ y / f θ₀ y) • g y ∂lawOf μ f θ₀) = ∫ y, g y ∂lawOf μ f θ := by
  have hEq : (fun y => f θ₀ y • (f θ y / f θ₀ y) • g y) =ᵐ[μ] (fun y => f θ y • g y) := by
    filter_upwards [hs] with y hy
    by_cases h : f θ₀ y = 0
    · simp [h, hy h]
    · rw [smul_smul, ← mul_div_assoc, mul_div_cancel_left₀ _ h]
  constructor
  · rw [lawOf, integrable_withDensity_iff_integrable_smul' hm₀.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    rw [lawOf, integrable_withDensity_iff_integrable_smul' hm.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hg
    simpa only [ENNReal.toReal_ofReal (hp₀ _), ENNReal.toReal_ofReal (hp _)]
      using (integrable_congr hEq).2 (by simpa only [ENNReal.toReal_ofReal (hp _)] using hg)
  · rw [lawOf, integral_withDensity_eq_integral_toReal_smul hm₀.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      lawOf, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simpa only [ENNReal.toReal_ofReal (hp₀ _), ENNReal.toReal_ofReal (hp _)]
      using integral_congr_ae hEq

private theorem integral_tilted_average {f : Parameter d p → Y → ℝ}
    {βtrue β : Vec p} {Γtrue : Fin K → Vec (d - p)} {ref : Fin K}
    {z : Ω → Fin K → Fin n → Y} {S : Fin K → Y → Vec p → Score p} {k : ℕ}
    (hn : 0 < n) (hm : ∀ j, Measurable (f (βtrue, Γtrue j)))
    (hp : ∀ j y, 0 ≤ f (βtrue, Γtrue j) y)
    (hs : ∀ j, ∀ᵐ y ∂μ, f (βtrue, Γtrue ref) y = 0 → f (βtrue, Γtrue j) y = 0)
    (hz : ∀ j i, HasLaw (fun ω => z ω j i) (lawOf μ f (βtrue, Γtrue j)) P)
    (hsmooth : ∀ j, ∀ᵐ y ∂μ, ContDiffAt ℝ k (S j y) β)
    (hI : ∀ j, Integrable (fun y => iteratedFDeriv ℝ k (S j y) β)
      (lawOf μ f (βtrue, Γtrue j))) :
    let tilted := fun y b => (K : ℝ)⁻¹ • ∑ j,
      (f (βtrue, Γtrue j) y / f (βtrue, Γtrue ref) y) • S j y b
    let pooled := fun ω b => ((K * n : ℕ) : ℝ)⁻¹ • ∑ j, ∑ i, S j (z ω j i) b
    let ν₀ := lawOf μ f (βtrue, Γtrue ref)
    ((∫ y, iteratedFDeriv ℝ k (tilted y) β ∂ν₀) =
      ∫ ω, iteratedFDeriv ℝ k (pooled ω) β ∂P) ∧
    (∀ i : Fin n, (∫ ω, iteratedFDeriv ℝ k (tilted (z ω ref i)) β ∂P) =
      ∫ ω, iteratedFDeriv ℝ k (pooled ω) β ∂P) := by
  intro tilted pooled ν₀
  let D := fun j y => iteratedFDeriv ℝ k (S j y) β
  let ratio := fun j y => f (βtrue, Γtrue j) y / f (βtrue, Γtrue ref) y
  let T := fun j y => ratio j y • D j y
  have hr j : Integrable (T j) ν₀ ∧
      (∫ y, T j y ∂ν₀) = ∫ y, D j y ∂lawOf μ f (βtrue, Γtrue j) :=
    reweight (hm ref) (hm j) (hp ref) (hp j) (hs j) (hI j)
  have hst : ∀ᵐ y ∂ν₀, ∀ j, ContDiffAt ℝ k (S j y) β :=
    (ae_all_iff.2 hsmooth).filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  have heq : (fun y => iteratedFDeriv ℝ k (tilted y) β) =ᵐ[ν₀]
      (fun y => (K : ℝ)⁻¹ • ∑ j, T j y) := by
    filter_upwards [hst] with y hy
    change iteratedFDeriv ℝ k (fun b => (K : ℝ)⁻¹ • ∑ j, ratio j y • S j y b) β = _
    rw [iteratedFDeriv_average _ (fun j => (hy j).const_smul _)]
    simp_rw [iteratedFDeriv_const_smul_apply' (hy _)]
    rfl
  have hsp : ∀ᵐ ω ∂P, ∀ j i, ContDiffAt ℝ k (S j (z ω j i)) β := by
    simp only [ae_all_iff]
    exact fun j i => ae_observation (hz j i) ((hsmooth j).filter_mono
      (withDensity_absolutelyContinuous _ _).ae_le)
  have hpEq : (fun ω => iteratedFDeriv ℝ k (pooled ω) β) =ᵐ[P]
      (fun ω => ((K * n : ℕ) : ℝ)⁻¹ • ∑ j, ∑ i, D j (z ω j i)) := by
    filter_upwards [hsp] with ω hω
    change iteratedFDeriv ℝ k (fun b => ((K * n : ℕ) : ℝ)⁻¹ • ∑ j, ∑ i, S j (z ω j i) b) β = _
    rw [iteratedFDeriv_average _ (fun j => ContDiffAt.sum fun i _ => hω j i)]
    simp_rw [iteratedFDeriv_fun_sum_apply fun i _ => hω _ i]
    rfl
  let means := fun j => ∫ y, D j y ∂lawOf μ f (βtrue, Γtrue j)
  have hTiltedMean : (∫ y, iteratedFDeriv ℝ k (tilted y) β ∂ν₀) =
      (K : ℝ)⁻¹ • ∑ j, means j := by
    rw [integral_congr_ae heq, integral_smul, integral_finsetSum _ (fun j _ => (hr j).1)]
    exact congrArg ((K : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun j _ => (hr j).2)
  have hi (j : Fin K) (i : Fin n) : Integrable (fun ω => D j (z ω j i)) P :=
    (hz j i).integrable_comp (hI j)
  have hsite (j : Fin K) : (∫ ω, ∑ i, D j (z ω j i) ∂P) = (n : ℝ) • means j := by
    rw [integral_finsetSum _ (fun i _ => hi j i)]
    have hEach (i : Fin n) : (∫ ω, D j (z ω j i) ∂P) = means j :=
      (hz j i).integral_comp (hI j).aestronglyMeasurable
    rw [show (∑ i, ∫ ω, D j (z ω j i) ∂P) = ∑ _i : Fin n, means j from
      Finset.sum_congr rfl fun i _ => hEach i]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  have hPooledMean : (∫ ω, iteratedFDeriv ℝ k (pooled ω) β ∂P) =
      (K : ℝ)⁻¹ • ∑ j, means j := by
    rw [integral_congr_ae hpEq, integral_smul,
      integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun i _ => hi j i)]
    rw [show (∑ j, ∫ ω, ∑ i, D j (z ω j i) ∂P) = ∑ j, (n : ℝ) • means j from
      Finset.sum_congr rfl fun j _ => hsite j]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [← Finset.smul_sum, smul_smul, Nat.cast_mul, mul_inv, mul_assoc,
      inv_mul_cancel₀ hn', mul_one]
  have hsum : Integrable (fun y => ∑ j, T j y) ν₀ :=
    integrable_finsetSum _ fun j _ => (hr j).1
  have ht : Integrable (fun y => iteratedFDeriv ℝ k (tilted y) β) ν₀ :=
    (integrable_congr heq).2 (hsum.smul ((K : ℝ)⁻¹))
  have hReference (i : Fin n) :
      (∫ ω, iteratedFDeriv ℝ k (tilted (z ω ref i)) β ∂P) =
        ∫ y, iteratedFDeriv ℝ k (tilted y) β ∂ν₀ :=
    (hz ref i).integral_comp ht.aestronglyMeasurable
  exact ⟨hTiltedMean.trans hPooledMean.symm, fun i =>
    (hReference i).trans (hTiltedMean.trans hPooledMean.symm)⟩

private theorem scalarCount_append (xs ys : List (List ℝ)) :
    scalarCount (xs ++ ys) = scalarCount xs + scalarCount ys := by
  simp [scalarCount]

private theorem scalarCount_ofFn_le (messages : Fin K → List ℝ)
    (hd : ∀ j, (messages j).length ≤ d) :
    scalarCount (List.ofFn messages) ≤ K * d := by
  induction K with
  | zero => simp [scalarCount]
  | succ K ih =>
    rw [List.ofFn_succ]
    simp only [scalarCount, List.map_cons, List.sum_cons] at ih ⊢
    rw [Nat.succ_mul, Nat.add_comm (K * d)]
    exact Nat.add_le_add (hd 0) (ih (fun j => messages j.succ) fun j => hd j.succ)

end Helpers

-- The frozen statement retains all hypothesis names, including names inside the derivative clause.
set_option linter.unusedVariables false in
/-- **Density-ratio-tilted surrogate efficient score**, equations (2.1), (2.2), and Algorithm 1
of Duan, Ning and Chen. The construction supplies the efficient scores, their pooled score,
the fixed-true-parameter tilt, the empirical plug-in surrogate, and the message protocol.
The nuisance derivative has zero expectation at the true parameter. For every finite order
`k`, including zero, the site-1 tilt and the pooled score have the same expected derivative
whenever the order-`k` scores are smooth and integrable as specified below.

Local MLE initialization and each nuisance refit maximize the real-valued log-likelihood
only over parameters in the parameter domain with strictly positive density at every local
observation, and the selected estimates must belong to these restricted domains. This
observed-support restriction excludes impossible observations from maximization, since
`Real.log 0 = 0`.

Densities are measurable probability densities on their parameter domain. The support
condition makes every true site law dominated by the reference site's law, so zero
denominators do not discard positive mass. The twice differentiable log-likelihood,
integrable Hessian, and positive definite information express the regularity needed for
nuisance orthogonality. The derivative clause requires only its stated finite-order
regularity, and does not assume analyticity or assert that arbitrary models are infinitely
smooth. Algorithm traces describe solutions on rounds with positive observed reference
densities and nonsingular nuisance Hessian blocks; no unconditional existence or uniqueness
of likelihood maximizers or score roots is asserted. Initial local estimates precede the first
shared-vector broadcast and score uploads; later broadcasts precede nuisance-and-score uploads.
The transcript also includes the broadcast shared vector. Its actual list lengths are bounded
by `3 * K * d`, independently of `n`, giving the claimed `O(Kd)` scalars per round.

Source: R. Duan, Y. Ning and Y. Chen, "Heterogeneity-aware and communication-efficient
distributed statistical inference", Biometrika (2022),
https://doi.org/10.1093/biomet/asab007. -/
public theorem densityRatioSurrogate_exists
    {Y Ω : Type*} [MeasurableSpace Y] [MeasurableSpace Ω]
    (K n d p : ℕ) (hK : 0 < K) (hn : 0 < n) (hpd : p ≤ d)
    (μ : Measure Y) (P : Measure Ω) [IsProbabilityMeasure P]
    (Θ : Set (Parameter d p)) (f : Parameter d p → Y → ℝ)
    (βtrue : Vec p) (Γtrue : Fin K → Vec (d - p))
    (observations : Ω → Fin K → Fin n → Y)
    (x : Fin K → Fin n → Y)
    (βlocal : Fin K → Vec p) (Γlocal : Fin K → Vec (d - p))
    (htrue : ∀ j, (βtrue, Γtrue j) ∈ Θ)
    (hpdf : ∀ θ ∈ Θ, Measurable (f θ) ∧ (∀ y, 0 ≤ f θ y) ∧ ∫ y, f θ y ∂μ = 1)
    (hsupport : ∀ j, ∀ᵐ y ∂μ,
      f (βtrue, Γtrue ⟨0, hK⟩) y = 0 → f (βtrue, Γtrue j) y = 0)
    (hdata : ∀ j i, HasLaw (fun ω => observations ω j i)
      (lawOf μ f (βtrue, Γtrue j)) P)
    (hindependent : iIndepFun
      (fun ji : Fin K × Fin n => fun ω => observations ω ji.1 ji.2) P)
    (hlog : ∀ j, ∀ᵐ y ∂μ, ContDiffAt ℝ 2
      (fun θ => Real.log (f θ y)) (βtrue, Γtrue j))
    (hHessian : ∀ j a b, Integrable
      (fun y => hessian (fun θ => Real.log (f θ y)) (βtrue, Γtrue j) a b)
      (lawOf μ f (βtrue, Γtrue j)))
    (hInformation : ∀ j, Matrix.PosDef
      (∫ y, -hessian (fun θ => Real.log (f θ y)) (βtrue, Γtrue j)
        ∂lawOf μ f (βtrue, Γtrue j)))
    (hMLE : ∀ j,
      (βlocal j, Γlocal j) ∈ {θ ∈ Θ | ∀ i, 0 < f θ (x j i)} ∧
      IsMaxOn (localLogLikelihood f (x j))
        {θ ∈ Θ | ∀ i, 0 < f θ (x j i)} (βlocal j, Γlocal j)) :
    ∃ c : SurrogateSystem Y K n d p,
      (∀ z β Γ, c.pooledLikelihood z β Γ =
        (K : ℝ)⁻¹ * ∑ j, localLogLikelihood f (z j) (β, Γ j)) ∧
      (∀ j, c.information j =
        ∫ y, -hessian (fun θ => Real.log (f θ y)) (βtrue, Γtrue j)
          ∂lawOf μ f (βtrue, Γtrue j)) ∧
      (∀ j, c.information j =
        ∫ ω, -hessian (localLogLikelihood f (observations ω j)) (βtrue, Γtrue j) ∂P) ∧
      (∀ j y θ, c.efficient j y θ =
        betaScore (fun θ' => Real.log (f θ' y)) θ -
          (betaGamma (c.information j) * (gammaGamma (c.information j))⁻¹).mulVec
            (gammaScore (fun θ' => Real.log (f θ' y)) θ)) ∧
      (∀ j, (∫ y, fderiv ℝ (fun γ => c.efficient j y (βtrue, γ)) (Γtrue j)
        ∂lawOf μ f (βtrue, Γtrue j)) = 0) ∧
      (∀ z β Γ, c.pooled z β Γ =
        ((K * n : ℕ) : ℝ)⁻¹ • ∑ j, ∑ i, c.efficient j (z j i) (β, Γ j)) ∧
      (∀ y β, c.tilted y β =
        (K : ℝ)⁻¹ • ∑ j,
          (f (βtrue, Γtrue j) y / f (βtrue, Γtrue ⟨0, hK⟩) y) •
            c.efficient j y (β, Γtrue j)) ∧
      (∀ (k : ℕ) (β : Vec p)
        (hsmooth : ∀ j, ∀ᵐ y ∂μ,
          ContDiffAt ℝ k (fun b => c.efficient j y (b, Γtrue j)) β)
        (hderivativeMeasurable : ∀ j, AEStronglyMeasurable
          (fun y => iteratedFDeriv ℝ k (fun b => c.efficient j y (b, Γtrue j)) β) μ)
        (hderivativeIntegrable : ∀ j, Integrable
          (fun y => iteratedFDeriv ℝ k (fun b => c.efficient j y (b, Γtrue j)) β)
          (lawOf μ f (βtrue, Γtrue j))),
        ((∫ y, iteratedFDeriv ℝ k (c.tilted y) β
          ∂lawOf μ f (βtrue, Γtrue ⟨0, hK⟩)) =
          ∫ ω, iteratedFDeriv ℝ k (fun b => c.pooled (observations ω) b Γtrue) β ∂P) ∧
        (∀ i : Fin n,
          (∫ ω, iteratedFDeriv ℝ k (c.tilted (observations ω ⟨0, hK⟩ i)) β ∂P) =
            ∫ ω, iteratedFDeriv ℝ k (fun b => c.pooled (observations ω) b Γtrue) β ∂P)) ∧
      (∀ z β Γ j, c.tiltedHessian z β Γ j =
        -(n : ℝ)⁻¹ • ∑ i,
          (f (β, Γ j) (z i) / f (β, Γ ⟨0, hK⟩) (z i)) •
            hessian (fun θ => Real.log (f θ (z i))) (β, Γ j)) ∧
      (∀ z θ, c.localScore z θ =
        betaScore (localLogLikelihood f z) θ -
          (betaGamma (-hessian (localLogLikelihood f z) θ) *
            (gammaGamma (-hessian (localLogLikelihood f z) θ))⁻¹).mulVec
              (gammaScore (localLogLikelihood f z) θ)) ∧
      (∀ z βbar Γ y β, c.plugin z βbar Γ y β =
        (K : ℝ)⁻¹ • ∑ j, (f (βbar, Γ j) y / f (βbar, Γ ⟨0, hK⟩) y) •
          (betaScore (fun θ => Real.log (f θ y)) (β, Γ j) -
            (betaGamma (c.tiltedHessian z βbar Γ j) *
              (gammaGamma (c.tiltedHessian z βbar Γ j))⁻¹).mulVec
                (gammaScore (fun θ => Real.log (f θ y)) (β, Γ j)))) ∧
      (∀ z βbar Γ β, c.empirical z βbar Γ β =
        (n : ℝ)⁻¹ • ∑ i, c.plugin z βbar Γ (z i) β) ∧
      (∀ z βbar Γ scores β, c.surrogate z βbar Γ scores β =
        c.empirical z βbar Γ β + (K : ℝ)⁻¹ • ∑ j, scores j -
          c.empirical z βbar Γ βbar) ∧
      c.initial = (K : ℝ)⁻¹ • ∑ j, βlocal j ∧
      (∀ j, c.estimates j = if j = ⟨0, hK⟩ then [] else
        List.ofFn (βlocal j).ofLp ++ List.ofFn (Γlocal j).ofLp) ∧
      (∀ first j βbar Γ, c.upload first j βbar Γ =
        if j = ⟨0, hK⟩ then [] else
          (if first then [] else List.ofFn (Γ j).ofLp) ++
            List.ofFn (c.localScore (x j) (βbar, Γ j))) ∧
      (∀ j βbar, c.broadcast j βbar =
        if j = ⟨0, hK⟩ then [] else List.ofFn βbar.ofLp) ∧
      (∀ first βbar Γ, c.transcript first βbar Γ =
        (if first then List.ofFn c.estimates else []) ++
          List.ofFn (fun j => c.broadcast j βbar) ++
            List.ofFn (fun j => c.upload first j βbar Γ)) ∧
      (∀ first βbar Γ, scalarCount (c.transcript first βbar Γ) ≤ 3 * K * d) ∧
      (∀ T centers nuisances solutions, c.trace T centers nuisances solutions ↔
        centers 0 = c.initial ∧ nuisances 0 = Γlocal ∧
        (∀ t, t < T →
          (∀ i, 0 < f (centers t, nuisances t ⟨0, hK⟩) (x ⟨0, hK⟩ i)) ∧
          (∀ j, (gammaGamma
            (-hessian (localLogLikelihood f (x j)) (centers t, nuisances t j))).det ≠ 0 ∧
            (gammaGamma (c.tiltedHessian (x ⟨0, hK⟩) (centers t) (nuisances t) j)).det ≠ 0) ∧
          c.surrogate (x ⟨0, hK⟩) (centers t) (nuisances t)
            (fun j => c.localScore (x j) (centers t, nuisances t j)) (solutions t) = 0) ∧
        (∀ t, t + 1 < T →
          centers (t + 1) = solutions t ∧
          (∀ j, nuisances (t + 1) j ∈
            {γ | (centers (t + 1), γ) ∈ Θ ∧
              ∀ i, 0 < f (centers (t + 1), γ) (x j i)} ∧
            IsMaxOn (fun γ => localLogLikelihood f (x j) (centers (t + 1), γ))
              {γ | (centers (t + 1), γ) ∈ Θ ∧
                ∀ i, 0 < f (centers (t + 1), γ) (x j i)} (nuisances (t + 1) j))))
    := by
  classical
  let ref : Fin K := ⟨0, hK⟩
  let ℓ := fun y θ => Real.log (f θ y)
  let info := fun j => ∫ y, -hessian (ℓ y) (βtrue, Γtrue j) ∂lawOf μ f (βtrue, Γtrue j)
  let efficient := fun j y θ =>
    efficientScore (betaGamma (info j) * (gammaGamma (info j))⁻¹) (ℓ y) θ
  let tiltedHessian := fun (z : Fin n → Y) (β : Vec p) (Γ : Fin K → Vec (d - p)) j =>
    -(n : ℝ)⁻¹ • ∑ i, (f (β, Γ j) (z i) / f (β, Γ ref) (z i)) •
      hessian (ℓ (z i)) (β, Γ j)
  let localScore := fun (z : Fin n → Y) θ =>
    let H := -hessian (localLogLikelihood f z) θ
    efficientScore (betaGamma H * (gammaGamma H)⁻¹) (localLogLikelihood f z) θ
  let plugin := fun z βbar (Γ : Fin K → Vec (d - p)) y β =>
    (K : ℝ)⁻¹ • ∑ j, (f (βbar, Γ j) y / f (βbar, Γ ref) y) •
      efficientScore (betaGamma (tiltedHessian z βbar Γ j) *
        (gammaGamma (tiltedHessian z βbar Γ j))⁻¹) (ℓ y) (β, Γ j)
  let empirical := fun (z : Fin n → Y) βbar Γ β =>
    (n : ℝ)⁻¹ • ∑ i, plugin z βbar Γ (z i) β
  let surrogate := fun z βbar Γ (scores : Fin K → Score p) β =>
    empirical z βbar Γ β + (K : ℝ)⁻¹ • ∑ j, scores j - empirical z βbar Γ βbar
  let initial := (K : ℝ)⁻¹ • ∑ j, βlocal j
  let estimates := fun j => if j = ref then [] else
    List.ofFn (βlocal j).ofLp ++ List.ofFn (Γlocal j).ofLp
  let upload := fun (first : Bool) (j : Fin K) βbar (Γ : Fin K → Vec (d - p)) =>
    if j = ref then [] else (if first then [] else List.ofFn (Γ j).ofLp) ++
      List.ofFn (localScore (x j) (βbar, Γ j))
  let broadcast := fun (j : Fin K) (βbar : Vec p) =>
    if j = ref then [] else List.ofFn βbar.ofLp
  let transcript := fun (first : Bool) βbar Γ =>
    (if first then List.ofFn estimates else []) ++
      List.ofFn (fun j => broadcast j βbar) ++ List.ofFn (fun j => upload first j βbar Γ)
  let c : SurrogateSystem Y K n d p :=
    { pooledLikelihood := fun z β Γ =>
        (K : ℝ)⁻¹ * ∑ j, localLogLikelihood f (z j) (β, Γ j)
      information := info
      efficient := efficient
      pooled := fun z β Γ =>
        ((K * n : ℕ) : ℝ)⁻¹ • ∑ j, ∑ i, efficient j (z j i) (β, Γ j)
      tilted := fun y β =>
        (K : ℝ)⁻¹ • ∑ j, (f (βtrue, Γtrue j) y / f (βtrue, Γtrue ref) y) •
          efficient j y (β, Γtrue j)
      tiltedHessian := tiltedHessian
      localScore := localScore
      plugin := plugin
      empirical := empirical
      surrogate := surrogate
      initial := initial
      estimates := estimates
      upload := upload
      broadcast := broadcast
      transcript := transcript
      trace := fun T centers nuisances solutions =>
        centers 0 = initial ∧ nuisances 0 = Γlocal ∧
        (∀ t, t < T →
          (∀ i, 0 < f (centers t, nuisances t ref) (x ref i)) ∧
          (∀ j, (gammaGamma
            (-hessian (localLogLikelihood f (x j)) (centers t, nuisances t j))).det ≠ 0 ∧
            (gammaGamma (tiltedHessian (x ref) (centers t) (nuisances t) j)).det ≠ 0) ∧
          surrogate (x ref) (centers t) (nuisances t)
            (fun j => localScore (x j) (centers t, nuisances t j)) (solutions t) = 0) ∧
        (∀ t, t + 1 < T →
          centers (t + 1) = solutions t ∧
          (∀ j, nuisances (t + 1) j ∈
            {γ | (centers (t + 1), γ) ∈ Θ ∧
              ∀ i, 0 < f (centers (t + 1), γ) (x j i)} ∧
            IsMaxOn (fun γ => localLogLikelihood f (x j) (centers (t + 1), γ))
              {γ | (centers (t + 1), γ) ∈ Θ ∧
                ∀ i, 0 < f (centers (t + 1), γ) (x j i)} (nuisances (t + 1) j))) }
  refine ⟨c, fun _ _ _ => rfl, fun _ => rfl, ?_, fun _ _ _ => rfl, ?_,
    fun _ _ _ => rfl, fun _ _ => rfl, ?_, fun _ _ _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, rfl, fun _ => rfl,
    fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, ?_, fun _ _ _ _ => Iff.rfl⟩
  · exact fun j => information_average hn (hdata j) (hlog j) (hHessian j)
  · intro j
    exact integral_nuisanceScore ((hlog j).filter_mono
      (withDensity_absolutelyContinuous _ _).ae_le) (hHessian j) (hInformation j)
  · intro k β hsmooth _ hInt
    exact integral_tilted_average hn (fun j => (hpdf _ (htrue j)).1)
      (fun j => (hpdf _ (htrue j)).2.1) hsupport hdata hsmooth hInt
  · intro first βbar Γ
    change scalarCount (transcript first βbar Γ) ≤ _
    have hdim : p + (d - p) = d := Nat.add_sub_of_le hpd
    have he : scalarCount (if first then List.ofFn estimates else []) ≤ K * d := by
      cases first
      · simp [scalarCount]
      · apply scalarCount_ofFn_le
        intro j
        by_cases hj : j = ref <;> simp [estimates, hj, hdim]
    have hb : scalarCount (List.ofFn (fun j => broadcast j βbar)) ≤ K * d := by
      apply scalarCount_ofFn_le
      intro j
      by_cases hj : j = ref <;> simp [broadcast, hj, hpd]
    have hu : scalarCount (List.ofFn (fun j => upload first j βbar Γ)) ≤ K * d := by
      apply scalarCount_ofFn_le
      intro j
      by_cases hj : j = ref
      · simp [upload, hj]
      · cases first <;> simp [upload, hj, hpd, Nat.add_comm (d - p), hdim]
    dsimp only [transcript]
    rw [scalarCount_append, scalarCount_append]
    calc _ ≤ K * d + K * d + K * d := Nat.add_le_add (Nat.add_le_add he hb) hu
      _ = 3 * K * d := by ring

end WantedExt.Biology.DensityRatioSurrogateWanted
