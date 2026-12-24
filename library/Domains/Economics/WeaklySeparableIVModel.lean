/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Moments.Covariance

/-!
# Weakly separable selection and marginal treatment responses

A normalized binary treatment model, weighted targets and IV-like estimands. The propensity
score agrees almost surely with the selection threshold. The examples cover the average
and marginal treatment effects and the slope for a scalar instrument.

## References

* [M. Mogstad, A. Santos and A. Torgovitsky, *Using instrumental variables for inference about
  policy relevant treatment parameters* (§§2.1–2.3, (1)–(10), Assumptions I and
  Tables I–II)][mogstad2018iv] (not read; unverified).
-/

open MeasureTheory ProbabilityTheory Set

namespace Domains.Economics

/-- **Binary treatment model with weakly separable selection.** On a probability space let
$Z=(X,Z_0)$ consist of two real vectors of dimensions $n_x,n_z$ (possibly zero). The treatment
$D$ is binary, with `true` denoting treatment. The outcome $Y$, potential outcomes $Y_d$ and
latent rank $U$ are real. All these variables are measurable. For a measurable threshold
$\nu$ in $[0,1]$, almost surely $D=1$ exactly when $U\le\nu(Z)$, and $Y=Y_D$.

* (I.1) The conditional law of $U$ given $Z$ agrees with that given $X$.
* (I.2) Each $Y_d$ is square integrable and its conditional means given $(U,Z)$ and
  $(U,X)$ agree.
* (I.3) The conditional law of $U$ given $X$ is atomless.

The normalization specifies the uniform law on $[0,1]$ given $Z$. The model includes chosen
measurable versions $m_d(u,x)$ of the conditional means of $Y_d$ given $(U,X)$. Their difference
$m_1-m_0$ is the marginal treatment effect. All conditional identities hold almost surely;
values of the versions on null sets are not identified by these identities.

Source: [M. Mogstad, A. Santos and A. Torgovitsky, *Using instrumental variables for inference
about policy relevant treatment parameters* (§2.1, (1)–(5), Assumptions I)][mogstad2018iv]
(not read; unverified). -/
public structure WeaklySeparableIVModel {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (nx nz : ℕ) where
  /-- Controls and instruments. -/
  Z : Ω → (Fin nx → ℝ) × (Fin nz → ℝ)
  /-- Treatment status. -/
  D : Ω → Bool
  /-- Observed outcome. -/
  Y : Ω → ℝ
  /-- Potential outcomes by treatment status. -/
  Yp : Bool → Ω → ℝ
  /-- Latent selection rank. -/
  U : Ω → ℝ
  /-- Normalized threshold. -/
  ν : (Fin nx → ℝ) × (Fin nz → ℝ) → ℝ
  /-- The two marginal treatment response functions. -/
  m : Bool → ℝ × (Fin nx → ℝ) → ℝ
  measurable_Z : Measurable Z
  measurable_D : Measurable D
  measurable_Y : Measurable Y
  measurable_Yp : ∀ d, Measurable (Yp d)
  measurable_U : Measurable U
  measurable_ν : Measurable ν
  measurable_m : ∀ d, Measurable (m d)
  threshold : ∀ z, ν z ∈ Icc 0 1
  selection : ∀ᵐ ω ∂P, D ω = true ↔ U ω ≤ ν (Z ω)
  observed : ∀ᵐ ω ∂P, Y ω = Yp (D ω) ω
  independent : ∀ᵐ ω ∂P, condDistrib U Z P (Z ω) = condDistrib U (Prod.fst ∘ Z) P (Z ω).1
  square : ∀ d, MemLp (Yp d) 2 P
  mean : ∀ d, P[Yp d | MeasurableSpace.comap (fun ω ↦ (U ω, Z ω)) inferInstance] =ᵐ[P]
    P[Yp d | MeasurableSpace.comap (fun ω ↦ (U ω, (Z ω).1)) inferInstance]
  continuous : ∀ᵐ ω ∂P, NullSingletonClass (condDistrib U (Prod.fst ∘ Z) P (Z ω).1)
  uniform : ∀ᵐ ω ∂P, condDistrib U Z P (Z ω) = volume.restrict (Icc (0 : ℝ) 1)
  mtr : ∀ d, (fun ω ↦ m d (U ω, (Z ω).1)) =ᵐ[P]
    P[Yp d | MeasurableSpace.comap (fun ω ↦ (U ω, (Z ω).1)) inferInstance]

namespace WeaklySeparableIVModel

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {nx nz : ℕ} (M : WeaklySeparableIVModel P nx nz)

/-- **Weighted marginal treatment response target.** In the normalized model, take a measure
$\mu$ restricted to $[0,1]$ and two given real weights $w_d(u,z)$ on ranks and covariates.
The target is the sum over treatment states of the expectations of the integrals of
$m_d(u,X)w_d(u,Z)$ against $\mu$. The identified weights are supplied as inputs.
This formula uses the chosen versions of the responses, including at atoms of $\mu$. It
represents a finite target when the inner integrals exist almost surely and are integrable
as functions of the observations. Each nonintegrable Bochner integral defaults to zero.

Source: [M. Mogstad, A. Santos and A. Torgovitsky, *Using instrumental variables for inference
about policy relevant treatment parameters* (§2.2, (6))][mogstad2018iv] (not read; unverified). -/
public noncomputable abbrev mtrTarget (μ : Measure ℝ)
    (w : Bool → ℝ → (Fin nx → ℝ) × (Fin nz → ℝ) → ℝ) : ℝ :=
  (∫ ω, ∫ u in Icc 0 1, M.m false (u, (M.Z ω).1) * w false u (M.Z ω) ∂μ ∂P) +
    ∫ ω, ∫ u in Icc 0 1, M.m true (u, (M.Z ω).1) * w true u (M.Z ω) ∂μ ∂P

/-- **IV-like specifications.** For a binary treatment $D$ and covariate vector $Z$ in the
normalized model, a specification is a given measurable real function $s$ on treatment states
and covariates such that $s(D,Z)$ is square integrable.

Source: [M. Mogstad, A. Santos and A. Torgovitsky, *Using instrumental variables for inference
about policy relevant treatment parameters* (§2.3, (7)–(10))][mogstad2018iv]
(not read; unverified). -/
public abbrev IVLikeSpec :=
  {s : Bool × (Fin nx → ℝ) × (Fin nz → ℝ) → ℝ //
    Measurable s ∧ MemLp (fun ω ↦ s (M.D ω, M.Z ω)) 2 P}

/-- **IV-like estimand.** For a measurable score $s$ with $s(D,Z)$ square integrable in the
normalized binary treatment model, the estimand is $E[s(D,Z)Y]$ for observed outcome $Y$.

Source: [M. Mogstad, A. Santos and A. Torgovitsky, *Using instrumental variables for inference
about policy relevant treatment parameters* (§2.3, (7)–(10))][mogstad2018iv]
(not read; unverified). -/
public noncomputable abbrev ivLikeEstimand (s : M.IVLikeSpec) : ℝ :=
  ∫ ω, s.val (M.D ω, M.Z ω) * M.Y ω ∂P

/-- **Propensity score in the normalized model.** Under weakly separable selection at a
threshold $\nu(Z)$ in $[0,1]$ and a uniform rank given covariates $Z$, the conditional
probability of treatment given $Z$ equals $\nu(Z)$ almost surely. -/
public lemma ivPropensity_eq :
    (fun ω ↦ (condDistrib M.D M.Z P (M.Z ω)).real {true}) =ᵐ[P] fun ω ↦ M.ν (M.Z ω) := by
  let A := M.D ⁻¹' {true}
  let B := {p : ((Fin nx → ℝ) × (Fin nz → ℝ)) × ℝ | p.2 ≤ M.ν p.1}
  let f := B.indicator (fun _ ↦ (1 : ℝ))
  have hB : MeasurableSet B := measurableSet_le measurable_snd (M.measurable_ν.comp measurable_fst)
  have h : A.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P] fun ω ↦ f (M.Z ω, M.U ω) := by
    filter_upwards [M.selection] with ω hω
    simp [f, A, B, indicator, hω]
  have hi := ((integrable_const (1 : ℝ)).indicator
    (M.measurable_D (measurableSet_singleton true))).congr h
  refine (condDistrib_ae_eq_condExp M.measurable_Z M.measurable_D
    (measurableSet_singleton true)).trans ((condExp_congr_ae h).trans ?_)
  refine (condExp_prod_ae_eq_integral_condDistrib (f := f) M.measurable_Z
    M.measurable_U.aemeasurable (measurable_const.indicator hB).stronglyMeasurable hi).trans ?_
  filter_upwards [M.uniform] with ω hω
  rw [hω]
  let t := M.ν (M.Z ω)
  have ht : t ∈ Icc 0 1 := M.threshold _
  have heq : Iic t ∩ Icc 0 1 = Icc 0 t := by
    ext x
    exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans ht.2⟩⟩
  change (∫ u in Icc 0 1, (Iic t).indicator (fun _ ↦ (1 : ℝ)) u) = t
  rw [integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one,
    measureReal_restrict_apply measurableSet_Iic, heq, Real.volume_real_Icc_of_le ht.1, sub_zero]

/-- **Average treatment effect as a target.** In the normalized model with square-integrable
potential outcomes $Y_0,Y_1$, the target with Lebesgue measure on $[0,1]$ and constant weights
$-1,1$ in states $0,1$ equals $E[Y_1-Y_0]$. -/
public lemma mtrTarget_volume :
    M.mtrTarget volume (fun d _ _ ↦ if d then 1 else -1) =
      ∫ ω, M.Yp true ω - M.Yp false ω ∂P := by
  have hmean (d : Bool) :
      (∫ ω, ∫ u in Icc 0 1, M.m d (u, (M.Z ω).1) ∂volume ∂P) = ∫ ω, M.Yp d ω ∂P := by
    let f := fun p : ((Fin nx → ℝ) × (Fin nz → ℝ)) × ℝ ↦ M.m d (p.2, p.1.1)
    have hf : Measurable f := (M.measurable_m d).comp (measurable_snd.prodMk measurable_fst.fst)
    have hi : Integrable (fun ω ↦ f (M.Z ω, M.U ω)) P := integrable_condExp.congr (M.mtr d).symm
    have hc := condExp_prod_ae_eq_integral_condDistrib (f := f) M.measurable_Z
      M.measurable_U.aemeasurable hf.stronglyMeasurable hi
    have hux := M.measurable_U.prodMk M.measurable_Z.fst
    rw [← integral_condExp (μ := P) (f := M.Yp d) hux.comap_le, ← integral_congr_ae (M.mtr d),
      ← integral_condExp (f := fun ω ↦ M.m d (M.U ω, (M.Z ω).1)) M.measurable_Z.comap_le]
    apply integral_congr_ae
    filter_upwards [M.uniform, hc] with ω hω hcond
    rw [hcond, hω]
  rw [integral_sub ((M.square true).integrable (by simp)) ((M.square false).integrable (by simp))]
  simp only [mtrTarget, Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one, integral_neg,
    hmean, sub_eq_neg_add]

/-- **Mean marginal treatment effect at a rank.** Fix $u\in[0,1]$ in the normalized model.
If both chosen response functions $m_d(u,X)$ are integrable over the controls $X$, the target
with unit mass at $u$ and weights $-1,1$ equals $E[m_1(u,X)-m_0(u,X)]$. -/
public lemma mtrTarget_dirac (u : ℝ) (hu : u ∈ Icc 0 1)
    (hi : ∀ d, Integrable (fun ω ↦ M.m d (u, (M.Z ω).1)) P) :
    M.mtrTarget (Measure.dirac u) (fun d _ _ ↦ if d then 1 else -1) =
      ∫ ω, (M.m true - M.m false) (u, (M.Z ω).1) ∂P := by
  simp only [mtrTarget, setIntegral_dirac, hu, Bool.false_eq_true, ↓reduceIte, mul_neg,
    mul_one, integral_neg, Pi.sub_apply]
  rw [integral_sub (hi true) (hi false), sub_eq_neg_add]

/-- **Linear IV slope.** In the normalized model with one square-integrable scalar instrument
$Z_0$, suppose $c=\operatorname{Cov}(D,Z_0)\ne0$ with treatment coded as zero or one. The score
$(Z_0-E[Z_0])/c$ is IV-like and its estimand equals $\operatorname{Cov}(Y,Z_0)/c$. The
nonzero condition is for the slope interpretation; real division by zero defaults to zero. -/
public lemma ivLikeEstimand_linearIV (N : WeaklySeparableIVModel P nx 1)
    (hz : MemLp (fun ω ↦ (N.Z ω).2 0) 2 P)
    (_hc : cov[fun ω ↦ if N.D ω then (1 : ℝ) else 0, fun ω ↦ (N.Z ω).2 0; P] ≠ 0) :
    let z := fun ω ↦ (N.Z ω).2 0
    let c := cov[fun ω ↦ if N.D ω then (1 : ℝ) else 0, z; P]
    let s := fun p : Bool × (Fin nx → ℝ) × (Fin 1 → ℝ) ↦ (p.2.2 0 - P[z]) / c
    ∃ hs : Measurable s ∧ MemLp (fun ω ↦ s (N.D ω, N.Z ω)) 2 P,
      N.ivLikeEstimand ⟨s, hs⟩ = cov[N.Y, z; P] / c := by
  intro z c s
  have hY : MemLp N.Y 2 P := by
    apply ((N.square false).norm.add (N.square true).norm).mono' N.measurable_Y.aestronglyMeasurable
    filter_upwards [N.observed] with ω hω
    rw [hω, Pi.add_apply]
    cases N.D ω <;> simp
  refine ⟨⟨by unfold s; fun_prop, ?_⟩, ?_⟩
  · simpa only [s, z, div_eq_mul_inv, Pi.sub_apply] using
      (hz.sub (memLp_const P[z])).mul_const c⁻¹
  · change (∫ ω, (z ω - P[z]) / c * N.Y ω ∂P) = _
    simp_rw [div_mul_eq_mul_div, sub_mul]
    have hprod : Integrable (fun ω ↦ z ω * N.Y ω) P := hz.integrable_mul hY
    rw [integral_div, integral_sub hprod ((hY.integrable (by simp)).const_mul _),
      integral_const_mul, covariance_comm N.Y, covariance_eq_sub hz hY]
    rfl

end WeaklySeparableIVModel

end Domains.Economics
