/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Quantile
public import Mathlib.Probability.Kernel.CondDistrib

/-!
# The instrumental quantile treatment effects model

The IVQR model of Chernozhukov and Hansen describes how a treatment changes the quantiles of an
outcome when the treatment a unit receives may depend on its potential outcomes; this module
states it for a binary treatment, the case of the source's Section 2. Given the covariates, each
potential outcome is its conditional quantile function evaluated at a rank variable with the
uniform law on $(0, 1)$. The instrument leaves the joint law of the two ranks
given the covariates unchanged, the treatment is a function of the instrument, the covariates and
a selection vector, and the two ranks either coincide or have the same conditional law given the
selection information. `instrumentalQuantileTreatmentEffectsModel` is the set of latent data
(ranks, selection vector and selection rule) that satisfy these conditions together with the
observed data, given with its specification.

## Main definitions

* `instrumentalQuantileTreatmentEffectsModel`: the set of latent data of the model, with its
  specification.

## References

* [V. Chernozhukov and C. Hansen, *An IV model of quantile treatment effects* (§2.1,
  (2.1)–(2.4); §2.2, (2.5), conditions A1–A5 and footnote 9; §2.3, (2.9))][chernozhukov2005ivqr]
-/

@[expose] public section

namespace MathlibExt.Economics.InstrumentalQuantileTreatmentEffectsModelWanted

open MeasureTheory ProbabilityTheory Set

-- The quantile treatment response q(d, x, τ): the τ-quantile of the conditional law of the
-- potential outcome of state `d` given covariates `x`. It has no docstring, and so no page of its
-- own: the docstring of `instrumentalQuantileTreatmentEffectsModel` states it.
@[nolint docBlame]
noncomputable def quantileTreatmentResponse {Ω C : Type*}
    [MeasurableSpace Ω] [MeasurableSpace C] (P : Measure Ω) [IsProbabilityMeasure P]
    (Yp : Fin 2 → Ω → ℝ) (X : Ω → C) (d : Fin 2) (x : C) (τ : ℝ) : ℝ :=
  cdfQuantile (condDistrib (Yp d) X P x) τ

-- The quantile treatment effect q(1, x, τ) - q(0, x, τ). The docstring of
-- `instrumentalQuantileTreatmentEffectsModel` states it.
@[nolint docBlame]
noncomputable def quantileTreatmentEffect {Ω C : Type*}
    [MeasurableSpace Ω] [MeasurableSpace C] (P : Measure Ω) [IsProbabilityMeasure P]
    (Yp : Fin 2 → Ω → ℝ) (X : Ω → C) (x : C) (τ : ℝ) : ℝ :=
  quantileTreatmentResponse P Yp X 1 x τ - quantileTreatmentResponse P Yp X 0 x τ

-- The latent data of the model: the two rank variables, the selection vector and the selection
-- rule. The docstring of `instrumentalQuantileTreatmentEffectsModel` states them.
@[nolint docBlame]
structure IVQRLatentData (Ω C I : Type*) (n : ℕ) where
  U : Fin 2 → Ω → ℝ
  V : Ω → (Fin n → ℝ)
  δ : I → C → (Fin n → ℝ) → Fin 2

-- The fields of `IVQRLatentData` have no docstrings either, for the same reason.
attribute [nolint docBlame] IVQRLatentData.U IVQRLatentData.V IVQRLatentData.δ

/-- **The instrumental quantile treatment effects model.** On a probability space, let the
measurable observables be binary treatment $D$, covariates $X$, instrument $Z$, and real outcome
$Y$, with measurable real potential outcomes $Y_0,Y_1$. Write
$q(d,x,\tau)=Q_{\mathcal L(Y_d\mid X=x)}(\tau)$ using `cdfQuantile`, with its zero extension
outside $(0,1)$, and define the quantile treatment effect as $q(1,x,\tau)-q(0,x,\tau)$.
The model is the set $M$ of latent data, specified by membership in $M$ if and only if the
data consist of measurable ranks $U_0,U_1$, a measurable selection vector
$V\in\mathbb R^n$, and a measurable binary selection rule $\delta$, satisfying:
(A1) almost surely $Y_d=q(d,X,U_d)$ for both states, $q(d,X,\cdot)$ is strictly increasing
on $(0,1)$, and $\mathcal L(U_d\mid X)$ is Lebesgue measure restricted to $(0,1)$;
(A2) the joint rank law given $(X,Z)$ equals that given $X$, expressing independence of
$(U_0,U_1)$ from $Z$ conditional on $X$, without requiring the ranks to be mutually independent;
(A3) almost surely $D=\delta(Z,X,V)$;
(A4) either $U_0=U_1$ almost surely (rank invariance), or their conditional laws given
$(X,Z,V)$ agree almost surely (rank similarity); and
(A5) almost surely $Y=q(D,X,U_D)$, where $U_D=D U_1+(1-D)U_0$.
Treatment states are `Fin 2`, identified with the real numbers $0,1$. Conditional laws use
regular conditional distributions and their conditions hold almost everywhere under the law
of the conditioning variables, without imposing conditions at null covariate values.
Rank similarity allows changes in ranks whose conditional distribution given the selection
information $(X,Z,V)$ does not depend on the treatment state.

Source: V. Chernozhukov and C. Hansen, "An IV model of quantile treatment effects",
Econometrica 73(1):245–261 (2005), Sections 2.1–2.3, equations (2.1)–(2.5), conditions A1–A5,
footnote 9, and equation (2.9), https://doi.org/10.1111/j.1468-0262.2005.00570.x. -/
def instrumentalQuantileTreatmentEffectsModel {Ω C I : Type*}
    [MeasurableSpace Ω] [MeasurableSpace C] [MeasurableSpace I]
    (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ)
    (D : Ω → Fin 2) (X : Ω → C) (Z : Ω → I) (Yp : Fin 2 → Ω → ℝ) (Y : Ω → ℝ)
    (hD : Measurable D) (hX : Measurable X) (hZ : Measurable Z)
    (hYp : ∀ d, Measurable (Yp d)) (hY : Measurable Y) :
    {models : Set (IVQRLatentData Ω C I n) // ∀ model, model ∈ models ↔
      (∀ d, Measurable (model.U d)) ∧
      Measurable model.V ∧
      Measurable (fun p : I × C × (Fin n → ℝ) ↦ model.δ p.1 p.2.1 p.2.2) ∧
      (∀ᵐ ω ∂P,
        (∀ d, Yp d ω = quantileTreatmentResponse P Yp X d (X ω) (model.U d ω)) ∧
        (∀ d, StrictMonoOn (quantileTreatmentResponse P Yp X d (X ω)) (Ioo 0 1)) ∧
        (∀ d, condDistrib (model.U d) X P (X ω) = volume.restrict (Ioo (0 : ℝ) 1)) ∧
        condDistrib (fun a ↦ (model.U 0 a, model.U 1 a))
            (fun a ↦ (X a, Z a)) P (X ω, Z ω) =
          condDistrib (fun a ↦ (model.U 0 a, model.U 1 a)) X P (X ω) ∧
        D ω = model.δ (Z ω) (X ω) (model.V ω) ∧
        Y ω = quantileTreatmentResponse P Yp X (D ω) (X ω)
          ((D ω : ℝ) * model.U 1 ω + (1 - (D ω : ℝ)) * model.U 0 ω)) ∧
      ((model.U 0 =ᵐ[P] model.U 1) ∨
        (∀ᵐ ω ∂P,
          condDistrib (model.U 0) (fun a ↦ (X a, Z a, model.V a)) P
              (X ω, Z ω, model.V ω) =
            condDistrib (model.U 1) (fun a ↦ (X a, Z a, model.V a)) P
              (X ω, Z ω, model.V ω)))} :=
  ⟨Set.ofPred _, fun _ =>
    -- The statement keeps the measurability of the observables and the potential outcomes,
    -- though the set itself does not need it.
    have _ := hD
    have _ := hX
    have _ := hZ
    have _ := hYp
    have _ := hY
    Iff.rfl⟩

end MathlibExt.Economics.InstrumentalQuantileTreatmentEffectsModelWanted
