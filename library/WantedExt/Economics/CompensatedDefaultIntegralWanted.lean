/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.VectorMeasure.BoundedVariation
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Probability.Martingale.Basic

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace WantedExt.Economics.CompensatedDefaultIntegralWanted

noncomputable def stoppedPathMeasure (f : ℝ≥0 → ℝ) (t : ℝ≥0) : SignedMeasure ℝ := by
  classical
  exact if h : BoundedVariationOn (fun u : ℝ => f (min u.toNNReal t)) Set.univ then
    h.vectorMeasure else 0

noncomputable def compensatedDefaultIntegral {Ω : Type*}
    (M R : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ᵛ u in Set.Ioc (0 : ℝ) (t : ℝ), R u.toNNReal ω
    ∂•(stoppedPathMeasure (fun s => M s ω) t)

/-- **Compensated default integrals are uniformly integrable martingales.**
Let `P` be a probability measure and `F` a complete, right-continuous filtration.
Let `τ : Ω → WithTop ℝ≥0` be a strictly positive stopping time. The strictly
positive intensity `λ` is progressively measurable (`IsProgressive`, hence
adapted), and each path is Lebesgue-integrable on every finite time interval.
This makes `A_t = ∫_0^{t ∧ τ} λ_s ds` a finite continuous compensator, with
`M_t = 1_{τ ≤ t} - A_t` assumed to be a martingale. Progressive measurability
and pathwise local integrability make explicit the measurable-process and
finite-compensator conventions in the source.

For each horizon `t`, extend the stopped path to real time by
`u ↦ M (min u.toNNReal t) ω`. The conclusion states that it has bounded
variation and that its Stieltjes signed measure `μ_t = stoppedPathMeasure`
satisfies `μ_t((a,b]) = M_b - M_a` for `0 ≤ a ≤ b ≤ t`.
The helper uses zero outside the bounded-variation case. Define independently
`I_t(R) = compensatedDefaultIntegral M R t = ∫_(0,t] R_s dμ_t` using
Mathlib's vector-measure integral and real scalar multiplication.

If `R` is strongly predictable and
`E[sup_{t ≥ 0} |R_t|^p] < ∞` for a finite real `p ≥ 1`, with the extended-real
supremum almost surely measurable, then almost surely, simultaneously for
all `t`, `R` is integrable against the variation of `μ_t` on `(0,t]`, the
weighted drift is interval-integrable, and
`I_t(R) = R_τ 1_{τ ≤ t} - ∫_0^{t ∧ τ} R_s λ_s ds`.
Moreover, `I(R)` is a martingale and is uniformly integrable at exponent `1`.

Time integrals use real time with `s.toNNReal`; the stopped endpoint is
`(min ↑t (τ ω)).untopD 0`. The default value `R_τ` is
`R ((τ ω).untopD 0) ω`, used only on `{τ ≤ t}` where `τ` is finite.
The interval convention `(0,t]` excludes time zero, at which `M_0 = 0`.

Source: P. Collin-Dufresne, R. Goldstein and J. Hugonnier,
"A general formula for valuing defaultable securities", _Econometrica_
72(5) (2004), 1377–1407, Appendix A, Lemma A.1, with its proof.
https://doi.org/10.1111/j.1468-0262.2004.00538.x;
published version hosted by the third author's laboratory:
https://www.epfl.ch/labs/sfi-jh/wp-content/uploads/2019/07/formula.pdf. -/
theorem_wanted compensatedDefaultIntegral_uniformIntegrableMartingale
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (hComplete : F.IsComplete P)
    (hRightCont : F.IsRightContinuous)
    (τ : Ω → WithTop ℝ≥0)
    (hτ : IsStoppingTime F τ)
    (hτpos : ∀ ω, (0 : WithTop ℝ≥0) < τ ω)
    (lam : ℝ≥0 → Ω → ℝ)
    (hlam_prog : IsProgressive F lam)
    (hlam_pos : ∀ t ω, 0 < lam t ω)
    (hlam_int : ∀ ω (t : ℝ≥0),
      IntervalIntegrable (fun u : ℝ => lam u.toNNReal ω) volume 0 (t : ℝ))
    (M : ℝ≥0 → Ω → ℝ)
    (hM_def : ∀ t ω, M t ω =
      (if τ ω ≤ (↑t : WithTop ℝ≥0) then (1 : ℝ) else 0) -
        ∫ u in (0 : ℝ)..((min (↑t : WithTop ℝ≥0) (τ ω)).untopD 0 : ℝ≥0),
          lam u.toNNReal ω)
    (hM : Martingale M F P)
    (R : ℝ≥0 → Ω → ℝ)
    (hR_pred : IsStronglyPredictable F R)
    {p : ℝ} (hp : 1 ≤ p)
    (hR_sup_meas : AEMeasurable
      (fun ω => ⨆ t : ℝ≥0, ENNReal.ofReal (|R t ω| ^ p)) P)
    (hR_int : (∫⁻ ω, ⨆ t : ℝ≥0, ENNReal.ofReal (|R t ω| ^ p) ∂P) < ∞) :
    (∀ t ω,
      BoundedVariationOn (fun u : ℝ => M (min u.toNNReal t) ω) Set.univ ∧
      ∀ a b : ℝ≥0, a ≤ b → b ≤ t →
        stoppedPathMeasure (fun s => M s ω) t (Set.Ioc (a : ℝ) (b : ℝ)) =
          M b ω - M a ω) ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (stoppedPathMeasure (fun s => M s ω) t).IntegrableOn
        (fun u : ℝ => R u.toNNReal ω) (Set.Ioc (0 : ℝ) (t : ℝ)) ∧
      IntervalIntegrable (fun u : ℝ => R u.toNNReal ω * lam u.toNNReal ω)
        volume 0 ((min (↑t : WithTop ℝ≥0) (τ ω)).untopD 0 : ℝ≥0) ∧
      compensatedDefaultIntegral M R t ω =
        R ((τ ω).untopD 0) ω *
            (if τ ω ≤ (↑t : WithTop ℝ≥0) then (1 : ℝ) else 0) -
          ∫ u in (0 : ℝ)..((min (↑t : WithTop ℝ≥0) (τ ω)).untopD 0 : ℝ≥0),
            R u.toNNReal ω * lam u.toNNReal ω) ∧
    Martingale (compensatedDefaultIntegral M R) F P ∧
    UniformIntegrable (compensatedDefaultIntegral M R) 1 P

end WantedExt.Economics.CompensatedDefaultIntegralWanted
