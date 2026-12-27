/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.NonadditiveModel
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-! # Tests for the nonadditive model with a monotone unobservable -/

namespace DomainsTest.Economics.NonadditiveModel

open MeasureTheory Domains.Economics.NonadditiveModel

variable {L : ℕ} {A : Set (Fin L → ℝ)} {E : Set ℝ}

-- The nonadditive function `m(x, ε) = ε`.
private def idFun : NonadditiveFunction A E where
  toFun := fun p => p.2
  continuous_toFun := continuous_subtype_val.comp continuous_snd
  strictMono := fun _ => Subtype.strictMono_coe _

-- Its inverse given `X` returns the unobservable: `v(x, ε) = ε`.
example (x : A) (e : E) :
    inverse (idFun : NonadditiveFunction A E).toFun idFun.strictMono x ⟨e, e, rfl⟩ = e :=
  (inverse_eq_iff _ _ x _ e).mpr rfl

-- The inverse given `X` inverts `m(x, ·)`, with no continuity needed.
example (m : A × E → ℝ) (hm : ∀ x, StrictMono fun e => m (x, e)) (x : A) (e : E) :
    m (x, inverse m hm x ⟨m (x, e), e, rfl⟩) = m (x, e) :=
  toFun_inverse m hm x ⟨m (x, e), e, rfl⟩

-- For a continuous `m`, the generated distribution is the image of the product law: it gives each
-- measurable set the mass of its preimage.
example (μ : ProbabilityMeasure A) (m : C(A × E, ℝ)) (F : ProbabilityMeasure E)
    {S : Set (ℝ × (Fin L → ℝ))} (hS : MeasurableSet S) :
    generatedDistribution μ m F S =
      ((μ : Measure A).prod (F : Measure E)) ((fun p => (m p, (p.1 : Fin L → ℝ))) ⁻¹' S) := by
  have hmeas : Measurable fun p : A × E => (m p, (p.1 : Fin L → ℝ)) :=
    (m.continuous.prodMk (continuous_subtype_val.comp continuous_fst)).measurable
  rw [generatedDistribution_def, Measure.map_apply hmeas hS]

-- Observational equivalence is reflexive for the model's regressors and functions when the set of
-- distributions is nonempty.
example (X : RegressorDistribution A) (Γ : Set (ProbabilityMeasure E)) (F : ProbabilityMeasure E)
    (hF : F ∈ Γ) (m : NonadditiveFunction A E) :
    ObservationallyEquivalent X.law Γ m.toContinuousMap m.toContinuousMap :=
  (observationallyEquivalent_iff X.law Γ _ _).mpr ⟨F, hF, F, hF, rfl⟩

-- A pair is identified in the product of the singletons that contain it.
example (μ : ProbabilityMeasure A) (m : C(A × E, ℝ)) (F : ProbabilityMeasure E) :
    IsIdentified μ {m} {F} m F :=
  (isIdentified_iff μ {m} {F} m F).mpr ⟨rfl, rfl, fun _ hm' _ hF' _ => ⟨hm', hF'⟩⟩

-- An identified pair equals every pair in the product that generates the same distribution.
example (μ : ProbabilityMeasure A) (M : Set C(A × E, ℝ)) (Γ : Set (ProbabilityMeasure E))
    (m m' : C(A × E, ℝ)) (F F' : ProbabilityMeasure E) (h : IsIdentified μ M Γ m F)
    (hm' : m' ∈ M) (hF' : F' ∈ Γ)
    (heq : generatedDistribution μ m' F' = generatedDistribution μ m F) : m' = m ∧ F' = F :=
  ((isIdentified_iff μ M Γ m F).mp h).2.2 m' hm' F' hF' heq

-- In dimension zero, the point mass at the unique point is a distribution of the regressors with
-- support the whole space and the constant density `1`.
private noncomputable def pointRegressor : RegressorDistribution (Set.univ : Set (Fin 0 → ℝ)) where
  law := ⟨Measure.dirac ⟨fun i => i.elim0, Set.mem_univ _⟩, inferInstance⟩
  density := fun _ => 1
  continuous_density := continuous_const
  density_nonneg := fun _ => zero_le_one
  map_law := by
    change (Measure.dirac _).map Subtype.val = _
    rw [Measure.map_dirac' measurable_subtype_coe, ENNReal.ofReal_one,
      show (fun _ : Fin 0 → ℝ => (1 : ENNReal)) = 1 from rfl, withDensity_one,
      MeasureTheory.volume_pi, Measure.pi_of_empty]
    exact congrArg Measure.dirac (Subsingleton.elim _ _)
  tsupport_density := by
    rw [tsupport, Function.support_const one_ne_zero, closure_univ]

-- The point-mass regressors have the constant density `1`.
example : pointRegressor.density = fun _ => 1 := rfl

end DomainsTest.Economics.NonadditiveModel
