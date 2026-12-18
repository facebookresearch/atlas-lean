/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.Superposition
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Tests for the superposition of single-index-case branching epidemics

Witnesses for `branching_epidemic_superposition`:

* two founders with superspreading offspring (`R = 2`, `k = 1/2`), a generation interval of
  exactly one day, and dependent introduction dates `(S, S + 3)` with `S` standard normal; every
  conjunct is instantiated, and the founders' total direct offspring is negative binomial with
  mean `4` and dispersion `1`;
* with no founder (`n = 0`) the total direct offspring is `0` almost surely and the forest goes
  extinct almost surely;
* with `R = 0` the extinction probability is `1`, so every forest goes extinct almost surely.
-/

namespace DomainsTest.Biology.Epidemiology.Superposition

open MeasureTheory ProbabilityTheory Set
open WantedExt.Biology.SuperpositionWanted
open MathlibExt.Biology.Epidemiology.Superspreading MathlibExt.Probability.GaltonWatson

/-- The mark law is a probability measure on the parameter domain. -/
theorem isProbabilityMeasure_transmissionLaw {R k : ℝ} (hR : 0 ≤ R) (hk : 0 < k)
    (G : Measure ℝ) [IsProbabilityMeasure G] : IsProbabilityMeasure (transmissionLaw R k G) := by
  have := isProbabilityMeasure_nbOffspring hk hR
  unfold transmissionLaw
  infer_instance

/-- A generation interval of exactly one day. -/
noncomputable abbrev oneDay : Measure ℝ := Measure.dirac 1

theorem ae_pos_oneDay : ∀ᵐ d ∂oneDay, 0 < d :=
  (ae_dirac_iff (measurableSet_lt measurable_const measurable_id)).2 one_pos

/-- Dependent introduction dates `(S, S + 3)` with `S` standard normal. -/
noncomputable abbrev datesLaw : Measure (Fin 2 → ℝ) :=
  (gaussianReal 0 1).map fun s (i : Fin 2) => s + 3 * ((i : ℕ) : ℝ)

instance : IsProbabilityMeasure (transmissionLaw 2 (1 / 2) oneDay) :=
  isProbabilityMeasure_transmissionLaw (by norm_num) (by norm_num) oneDay

/-- Introduction dates independent of the marks of the two founders' trees. -/
noncomputable abbrev P₂ : Measure ((Fin 2 → ℝ) × (Fin 2 → Transmission)) :=
  datesLaw.prod (Measure.pi fun _ : Fin 2 => transmissionLaw 2 (1 / 2) oneDay)

theorem hasLaw_marks : HasLaw (fun ω : (Fin 2 → ℝ) × (Fin 2 → Transmission) => ω.2)
    (Measure.pi fun _ : Fin 2 => transmissionLaw 2 (1 / 2) oneDay) P₂ :=
  measurePreserving_snd.hasLaw

theorem indepFun_dates_marks :
    IndepFun (fun ω : (Fin 2 → ℝ) × (Fin 2 → Transmission) => ω.1) (fun ω => ω.2) P₂ :=
  indepFun_prod measurable_id measurable_id

/-- The full conclusion for the two-founder example. -/
theorem superposition_two :
    (∀ᵐ x ∂transmissionLaw 2 (1 / 2) oneDay,
      cumulative x 0 = 1 ∧ ∀ t : ℝ, (casesBy x t).Finite) ∧
    (∀ᵐ ω ∂P₂, ∀ t : ℝ, (forestCasesBy 2 ω.2 ω.1 t).Finite) ∧
    iIndepFun (fun i : Fin 2 => fun ω : (Fin 2 → ℝ) × (Fin 2 → Transmission) =>
      cumulative (ω.2 i)) P₂ ∧
    (∀ i : Fin 2, HasLaw (fun ω : (Fin 2 → ℝ) × (Fin 2 → Transmission) => cumulative (ω.2 i))
      (Measure.map cumulative (transmissionLaw 2 (1 / 2) oneDay)) P₂) ∧
    IndepFun (fun ω : (Fin 2 → ℝ) × (Fin 2 → Transmission) => ω.1)
      (fun ω i => cumulative (ω.2 i)) P₂ ∧
    IdentDistrib
      (fun ω : (Fin 2 → ℝ) × (Fin 2 → Transmission) => (ω.1, forestCumulative 2 ω.2 ω.1))
      (fun ω => (ω.1, fun t : ℝ => ∑ i : Fin 2, cumulative (ω.2 i) (t - ω.1 i))) P₂ P₂ ∧
    HasLaw (fun ω : (Fin 2 → ℝ) × (Fin 2 → Transmission) => ∑ i : Fin 2, (ω.2 i []).1)
      (if 2 = 0 then Measure.dirac 0 else
        nbOffspring (((2 : ℕ) : ℝ) * 2) (((2 : ℕ) : ℝ) * (1 / 2))) P₂ ∧
    IsLeast {s : ℝ | s ∈ Icc 0 1 ∧ nbPgf 2 (1 / 2) s = s}
      (extinctionProb (nbOffspring 2 (1 / 2))) ∧
    P₂.real {ω | forestExtinct 2 ω.2} = extinctionProb (nbOffspring 2 (1 / 2)) ^ 2 :=
  branching_epidemic_superposition P₂ 2 (1 / 2) (by norm_num) (by norm_num) oneDay
    ae_pos_oneDay 2 (fun ω => ω.2) (fun ω => ω.1) hasLaw_marks measurable_fst
    indepFun_dates_marks

/-- Almost surely a single founder causes one case by day `0` and finitely many by every day. -/
example : ∀ᵐ x ∂transmissionLaw 2 (1 / 2) oneDay,
    cumulative x 0 = 1 ∧ ∀ t : ℝ, (casesBy x t).Finite :=
  superposition_two.1

/-- Before its introduction a tree has caused no case. -/
example : ∀ᵐ x ∂transmissionLaw 2 (1 / 2) oneDay, cumulative x (-1) = 0 :=
  ae_of_all _ fun x => by simp [cumulative]

/-- Almost surely the forest has finitely many cases by every calendar time. -/
example : ∀ᵐ ω ∂P₂, ∀ t : ℝ, (forestCasesBy 2 ω.2 ω.1 t).Finite :=
  superposition_two.2.1

/-- The two subtree processes are independent. -/
example : iIndepFun (fun i : Fin 2 => fun ω : (Fin 2 → ℝ) × (Fin 2 → Transmission) =>
    cumulative (ω.2 i)) P₂ :=
  superposition_two.2.2.1

/-- Each subtree process is a copy of the single-founder process. -/
example (i : Fin 2) : HasLaw (fun ω : (Fin 2 → ℝ) × (Fin 2 → Transmission) =>
    cumulative (ω.2 i)) (Measure.map cumulative (transmissionLaw 2 (1 / 2) oneDay)) P₂ :=
  superposition_two.2.2.2.1 i

/-- The subtree processes are jointly independent of the dependent introduction dates. -/
example : IndepFun (fun ω : (Fin 2 → ℝ) × (Fin 2 → Transmission) => ω.1)
    (fun ω i => cumulative (ω.2 i)) P₂ :=
  superposition_two.2.2.2.2.1

/-- The combined incidence has the same joint law with the dates as the time-shifted sum. -/
example : IdentDistrib
    (fun ω : (Fin 2 → ℝ) × (Fin 2 → Transmission) => (ω.1, forestCumulative 2 ω.2 ω.1))
    (fun ω => (ω.1, fun t : ℝ => ∑ i : Fin 2, cumulative (ω.2 i) (t - ω.1 i))) P₂ P₂ :=
  superposition_two.2.2.2.2.2.1

/-- In particular the combined incidence alone has the law of the time-shifted sum. -/
example : IdentDistrib
    (fun ω : (Fin 2 → ℝ) × (Fin 2 → Transmission) => forestCumulative 2 ω.2 ω.1)
    (fun ω => fun t : ℝ => ∑ i : Fin 2, cumulative (ω.2 i) (t - ω.1 i)) P₂ P₂ :=
  superposition_two.2.2.2.2.2.1.comp measurable_snd

/-- The two founders' total direct offspring is negative binomial with mean `4` and dispersion
`1`. -/
example : HasLaw (fun ω : (Fin 2 → ℝ) × (Fin 2 → Transmission) => ∑ i : Fin 2, (ω.2 i []).1)
    (nbOffspring 4 1) P₂ := by
  have h := superposition_two.2.2.2.2.2.2.1
  norm_num at h
  exact h

/-- The extinction probability is the least fixed point of the generating function. -/
example : IsLeast {s : ℝ | s ∈ Icc 0 1 ∧ nbPgf 2 (1 / 2) s = s}
    (extinctionProb (nbOffspring 2 (1 / 2))) :=
  superposition_two.2.2.2.2.2.2.2.1

/-- The two-founder forest goes extinct with probability `q ^ 2`. -/
example : P₂.real {ω | forestExtinct 2 ω.2} = extinctionProb (nbOffspring 2 (1 / 2)) ^ 2 :=
  superposition_two.2.2.2.2.2.2.2.2

/-! ### No founder -/

/-- With no founder there are no direct offspring and certain extinction. -/
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : Ω → Fin 0 → Transmission) (T : Ω → Fin 0 → ℝ)
    (hξ : HasLaw ξ (Measure.pi fun _ : Fin 0 => transmissionLaw 2 (1 / 2) oneDay) P)
    (hT : Measurable T) (hTξ : IndepFun T ξ P) :
    HasLaw (fun ω => ∑ i : Fin 0, (ξ ω i []).1) (Measure.dirac 0) P ∧
      P.real {ω | forestExtinct 0 (ξ ω)} = 1 := by
  have h := branching_epidemic_superposition P 2 (1 / 2) (by norm_num) (by norm_num) oneDay
    ae_pos_oneDay 0 ξ T hξ hT hTξ
  exact ⟨by simpa using h.2.2.2.2.2.2.1, by simpa using h.2.2.2.2.2.2.2.2⟩

/-! ### No transmission -/

/-- With `R = 0` the generating function is constant `1`, so extinction is certain. -/
theorem extinctionProb_nbOffspring_zero {k : ℝ} (hk : 0 < k) :
    extinctionProb (nbOffspring 0 k) = 1 := by
  have hfix := (isLeast_extinctionProb_nbOffspring hk le_rfl).1.2
  simpa [nbPgf] using hfix.symm

/-- With `R = 0` every forest of `n` founders goes extinct almost surely. -/
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {k : ℝ}
    (hk : 0 < k) (n : ℕ) (ξ : Ω → Fin n → Transmission) (T : Ω → Fin n → ℝ)
    (hξ : HasLaw ξ (Measure.pi fun _ : Fin n => transmissionLaw 0 k oneDay) P)
    (hT : Measurable T) (hTξ : IndepFun T ξ P) :
    P.real {ω | forestExtinct n (ξ ω)} = 1 := by
  have h := branching_epidemic_superposition P 0 k le_rfl hk oneDay ae_pos_oneDay n ξ T hξ hT
    hTξ
  rw [h.2.2.2.2.2.2.2.2, extinctionProb_nbOffspring_zero hk, one_pow]

end DomainsTest.Biology.Epidemiology.Superposition
