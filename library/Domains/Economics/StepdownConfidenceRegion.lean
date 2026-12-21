/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.PFun
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Order.Filter.Extr

/-!
# Step-down confidence regions for identified sets

Fix a sample size and a nominal level. The data `ω : Ω` represent the whole sample. An
acceptance rule `Ω → Θ → Prop` is definitionally a set-valued function `Ω → Set Θ`: accepting
the null at `θ` on data `ω` means `θ ∈ C ω`. The true nulls form the identified set `Θ₀`.

The step-down construction runs pointwise in the data: `T θ` is the observed scaled statistic
$a_n \hat Q_n(θ)$ and `c K` the observed critical value $\hat c_n(K, 1 - α)$ for its supremum
on `K`. A run with no stopping stage has no output, distinct from returning the empty set.

## References

* [J. P. Romano and A. M. Shaikh, *Inference for the identified set in partially identified
  econometric models* (§1, (1); §§2.1.1–2.1.3, (7)–(8), (12), Algorithm 2.1)
  (not read; unverified)][romano2010inference]
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace Domains.Economics.PartialIdentification

variable {Ω Θ : Type*} [MeasurableSpace Ω]

/-- For a population objective `Q` and data law `P`, the identified set consists of all global
minimisers of `θ ↦ Q θ P` on the parameter space `Θ`.

Source: [J. P. Romano and A. M. Shaikh, *Inference for the identified set in partially identified
econometric models* (§1, (1)) (not read; unverified)][romano2010inference]. -/
def identifiedSet (Q : Θ → ProbabilityMeasure Ω → ℝ) (P : ProbabilityMeasure Ω) : Set Θ :=
  {θ | IsMinOn (fun t => Q t P) Set.univ θ}

/-- The familywise error rate under `P` is the probability that the acceptance region `C` omits
at least one member of the identified set `Θ₀`. As with `ProbabilityMeasure` application, this
uses outer probability if the error event is not measurable.

Source: [J. P. Romano and A. M. Shaikh, *Inference for the identified set in partially identified
econometric models* (§2.1.1, (7)–(8)) (not read; unverified)][romano2010inference]. -/
noncomputable def familywiseErrorRate (P : ProbabilityMeasure Ω) (Θ₀ : Set Θ) (C : Ω → Set Θ) :
    ℝ≥0 :=
  P {ω | ∃ θ ∈ Θ₀, θ ∉ C ω}

/-- Critical values are monotone relative to the identified set `Θ₀` when every superset of
`Θ₀` has critical value at least `c Θ₀`. No comparison between other pairs is required.

Source: [J. P. Romano and A. M. Shaikh, *Inference for the identified set in partially identified
econometric models* (§2.1.3, (12)) (not read; unverified)][romano2010inference]. -/
def IsMonotoneCriticalValue (Θ₀ : Set Θ) (c : Set Θ → ℝ) : Prop :=
  ∀ K ⊇ Θ₀, c Θ₀ ≤ c K

/-- One stage of step-down testing. Stop with `S` (`inl`) if `c S` bounds the statistic `T`
on `S`, and otherwise continue (`inr`) with the full sublevel set in `Θ`. Testing the upper
bound pointwise avoids any boundedness or nonemptiness assumption on the supremum.

Source: [J. P. Romano and A. M. Shaikh, *Inference for the identified set in partially identified
econometric models* (§§2.1.2–2.1.3, Algorithm 2.1) (not read; unverified)][romano2010inference]. -/
noncomputable def stepdownStep (T : Θ → ℝ) (c : Set Θ → ℝ) : PFun (Set Θ) (Set Θ ⊕ Set Θ) :=
  open Classical in
  fun S => Part.some (if ∀ θ ∈ S, T θ ≤ c S then .inl S else .inr {θ | T θ ≤ c S})

/-- The step-down confidence region for the observed statistics `T` and critical values `c`.
Starting with all parameters, return the set accepted at the first stopping stage of
`stepdownStep`. The result is undefined if the procedure never stops.

Source: [J. P. Romano and A. M. Shaikh, *Inference for the identified set in partially identified
econometric models* (§2.1.3, Algorithm 2.1) (not read; unverified)][romano2010inference]. -/
noncomputable def stepdownConfidenceRegion (T : Θ → ℝ) (c : Set Θ → ℝ) : Part (Set Θ) :=
  (stepdownStep T c).fix Set.univ

/-- Every parameter in a returned confidence region passes the cutoff for that region. -/
theorem stepdownConfidenceRegion_stops {T : Θ → ℝ} {c : Set Θ → ℝ} {C : Set Θ}
    (h : C ∈ stepdownConfidenceRegion T c) : ∀ θ ∈ C, T θ ≤ c C := by
  refine PFun.fixInduction' (f := stepdownStep T c) (a := Set.univ)
    (C := fun _ => ∀ θ ∈ C, T θ ≤ c C) h ?_ (fun _ _ _ _ ih => ih)
  intro S hS
  rw [stepdownStep, Part.mem_some_iff] at hS
  split at hS
  · rename_i hstop
    exact (Sum.inl.inj hS).symm ▸ hstop
  · contradiction

end Domains.Economics.PartialIdentification
