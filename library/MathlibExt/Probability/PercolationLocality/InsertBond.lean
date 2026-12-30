/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.TransitiveSharpness
public import Mathlib.Probability.Independence.InfinitePi

/-! # Quantitative insertion tolerance for a single Bernoulli coordinate -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open StatMech MeasureTheory ProbabilityTheory
open scoped NNReal

/-- **Single-bond insertion.** For any measurable event of an independent Bernoulli bond field,
its probability after forcing one coordinate open times $p$ is its original probability with
that edge open. Neither monotonicity nor finite dependence of the event is required.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem bernoulli_insert_identity {E : Type*} [DecidableEq E] [Countable E]
    (p : ℝ≥0) (hp : p ≤ 1) (e : E) {A : Set (ConfigSpace E)} (hA : MeasurableSet A) :
    let μ := bernoulliProductMeasure (E := E) p hp
    (p : ℝ) * μ.real ((setOpen e) ⁻¹' A) = μ.real ({ω | ω e = true} ∩ A) := by
  classical
  let μ := bernoulliProductMeasure (E := E) p hp
  let S := ({e} : Set E)
  let U := Sᶜ
  let B := {η : S → Bool | η ⟨e, rfl⟩ = true}
  let fill (η : U → Bool) (i : E) : Bool := if h : i ∈ U then η ⟨i, h⟩ else true
  let T := fill ⁻¹' A
  have hm : Measurable fill := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i ∈ U
    · simpa only [fill, dite_eq_left hi] using (measurable_pi_apply (⟨i, hi⟩ : U))
    · simp only [fill, dite_eq_right hi]; exact measurable_const
  have hB : MeasurableSet B :=
    (show Measurable (fun η : S → Bool => η ⟨e, rfl⟩) from measurable_pi_apply _)
      (measurableSet_singleton true)
  have hind : iIndepFun (fun i (ω : ConfigSpace E) => ω i) μ :=
    iIndepFun_infinitePi (𝓧 := fun _ => Bool) (Ω := fun _ => Bool) (X := fun _ b => b)
      (fun _ => measurable_id)
  have hI := hind.indepFun_set S U disjoint_compl_right (fun i => measurable_pi_apply i)
  have hEq := hI.measure_inter_preimage_eq_mul B T hB (hm hA)
  have hforce (ω : E → Bool) : fill (fun i : U => ω i) = setOpen e ω := by
    funext i
    by_cases hi : i = e
    · subst i; simp [fill, U, S]
    · simp [fill, U, S, hi, setOpen_of_ne]
  let O := {ω : ConfigSpace E | ω e = true}
  have hevent : (fun ω (i : U) => ω i.val) ⁻¹' T = (setOpen e) ⁻¹' A := by
    ext ω
    change fill (fun i : U => ω i.val) ∈ A ↔ setOpen e ω ∈ A
    rw [hforce]
  change μ (O ∩ _) = μ O * μ _ at hEq
  rw [hevent] at hEq
  have hopen : O ∩ (setOpen e) ⁻¹' A = O ∩ A := by
    ext ω
    apply and_congr_right
    intro ho
    have hsame : setOpen e ω = ω := by
      funext i; by_cases hi : i = e
      · subst i; exact (setOpen_self ..).trans ho.symm
      · exact setOpen_of_ne hi ω
    change setOpen e ω ∈ A ↔ ω ∈ A
    rw [hsame]
  rw [hopen] at hEq
  have hreal := congrArg ENNReal.toReal hEq
  rw [ENNReal.toReal_mul] at hreal
  change μ.real (O ∩ A) = μ.real O * μ.real _ at hreal
  rw [show μ.real O = p from StatMech.Percolation.coord_true_prob p hp e] at hreal
  exact hreal.symm

end MathlibExt.Probability.PercolationLocality
