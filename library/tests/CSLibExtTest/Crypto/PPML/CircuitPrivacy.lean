/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PPML.CircuitPrivacy
import Cslib.Probability.PMF
import MathlibExt.InformationTheory.MeasurePinsker
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for statistical circuit privacy

Messages are bits, and a fresh ciphertext of `m` is `(m, b)` for a uniform bit `b`; decryption
returns the first coordinate. Two evaluators compute the circuit on the first coordinates:
* the one that tags the result with a fresh uniform bit is circuit private for all circuits;
* the one that tags it with `false` is not circuit private.

Circuit privacy also implies main's uniform correctness with the same bound.
-/

namespace CSLibExtTest.Crypto.PPML.CircuitPrivacy

open Cslib.Circuits Cslib.Crypto.Framework Cslib.Crypto.Homomorphic
  Cslib.Crypto.PPML.CircuitPrivacy MathlibExt.Probability.TotalVariationDistance Computability
  MeasureTheory

private def pairCode : Encoding (Bool × Bool) Bool where
  encode x := [x.1, x.2]
  decode | [a, b] => some (a, b) | _ => none
  decode_encode _ := rfl

private abbrev bits : Spaces Boolean.signature where
  Message := Bool
  SecretKey := Bool
  Ciphertext := Bool × Bool
  gates := Boolean.interpretation
  messageCode := encodingBoolBool
  secretCode := encodingBoolBool
  cipherCode := pairCode

-- A fresh ciphertext of `m`: the pair of `m` and a uniform bit.
private noncomputable def tags (m : Bool) : PMF (Bool × Bool) :=
  (Cslib.Probability.PMF.uniformOfFintype Bool).map fun b => (m, b)

private theorem first_of_tag {m : Bool} {x : Bool × Bool} (h : x ∈ (tags m).support) :
    x.1 = m := by
  obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp h
  rfl

-- The scheme with a given evaluator.
private noncomputable def scheme
    (evaluate : ∀ {t : ℕ}, Bool → Circuit Boolean.signature t 1 → (Fin t → Bool × Bool) →
      PMF (Bool × Bool)) : Scheme bits where
  PublicKey := Bool
  publicCode := encodingBoolBool
  pke := { gen := PMF.pure (true, false), enc := fun _ m => tags m, dec := fun _ x => some x.1 }
  fresh_correct := fun _ _ _ _ hx => congrArg some (first_of_tag hx)
  evaluate := evaluate

/-- Tagging the result with a fresh uniform bit gives exactly a fresh encryption of the output,
so this evaluator is circuit private for all circuits, with `ε = 0`. -/
theorem circuitPrivate_rerandomized :
    CircuitPrivate (A := fun _ => bits)
      (fun _ => scheme fun _ c x => tags (c.eval Boolean.interpretation (Prod.fst ∘ x) 0))
      (fun _ _ => Set.univ) := by
  refine ⟨fun _ => 0, negligibleAdv_zero, fun n kp _ t c _ m x hx => ?_⟩
  have h : Prod.fst ∘ x = m := funext fun i => first_of_tag (hx i)
  let _ : MeasurableSpace (Bool × Bool) := ⊤
  simp only [scheme, h]
  exact (totalVariationDist_self).le

/-- Tagging the result with `false` is not circuit private: on the identity circuit, a fresh
encryption takes the tag `true` with probability `1/2` and the evaluation never does, so the
total variation distance is at least `1/2` at every parameter. -/
theorem not_circuitPrivate_constantTag :
    ¬ CircuitPrivate (A := fun _ => bits)
      (fun _ => scheme fun _ c x =>
        PMF.pure (c.eval Boolean.interpretation (Prod.fst ∘ x) 0, false))
      (fun _ _ => Set.univ) := by
  rintro ⟨ε, hε, h⟩
  have hhalf : ∀ n, 1 / 2 ≤ ε n := fun n => by
    have hx : ∀ i : Fin 1,
        (![(true, false)] : Fin 1 → Bool × Bool) i ∈ (tags (![true] i)).support := fun i => by
      fin_cases i
      exact (PMF.mem_support_map_iff ..).mpr ⟨false, by simp, rfl⟩
    have hk : ((true, false) : Bool × Bool) ∈ (PMF.pure ((true, false) : Bool × Bool)).support :=
      (PMF.mem_support_pure_iff _ _).mpr rfl
    have hd := h n (true, false) hk 1 (Circuit.wiring _ ![0]) trivial ![true] ![(true, false)] hx
    let _ : MeasurableSpace (Bool × Bool) := ⊤
    have _ : MeasurableSingletonClass (Bool × Bool) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
    refine le_trans ?_ hd
    have hB := MathlibExt.InformationTheory.MeasurePinsker.abs_sub_le_totalVariationDist
      (μ := (tags true).toMeasure) (ν := (PMF.pure ((true, false))).toMeasure)
      (B := {(true, true)}) MeasurableSpace.measurableSet_top
    have h1 : (tags true).toMeasure.real {(true, true)} = 1 / 2 := by
      rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ MeasurableSpace.measurableSet_top,
        tags, PMF.map_apply, tsum_eq_single true (fun b hb => by simp [hb])]
      simp [Cslib.Probability.PMF.uniformOfFintype_apply]
    have h2 : (PMF.pure ((true, false))).toMeasure.real {(true, true)} = 0 := by
      rw [measureReal_def, PMF.toMeasure_pure, Measure.dirac_apply' _
        MeasurableSpace.measurableSet_top]
      simp
    rw [h1, h2, sub_zero, abs_of_pos (by norm_num)] at hB
    simpa [scheme, Circuit.eval_wiring] using hB
  obtain ⟨N, hN⟩ := hε.eventually_le 1
  have := (hhalf (max N 3)).trans (hN (max N 3) (le_max_left _ _))
  have h3 : (3 : ℝ) ≤ (max N 3 : ℕ) := by exact_mod_cast le_max_right N 3
  rw [pow_one, le_div_iff₀ (by linarith)] at this
  linarith

/-- Statistical circuit privacy implies uniform correctness with the same bound. Fresh
encryptions always decrypt correctly, so the ciphertexts that decrypt to a wrong message have
probability zero under a fresh encryption, and at most the total variation distance under the
evaluation. -/
theorem correct_of_circuitPrivate {σ : Signature} {A : ℕ → Spaces σ}
    (E : (n : ℕ) → Scheme (A n)) (allowed : ℕ → (t : ℕ) → Set (Circuit σ t 1))
    (h : CircuitPrivate E allowed) : Correct E allowed := by
  obtain ⟨ε, hε, h⟩ := h
  refine ⟨ε, hε, fun n t c hc => ?_⟩
  unfold EvaluationErrorAtMost
  intro kp hkp m x hx
  have hd := h n kp hkp t c hc m x hx
  let _ : MeasurableSpace (A n).Ciphertext := ⊤
  set B : Set (A n).Ciphertext :=
    {y | (E n).pke.dec kp.2 y ≠ some (c.eval (A n).gates m 0)} with hBdef
  have hB := MathlibExt.InformationTheory.MeasurePinsker.abs_sub_le_totalVariationDist
    (μ := ((E n).pke.enc kp.1 (c.eval (A n).gates m 0)).toMeasure)
    (ν := ((E n).evaluate kp.1 c x).toMeasure) (B := B) MeasurableSpace.measurableSet_top
  have h0 : ((E n).pke.enc kp.1 (c.eval (A n).gates m 0)).toMeasure.real B = 0 := by
    rw [measureReal_def,
      PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSpace.measurableSet_top]
    have : ((E n).pke.enc kp.1 (c.eval (A n).gates m 0)).toOuterMeasure B = 0 := by
      rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
      intro y hy hyB
      exact hyB ((E n).fresh_correct kp hkp _ y hy)
    simp [this]
  have key : ((E n).evaluate kp.1 c x).toMeasure.real B ≤ ε n := by
    rw [h0, zero_sub, abs_neg] at hB
    exact (le_abs_self _).trans (hB.trans hd)
  refine le_trans (le_of_eq ?_) key
  rw [winProb, measureReal_def,
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSpace.measurableSet_top,
    ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  congr 2
  ext y
  simp [hBdef]

end CSLibExtTest.Crypto.PPML.CircuitPrivacy
