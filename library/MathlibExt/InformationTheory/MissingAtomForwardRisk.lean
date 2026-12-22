/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.InformationMeasures
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Positivity

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace InformationTheory

-- Select a sample position uniformly. The support of its image consists
-- precisely of the observed letters, independently of their multiplicities.
private lemma empirical_zero_iff {α : Type*} {n : ℕ}
    (x : Fin (n + 1) → α) (a : α) :
    ((PMF.uniformFintype (Fin (n + 1))).map x) a = 0 ↔ ∀ i, x i ≠ a := by
  classical
  let q := (PMF.uniformFintype (Fin (n + 1))).map x
  have seen : a ∈ q.support ↔ ∃ i, x i = a := by
    change a ∈ ((PMF.uniformFintype (Fin (n + 1))).map x).support ↔ _
    rw [PMF.support_map]
    constructor
    · rintro ⟨i, _, hi⟩
      exact ⟨i, hi⟩
    · rintro ⟨i, hi⟩
      refine ⟨i, (PMF.mem_support_iff _ _).2 ?_, hi⟩
      simp [PMF.uniformFintype_apply]
  change q a = 0 ↔ _
  constructor
  · intro hz i hi
    exact ((PMF.mem_support_iff q a).1 (seen.2 ⟨i, hi⟩)) hz
  · intro h
    by_contra hne
    obtain ⟨i, hi⟩ := seen.1 ((PMF.mem_support_iff q a).2 hne)
    exact h i hi

-- Use the nonnegative Pearson sum directly: no subtraction from infinity,
-- and a cell on which both masses vanish contributes zero.
private lemma pearson_top_iff {α : Type*} [Fintype α] (p q : PMF α) :
    (∑ a, ENNReal.ofReal (((p a).toReal - (q a).toReal) ^ 2) / q a) = ∞ ↔
      ∃ a, q a = 0 ∧ p a ≠ 0 := by
  classical
  rw [ENNReal.sum_eq_top]
  constructor
  · rintro ⟨a, _, h⟩
    by_cases hq : q a = 0
    · refine ⟨a, hq, ?_⟩
      intro hp
      simp [hp, hq] at h
    · exact (ENNReal.div_ne_top ENNReal.ofReal_ne_top hq h).elim
  · rintro ⟨a, hq, hp⟩
    refine ⟨a, Finset.mem_univ _, ?_⟩
    have hpos : 0 < ENNReal.ofReal ((p a).toReal ^ 2) :=
      ENNReal.ofReal_pos.2 (sq_pos_of_pos (ENNReal.toReal_pos hp (p.apply_ne_top a)))
    simp only [hq, ENNReal.toReal_zero, sub_zero, div_eq_mul_inv, ENNReal.inv_zero]
    exact ENNReal.mul_top hpos.ne'

private lemma top_integral_of_atom {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (P : Measure Ω) (L : Ω → ℝ≥0∞)
    (w : Ω) (hw : P {w} ≠ 0) (hl : L w = ∞) :
    (∫⁻ x, L x ∂P) = ∞ := by
  classical
  apply top_unique
  calc
    ∞ = ∫⁻ x, ({w} : Set Ω).indicator (fun _ => (∞ : ℝ≥0∞)) x ∂P := by
      rw [lintegral_indicator_const (measurableSet_singleton w), ENNReal.top_mul hw]
    _ ≤ _ := by
      apply lintegral_mono
      intro x
      by_cases h : x = w
      · subst x
        simp [hl]
      · simp [Set.indicator_of_notMem, h]

/-- **Missing source atoms give infinite forward loss for empirical frequencies.**

Draw a positive number of independent observations from a finite law $p$ and
form their empirical distribution. Forward KL and forward Pearson loss are
infinite exactly on words omitting a positive-mass letter. Omitting a specified
letter of mass $s$ has probability $(1-s)^N$ for sample size $N$. If two
distinct letters have positive mass, both nonnegative expected losses are infinite.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*,
author edition of August 16, 2024,
Exercise VI.10(a), p. 665, asks to show infinite forward KL and Pearson loss for
the empirical estimator. The exact samplewise event, omission probability and
non-point-mass condition for the infinite-risk conclusion are derived here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
theorem missing_atom_forward_risk {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (n : ℕ) :
    let q := fun x : Fin (n + 1) → α => (PMF.uniformFintype (Fin (n + 1))).map x
    let P := Measure.pi fun _ : Fin (n + 1) => p.toMeasure
    let K := fun x => klDiv p.toMeasure (q x).toMeasure
    let C := fun x => ∑ a, ENNReal.ofReal (((p a).toReal - (q x a).toReal) ^ 2) / q x a
    let miss := fun x : Fin (n + 1) → α => ∃ a, p a ≠ 0 ∧ ∀ i, x i ≠ a
    (∀ x, (K x = ∞ ↔ miss x) ∧ (C x = ∞ ↔ miss x)) ∧
      (∀ a : α, P {x | ∀ i, x i ≠ a} = (1 - p a) ^ (n + 1)) ∧
      (∀ a b : α, a ≠ b → p a ≠ 0 → p b ≠ 0 →
        (∫⁻ x, K x ∂P) = ∞ ∧ (∫⁻ x, C x ∂P) = ∞) := by
  classical
  intro q P K C miss
  have events (x : Fin (n + 1) → α) :
      (K x = ∞ ↔ miss x) ∧ (C x = ∞ ↔ miss x) := by
    have support :
        (∃ a, q x a = 0 ∧ p a ≠ 0) ↔ miss x := by
      constructor
      · rintro ⟨a, hq, hp⟩
        exact ⟨a, hp, (empirical_zero_iff x a).1 hq⟩
      · rintro ⟨a, hp, hx⟩
        exact ⟨a, (empirical_zero_iff x a).2 hx, hp⟩
    exact ⟨klDiv_toMeasure_eq_top_iff.trans support, (pearson_top_iff p (q x)).trans support⟩
  refine ⟨events, ?_, ?_⟩
  · intro a
    have box : {x : Fin (n + 1) → α | ∀ i, x i ≠ a} =
        Set.univ.pi (fun _ : Fin (n + 1) => ({a} : Set α)ᶜ) := by
      ext x
      simp
    change (Measure.pi fun _ : Fin (n + 1) => p.toMeasure) _ = _
    rw [box, Measure.pi_pi]
    simp only [prob_compl_eq_one_sub (measurableSet_singleton a),
      PMF.toMeasure_apply_singleton p a (measurableSet_singleton a),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro a b hab ha hb
    let w : Fin (n + 1) → α := fun _ => b
    have hw : P {w} = (p b) ^ (n + 1) := by
      change (Measure.pi fun _ : Fin (n + 1) => p.toMeasure) {w} = _
      rw [Measure.pi_singleton]
      simp only [w, PMF.toMeasure_apply_singleton p b (measurableSet_singleton b),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpos : P {w} ≠ 0 := hw.symm ▸ pow_ne_zero _ hb
    have hm : miss w := ⟨a, ha, fun _ => Ne.symm hab⟩
    exact ⟨top_integral_of_atom P K w hpos ((events w).1.2 hm),
      top_integral_of_atom P C w hpos ((events w).2.2 hm)⟩

end InformationTheory
