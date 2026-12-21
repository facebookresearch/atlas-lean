/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.HillGeneNetworkSmallGain
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tests for the Hill-network small-gain criterion

A single mRNA and a single protein with activation and positive translation
give a feedback loop with equilibrium at the origin.
-/

open Matrix
open WantedExt.Biology.HillGeneNetworkSmallGainWanted

private abbrev State := Fin 1 ⊕ Fin 1 → ℝ

private abbrev decay : Fin 1 → ℝ := fun _ => 2

private abbrev strength : Fin 1 → Fin 1 → ℝ := fun _ _ => 1

private abbrev mode : Fin 1 → Fin 1 → GeneRegulation := fun _ _ => .activation

private abbrev translation : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => 1

private noncomputable abbrev field : State → State :=
  geneField decay decay strength mode translation 1 1

private lemma sector_one : IsSectorBound (hillActivation 1 1) 1 := by
  intro p e hp hpe
  have hprod : 1 ≤ (1 + (p + e)) * (1 + p) := by
    nlinarith [mul_nonneg hp hpe]
  have hden : 0 < (1 + (p + e)) * (1 + p) := by linarith
  have hdiff : hillActivation 1 1 (p + e) - hillActivation 1 1 p =
      e / ((1 + (p + e)) * (1 + p)) := by
    have hr (x : ℝ) : x.rpow 1 = x := Real.rpow_one x
    simp only [hillActivation, div_one, hr]
    field_simp [show 1 + p ≠ 0 by linarith, show 1 + (p + e) ≠ 0 by linarith]
    ring
  rw [hdiff, one_mul, one_mul, div_mul_eq_mul_div, ← sq, abs_div, abs_of_pos hden]
  exact ⟨div_nonneg (sq_nonneg _) hden.le, div_le_self (sq_nonneg _) hprod,
    div_le_self (abs_nonneg _) hprod⟩

private lemma field_zero : field 0 = 0 := by
  ext s
  have hz : (fun _ : Fin 1 => (0 : ℝ)) = 0 := rfl
  cases s <;>
    simp [field, geneField, hillActivation, repressorOffset, closedLoopOffset, hz]

private lemma identity_certificate :
    IsSmallGainCertificate decay decay strength mode translation 1
      (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) := by
  refine ⟨isSymm_one, PosDef.one, ?_⟩
  simp only [Matrix.one_mul, Matrix.mul_one]
  let Q : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    fun i j => if i = j then 3 else -1
  have hQ : -((closedLoopA decay decay translation)ᵀ +
      closedLoopA decay decay translation + closedLoopB strength mode *
      (closedLoopB strength mode)ᵀ + (1 : ℝ) ^ 2 • ((closedLoopC 1 1)ᵀ *
      closedLoopC 1 1)) = Q := by
    ext (i | i) (j | j) <;>
      have hi : i = 0 := Subsingleton.elim _ _ <;>
      have hj : j = 0 := Subsingleton.elim _ _ <;>
      subst i <;> subst j <;>
      norm_num [Q, closedLoopA, closedLoopB, closedLoopC, regulationMatrix, strength, mode,
        translation, decay, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one]
  rw [hQ]
  refine PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · change Qᴴ = Q
    ext i j
    change (if j = i then (3 : ℝ) else -1) = (if i = j then 3 else -1)
    rcases eq_or_ne i j with rfl | h
    · rfl
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
  · intro v hv
    let a := v (Sum.inl 0)
    let b := v (Sum.inr 0)
    change 0 < star v ⬝ᵥ (Q *ᵥ v)
    have he : star v ⬝ᵥ (Q *ᵥ v) = 2 * a ^ 2 + 2 * b ^ 2 + (a - b) ^ 2 := by
      simp [a, b, Q, mulVec, dotProduct, Fintype.sum_sum_type]
      ring
    rw [he]
    by_cases ha : a = 0
    · have hb : b ≠ 0 := by
        intro hb
        apply hv
        ext (i | j)
        · simpa [a, show i = 0 from Subsingleton.elim _ _] using ha
        · simpa [b, show j = 0 from Subsingleton.elim _ _] using hb
      nlinarith only [sq_nonneg a, sq_pos_of_ne_zero hb, sq_nonneg (a - b)]
    · nlinarith only [sq_pos_of_ne_zero ha, sq_nonneg b, sq_nonneg (a - b)]

private lemma criterion :
    0 < (1 : ℝ) ∧ (closedLoopA decay decay translation).IsHurwitz ∧
    (∀ x : ℝ → State, (∀ t, 0 ≤ t → HasDerivAt x (field (x t)) t) →
      (∀ s, 0 ≤ x 0 s) → ∀ t, 0 ≤ t → ∀ s, 0 ≤ x t s) ∧
    ((∃ P, IsSmallGainCertificate decay decay strength mode translation 1 P) ↔
      HasStrictFrequencyGainBound decay decay strength mode translation 1) ∧
    ((∃ P, IsSmallGainCertificate decay decay strength mode translation 1 P) →
      (∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ x : ℝ → State,
        (∀ t, 0 ≤ t → HasDerivAt x (field (x t)) t) → (∀ s, 0 ≤ x 0 s) →
        ∀ t, 0 ≤ t → ‖x t - 0‖ ≤ K * Real.exp (-(c * t)) * ‖x 0 - 0‖) ∧
      ∀ y : State, field y = 0 → (∀ s, 0 ≤ y s) → y = 0) :=
  small_gain_criterion_hill_gene_network decay decay strength mode translation 1 1 1 0
    (fun _ => by norm_num [decay]) (fun _ => by norm_num [decay])
    (fun _ _ => by norm_num [strength]) (fun _ _ => by norm_num [translation])
    (by norm_num) (by norm_num) sector_one field_zero (fun _ => le_rfl)

example : 0 < (1 : ℝ) ∧ (closedLoopA decay decay translation).IsHurwitz :=
  ⟨criterion.1, criterion.2.1⟩

example (x : ℝ → State) (hx : ∀ t, 0 ≤ t → HasDerivAt x (field (x t)) t)
    (hx₀ : ∀ s, 0 ≤ x 0 s) (t : ℝ) (ht : 0 ≤ t) : ∀ s, 0 ≤ x t s :=
  criterion.2.2.1 x hx hx₀ t ht

example : HasStrictFrequencyGainBound decay decay strength mode translation 1 :=
  criterion.2.2.2.1.mp ⟨1, identity_certificate⟩

example (h : HasStrictFrequencyGainBound decay decay strength mode translation 1) :
    ∃ P, IsSmallGainCertificate decay decay strength mode translation 1 P :=
  criterion.2.2.2.1.mpr h

example : ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ (x : ℝ → State),
    (∀ t, 0 ≤ t → HasDerivAt x (field (x t)) t) → (∀ s, 0 ≤ x 0 s) →
    ∀ t, 0 ≤ t → ‖x t‖ ≤ K * Real.exp (-(c * t)) * ‖x 0‖ := by
  simpa only [sub_zero] using (criterion.2.2.2.2 ⟨1, identity_certificate⟩).1

example (y : State) (hy : field y = 0) (hy₀ : ∀ s, 0 ≤ y s) : y = 0 :=
  (criterion.2.2.2.2 ⟨1, identity_certificate⟩).2 y hy hy₀
