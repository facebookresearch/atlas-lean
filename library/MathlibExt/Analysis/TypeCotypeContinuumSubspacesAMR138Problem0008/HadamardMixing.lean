/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.TypeCotypeContinuumSubspacesAMR138Problem0008.PrefixSpaces
import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

/-!
# Mixing coordinates in neighboring slots

The permitted incidences are the identity between different slots of one level, appending
a fixed final bit, and the transpose of that operation.
-/

@[expose] public section

namespace MathlibExt.Analysis.TypeCotypeContinuumSubspacesAMR138Problem0008Wanted.SignBlocks

noncomputable section

/-- Orthonormal columns at every level and slot. Distinct slots at level `n`, and any slots
at levels `n` and `n + 1` compared after appending one fixed bit, have absolute row overlaps
at most `160 (n + 1) / √(2^n)`. -/
structure Mixing where
  row : ∀ s : Site, Word s.1 → Word s.1 → ℝ
  orth : ∀ s i j, ∑ k, row s k i * row s k j = if i = j then 1 else 0
  level : ∀ (n : ℕ) (r t : Slot), r ≠ t → ∀ i j,
    |∑ k, row (n, r) i k * row (n, t) j k| ≤ 160 * (n + 1 : ℝ) / Real.sqrt (2 ^ n)
  next : ∀ (n : ℕ) (r t : Slot) (a : Bool) i j,
    |∑ k, row (n, r) i k * row (n + 1, t) j (Fin.snoc k a)| ≤
      160 * (n + 1 : ℝ) / Real.sqrt (2 ^ n)

open Finset BooleanCube
open scoped BigOperators

variable {n : ℕ}

private def walsh (i j : Word n) : ℝ := cubeChi n (univ.filter fun k => j k) i

private lemma walsh_abs (i j : Word n) : |walsh i j| = 1 := by
  apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
  rw [sq_abs, sq, walsh, cubeChi_mul_self, one_pow]

private lemma walsh_gram (i j : Word n) :
    (∑ k, walsh k i * walsh k j) = if i = j then (2 : ℝ) ^ n else 0 := by
  have he : (univ.filter fun k => i k) = (univ.filter fun k => j k) ↔ i = j := by
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    funext k
    have hk := Finset.ext_iff.mp h k
    simpa using hk
  simp only [walsh, sum_cubeChi_mul_cubeChi_eq_ite, he]

private abbrev Seed (n : ℕ) := Fin (Fintype.card (Slot × Word n)) → Bool
private abbrev Old (n : ℕ) := Slot → Word n → Bool → Word n → ℝ
private abbrev Test (n : ℕ) := Slot × Slot × Word n × Word n × Option Bool

private def indexAt (r : Slot) (j : Word n) := Fintype.equivFin (Slot × Word n) (r, j)

private def raw (σ : Seed n) (r : Slot) (i j : Word n) := cubeVal (σ (indexAt r j)) * walsh i j

private lemma raw_abs (σ : Seed n) (r : Slot) (i j : Word n) : |raw σ r i j| = 1 := by
  unfold raw
  cases σ (indexAt r j) <;> simp [walsh_abs]

private def term (v : Old n) (σ : Seed n) : Test n → Word n → ℝ
  | (r, t, i, k, none), j =>
    if r = t then 0 else raw σ r i j * raw σ t k j
  | (r, t, i, k, some b), j => raw σ r i j * v t k b j

private lemma term_abs (v : Old n) (hv : ∀ t k b j, |v t k b j| ≤ 1) (σ : Seed n)
    (z : Test n) (j : Word n) : |term v σ z j| ≤ 1 := by
  rcases z with ⟨r, t, i, k, _ | a⟩
  · rw [term]; split <;> simp [abs_mul, raw_abs]
  · rw [term, abs_mul, raw_abs, one_mul]; exact hv ..

private lemma centered (v : Old n) (z : Test n) :
    (𝔼 σ : Seed n, ∑ j, term v σ z j) = 0 := by
  rcases z with ⟨r, t, i, k, a⟩
  let u : Seed n := fun q => decide (((Fintype.equivFin (Slot × Word n)).symm q).1 = r)
  let g (σ : Seed n) := ∑ j, term v σ (r, t, i, k, a) j
  have he (σ) : g (fun q => σ q ^^ u q) = -g σ := by
    unfold g
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    have h₁ : u (indexAt r j) = true := by simp [u, indexAt]
    have h₂ : raw (fun q => σ q ^^ u q) r i j = -raw σ r i j := by
      dsimp only [raw]; rw [h₁]; cases σ (indexAt r j) <;> simp
    cases a with
    | none =>
      by_cases h : r = t
      · simp [term, h]
      have h₃ : u (indexAt t j) = false := by simp [u, indexAt, Ne.symm h]
      have h₄ : raw (fun q => σ q ^^ u q) t k j = raw σ t k j := by simp [raw, h₃]
      simp [term, h, h₂, h₄]
    | some a => simp [term, h₂]
  have h := expect_flip u g
  simp_rw [he, expect_neg_distrib] at h
  change (𝔼 σ, g σ) = 0
  linarith

private lemma oscillation (v : Old n) (hv : ∀ t k b j, |v t k b j| ≤ 1) (z : Test n)
    (q) (σ τ : Seed n) (h : ∀ p, p ≠ q → σ p = τ p) :
    |(∑ j, term v σ z j) - ∑ j, term v τ z j| ≤ 2 := by
  let j := ((Fintype.equivFin (Slot × Word n)).symm q).2
  rw [← sum_sub_distrib, sum_eq_single_of_mem j (mem_univ _)]
  · exact (abs_sub _ _).trans ((add_le_add (term_abs v hv σ z j) (term_abs v hv τ z j)).trans_eq
      (by norm_num))
  intro l _ hl
  have h₁ (t : Slot) : indexAt t l ≠ q := by
    intro e
    apply hl
    dsimp [j]
    rw [← e]
    simp [indexAt]
  have h₂ (t : Slot) (k) : raw σ t k l = raw τ t k l := by rw [raw, raw, h _ (h₁ t)]
  rcases z with ⟨r, t, i, k, _ | a⟩ <;> simp [term, h₂]

private def limitAt (n : ℕ) := 80 * (n + 1 : ℝ) * Real.sqrt (2 ^ n)

private lemma enough (n : ℕ) :
    2 * (Fintype.card (Test n) : ℝ) < Real.exp
      (2 * (limitAt n) ^ 2 / ∑ _i : Fin (Fintype.card (Slot × Word n)), (2 : ℝ) ^ 2) := by
  have hslot : Fintype.card Slot = 8 := by decide
  have hd : Fintype.card (Word n) = 2 ^ n := by simp [Word]
  simp only [limitAt, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, Fintype.card_prod,
    Test, Fintype.card_option, Fintype.card_bool, hslot, hd, mul_pow,
    Real.sq_sqrt (by positivity : 0 ≤ (2 : ℝ) ^ n)]
  push_cast
  have h₁ : 2 * ((8 : ℝ) * (8 * (2 ^ n * (2 ^ n * 3)))) < 2 ^ (2 * n + 9) := by
    rw [pow_add, mul_comm 2 n, pow_mul]
    linarith only [show 0 < ((2 : ℝ) ^ n) ^ 2 by positivity]
  refine h₁.trans_le ?_
  apply le_trans (pow_le_pow_left₀ (by norm_num) (show (2 : ℝ) ≤ Real.exp 1 by
    linarith [Real.add_one_le_exp 1]) (2 * n + 9))
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  push_cast
  field_simp
  nlinarith

private lemma choose_raw (v : Old n) (hv : ∀ t k b j, |v t k b j| ≤ 1) :
    ∃ σ : Seed n, ∀ z : Test n, |∑ j, term v σ z j| ≤ limitAt n := by
  obtain ⟨σ, hσ⟩ := finite_choice (univ : Finset (Test n))
    (fun z (σ : Seed n) => ∑ j, term v σ z j) (fun _ => 2) (fun _ => by norm_num)
    (limitAt n) (by unfold limitAt; positivity) (by rw [card_univ]; exact enough n)
    (fun z _ => oscillation v hv z)
  exact ⟨σ, fun z => by simpa only [centered, sub_zero] using (hσ z (mem_univ _)).le⟩

private def past (σ : Seed n) : Old (n + 1) := fun t k b j =>
  if j (Fin.last n) = b then raw σ t (Fin.init k) (Fin.init j) else 0

private lemma past_le (σ : Seed n) : ∀ t k b j, |past σ t k b j| ≤ 1 := by
  intro t k b j
  unfold past
  split <;> simp [raw_abs]

private def seed : ∀ n, Seed n
  | 0 => (choose_raw (n := 0) (fun _ _ _ _ => 0) (by intros; simp)).choose
  | k + 1 => (choose_raw (past (seed k)) (past_le (seed k))).choose

private lemma lateral (n : ℕ) (r t : Slot) (h : r ≠ t) (i k : Word n) :
    |∑ j, raw (seed n) r i j * raw (seed n) t k j| ≤ limitAt n := by
  have he (v : Old n) (hv) :
      |∑ j, raw (choose_raw v hv).choose r i j * raw (choose_raw v hv).choose t k j| ≤
      limitAt n := by
    simpa only [term, h, ↓reduceIte] using (choose_raw v hv).choose_spec (r, t, i, k, none)
  cases n with
  | zero => exact he (fun _ _ _ _ => 0) (by intros; simp)
  | succ n => exact he (past (seed n)) (past_le _)

private lemma vertical (n : ℕ) (r t : Slot) (b : Bool) (i : Word n) (k : Word (n + 1)) :
    |∑ j, raw (seed n) r i j * raw (seed (n + 1)) t k (Fin.snoc j b)| ≤ limitAt (n + 1) := by
  have h := (choose_raw (past (seed n)) (past_le _)).choose_spec (t, r, k, Fin.snoc i b, some b)
  change |∑ j, term (past (seed n)) (seed (n + 1)) (t, r, k, Fin.snoc i b, some b) j| ≤ _ at h
  rw [← (Fin.snocEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp
    (term (past (seed n)) (seed (n + 1)) (t, r, k, Fin.snoc i b, some b)),
    Fintype.sum_prod_type_right] at h
  simpa [term, Fin.snocEquiv, past, mul_ite, mul_comm] using h

private lemma raw_gram (n : ℕ) (r : Slot) (i j : Word n) :
    ∑ k, raw (seed n) r k i * raw (seed n) r k j = if i = j then (2 : ℝ) ^ n else 0 := by
  unfold raw
  simp_rw [mul_mul_mul_comm (cubeVal _) (walsh _ _) (cubeVal _) (walsh _ _), ← mul_sum, walsh_gram]
  split
  · subst j; rw [cubeVal_mul_self, one_mul]
  · exact mul_zero _

/-- There are orthogonal matrices with the same-level and adjacent-level overlap bounds
of `Mixing`. The construction chooses signs on the columns of Walsh matrices. -/
theorem exists_mixing : Nonempty Mixing := by
  refine ⟨⟨fun s i j => raw (seed s.1) s.2 i j / Real.sqrt (2 ^ s.1), ?_, ?_, ?_⟩⟩
  · rintro ⟨n, r⟩ i j
    simp only [div_mul_div_comm, ← sum_div, raw_gram, Real.mul_self_sqrt
      (by positivity : 0 ≤ (2 : ℝ) ^ n)]
    split <;> simp
  · intro n r t h i j
    simp only [div_mul_div_comm, ← sum_div, abs_div, abs_of_pos
      (by positivity : 0 < Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt (2 ^ n))]
    refine (div_le_div_of_nonneg_right (lateral n r t h i j) (by positivity)).trans ?_
    unfold limitAt
    field_simp
    linarith
  · intro n r t a i j
    simp only [div_mul_div_comm, ← sum_div, abs_div, abs_of_pos (by positivity :
      0 < Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt (2 ^ (n + 1)))]
    refine (div_le_div_of_nonneg_right (vertical n r t a i j) (by positivity)).trans ?_
    unfold limitAt
    push_cast
    field_simp
    linarith

end
end MathlibExt.Analysis.TypeCotypeContinuumSubspacesAMR138Problem0008Wanted.SignBlocks
