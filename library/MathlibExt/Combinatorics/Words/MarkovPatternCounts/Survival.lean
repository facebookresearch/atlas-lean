/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.MarkovPatternCounts.Model
import Mathlib.Tactic.Linarith

/-! # Survival identities for the weighted finite-word laws -/

open PowerSeries
open MathlibExt.Combinatorics.Words.PatternOccurrenceMoments

@[expose] public section

namespace MathlibExt.Combinatorics.Words.MarkovPatternCounts

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem markovProb_append {W : Type*} (π : W → ℝ) (P : W → W → ℝ) {n : ℕ}
    (w : Fin (n + 1) → W) (a : W) :
    markovProb π P (Fin.snoc (α := fun _ => W) w a) = markovProb π P w * P (w (Fin.last n)) a := by
  simp only [markovProb]
  rw [Fin.prod_univ_castSucc]
  have h0 : Fin.snoc (α := fun _ => W) w a 0 = w 0 := by
    change Fin.snoc (α := fun _ => W) w a (Fin.castSucc (0 : Fin (n + 1))) = w 0
    exact Fin.snoc_castSucc ..
  have hprod :
      (∏ i : Fin n, P (Fin.snoc (α := fun _ => W) w a i.castSucc.castSucc)
          (Fin.snoc (α := fun _ => W) w a i.castSucc.succ)) =
        ∏ i : Fin n, P (w i.castSucc) (w i.succ) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fin.snoc_castSucc]
    have he : i.castSucc.succ = i.succ.castSucc := rfl
    rw [he, Fin.snoc_castSucc]
  have hlast : (Fin.last n).succ = Fin.last (n + 1) := rfl
  rw [h0, hprod, Fin.snoc_castSucc, hlast, Fin.snoc_last, mul_assoc]

/-- Dropping the last letter preserves the mass of any event on the remaining prefix.

Source: M. Régnier and W. Szpankowski, [*On Pattern Frequency Occurrences in a Markovian Sequence*](https://doi.org/10.1007/PL00009244), Algorithmica 22 (1998), Lemma 3.1, proof of Eq. (40).

The general finite-prefix identity follows by summing out the last transition. -/
theorem wordMass_init {π : V → ℝ} {P : V → V → ℝ} (h : IsStationaryChain π P) {n : ℕ}
    (E : (Fin n → V) → Prop) : wordMass π P (fun w : Fin (n + 1) → V => E (Fin.init w)) =
      wordMass π P E := by
  classical
  unfold wordMass
  cases n with
  | zero =>
    let w₀ : Fin 0 → V := fun i => Fin.elim0 i
    have hw (w : Fin 1 → V) : Fin.init w = w₀ := Subsingleton.elim _ _
    simp_rw [hw]
    conv_rhs => rw [Fintype.sum_unique]
    change (∑ w : Fin 1 → V, if E w₀ then markovProb π P w else 0) =
      if E w₀ then 1 else 0
    by_cases he : E w₀
    · simp only [he, ite_true, markovProb, Fin.prod_univ_zero, mul_one]
      exact (Fintype.sum_equiv (Equiv.funUnique (Fin 1) V) _ _ (fun _ => rfl)).trans h.pi_sum
    · simp [he]
  | succ n =>
    rw [← Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (n + 2) => V)) _ _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [Fin.snocEquiv_apply, Fin.init_snoc, markovProb_append]
    by_cases he : E w
    · have hrow (i : V) : ∑ j, P i j = 1 :=
        (Matrix.mem_rowStochastic_iff_sum.mp h.stochastic).2 i
      simp only [he, ite_true, ← Finset.mul_sum, hrow, mul_one]
    · simp [he]

private theorem matchAt_snoc {W : Type*} {m n i : ℕ} (H : Fin m → W) (w : Fin n → W) (a : W)
    (hi : i + m ≤ n) : matchAt H (Fin.snoc (α := fun _ => W) w a) i ↔ matchAt H w i := by
  unfold matchAt
  simp only [hi, true_and, show i + m ≤ n + 1 by omega]
  constructor
  · intro h j hj
    have hh := h j (by omega)
    change Fin.snoc (α := fun _ => W) w a (⟨i + j, hj⟩ : Fin n).castSucc = H j at hh
    rwa [Fin.snoc_castSucc] at hh
  · intro h j hj
    have hj' : i + j < n := by have := j.isLt; omega
    change Fin.snoc (α := fun _ => W) w a (⟨i + j, hj'⟩ : Fin n).castSucc = H j
    rw [Fin.snoc_castSucc]
    exact h j hj'

private instance {m n : ℕ} (H : Fin m → V) (w : Fin n → V) (i : ℕ) :
    Decidable (matchAt H w i) := by unfold matchAt; infer_instance

omit [Fintype V] in
private theorem occurrences_eq_filter {m n : ℕ} (H : Fin m → V) (w : Fin n → V) :
    occurrences H w = ((Finset.range (n + 1 - m)).filter fun i => matchAt H w i).card := by
  classical
  unfold occurrences
  congr 1
  apply Finset.filter_congr
  intro i hi
  have hi' := Finset.mem_range.mp hi
  simp only [matchAt, show i + m ≤ n by omega, true_and]

omit [Fintype V] in
private theorem occurrences_snoc {m n : ℕ} (H : Fin (m + 1) → V) (w : Fin n → V) (a : V) :
    occurrences H (Fin.snoc w a) = occurrences H w +
      if matchAt H (Fin.snoc w a) (n - m) then 1 else 0 := by
  classical
  simp only [occurrences_eq_filter]
  by_cases hm : m ≤ n
  · have he : n + 1 + 1 - (m + 1) = (n + 1 - (m + 1)) + 1 := by omega
    rw [he]
    have hr (k : ℕ) : Finset.range (k + 1) = insert k (Finset.range k) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert]
      omega
    rw [hr, Finset.filter_insert]
    have hf : ((Finset.range (n + 1 - (m + 1))).filter
        fun i => matchAt H (Fin.snoc w a) i) =
        ((Finset.range (n + 1 - (m + 1))).filter fun i => matchAt H w i) := by
      apply Finset.filter_congr
      intro i hi
      have hi' := Finset.mem_range.mp hi
      exact matchAt_snoc H w a (by omega)
    rw [hf, show n + 1 - (m + 1) = n - m by omega]
    split_ifs with ht
    · rw [Finset.card_insert_of_notMem (fun ha => (Nat.lt_irrefl _)
        (Finset.mem_range.mp (Finset.mem_filter.mp ha).1))]
    · exact (Nat.add_zero _).symm
  · have h₀ : n + 1 - (m + 1) = 0 := by omega
    have h₁ : n + 1 + 1 - (m + 1) = 0 := by omega
    have h₂ : ¬ matchAt H (Fin.snoc w a) (n - m) := fun h => by have := h.1; omega
    simp [h₀, h₁, h₂]

omit [DecidableEq V] in
private theorem mass_partition (π : V → ℝ) (P : V → V → ℝ) {n : ℕ}
    (A B D : (Fin n → V) → Prop) (h : ∀ w, A w ↔ B w ∨ D w)
    (hd : ∀ w, B w → ¬ D w) : wordMass π P A = wordMass π P B + wordMass π P D := by
  classical
  unfold wordMass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hb : B w
  · simp [h w, hb, hd w hb]
  · by_cases hz : D w <;> simp [h w, hb, hz]

private theorem avoidance_step {π : V → ℝ} {P : V → V → ℝ} (h : IsStationaryChain π P)
    {m : ℕ} (H : Fin (m + 1) → V) (n : ℕ) :
    coeff n (countSeries π P H 0) =
      coeff (n + 1) (countSeries π P H 0) + coeff (n + 1) (firstEndSeries π P H) := by
  simp only [countSeries, firstEndSeries, coeff_mk]
  rw [← wordMass_init h (fun w : Fin n → V => occurrences H w = 0)]
  apply mass_partition
  · intro w
    have hh := occurrences_snoc H (Fin.init w) (w (Fin.last n))
    rw [Fin.snoc_init_self] at hh
    rw [show n + 1 - (m + 1) = n - m by omega]
    by_cases he : matchAt H w (n - m) <;> simp [he] at hh ⊢ <;> omega
  · intro w h₀ h₁
    omega

/-- Zero occurrences is survival of the first hit: `T^(0)(z)=(1-R(z))/(1-z)`.
The assertion is for the actual stationary finite-word law, including empty text.

Source: M. Régnier and W. Szpankowski, [*On Pattern Frequency Occurrences in a Markovian Sequence*](https://doi.org/10.1007/PL00009244), Algorithmica 22 (1998), §3.2, zero-count discussion after Lemma 3.1.

Appending one letter either preserves avoidance or creates a first hit at the new endpoint. -/
theorem zero_count_survival {π : V → ℝ} {P : V → V → ℝ} (h : IsStationaryChain π P)
    {m : ℕ} (H : Fin (m + 1) → V) :
    countSeries π P H 0 = (1 - firstEndSeries π P H) * invOne (1 - X) := by
  classical
  have hmul : countSeries π P H 0 * (1 - X) = 1 - firstEndSeries π P H := by
    apply PowerSeries.ext
    intro n
    rw [mul_comm _ (1 - X), sub_mul, one_mul, map_sub, map_sub]
    cases n with
    | zero =>
      simp only [coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_X, zero_mul, sub_zero,
        map_one]
      rw [← coeff_zero_eq_constantCoeff_apply (countSeries π P H 0),
        ← coeff_zero_eq_constantCoeff_apply (firstEndSeries π P H)]
      simp [countSeries, firstEndSeries, wordMass, occurrences, matchAt, markovProb]
    | succ n =>
      rw [coeff_succ_X_mul, coeff_one, ite_eq_right (Nat.succ_ne_zero n), zero_sub]
      linarith [avoidance_step h H n]
  have hi : (1 - X : PowerSeries ℝ) * invOne (1 - X) = 1 :=
    mul_invOfUnit _ _ (by simp)
  calc
    _ = countSeries π P H 0 * ((1 - X) * invOne (1 - X)) := by rw [hi, mul_one]
    _ = _ := by rw [← mul_assoc, hmul]

/-- The conditional gap survival and first next gap satisfy `U(z)(1-z)=1-M(z)`.

Source: M. Régnier and W. Szpankowski, [*On Pattern Frequency Occurrences in a Markovian Sequence*](https://doi.org/10.1007/PL00009244), Algorithmica 22 (1998), Lemma 3.1, Eq. (40).

This follows by appending a letter while keeping the initial occurrence fixed. -/
theorem gap_survival_relation {π : V → ℝ} {P : V → V → ℝ} (h : IsStationaryChain π P)
    {m : ℕ} (H : Fin (m + 1) → V) (hp : 0 < markovProb π P H) :
    gapSurvivalSeries π P H * (1 - X) = 1 - gapSeries π P H := by
  let mass := markovProb π P H
  have hm₀ : mass ≠ 0 := ne_of_gt hp
  have step (n : ℕ) :
      coeff n (gapSurvivalSeries π P H) =
        coeff (n + 1) (gapSurvivalSeries π P H) + coeff (n + 1) (gapSeries π P H) := by
    simp only [gapSurvivalSeries, gapSeries, coeff_mk, Nat.succ_ne_zero, ite_false]
    rw [← add_div, ← wordMass_init h (fun w : Fin (m + 1 + n) → V =>
      matchAt H w 0 ∧ occurrences H w = 1)]
    congr 1
    apply mass_partition
    · intro w
      have hc := occurrences_snoc H (Fin.init w) (w (Fin.last (m + 1 + n)))
      rw [Fin.snoc_init_self, show m + 1 + n - m = n + 1 by omega] at hc
      have hstart := matchAt_snoc H (Fin.init w) (w (Fin.last (m + 1 + n)))
        (i := 0) (by omega)
      rw [Fin.snoc_init_self] at hstart
      rw [← hstart]
      by_cases hs : matchAt H w 0
      · have hn : 0 < occurrences H (Fin.init w) := by
          rw [occurrences_eq_filter, Finset.card_pos]
          exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hstart.mp hs⟩⟩
        by_cases ht : matchAt H w (n + 1) <;> simp [hs, ht] at hc ⊢ <;> omega
      · simp [hs]
    · intro w h₁ h₂
      have ha := h₁.2
      have hb := h₂.2.2
      omega
  apply PowerSeries.ext
  intro n
  rw [mul_comm _ (1 - X), sub_mul, one_mul, map_sub, map_sub]
  cases n with
  | zero =>
    simp only [coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_X, zero_mul,
      sub_zero, map_one]
    rw [← coeff_zero_eq_constantCoeff_apply (gapSurvivalSeries π P H),
      ← coeff_zero_eq_constantCoeff_apply (gapSeries π P H)]
    have hit : wordMass π P (fun w : Fin (m + 1) → V => matchAt H w 0 ∧ occurrences H w = 1) =
        markovProb π P H := by
      have h₀ := coeff_firstEnd_at_length π P H
      simpa only [firstEndSeries, coeff_mk, Nat.sub_self, and_comm] using h₀
    simp only [gapSeries, gapSurvivalSeries, coeff_mk, Nat.add_zero, ite_true, hit, sub_zero]
    exact div_self hm₀
  | succ n =>
    rw [coeff_succ_X_mul, coeff_one, ite_eq_right (Nat.succ_ne_zero n), zero_sub]
    linarith [step n]

end MathlibExt.Combinatorics.Words.MarkovPatternCounts
