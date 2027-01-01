/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.AmplifierInitialization
public import Domains.Biology.Ecology.DeathBirthMoran
import Domains.Biology.Ecology.DeathBirthWeakSelection
import MathlibExt.Probability.MarkovChain.AbsorptionProbability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transience of death-Birth amplification

On the complete graph a potential of the mutant count is harmonic: swapping the parent
and vacancy cancels the expected change for each pair. A missing edge reduces the average
out-degree enough for the degree bound to fall below this benchmark at high fitness.
-/

namespace Domains.Biology.Ecology.DeathBirthMoran.Transient

open Finset
open AmplifierInitialization (completeWeights)

variable {n : ℕ} {r : ℝ}

private noncomputable def potential (n : ℕ) (r : ℝ) (k : ℕ) : ℝ :=
  n - r⁻¹ ^ k * (n + (r - 1) * k)

private lemma increment (n k : ℕ) (hr : 0 < r) :
    potential n r (k + 1) - potential n r k =
      r⁻¹ ^ (k + 1) * (r - 1) * (n + (r - 1) * k - 1) := by
  simp only [potential, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp
  ring

private lemma denominator (r : ℝ) (S : Finset (Fin n)) (v : Fin n) :
    (∑ u, completeWeights n u v * fitness r S u) = n + (r - 1) * S.card - fitness r S v := by
  have h (u : Fin n) : completeWeights n u v * fitness r S u =
      (1 + if u ∈ S then r - 1 else 0) - (if u = v then fitness r S u else 0) := by
    unfold completeWeights fitness
    split_ifs <;> ring
  simp only [h, sum_sub_distrib, sum_add_distrib, sum_ite_mem, univ_inter, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, sum_ite_eq', mem_univ, ite_true, mul_one]
  ring

private noncomputable def changeTerm (r : ℝ) (S : Finset (Fin n)) (u v : Fin n) : ℝ :=
  completeWeights n u v * fitness r S u / (∑ i, completeWeights n i v * fitness r S i) *
    (potential n r (replace S u v).card - potential n r S.card)

private lemma complete_nonneg (i j : Fin n) : 0 ≤ completeWeights n i j := by
  unfold completeWeights
  split <;> simp

private lemma crossing (hr : 0 < r) {S : Finset (Fin n)} {u v : Fin n}
    (hu : u ∈ S) (hv : v ∉ S) : changeTerm r S u v = -changeTerm r S v u := by
  have hne : u ≠ v := ne_of_mem_of_not_mem hu hv
  have hw := complete_nonneg (n := n)
  have up := sum_mul_fitness_pos hw hr (v := v) ⟨u, by simp [completeWeights, hne]⟩ S
  have down := sum_mul_fitness_pos hw hr (v := u) ⟨v, by simp [completeWeights, hne.symm]⟩ S
  rw [denominator, fitness, ite_eq_right hv] at up
  rw [denominator, fitness, ite_eq_left hu] at down
  have dec : potential n r S.card - potential n r (S.erase u).card =
      r⁻¹ ^ S.card * (r - 1) * (n + (r - 1) * S.card - r) := by
    have h := increment n (S.erase u).card hr
    rw [card_erase_add_one hu, card_erase_of_mem hu, Nat.cast_sub (card_pos.mpr ⟨u, hu⟩),
      Nat.cast_one] at h
    rw [card_erase_of_mem hu, h]
    ring
  unfold changeTerm
  rw [denominator, denominator]
  simp only [completeWeights, hne, hne.symm, ite_false, fitness, hu, hv, ite_true, one_mul,
    replace, card_insert_of_notMem hv, increment n S.card hr, ← neg_sub (potential n r S.card), dec]
  rw [pow_succ]
  field_simp

private lemma harmonic (hr : 0 < r)
    (hp : transitionMatrix (completeWeights n) r ∈ Matrix.rowStochastic ℝ (Finset (Fin n)))
    (S : Finset (Fin n)) : potential n r S.card =
      ∑ T, transitionMatrix (completeWeights n) r S T * potential n r T.card := by
  have skew (u v : Fin n) : changeTerm r S u v = -changeTerm r S v u := by
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · simp [changeTerm, replace, hu, hv, insert_eq_of_mem]
    · exact crossing hr hu hv
    · rw [crossing hr hv hu, neg_neg]
    · simp [changeTerm, replace, hu, hv, erase_eq_of_notMem]
  have hsum : (∑ v, ∑ u, changeTerm r S u v) = 0 := by
    apply neg_eq_self.mp
    conv_lhs => rw [sum_comm]
    simp only [← sum_neg_distrib]
    exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => (skew u v).symm
  have h := sum_transitionMatrix_mul (completeWeights n) r S
    (fun T => potential n r T.card - potential n r S.card)
  change _ = _ * ∑ v, ∑ u, changeTerm r S u v at h
  rw [hsum, mul_zero] at h
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, Matrix.sum_row_of_mem_rowStochastic hp,
    one_mul, sub_eq_zero] at h
  exact h.symm

private lemma complete_formula (hn : 2 ≤ n) (hr : 0 < r) (hr₁ : r ≠ 1) :
    fixationProb (completeWeights n) r =
      (1 - 1 / (n : ℝ)) * ((1 - 1 / r) / (1 - (1 / r) ^ (n - 1))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_fin]
    exact hn)
  have hW := complete_nonneg (n := n)
  have hin (v : Fin n) : ∃ u, 0 < completeWeights n u v := by
    obtain ⟨u, hu⟩ := exists_ne v
    exact ⟨u, by simp [completeWeights, hu]⟩
  have hsymm : (completeWeights n).IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, completeWeights, eq_comm]
  have hconn : (SimpleGraph.fromRel fun i j => 0 < completeWeights n i j).Connected := by
    have h : (SimpleGraph.fromRel fun i j => 0 < completeWeights n i j) = ⊤ := by
      ext i j
      by_cases he : i = j <;> simp [SimpleGraph.fromRel_adj, completeWeights, he]
    rw [h]
    exact SimpleGraph.connected_top
  have hp := transitionMatrix_mem_rowStochastic hW hr hin
  let B := ({∅, univ} : Set (Finset (Fin n)))
  have reach (S) (hS : S ∉ B) :
      ∃ m, ∃ T ∈ B, 0 < (transitionMatrix (completeWeights n) r ^ m) S T := by
    obtain ⟨m, hm⟩ := DeathBirthWeakSelection.exists_pow_transitionMatrix_pos hn hW hsymm hconn hr
      (S := S) (nonempty_iff_ne_empty.mpr fun h => hS (Or.inl h))
    exact ⟨m, univ, Or.inr rfl, hm⟩
  have heq (S : Finset (Fin n)) :
      potential n r S.card = fixationProbFrom (completeWeights n) r S * potential n r n := by
    refine Matrix.eq_of_harmonic hp reach (f := fun T => potential n r T.card)
      (g := fun T => fixationProbFrom (completeWeights n) r T * potential n r n)
      (fun T _ => harmonic hr hp T) ?_ ?_ S
    · intro T _
      rw [fixationProbFrom_eq_sum hW hr hin T, sum_mul]
      simp only [mul_assoc]
    · rintro T (rfl | rfl)
      · rw [fixationProbFrom_empty hW hr hin]
        simp [potential]
      · rw [fixationProbFrom_univ hW hr hin]
        simp
  have hall : potential n r n = n * (1 - r⁻¹ ^ (n - 1)) := by
    have hpow : r⁻¹ ^ n = r⁻¹ ^ (n - 1) * r⁻¹ := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    rw [potential, hpow]
    field_simp
    ring
  have hne : 1 - r⁻¹ ^ (n - 1) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have he := (pow_eq_one_iff_of_nonneg (inv_pos.mpr hr).le (by omega : n - 1 ≠ 0)).mp h.symm
    exact hr₁ (inv_eq_one.mp he)
  have hsingle (v : Fin n) : fixationProbFrom (completeWeights n) r {v} =
      potential n r 1 / (n * (1 - r⁻¹ ^ (n - 1))) := by
    rw [eq_div_iff (mul_ne_zero hn'.ne' hne)]
    simpa only [card_singleton, hall] using (heq {v}).symm
  simp only [fixationProb, hsingle, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    potential, Nat.cast_one, pow_one, one_div]
  field_simp
  ring

-- Count ordered edges before casting: strict inequality then costs at least one edge.
private lemma degree_gap (hn : 2 ≤ n) {W : Matrix (Fin n) (Fin n) ℝ}
    (hloop : ∀ i, W i i = 0) (hmiss : ∃ i j, i ≠ j ∧ W i j = 0) :
    1 ≤ (n : ℝ) * (n - 1 - averageOutDegree W) := by
  let row := fun i => univ.filter (fun j => 0 < W i j)
  have hsub (i) : row i ⊆ univ.erase i := by
    intro j hj
    exact mem_erase.mpr ⟨fun h => by simpa [h, hloop] using (mem_filter.mp hj).2, mem_univ _⟩
  obtain ⟨i, j, hij, hw⟩ := hmiss
  have hs : row i ⊂ univ.erase i := (ssubset_iff_of_subset (hsub i)).mpr
    ⟨j, mem_erase.mpr ⟨hij.symm, mem_univ _⟩, by simp [row, hw]⟩
  have hl : (∑ k, (row k).card) < ∑ k : Fin n, (univ.erase k).card :=
    sum_lt_sum (fun k _ => card_le_card (hsub k)) ⟨i, mem_univ _, card_lt_card hs⟩
  have hc : (∑ k, (row k).card) + 1 ≤ n * (n - 1) := by
    simpa [card_erase_of_mem] using Nat.succ_le_of_lt hl
  have hreal := (Nat.cast_le (α := ℝ)).mpr hc
  push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at hreal
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [averageOutDegree, Fintype.card_fin, mul_sub, mul_div_cancel₀ _ hn']
  unfold row at hreal
  linarith

private lemma threshold {d N r : ℝ} (hN : 2 ≤ N) (hd : 0 ≤ d) (gap : 1 ≤ N * (N - 1 - d))
    (hr : 2 * N ^ 2 < r) : d * r / (d * r + d + r - 1) < (1 - 1 / N) * (1 - 1 / r) := by
  have h : 0 < N := by linarith
  have hr₁ : 1 < r := by nlinarith
  have hr₀ : 0 < r := by linarith
  have den : 0 < d * r + d + r - 1 := by nlinarith
  have gap' : 0 < N - 1 - d := pos_of_mul_pos_right (by linarith : 0 < N * (N - 1 - d)) h.le
  have big : 2 * N < (N - 1 - d) * r := by
    nlinarith [mul_le_mul_of_nonneg_left gap h.le, mul_pos gap' (sub_pos.mpr hr)]
  have small : (N - 1) * (d - 1) < 2 * r := by
    nlinarith [mul_pos gap' (by linarith : 0 < N - 1)]
  rw [div_lt_iff₀ den]
  field_simp
  nlinarith [mul_lt_mul_of_pos_right big hr₀]

/-- For `n ≥ 2` and positive fitness other than one, the death-Birth fixation probability
of a uniformly placed mutant on the unit-weight complete graph is
`(1 - 1/n) * (1 - 1/r) / (1 - (1/r)^(n-1))`. On any loopless graph with nonnegative,
possibly directed weights, a possible parent at each vertex and a missing ordered edge,
fixation is strictly less likely than on the complete graph whenever `r > 2n²`.
Thus such a graph cannot amplify selection for every `r > 1`.

Source: J. Tkadlec, A. Pavlogiannis, K. Chatterjee, M. A. Nowak, "Limits on amplifiers
of natural selection under death-Birth updating", PLoS Computational Biology 16 (2020)
e1007494, Theorem 1 and Eq. (2), <https://doi.org/10.1371/journal.pcbi.1007494> (PMC6968837)
(not read; unverified) -/
public theorem transient :
    ∀ n : ℕ, 2 ≤ n →
      (∀ r : ℝ, 0 < r → r ≠ 1 → fixationProb (completeWeights n) r =
        (1 - 1 / (n : ℝ)) * ((1 - 1 / r) / (1 - (1 / r) ^ (n - 1)))) ∧
      ∀ W : Matrix (Fin n) (Fin n) ℝ, (∀ i j, 0 ≤ W i j) → (∀ i, W i i = 0) →
        (∀ j, ∃ i, 0 < W i j) → (∃ i j, i ≠ j ∧ W i j = 0) →
        (1 < 2 * (n : ℝ) ^ 2 ∧ ∀ r : ℝ, 2 * (n : ℝ) ^ 2 < r →
          fixationProb W r < fixationProb (completeWeights n) r) ∧
        ¬ ∀ r : ℝ, 1 < r → fixationProb (completeWeights n) r < fixationProb W r := by
  intro n hn
  refine ⟨fun _ hr hr₁ => complete_formula hn hr hr₁, ?_⟩
  intro W hW hloop hin hmiss
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hstar : 1 < 2 * (n : ℝ) ^ 2 := by nlinarith
  have compare (r : ℝ) (hr : 2 * (n : ℝ) ^ 2 < r) :
      fixationProb W r < fixationProb (completeWeights n) r := by
    have hr₁ := hstar.trans hr
    have hr₀ := zero_lt_one.trans hr₁
    have hd : 0 ≤ averageOutDegree W := by unfold averageOutDegree; positivity
    refine (fixationProb_le_of_forall_exists_pos hW hloop hin hr₁).trans_lt
      ((threshold hn' hd (degree_gap hn hloop hmiss) hr).trans_le ?_)
    rw [complete_formula hn hr₀ hr₁.ne']
    have hi : 1 / r < 1 := by simpa using inv_lt_one_of_one_lt₀ hr₁
    have hp := pow_lt_one₀ (by positivity : 0 ≤ 1 / r) hi (by omega : n - 1 ≠ 0)
    have hN : 1 / (n : ℝ) < 1 := by
      simpa using inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < n)
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hN.le)
    rw [le_div_iff₀ (sub_pos.mpr hp)]
    exact mul_le_of_le_one_right (sub_nonneg.mpr hi.le) (sub_le_self _ (by positivity))
  refine ⟨⟨hstar, compare⟩, ?_⟩
  intro hall
  obtain ⟨r, hr⟩ := exists_gt (2 * (n : ℝ) ^ 2)
  exact (compare r hr).asymm (hall r (hstar.trans hr))

end Domains.Biology.Ecology.DeathBirthMoran.Transient
