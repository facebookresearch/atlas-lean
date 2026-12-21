/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

namespace InformationTheory

open Finset MeasureTheory
open scoped ENNReal

private theorem sum_le_initial_mass (p : PMF ℕ) (hp : Antitone p) (s : Finset ℕ) {m : ℕ}
    (hm : s.card ≤ m) : ∑ n ∈ s, p n ≤ ∑ n ∈ range m, p n := by
  let e := s.orderEmbOfFin rfl
  have lower (i : Fin s.card) : i.val ≤ e i := by
    rcases i with ⟨a, ha⟩
    induction a with
    | zero => exact Nat.zero_le _
    | succ a ih =>
      have h := e.strictMono
        (show (⟨a, by omega⟩ : Fin s.card) < ⟨a+1, ha⟩ from a.lt_succ_self)
      exact Nat.le_trans (Nat.succ_le_succ (ih (by omega))) h
  calc ∑ n ∈ s, p n = ∑ i : Fin s.card, p (e i) := by
         rw [← Finset.sum_attach]
         exact ((s.orderIsoOfFin rfl).toEquiv.sum_comp fun j : s => p j.val).symm
       _ ≤ ∑ i : Fin s.card, p i := Finset.sum_le_sum fun i _ => hp (lower i)
       _ = ∑ i ∈ range s.card, p i := Fin.sum_univ_eq_sum_range _ _
       _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) (by intros; positivity)

/-- **Optimal fixed-length compression with detectable errors.** Rank a countably infinite
source alphabet in decreasing probability, starting at zero. A $k$-bit encoder has $2^k$
messages; the decoder must return the original symbol or announce failure, for every input.
The least failure probability is the tail starting at rank $2^k-1$. It is also the probability
that the optimal unconstrained rank-code length $\lfloor\log_2(n+1)\rfloor$ is at least $k$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*,
author edition of 16 August 2024,
§11.1, Definition 11.1 and Theorem 11.2, p. 213; §10.1, Theorem 10.2(1), p. 199.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem optimal_detectable_compression (p : PMF ℕ) (hp : Antitone p) (k : ℕ) :
    let N := 2 ^ k
    let tail := p.toMeasure {n | N - 1 ≤ n}
    IsLeast {r : ℝ≥0∞ | ∃ (f : ℕ → Fin N) (g : Fin N → Option ℕ),
      (∀ n, g (f n) = some n ∨ g (f n) = none) ∧ r = p.toMeasure {n | g (f n) = none}} tail ∧
    tail = p.toMeasure {n | k ≤ Nat.log 2 (n + 1)} := by
  classical
  dsimp only
  let N := 2 ^ k
  have hN : 0 < N := by dsimp [N]; positivity
  let last : Fin N := ⟨N-1, by omega⟩
  let head := Finset.range (N-1)
  have hc : {n : ℕ | N-1 ≤ n} = (↑head : Set ℕ)ᶜ := by ext n; simp [head]
  have hm (s : Set ℕ) : MeasurableSet s := Set.Countable.measurableSet (Set.to_countable s)
  constructor
  · constructor
    · let f (n : ℕ) : Fin N := if h : n < N-1 then ⟨n, by omega⟩ else last
      let g (j : Fin N) : Option ℕ := if j.val < N-1 then some j.val else none
      have fg (n : ℕ) : g (f n) = if n < N-1 then some n else none := by
        by_cases h : n < N-1 <;> simp [f, g, h, last]
      refine ⟨f, g, fun n => ?_, ?_⟩
      · rw [fg]; split <;> simp
      · congr 1
        ext n
        change 2 ^ k - 1 ≤ n ↔ g (f n) = none
        rw [fg]
        by_cases h : n < N - 1 <;> simp [h] <;> omega
    · rintro _ ⟨f, g, hf, rfl⟩
      have hg : ∃ j, g j = none := by
        by_contra! h
        apply not_injective_infinite_finite f
        have hrec (n : ℕ) : g (f n) = some n := (hf n).resolve_right (h _)
        intro a b hab
        exact Option.some.inj ((hrec a).symm.trans ((congrArg g hab).trans (hrec b)))
      obtain ⟨j, hj⟩ := hg
      let S := (Finset.univ.erase j).image fun i => (g i).getD 0
      have hcard : S.card ≤ N-1 := Finset.card_image_le.trans_eq (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin])
      have hsucc : {n : ℕ | g (f n) ≠ none} ⊆ (S : Set ℕ) := by
        intro n hn
        have hs := (hf n).resolve_right hn
        exact Finset.mem_image.mpr ⟨f n, Finset.mem_erase.mpr
          ⟨fun h => hn (h ▸ hj), Finset.mem_univ _⟩, by simp [hs]⟩
      have hmass : p.toMeasure {n | g (f n) ≠ none} ≤ p.toMeasure head :=
        (measure_mono hsucc).trans (by
          rw [PMF.toMeasure_apply_finset, PMF.toMeasure_apply_finset]
          exact sum_le_initial_mass p hp S hcard)
      have hfail : {n : ℕ | g (f n) = none} = {n : ℕ | g (f n) ≠ none}ᶜ := by ext; simp
      change p.toMeasure {n | N - 1 ≤ n} ≤ _
      rw [hc, hfail, prob_compl_eq_one_sub (hm _), prob_compl_eq_one_sub (hm _)]
      exact tsub_le_tsub_left hmass 1
  · congr 1; ext n
    change N-1 ≤ n ↔ k ≤ Nat.log 2 (n+1)
    rw [Nat.le_log_iff_pow_le (by decide) (by omega)]
    change N-1 ≤ n ↔ N ≤ n+1
    omega

end InformationTheory
