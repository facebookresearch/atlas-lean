/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.IrreversibleChoice

/-!
# A first choice that cannot be undone: examples

* One door: every learner has the total `n`, so it loses nothing.
* Four doors and `n = 100`: every learner has an expected loss of at least `75` in some process, and
  the uniform learner has the expected loss `75` in every process.
* Two choices with costs `1` and `3`: `v = 3/4`; every law of the first choice loses at least `3/4`
  in some environment, and the law `(1/4, 3/4)` loses exactly `3/4` in both.
* Three choices with costs `1`, `10`, `10`: `v = 5/3 > 1`, and every probability law loses more
  than `5/3` in some environment.
* A safe choice of cost `S = v = 3/4` with costs `1` and `3`: every law loses at least `3/4` in some
  environment.
* A way back with `B = 0`: the learner that tries the doors in turn loses at most `K - 1`.
-/

namespace CSLibExtTest.IrreversibleChoice

open Cslib.Algorithms.Lean.MarkovDecision Finset

-- One door: the total is `n`, whatever the learner.
example (π : HistoryPolicy (fun _ : Room ↦ (Set.univ : Set (Fin 1)))) (n : ℕ) :
    doorTotal π 0 n = n := by
  have h1 : ∑ k, (π.actionLaw 0 .start k).toReal = 1 :=
    (isRowStochastic_ofPMF (fun _ : Unit ↦ π.actionLaw 0 .start)).2 ()
  rw [Fin.sum_univ_one] at h1
  rw [doorTotal_eq, h1, mul_one]

-- Four doors and `n = 100`: for every learner there is a process in which its expected loss is at
-- least `75`, and the uniform learner has the expected loss `75` in every process.
example : (∀ π : HistoryPolicy (fun _ : Room ↦ (Set.univ : Set (Fin 4))),
      ∃ k, (75 : ℝ) ≤ 100 - doorTotal π k 100) ∧
    ∀ k, (100 : ℝ) - doorTotal (uniformPolicy 4) k 100 = 75 := by
  obtain ⟨h1, h2⟩ := door_loss (K := 4) 100
  refine ⟨fun π ↦ ?_, fun k ↦ ?_⟩
  · obtain ⟨k, hk⟩ := (h1 π).2
    exact ⟨k, by norm_num at hk ⊢; linarith⟩
  · have := h2 k
    norm_num at this ⊢
    linarith

-- Two choices with costs `1` and `3`: every law loses at least `3/4` in some environment, and the
-- law `(1/4, 3/4)` loses `3/4` in both.
example (q : Fin 2 → ℝ) (hq : q 0 + q 1 = 1) :
    (∃ k, (3 / 4 : ℝ) ≤ (1 - q k) * ![1, 3] k) ∧
    ((1 - 1 / 4) * 1 = (3 / 4 : ℝ) ∧ (1 - 3 / 4) * 3 = (3 / 4 : ℝ)) := by
  have h := (max_loss (q := q) (D := ![1, 3]) (by rw [Fin.sum_univ_two]; exact hq)
    (fun k ↦ by fin_cases k <;> norm_num)).1
  have hv : ((Fintype.card (Fin 2) : ℝ) - 1) / ∑ k, 1 / (![1, 3] : Fin 2 → ℝ) k = 3 / 4 := by
    rw [Fin.sum_univ_two]; norm_num
  rw [hv] at h
  exact ⟨h, by norm_num, by norm_num⟩

-- Three choices with costs `1`, `10`, `10`: `v = 5/3 > 1`, and every probability law loses more
-- than `5/3` in some environment.
example (q : Fin 3 → ℝ) (hq0 : ∀ k, 0 ≤ q k) (hq : ∑ k, q k = 1) :
    ∃ k, (5 / 3 : ℝ) < (1 - q k) * ![1, 10, 10] k := by
  have hv : ((Fintype.card (Fin 3) : ℝ) - 1) / ∑ k, 1 / (![1, 10, 10] : Fin 3 → ℝ) k = 5 / 3 := by
    rw [Fin.sum_univ_three]; norm_num
  have h := (max_loss (q := q) (D := ![1, 10, 10]) hq
    (fun k ↦ by fin_cases k <;> norm_num)).2.2.2
  rw [hv] at h
  exact h ⟨0, by norm_num⟩ hq0

-- A safe choice of cost `3/4 = v` with costs `1` and `3`: every law loses at least `3/4`.
example (q : Fin 2 → ℝ) (qs : ℝ) (hqs : 0 ≤ qs) (hq0 : ∀ k, 0 ≤ q k) (hq : qs + ∑ k, q k = 1) :
    ∃ k, (3 / 4 : ℝ) ≤ qs * (3 / 4) + (1 - qs - q k) * ![1, 3] k := by
  have hv : ((Fintype.card (Fin 2) : ℝ) - 1) / ∑ k, 1 / (![1, 3] : Fin 2 → ℝ) k = 3 / 4 := by
    rw [Fin.sum_univ_two]; norm_num
  have h := (safe_door (S := 3 / 4) (D := ![1, 3]) hqs hq0 hq
    (fun k ↦ by fin_cases k <;> norm_num)).1
  rw [hv, min_self] at h
  exact h

-- A way back with `B = 0`: the learner that tries the doors in turn loses at most `K - 1`.
example (K : ℕ) [NeZero K] (k : Fin K) (n : ℕ) :
    (n : ℝ) - backTotal K 0 k n ≤ K - 1 := by
  obtain ⟨h1, h2, -⟩ := way_back_loss (K := K) 0 n
  rw [h1 k]
  simpa using h2 k

end CSLibExtTest.IrreversibleChoice
