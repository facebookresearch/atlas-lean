/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SearchWithoutCoordination
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Searching together without talking: tests

* No workers, and one worker.
* Two workers and two equally likely places: `3/4` for the uniform law, `1/2` for copying, and `1`
  with agreement.
* Two workers and the places of probabilities `3/4` and `1/4`: the uniform law gives `3/4`, the
  bound of the uniform law on the most likely places, while the common law `(3/4, 1/4)` gives
  `13/16`.
* Fewer places than workers: three workers and two places.
* Places of probability `0`.
-/

namespace MathlibExtTest.Probability.SearchWithoutCoordinationTests

open MathlibExt.Probability.SearchWithoutCoordination

-- A probability law on `Fin n` from real masses.
noncomputable def ofReals {n : ℕ} (f : Fin n → ℝ) (h0 : ∀ i, 0 ≤ f i) (h1 : ∑ i, f i = 1) :
    PMF (Fin n) :=
  PMF.ofFintype (fun i => ENNReal.ofReal (f i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => h0 i, h1, ENNReal.ofReal_one])

-- The masses of a law from real masses.
theorem ofReals_toReal {n : ℕ} (f : Fin n → ℝ) (h0 : ∀ i, 0 ≤ f i) (h1 : ∑ i, f i = 1)
    (i : Fin n) : (ofReals f h0 h1 i).toReal = f i := by
  rw [ofReals, PMF.ofFintype_apply, ENNReal.toReal_ofReal (h0 i)]

-- Two equally likely places.
noncomputable def half : PMF (Fin 2) :=
  ofReals ![1 / 2, 1 / 2] (fun i => by fin_cases i <;> norm_num)
    (by simp [Fin.sum_univ_two]; norm_num)

-- The places of probabilities `3/4` and `1/4`.
noncomputable def skew : PMF (Fin 2) :=
  ofReals ![3 / 4, 1 / 4] (fun i => by fin_cases i <;> norm_num)
    (by simp [Fin.sum_univ_two]; norm_num)

-- Three places, the last of probability `0`.
noncomputable def halfAndZero : PMF (Fin 3) :=
  ofReals ![1 / 2, 1 / 2, 0] (fun i => by fin_cases i <;> norm_num)
    (by simp [Fin.sum_univ_three]; norm_num)

/-! ### No workers and one worker -/

-- With no workers the object is never found.
example {Y : Type} [Fintype Y] (p : PMF Y) (q : Fin 0 → PMF Y) : findProb p q = 0 := by
  simp [findProb]

-- With one worker, the probability of finding the object is `∑ p q`, at most the largest
-- probability.
example {Y : Type} [Fintype Y] [DecidableEq Y] (p q : PMF Y) :
    findProb p (fun _ : Fin 1 => q) = ∑ y, (p y).toReal * (q y).toReal ∧
      findProb p (fun _ : Fin 1 => q) ≤ topSum p 1 := by
  refine ⟨by simp [findProb], (findProb_le_topSum p 1).2.1 _⟩

/-! ### Two workers and two equally likely places -/

example : findProb half (fun _ : Fin 2 => half) = 3 / 4 ∧
    findProb half (fun _ : Fin 2 => PMF.pure 0) = 1 / 2 ∧ topSum half 2 = 1 ∧
    ∃ f : Fin 2 → Fin 2, findProb half (fun i => PMF.pure (f i)) = 1 := by
  have hp : ∀ y, (half y).toReal = if y ∈ (Finset.univ : Finset (Fin 2)) then
      (1 : ℝ) / (Finset.univ : Finset (Fin 2)).card else 0 := fun y => by
    rw [half, ofReals_toReal]
    fin_cases y <;> simp
  obtain ⟨-, h2, h3, h4⟩ := findProb_uniform_places half Finset.univ hp
  have hc : (Finset.univ : Finset (Fin 2)).card = 2 := rfl
  refine ⟨(h2 half hp).trans (by rw [hc]; norm_num), (h3 0 (Finset.mem_univ _)).trans
    (by rw [hc]; norm_num), h4, ?_⟩
  obtain ⟨f, hf⟩ := (findProb_le_topSum half 2).2.2.2.2
  exact ⟨f, hf.trans h4⟩

/-! ### Two workers and the places of probabilities `3/4` and `1/4` -/

example : findProb skew (fun _ : Fin 2 => half) = 3 / 4 ∧ topSum skew 2 = 1 ∧
    findProb skew (fun _ : Fin 2 => skew) = 13 / 16 ∧
    (1 - (1 - 1 / (2 : ℝ)) ^ 2) * topSum skew 2 = 3 / 4 := by
  have htop : ∀ y ∈ (Finset.univ : Finset (Fin 2)), ∀ z ∉ (Finset.univ : Finset (Fin 2)),
      skew z ≤ skew y := fun y _ z hz => absurd (Finset.mem_univ z) hz
  have hq : ∀ y, (half y).toReal = if y ∈ (Finset.univ : Finset (Fin 2)) then
      (1 : ℝ) / (Finset.univ : Finset (Fin 2)).card else 0 := fun y => by
    rw [half, ofReals_toReal]
    fin_cases y <;> simp
  have hM : topSum skew 2 = 1 := by
    rw [← (findProb_le_topSum skew 2).2.2.2.1 Finset.univ (by simp) htop]
    simp [skew, ofReals_toReal, Fin.sum_univ_two]
    norm_num
  obtain ⟨h1, -, -⟩ := findProb_uniform_top skew (k := 2) Finset.univ (by simp)
    htop half hq
  have hc : (Finset.univ : Finset (Fin 2)).card = 2 := rfl
  refine ⟨?_, hM, ?_, by rw [hM]; norm_num⟩
  · rw [h1, hM, hc]
    norm_num
  · simp [findProb, skew, ofReals_toReal, Fin.sum_univ_two]
    norm_num

/-! ### Fewer places than workers -/

-- Three workers and two places: the uniform law on both places gives `7/8`.
example : findProb skew (fun _ : Fin 3 => half) = 7 / 8 ∧ topSum skew 3 = 1 := by
  have htop : ∀ y ∈ (Finset.univ : Finset (Fin 2)), ∀ z ∉ (Finset.univ : Finset (Fin 2)),
      skew z ≤ skew y := fun y _ z hz => absurd (Finset.mem_univ z) hz
  have hq : ∀ y, (half y).toReal = if y ∈ (Finset.univ : Finset (Fin 2)) then
      (1 : ℝ) / (Finset.univ : Finset (Fin 2)).card else 0 := fun y => by
    rw [half, ofReals_toReal]
    fin_cases y <;> simp
  have hM : topSum skew 3 = 1 := by
    rw [← (findProb_le_topSum skew 3).2.2.2.1 Finset.univ (by simp) htop]
    simp [skew, ofReals_toReal, Fin.sum_univ_two]
    norm_num
  obtain ⟨h1, -, -⟩ := findProb_uniform_top skew (k := 3) Finset.univ (by simp)
    htop half hq
  have hc : (Finset.univ : Finset (Fin 2)).card = 2 := rfl
  refine ⟨?_, hM⟩
  rw [h1, hM, hc]
  norm_num

/-! ### Places of probability `0` -/

-- Two workers and three places, the last of probability `0`: no common law does better than
-- `3/4`, the uniform law on the two possible places attains it, and the copying workers find the
-- object with probability `1/2`.
example : (∀ q : PMF (Fin 3), findProb halfAndZero (fun _ : Fin 2 => q) ≤ 3 / 4) ∧
    findProb halfAndZero (fun _ : Fin 2 => halfAndZero) = 3 / 4 ∧
    findProb halfAndZero (fun _ : Fin 2 => PMF.pure 1) = 1 / 2 ∧ topSum halfAndZero 2 = 1 := by
  have hp : ∀ y, (halfAndZero y).toReal = if y ∈ ({0, 1} : Finset (Fin 3)) then
      (1 : ℝ) / ({0, 1} : Finset (Fin 3)).card else 0 := fun y => by
    rw [halfAndZero, ofReals_toReal]
    fin_cases y <;> simp
  have hcard : ({0, 1} : Finset (Fin 3)).card = 2 := rfl
  obtain ⟨h1, h2, h3, h4⟩ := findProb_uniform_places halfAndZero {0, 1} hp
  have h2 := h2 halfAndZero hp
  rw [hcard] at h1 h2 h3 h4
  refine ⟨fun q => (h1 q).trans_eq (by norm_num), h2.trans (by norm_num),
    by rw [h3 1 (by simp)]; norm_num, h4⟩

end MathlibExtTest.Probability.SearchWithoutCoordinationTests
