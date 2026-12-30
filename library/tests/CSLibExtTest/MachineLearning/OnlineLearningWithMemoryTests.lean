/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.OnlineLearningWithMemory

/-!
# Online learning when the loss remembers past decisions: tests

* No memory (`m = 0`): the bound is `D² / (2 η) + η G² T / 2`.
* One step of memory on `[0, 1]` with the losses `c_t x + |x - y|`, `|c_t| ≤ 1`, the clamp
  projection, `D = G = L = 1`: the regret bound of online gradient descent.
* The switching cost with `n = 1` and `n = 3`.
-/

public section

namespace CSLibExtTest.MachineLearning.OnlineLearningWithMemoryTests

open Finset Cslib.MachineLearning.OnlineGradientDescentAnytime
  Cslib.MachineLearning.OnlineLearningWithMemory

-- No memory: the bound has no memory term.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E} {proj : E → E}
    (hprojK : ∀ y, proj y ∈ K) (hproj : ∀ y, ∀ z ∈ K, ‖proj y - z‖ ≤ ‖y - z‖) {D G : ℝ}
    (hD : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D) (f : ℕ → (Fin 0 → E) → E → ℝ) (s : ℕ → E → E)
    (hsub : ∀ t, ∀ x ∈ K, ∀ y ∈ K,
      f t (fun _ ↦ x) x + inner ℝ (s t x) (y - x) ≤ f t (fun _ ↦ y) y)
    (hG : ∀ t, ∀ x ∈ K, ‖s t x‖ ≤ G) {η : ℝ} (hη : 0 < η) {x0 : E} (hx0 : x0 ∈ K) {u : E}
    (hu : u ∈ K) (T : ℕ) :
    lossWithMemory f (ogdIterVarying proj s (fun _ ↦ η) x0) T -
        ∑ t ∈ range T, f t (fun _ ↦ u) u ≤ D ^ 2 / (2 * η) + η * G ^ 2 * T / 2 := by
  have h := lossWithMemory_sub_le hprojK hproj hD f s hsub hG le_rfl
    (fun t y _ x _ ↦ by
      rw [show y = fun _ ↦ x from funext fun j ↦ j.elim0]
      simp) hη hx0 hu T
  simpa using h

-- The clamp of a real number to `[0, 1]`.
private noncomputable def clamp (y : ℝ) : ℝ := max 0 (min 1 y)

-- The clamp takes values in `[0, 1]`.
private theorem clamp_mem (y : ℝ) : clamp y ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

-- The clamp is nonexpansive towards the points of `[0, 1]`.
private theorem clamp_le (y : ℝ) (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    ‖clamp y - z‖ ≤ ‖y - z‖ := by
  obtain ⟨hz0, hz1⟩ := hz
  simp only [clamp, Real.norm_eq_abs]
  rcases le_total y 0 with h | h
  · rw [min_eq_right (by linarith), max_eq_left h]
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rcases le_total y 1 with h' | h'
    · rw [min_eq_right h', max_eq_right h]
    · rw [min_eq_left h', max_eq_right zero_le_one]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith

-- One step of memory on `[0, 1]` with a switching cost: the regret bound with `D = G = L = 1`.
example (c : ℕ → ℝ) (hc : ∀ t, |c t| ≤ 1) {η : ℝ} (hη : 0 < η) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (T : ℕ) :
    lossWithMemory (fun t (y : Fin 1 → ℝ) x ↦ c t * x + |x - y 0|)
        (ogdIterVarying clamp (fun t _ ↦ c t) (fun _ ↦ η) 0) T -
        ∑ t ∈ range T, (c t * u + |u - u|) ≤
      1 ^ 2 / (2 * η) + η * 1 ^ 2 * T / 2 + η * 1 * 1 * (1 * (1 + 1)) * T / 2 := by
  have h := lossWithMemory_sub_le (K := Set.Icc (0 : ℝ) 1) (m := 1) clamp_mem clamp_le
    (D := 1) (G := 1) (L := 1)
    (fun x hx y hy ↦ by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2])
    (fun t (y : Fin 1 → ℝ) x ↦ c t * x + |x - y 0|) (fun t _ ↦ c t)
    (fun t x _ y _ ↦ by
      have hin : inner ℝ (c t) (y - x) = (y - x) * c t := rfl
      simp only [sub_self, abs_zero, add_zero, hin]
      exact le_of_eq (by ring))
    (fun t x _ ↦ by rw [Real.norm_eq_abs]; exact hc t) zero_le_one
    (fun t y _ x _ ↦ by
      simp only [sub_self, abs_zero, add_zero, Fin.sum_univ_one, one_mul, Real.norm_eq_abs]
      rw [abs_sub_comm])
    hη (x0 := 0) ⟨le_rfl, zero_le_one⟩ hu T
  simpa using h

-- The switching cost over `2` rounds: regret `0`, and `-1` on the present losses.
example : lossWithMemory switchingLoss jumpingDecisions (2 * 1) -
      ∑ t ∈ range (2 * 1), switchingLoss t (fun _ ↦ 1 / 2) (1 / 2) = 0 ∧
    ∑ t ∈ range (2 * 1), ((-1) ^ t * jumpingDecisions t - (-1) ^ t * (1 / 2)) = -1 := by
  have h := lossWithMemory_switchingLoss 1 (1 / 2)
  norm_num at h ⊢
  exact ⟨h.2.1, h.2.2.1⟩

-- The switching cost over `6` rounds: regret `2`, and `-3` on the present losses.
example : lossWithMemory switchingLoss jumpingDecisions (2 * 3) -
      ∑ t ∈ range (2 * 3), switchingLoss t (fun _ ↦ 0) 0 = 2 ∧
    ∑ t ∈ range (2 * 3), ((-1) ^ t * jumpingDecisions t - (-1) ^ t * 0) = -3 := by
  have h := lossWithMemory_switchingLoss 3 0
  refine ⟨?_, ?_⟩
  · rw [h.2.1 (by norm_num)]; norm_num
  · rw [h.2.2.1]; norm_num

end CSLibExtTest.MachineLearning.OnlineLearningWithMemoryTests
