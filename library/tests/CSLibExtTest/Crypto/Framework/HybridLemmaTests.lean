/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.HybridLemma

/-!
# Tests for the adjacent-index hybrid lemma

* One step (`m = 1`): the lemma applies; every witness is the index `0`, where the bound is an
  equality; choosing the hybrid index uniformly among one index keeps the whole advantage.
* No steps (`m = 0`): no index lies below `0`, so the hypothesis `0 < m` cannot be dropped.
* Identical hybrids: the lemma applies and the share it guarantees is `0`.
* Point-mass hybrids switching from `0` to `1` at index `3`, with `m = 5`: the end-to-end
  advantage is `1`, and the only witness is the switching step `2`.
* Hybrids with success probability `i/4` on a uniform `Fin 4`: each of the four steps has exactly
  `1/4` of the end-to-end advantage, so the factor `1/m` cannot be improved.
-/

@[expose] public section

namespace Cslib.Crypto.FrameworkTests.HybridLemma

open Cslib.Crypto.Framework

private theorem advantage_pure_bool (a b : Bool) :
    advantage (PMF.pure a) (PMF.pure b) = if a = b then 0 else 1 := by
  cases a <;> cases b <;> simp [advantage, winProb_pure]

/-- One step: the lemma at `m = 1`. -/
example (H : ℕ → PMF Bool) :
    ∃ i < 1, advantage (H 0) (H 1) / ((1 : ℕ) : ℝ) ≤ advantage (H i) (H (i + 1)) :=
  exists_advantage_div_le_advantage H Nat.one_pos

/-- One step: every witness is `0`, and the bound is then an equality. -/
example (H : ℕ → PMF Bool) (i : ℕ) (hi : i < 1) :
    i = 0 ∧ advantage (H 0) (H 1) / ((1 : ℕ) : ℝ) = advantage (H i) (H (i + 1)) := by
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  exact ⟨rfl, by simp⟩

/-- One step: choosing the hybrid index uniformly among one index keeps the whole advantage. -/
example (H : ℕ → PMF Bool) :
    advantage ((Cslib.Probability.PMF.uniformOfFintype (Fin 1)).bind fun i => H i)
      ((Cslib.Probability.PMF.uniformOfFintype (Fin 1)).bind fun i => H (i + 1)) =
      advantage (H 0) (H 1) := by
  rw [advantage_hybrid_uniform]
  simp

/-- No steps: the clause has no witness, so it fails without `0 < m`. -/
example : ¬ ∀ H : ℕ → PMF Bool,
    ∃ i < 0, advantage (H 0) (H 0) / ((0 : ℕ) : ℝ) ≤ advantage (H i) (H (i + 1)) := by
  intro h
  obtain ⟨i, hi, -⟩ := h fun _ => PMF.pure false
  exact Nat.not_lt_zero i hi

/-- Identical hybrids: the lemma applies, and the share it guarantees is `0`. -/
example (G : PMF Bool) {m : ℕ} (hm : 0 < m) :
    ∃ i < m, advantage G G / m ≤ advantage G G ∧ advantage G G / m = 0 := by
  obtain ⟨i, hi, hle⟩ := exists_advantage_div_le_advantage (fun _ => G) hm
  exact ⟨i, hi, hle, by simp⟩

/-- Hybrids that switch from `0` to `1` at index `3`. -/
noncomputable def H (i : ℕ) : PMF Bool := PMF.pure (decide (3 ≤ i))

private theorem H0_eq : H 0 = PMF.pure false := by
  simp [H]

private theorem H1_eq : H 1 = PMF.pure false := by
  simp [H]

private theorem H2_eq : H 2 = PMF.pure false := by
  simp [H]

private theorem H3_eq : H 3 = PMF.pure true := by
  simp [H]

private theorem H4_eq : H 4 = PMF.pure true := by
  simp [H]

private theorem H5_eq : H 5 = PMF.pure true := by
  simp [H]

/-- With five steps the end-to-end advantage is `1`. -/
example : advantage (H 0) (H 5) = 1 := by
  rw [H0_eq, H5_eq, advantage_pure_bool]
  simp

/-- With five steps the lemma applies. -/
example : ∃ i < 5, advantage (H 0) (H 5) / 5 ≤ advantage (H i) (H (i + 1)) :=
  exists_advantage_div_le_advantage H (by norm_num)

/-- With five steps, the only index meeting the bound is the switching step `2`. -/
example : ∀ i < 5, advantage (H 0) (H 5) / 5 ≤ advantage (H i) (H (i + 1)) → i = 2 := by
  intro i hi hle
  have hlo : 0 ≤ i := Nat.zero_le i
  have h15 : advantage (H 0) (H 5) / 5 = 1 / 5 := by
    rw [H0_eq, H5_eq, advantage_pure_bool]
    simp
  rw [h15] at hle
  interval_cases i
  · simp only [show (0:ℕ) + 1 = 1 from rfl, H0_eq, H1_eq, advantage_pure_bool,
      ite_true] at hle
    norm_num at hle
  · simp only [show (1:ℕ) + 1 = 2 from rfl, H1_eq, H2_eq, advantage_pure_bool,
      ite_true] at hle
    norm_num at hle
  · rfl
  · simp only [show (3:ℕ) + 1 = 4 from rfl, H3_eq, H4_eq, advantage_pure_bool,
      ite_true] at hle
    norm_num at hle
  · simp only [show (4:ℕ) + 1 = 5 from rfl, H4_eq, H5_eq, advantage_pure_bool,
      ite_true] at hle
    norm_num at hle

/-- Hybrids with success probability `i/4` (for `i ≤ 4`) on a uniform `Fin 4`. -/
noncomputable def L (i : ℕ) : PMF Bool :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin 4)).map fun ω => decide (ω.val < i)

private theorem winProb_L0 : winProb (L 0) = 0 := by
  simp only [L, winProb_map_uniform]
  rw [show (Finset.univ.filter fun ω : Fin 4 => decide (ω.val < 0) = true).card = 0
    from by decide, Fintype.card_fin]
  norm_num

private theorem winProb_L1 : winProb (L 1) = 1 / 4 := by
  simp only [L, winProb_map_uniform]
  rw [show (Finset.univ.filter fun ω : Fin 4 => decide (ω.val < 1) = true).card = 1
    from by decide, Fintype.card_fin]
  norm_num

private theorem winProb_L2 : winProb (L 2) = 2 / 4 := by
  simp only [L, winProb_map_uniform]
  rw [show (Finset.univ.filter fun ω : Fin 4 => decide (ω.val < 2) = true).card = 2
    from by decide, Fintype.card_fin]
  norm_num

private theorem winProb_L3 : winProb (L 3) = 3 / 4 := by
  simp only [L, winProb_map_uniform]
  rw [show (Finset.univ.filter fun ω : Fin 4 => decide (ω.val < 3) = true).card = 3
    from by decide, Fintype.card_fin]
  norm_num

private theorem winProb_L4 : winProb (L 4) = 1 := by
  simp only [L, winProb_map_uniform]
  rw [show (Finset.univ.filter fun ω : Fin 4 => decide (ω.val < 4) = true).card = 4
    from by decide, Fintype.card_fin]
  norm_num

private theorem adv_L01 : advantage (L 0) (L 1) = 1 / 4 := by
  unfold advantage
  rw [winProb_L0, winProb_L1]
  norm_num

private theorem adv_L12 : advantage (L 1) (L 2) = 1 / 4 := by
  unfold advantage
  rw [winProb_L1, winProb_L2]
  norm_num

private theorem adv_L23 : advantage (L 2) (L 3) = 1 / 4 := by
  unfold advantage
  rw [winProb_L2, winProb_L3]
  norm_num

private theorem adv_L34 : advantage (L 3) (L 4) = 1 / 4 := by
  unfold advantage
  rw [winProb_L3, winProb_L4]
  norm_num

private theorem adv_L04 : advantage (L 0) (L 4) = 1 := by
  unfold advantage
  rw [winProb_L0, winProb_L4]
  norm_num

/-- The bound is attained at every step: each of the four steps has exactly `1/4` of the
end-to-end advantage. -/
example : ∀ i < 4, advantage (L i) (L (i + 1)) = advantage (L 0) (L 4) / 4 := by
  intro i hi
  have hlo : 0 ≤ i := Nat.zero_le i
  interval_cases i
  · simp only [show (0:ℕ) + 1 = 1 from rfl]
    rw [adv_L01, adv_L04]
  · simp only [show (1:ℕ) + 1 = 2 from rfl]
    rw [adv_L12, adv_L04]
  · simp only [show (2:ℕ) + 1 = 3 from rfl]
    rw [adv_L23, adv_L04]
  · simp only [show (3:ℕ) + 1 = 4 from rfl]
    rw [adv_L34, adv_L04]

#print axioms exists_advantage_div_le_advantage

end Cslib.Crypto.FrameworkTests.HybridLemma
