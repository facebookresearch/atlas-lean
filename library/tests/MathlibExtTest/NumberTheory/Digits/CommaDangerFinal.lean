/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.CommaDangerFinal
import MathlibExt.NumberTheory.Digits.CommaDangerSuccessor

namespace MetaMathlibExt

-- Both forms of the carry boundary, and the zero last digit at the far endpoint.
example : 5 ∈ commaDangerFinalSet 3 1 := by rw [commaDangerFinalSet_three.1]; decide
example : 5 ∉ commaDangerFinalSet 3 2 := by rw [commaDangerFinalSet_three.2]; decide
example : 7 ∈ commaDangerFinalSet 3 2 := by rw [commaDangerFinalSet_three.2]; decide
example : 9 ∉ commaDangerFinalSet 3 2 := by rw [commaDangerFinalSet_three.2]; decide

-- The cutoff itself is a valid successor in the d = 1 interval.
example : IsCommaSucc 3 20 27 :=
  (isCommaSucc_iff_near_pow (k := 3) (by decide) (by decide) (by decide) (by decide)).mpr
    (Or.inr ⟨by decide, by decide⟩)

example : IsCommaTerminal 3 22 ∨ ∀ m, IsCommaSucc 3 22 m → 27 ≤ m :=
  (commaDanger_final_iff_mem 3 1 3 5 (by decide) (by decide) (by decide) (by decide)).mpr
    (by rw [commaDangerFinalSet_three.1]; decide) |>.2.2

-- The first five base-ten comma differences from 1988 are 82, 2, 22, 42, 62.
-- This is one cycle of length 10 / gcd(10, 2) = 5.
example : commaCycleSum 10 2 12 = 210 := by
  rw [commaCycleSum_eq_sum_residues_mul_add]
  decide

open Relation

-- The binary rule keeps {2, 3} modulo 4 separate from {0, 1}.
private theorem binary_path_residue {x y : ℕ} (h : ReflTransGen (IsCommaSucc 2) x y) :
    (2 ≤ x % 4) ↔ (2 ≤ y % 4) := by
  induction h with
  | refl => rfl
  | @tail a b _ hstep ih =>
    rw [ih, isCommaSucc_two_iff.mp hstep]
    have hmod : (a + 2 * (a % 2) + 1) % 4 = (a % 4 + (2 * (a % 4 % 2) + 1)) % 4 := by
      rw [Nat.add_assoc, Nat.mod_add_mod, Nat.mod_mod_of_dvd a (by decide : 2 ∣ 4)]
    rw [hmod]
    rcases (show a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 by omega) with h | h | h | h <;>
      rw [h] <;> decide

-- The two steps 4i + 3 → 4i + 6 → 4i + 7 can be repeated any number of times.
private theorem binary_path_of_le {i j : ℕ} (h : i ≤ j) :
    ReflTransGen (IsCommaSucc 2) (4 * i + 3) (4 * j + 3) := by
  induction j, h using Nat.le_induction with
  | base => exact .refl
  | succ j _ ih =>
    have h₁ : IsCommaSucc 2 (4 * j + 3) (4 * j + 6) := isCommaSucc_two_iff.mpr (by omega)
    have h₂ : IsCommaSucc 2 (4 * j + 6) (4 * (j + 1) + 3) :=
      isCommaSucc_two_iff.mpr (by omega)
    exact (ih.tail h₁).tail h₂

private theorem binary_loop : commaReducedGraphEdge 2 (1, 1, 0) (1, 1, 0) := by
  apply commaReducedGraphEdge_two_iff.mpr
  refine ⟨rfl, rfl, Or.inl rfl, Or.inl rfl, rfl, rfl, 2, fun k hk => ?_⟩
  apply commaIntervalStep_iff.mpr
  simp only [one_mul, ite_eq_right (show ¬ (1 : ℕ) < 2 - 1 by decide)]
  change 0 < 1 ∧ 1 ≤ 4 ∧ ReflTransGen (IsCommaSucc 2) (2 ^ k - 1) (2 ^ (k + 1) - 1) ∧
    ∀ m, IsCommaSucc 2 (2 ^ (k + 1) - 1) m → 2 ^ (k + 1) ≤ m
  obtain ⟨i, hi⟩ := (pow_dvd_pow 2 hk : 4 ∣ (2 : ℕ) ^ k)
  have hi0 : 0 < i := by
    have hp : 0 < (2 : ℕ) ^ k := Nat.two_pow_pos k
    omega
  rw [pow_succ, hi]
  refine ⟨by decide, by decide, ?_, ?_⟩
  · have hp := binary_path_of_le (i := i - 1) (j := 2 * i - 1) (by omega)
    convert hp using 1 <;> omega
  · intro m hm
    rw [isCommaSucc_two_iff] at hm
    omega

-- Finite vertex validity and the residue invariant rule out either cross edge; this
-- does not use the degree theorem, or even uniqueness of a path's next interval step.
private theorem binary_edge_eq {v w : ℕ × ℕ × ℕ} (h : commaReducedGraphEdge 2 v w) : v = w := by
  obtain ⟨hd, he, hu, hv, hκ, hρ, K, hK⟩ := commaReducedGraphEdge_two_iff.mp h
  let k := max K 2
  have hk : 2 ≤ k := le_max_right _ _
  have hp := (commaIntervalStep_iff.mp (hK k (le_max_left _ _))).2.2.1
  simp only [one_mul, ite_eq_right (show ¬ (1 : ℕ) < 2 - 1 by decide)] at hp
  obtain ⟨i, hi⟩ := (pow_dvd_pow 2 hk : 4 ∣ (2 : ℕ) ^ k)
  have hi0 : 0 < i := by
    have hp : 0 < (2 : ℕ) ^ k := Nat.two_pow_pos k
    omega
  have hmod := binary_path_residue hp
  rw [pow_succ, hi] at hmod
  have hoffset : v.2.1 = w.2.1 := by
    rcases hu with hu | hu <;> rcases hv with hv | hv <;> omega
  exact Prod.ext (hd.trans he.symm) (Prod.ext hoffset (hκ.trans hρ.symm))

-- Both edge sets are exactly the singleton containing the vertex itself. In particular the
-- graph cannot be empty: the test constructs the loop from the binary successor rule.
example : {w | commaReducedGraphEdge 2 (1, 1, 0) w} = ({(1, 1, 0)} : Set (ℕ × ℕ × ℕ)) ∧
    {v | commaReducedGraphEdge 2 v (1, 1, 0)} = ({(1, 1, 0)} : Set (ℕ × ℕ × ℕ)) := by
  constructor
  · ext w
    change commaReducedGraphEdge 2 (1, 1, 0) w ↔ w = (1, 1, 0)
    exact ⟨fun h => (binary_edge_eq h).symm, fun h => h.symm ▸ binary_loop⟩
  · ext v
    change commaReducedGraphEdge 2 v (1, 1, 0) ↔ v = (1, 1, 0)
    exact ⟨binary_edge_eq, fun h => h.symm ▸ binary_loop⟩

-- Client examples compare the constructed loop to an arbitrary edge at the same vertex.
example (v : ℕ × ℕ × ℕ) (h : commaReducedGraphEdge 2 (1, 1, 0) v) : v = (1, 1, 0) :=
  (commaReducedGraphEdge_degree_le_one 2 (by decide)).1 (1, 1, 0) v (1, 1, 0) h binary_loop

example (v : ℕ × ℕ × ℕ) (h : commaReducedGraphEdge 2 v (1, 1, 0)) : v = (1, 1, 0) :=
  (commaReducedGraphEdge_degree_le_one 2 (by decide)).2 v (1, 1, 0) (1, 1, 0) h binary_loop

-- One period works both at the first digit and at the rollover to the next power of ten.
-- The starting offset can be the entire width of a danger interval.
example : ∃ L > 0, ∃ K, ∀ k ≥ K, ∀ v,
    (commaIntervalStep 10 1 100 k v ↔ commaIntervalStep 10 1 100 (k + L) v) ∧
    (commaIntervalStep 10 9 1 k v ↔ commaIntervalStep 10 9 1 (k + L) v) := by
  obtain ⟨L, hL, K, h⟩ := commaIntervalStep_eventually_periodic 10 (by decide)
  refine ⟨L, hL, K, fun k hk v => ?_⟩
  have hmod : k % L = (k + L) % L := (Nat.add_mod_right k L).symm
  exact ⟨h 1 100 v k (k + L) (by decide) (by decide) (by decide) (by decide) hk (by omega) hmod,
    h 9 1 v k (k + L) (by decide) (by decide) (by decide) (by decide) hk (by omega) hmod⟩

-- In base two the first and last digits coincide. Transport an actual step to a later exponent.
example : ∃ L > 0, ∃ K, commaIntervalStep 2 1 1 (K + L) 1 := by
  obtain ⟨L, hL, K, h⟩ := commaIntervalStep_eventually_periodic 2 (by decide)
  obtain ⟨-, -, -, -, -, -, N, hn⟩ := commaReducedGraphEdge_two_iff.mp binary_loop
  let k := max K N
  refine ⟨L, hL, k, ?_⟩
  have hk : K ≤ k := le_max_left _ _
  exact (h 1 1 1 k (k + L) (by decide) (by decide) (by decide) (by decide)
    hk (by omega) (Nat.add_mod_right k L).symm).mp (hn k (le_max_right _ _))

end MetaMathlibExt
