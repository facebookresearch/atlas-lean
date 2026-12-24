/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.AverageSourceExtraction
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open InformationTheory.AverageSourceExtraction Finset

-- Full entropy is special: copying a single bit is perfect on the only source at cap 1/2.
-- Relaxing that cap to one admits a point mass, at distance 1/2 (not any multiple of zero).
private def copyBit (i : Fin 2) (_ : Fin 1) := i
example : Extracts copyBit (1 / 2) 0 ∧ ¬Extracts copyBit 1 0 := by
  constructor
  · intro p hp hn
    rw [Fin.sum_univ_two] at hn
    have ha : p 0 = 1 / 2 := by linarith [(hp 0).2, (hp 1).2]
    have hb : p 1 = 1 / 2 := by linarith
    norm_num [error, output, copyBit, Fin.sum_univ_two, ha, hb]
  · intro h
    let p (i : Fin 2) : ℝ := if i = 0 then 1 else 0
    have hp i : 0 ≤ p i ∧ p i ≤ 1 := by dsimp [p]; split_ifs <;> norm_num
    have hh := h p hp (by norm_num [Fin.sum_univ_two, p])
    norm_num [error, output, copyBit, Fin.sum_univ_two, p] at hh

-- Two deterministic rare sides and one diffuse side. The average guessing cap is 1/2,
-- even though the conditional guessing probability of each rare row is one. The best
-- guess is supplied explicitly and works against the maximum over ALL guessing rules.
private noncomputable def J (z : Fin 3) (i : Fin 4) : ℝ :=
  if z = 2 ∨ z.val = i.val then 1 / 6 else 0
example : (∑ z, ∑ i, J z i) = 1 ∧ guessing J = 1 / 2 := by
  constructor
  · norm_num [J, Fin.sum_univ_succ]
  · obtain ⟨⟨f, hf⟩, hall⟩ := guessing_spec J
    have hu (z : Fin 3) : J z (f z) ≤ 1 / 6 := by unfold J; split_ifs <;> norm_num
    have h := sum_le_sum (s := univ) fun z _ ↦ hu z
    have hl := hall (Fin.castLE (by decide : 3 ≤ 4))
    simp only [J, Fin.val_castLE, or_true, ite_true, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hl
    rw [hf] at hl ⊢; simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    linarith

-- With the same side data the output marginal is fair, yet the joint distance is 1/6.
private def parity (i : Fin 4) (_ : Fin 1) : Fin 2 := if i = 0 ∨ i = 2 then 0 else 1
example : error parity (fun i ↦ ∑ z, J z i) = 0 ∧ (∑ z, error parity (J z)) = 1 / 6 := by
  norm_num [error, output, Fin.sum_univ_succ, parity, J]
