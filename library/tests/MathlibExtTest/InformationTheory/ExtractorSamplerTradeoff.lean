/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ExtractorSamplerTradeoff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open InformationTheory.ExtractorSampler Finset

private def copyBit (x : Bool) (_ : Unit) := x

-- At tolerance zero each nonconstant event has precisely one bad row. Allowing ≤K, with
-- K=1, is NOT enough for extraction at the unshifted cap 1: a point mass stays a point mass.
example : BoolSampler copyBit (1 / 2) 0 ∧ ¬ Extractor copyBit 1 0 := by
  classical
  constructor
  · intro T
    let f := ind T
    let high := decide (f false ≤ f true)
    have sub : bad copyBit f 0 ⊆ {high} := by
      intro x hx
      have hh := (mem_filter.mp hx).2
      change mean f + 0 < mean (f ∘ copyBit x) at hh
      simp [mean, copyBit] at hh
      cases x <;> simp [high] <;> linarith
    have hB : (bad copyBit f 0).card ≤ 1 := (card_le_card sub).trans_eq (card_singleton high)
    norm_num; exact hB
  · intro h
    let w (x : Bool) : ℝ := if x then 1 else 0
    have hn : ∑ x, w x = 1 := by simp [w]
    have hw (x) : 0 ≤ w x ∧ w x ≤ 1 := by cases x <;> norm_num [w]
    have hh := (extractor_iff_events copyBit 1 0).mp h w hw hn {true}
    norm_num [Fintype.sum_bool, copyBit, ind, mean, w, Function.comp_def] at hh

-- At tolerance one half even the all-true sample on the singleton event equals, rather
-- than exceeds, the threshold. A non-strict definition would incorrectly count that row.
example : bad copyBit (ind {true}) (1 / 2) = ∅ := by
  ext x; cases x <;> norm_num [bad, mean, ind, Function.comp_def, copyBit, Fintype.sum_bool]

private def oneBroken (x : Fin 16) (d : Bool) := if x = 0 then false else d

-- Fifteen rows give an unbiased seed bit; the remaining row always outputs false. From
-- Boolean failure at most 1/16 at error 1/8 obtain real failure at most 1/2 at error 1/4.
example : Sampler oneBroken (1 / 2) (1 / 4) := by
  have hs : BoolSampler oneBroken (1 / 16) (1 / 8) := by
    intro T
    have sub : bad oneBroken (ind T) (1 / 8) ⊆ {0} := by
      intro x hx; by_contra hn
      have h0 : x ≠ 0 := by simpa using hn
      have eq : ind T ∘ oneBroken x = ind T := by funext d; simp [oneBroken, h0]
      have hh := (mem_filter.mp hx).2
      change mean (ind T) + 1 / 8 < mean (ind T ∘ oneBroken x) at hh
      rw [eq] at hh; linarith
    have hc := card_le_card sub; simpa using (Nat.cast_le.mpr hc : (_ : ℝ) ≤ _)
  have hh := boolean_to_real oneBroken (δ := 1 / 16) (e := 1 / 8) (by norm_num) (by norm_num) hs
  rwa [show (1 / 16 : ℝ) / (1 / 8) = 1 / 2 by norm_num,
    show (2 : ℝ) * (1 / 8) = 1 / 4 by norm_num] at hh
