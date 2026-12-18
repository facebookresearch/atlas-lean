/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.DispersersFromExpanders
import Mathlib.Tactic.NormNum

/-! # Checks of integer-threshold and spectral dispersal -/

open Finset MathlibExt.Combinatorics.Coding.Disperser MathlibExt.Combinatorics.SpectralExpander

-- The identity matching on four vertices expands by one up to the integer threshold two.
example (S : Finset (Fin 4)) (hS : 2 ≤ S.card) :
    (((S.biUnion fun x ↦ {x})ᶜ.card : ℝ) / 4) ≤ 1/2 := by
  have hA (T : Finset (Fin 4)) (_ : T.card ≤ 2) : (1 : ℝ) * T.card ≤
      (T.biUnion fun x ↦ {x}).card := by simp
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using
    (large_set_of_small_expansion _ hA hS).2.trans_eq (by norm_num)

-- In the double cover of K₄ a single left vertex misses just its right copy.
private abbrev K₄ := (⊤ : SimpleGraph (Fin 4))
private abbrev leftSet : Finset (Fin 4) := {0}
private abbrev missed := (leftSet.biUnion fun v ↦ K₄.neighborFinset v)ᶜ

example : missed = {0} := by decide

-- Here d = 3 and ρ = 1/3. For γ = 1/4 the guaranteed missing fraction is 4/9.
example : (missed.card : ℝ) / 4 ≤ 4/9 := by
  have hG : IsSpectralExpander K₄ 3 (1/3) := by
    convert isSpectralExpander_top (V := Fin 4) (by simp) using 1 <;> norm_num
  have h := missing_fraction_of_spectral_expansion hG (by decide) (γ := 1/4) (by norm_num)
    (S := leftSet) (by norm_num [leftSet])
  change (missed.card : ℝ) / (Fintype.card (Fin 4) : ℝ) ≤ (1/3 : ℝ)^2 / (1/4) at h
  simp only [Fintype.card_fin, Nat.cast_ofNat] at h
  exact h.trans_eq (by norm_num)

-- Dividing the already-normalized parameter by the degree again gives the false bound 4/81.
example : ¬ (missed.card : ℝ) / 4 ≤ 4/81 := by
  have h : missed = {0} := by decide
  rw [h]; norm_num
