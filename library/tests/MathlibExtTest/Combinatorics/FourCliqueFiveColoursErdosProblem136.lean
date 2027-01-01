/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.FourCliqueFiveColoursErdosProblem136
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Finset Filter
open MathlibExt.Combinatorics.FourCliqueFiveColoursErdosProblem136Wanted

-- Apply both sides of the limit at tolerance 1/60 and clear the positive vertex count.
example : ∀ᶠ n : ℕ in atTop,
    49 * n < 60 * fourFiveColourNumber n ∧ 60 * fourFiveColourNumber n < 51 * n := by
  have lim := fourFiveColourNumberAsymptotic_holds
  unfold fourFiveColourNumberAsymptotic at lim
  have good := Metric.tendsto_nhds.mp lim (1 / 60 : ℝ) (by norm_num)
  filter_upwards [good, eventually_ge_atTop 1] with n hn hp
  have pos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [Real.dist_eq, abs_lt] at hn
  have lo : (49 : ℝ) / 60 < (fourFiveColourNumber n : ℝ) / n := by linarith [hn.1]
  have hi : (fourFiveColourNumber n : ℝ) / n < (51 : ℝ) / 60 := by linarith [hn.2]
  have a := (lt_div_iff₀ pos).mp lo
  have b := (div_lt_iff₀ pos).mp hi
  constructor
  · exact_mod_cast (show (49 : ℝ) * n < 60 * fourFiveColourNumber n by linarith)
  · exact_mod_cast (show (60 : ℝ) * fourFiveColourNumber n < 51 * n by linarith)

-- The first nonvacuous instance is sharp: just one pair of edges may repeat a colour.
private def four : Fin 4 → Fin 4 → Fin 5 :=
  ![![0, 0, 0, 1], ![0, 0, 2, 3], ![0, 2, 0, 4], ![1, 3, 4, 0]]

example : fourFiveColourNumber 4 = 5 := by
  have feasible : HasFourFiveColouring 4 5 := by
    refine ⟨four, by decide, ?_⟩
    intro v
    have onto := (Finite.injective_iff_surjective (f := (v : Fin 4 → Fin 4))).mp v.injective
    have incl : (univ.offDiag.image fun p : Fin 4 × Fin 4 => four p.1 p.2) ⊆
        univ.offDiag.image (fun p => four (v p.1) (v p.2)) := by
      intro c hc
      obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hc
      obtain ⟨a, rfl⟩ := onto i
      obtain ⟨b, rfl⟩ := onto j
      exact mem_image.mpr ⟨(a,b), mem_offDiag.mpr ⟨mem_univ _,mem_univ _,
        fun e => (mem_offDiag.mp hij).2.2 (congrArg v e)⟩, rfl⟩
    exact (by decide : 5 ≤ (univ.offDiag.image fun p : Fin 4 × Fin 4 => four p.1 p.2).card).trans
      (card_le_card incl)
  unfold fourFiveColourNumber
  refine Nat.le_antisymm (Nat.sInf_le feasible) (le_csInf ⟨5, feasible⟩ ?_)
  rintro k ⟨c, _, h⟩
  exact (h (Function.Embedding.refl _)).trans ((card_le_univ _).trans_eq (Fintype.card_fin k))
