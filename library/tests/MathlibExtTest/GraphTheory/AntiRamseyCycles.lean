/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.AntiRamseyCycles
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the anti-Ramsey numbers of cycles

The slope `(k - 2) / 2 + 1 / (k - 1)` is `1` for triangles and `4 / 3` for four-cycles. The
hypothesis `3 ≤ k` is needed: `cycleGraph 2` is a single edge, so every colouring of a complete
graph with an edge has a rainbow copy of it, while the formula would give slope `1`.
-/

open MathlibExt.GraphTheory.AntiRamseyCyclesErdosProblem1105Wanted
open SimpleGraph

namespace MathlibExtTest.GraphTheory.AntiRamseyCycles

/-- Triangles: `AR(n, C₃) = n + O(1)`. -/
example : ∃ C : ℝ, ∀ n : ℕ, |(antiRamseyNum (cycleGraph 3) n : ℝ) - n| ≤ C := by
  obtain ⟨C, hC⟩ := antiRamseyCycleLinear_holds 3 le_rfl
  refine ⟨C, fun n => ?_⟩
  have := hC n
  norm_num at this
  exact this

/-- Four-cycles: `AR(n, C₄) = (4 / 3) n + O(1)`. -/
example : ∃ C : ℝ, ∀ n : ℕ, |(antiRamseyNum (cycleGraph 4) n : ℝ) - 4 / 3 * n| ≤ C := by
  obtain ⟨C, hC⟩ := antiRamseyCycleLinear_holds 4 (by norm_num)
  refine ⟨C, fun n => ?_⟩
  have := hC n
  norm_num at this
  exact this

private theorem antiRamseyNum_cycleGraph_two {n : ℕ} (hn : 2 ≤ n) :
    antiRamseyNum (cycleGraph 2) n = 0 := by
  have hempty : {k | ∃ c : TopEdgeLabeling (Fin n) (Fin k), Function.Surjective c ∧
      ∀ f : (cycleGraph 2).Copy ⊤, ¬ IsRainbow f.toHom c} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro k ⟨c, -, hc⟩
    let f : (cycleGraph 2).Copy (⊤ : SimpleGraph (Fin n)) :=
      ⟨⟨Fin.castLE hn, fun h => by
        rw [top_adj]; exact fun e => h.ne (Fin.castLE_injective hn e)⟩, Fin.castLE_injective hn⟩
    apply hc f
    have hsub : Subsingleton (cycleGraph 2).edgeSet := by
      refine ⟨fun ⟨e, he⟩ ⟨e', he'⟩ => Subtype.ext ?_⟩
      induction e using Sym2.inductionOn with
      | _ a b =>
        induction e' using Sym2.inductionOn with
        | _ a' b' =>
          have h1 : a ≠ b := (mem_edgeSet _).1 he |>.ne
          have h2 : a' ≠ b' := (mem_edgeSet _).1 he' |>.ne
          rw [Sym2.eq_iff]
          omega
    exact Function.injective_of_subsingleton _
  unfold antiRamseyNum
  rw [hempty, csSup_empty, Nat.bot_eq_zero]

/-- The hypothesis `3 ≤ k` cannot be weakened to `2 ≤ k`. -/
example : ¬ ∃ C : ℝ, ∀ n : ℕ,
    |(antiRamseyNum (cycleGraph 2) n : ℝ) - (((2 : ℕ) - 2 : ℝ) / 2 + 1 / ((2 : ℕ) - 1 : ℝ)) * n| ≤
      C := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have h := hC (n + 2)
  rw [antiRamseyNum_cycleGraph_two (by omega)] at h
  norm_num at h
  linarith [(abs_le.1 h).1]

end MathlibExtTest.GraphTheory.AntiRamseyCycles
