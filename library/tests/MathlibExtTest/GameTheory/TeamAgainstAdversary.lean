/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.TeamAgainstAdversary
import Mathlib.Tactic

/-! # Tests for a team against an adversary

The examples give guarantees of two members with three options, $2/3$ with a common draw and at most
$1/4$, attained, with independent draws; the guarantee $2/9$ of two members who draw uniformly from
three options; the value $1/8$ for three members with two options; the guarantee $3/4$ of one member
with $4$ options; and the bound $0$ for two members with one option. Every hypothesis is proved. -/

open Finset Convexity
open MathlibExt.GameTheory.TeamAgainstAdversary

namespace MathlibExtTest.GameTheory.TeamAgainstAdversary

/-- Two members with three options: a common draw guarantees $2/3$, and independent draws
guarantee at most $1/4$, which some pair of mixed strategies attains. -/
example : (∃ μ, correlatedGuarantee (n := 2) (k := 3) μ = 2 / 3) ∧
    (∀ x, independentGuarantee (n := 2) (k := 3) x ≤ 1 / 4) ∧
    ∃ x, independentGuarantee (n := 2) (k := 3) x = 1 / 4 := by
  obtain ⟨⟨μ, hμ⟩, -⟩ := isGreatest_correlatedGuarantee (n := 2) (k := 3)
  obtain ⟨-, ⟨x, hx⟩, hub⟩ := isGreatest_independentGuarantee_two (k := 3) (by norm_num)
  refine ⟨⟨μ, by rw [hμ]; norm_num⟩, fun y => hub ⟨y, rfl⟩, ⟨x, hx⟩⟩

/-- Two members who both draw uniformly from three options guarantee only $2/9$: against every
guess they choose the same other option with probability $2/9$. -/
example : independentGuarantee (n := 2) (k := 3) (fun _ => StdSimplex.barycenter) = 2 / 9 := by
  have h : ∀ a : Fin 3, ∑ b ∈ univ.erase a,
      ∏ i : Fin 2, ((fun _ => (StdSimplex.barycenter : StdSimplex ℝ (Fin 3))) i).weights b =
        2 / 9 := by
    intro a
    simp only [StdSimplex.weights_barycenter_apply, Fintype.card_fin, prod_const, card_univ,
      sum_const, card_erase_of_mem (mem_univ a), nsmul_eq_mul]
    norm_num
  apply le_antisymm
  · exact (inf'_le _ (mem_univ 0)).trans_eq (h 0)
  · exact le_inf' _ _ fun a _ => (h a).ge

/-- Three members with two options guarantee at most $1/8$ when they draw independently, and $1/8$
is attained. -/
example : (∀ x, independentGuarantee (n := 3) (k := 2) x ≤ 1 / 8) ∧
    ∃ x, independentGuarantee (n := 3) (k := 2) x = 1 / 8 := by
  obtain ⟨⟨x, hx⟩, hub⟩ := isGreatest_independentGuarantee_two_options (n := 3)
  refine ⟨fun y => (hub ⟨y, rfl⟩).trans_eq (by norm_num), ⟨x, by rw [hx]; norm_num⟩⟩

/-- One member with $4$ options guarantees $3/4$. -/
example : ∃ x, independentGuarantee (n := 1) (k := 4) x = 3 / 4 := by
  obtain ⟨⟨x, hx⟩, -⟩ := isGreatest_independentGuarantee_one (k := 4)
  exact ⟨x, by rw [hx]; norm_num⟩

/-- With one option the adversary's guess is the only option: every correlated guarantee of a
team of two members is at most $0$. -/
example (μ : StdSimplex ℝ (Fin 2 → Fin 1)) : correlatedGuarantee μ ≤ 0 := by
  have := (isGreatest_correlatedGuarantee (n := 2) (k := 1)).2 ⟨μ, rfl⟩
  norm_num at this
  exact this

end MathlibExtTest.GameTheory.TeamAgainstAdversary
