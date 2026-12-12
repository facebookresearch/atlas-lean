/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.InequivalenceOfSimpleFunctionsPlusModDefs

namespace MetaMathlibExt.Complexity.NPComplete.InequivalenceOfSimpleFunctionsPlusMod

open MetaMathlibExt.Complexity.NPComplete.InequivalenceOfSimpleFunctions (SimpleExpr)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : InequivalenceOfSimpleFunctionsPlusModInstance) :
    inequivalenceOfSimpleFunctionsPlusModDec (bitEncode i) = true ↔
      WellFormed i ∧ InequivalenceOfSimpleFunctionsPlusModFeasible i := by
  simp [inequivalenceOfSimpleFunctionsPlusModDec, bitDecode_bitEncode]

/-- The instance type. -/
private abbrev Inst : Type := InequivalenceOfSimpleFunctionsPlusModInstance

/-- `tokens` of a variable. -/
private theorem tokens_var (k : ℕ) : (SimpleExpr.var k).tokens = [(0, k, 0)] := by
  unfold SimpleExpr.tokens; rw [WellFounded.fix_eq]

/-- `tokens` of `s`. -/
private theorem tokens_succ (e : SimpleExpr) :
    (SimpleExpr.succ e).tokens = (1, 0, 0) :: e.tokens := by
  unfold SimpleExpr.tokens; rw [WellFounded.fix_eq]

/-- `tokens` of `mod`. -/
private theorem tokens_mod (e : SimpleExpr) (t : ℕ) :
    (SimpleExpr.mod e t).tokens = (5, t, 0) :: e.tokens := by
  unfold SimpleExpr.tokens; rw [WellFounded.fix_eq]

/-- `eval` of a variable. -/
private theorem eval_var (a : ℕ → ℕ) (k : ℕ) : (SimpleExpr.var k).eval a = a k := by
  unfold SimpleExpr.eval; rw [WellFounded.fix_eq]

/-- `eval` of `s`. -/
private theorem eval_succ (a : ℕ → ℕ) (e : SimpleExpr) :
    (SimpleExpr.succ e).eval a = e.eval a + 1 := by
  unfold SimpleExpr.eval; rw [WellFounded.fix_eq]

/-- `eval` of `mod`. -/
private theorem eval_mod (a : ℕ → ℕ) (e : SimpleExpr) (t : ℕ) :
    (SimpleExpr.mod e t).eval a = e.eval a % t := by
  unfold SimpleExpr.eval; rw [WellFounded.fix_eq]

/-- The only expression with token list `[(0, 0, 0)]` is `x₀`. -/
private theorem eq_var_zero (f : SimpleExpr) (h : f.tokens = [(0, 0, 0)]) : f = .var 0 := by
  cases f <;> unfold SimpleExpr.tokens at h <;> rw [WellFounded.fix_eq] at h <;> simp_all

/-- `x₀` and `mod(x₀, 2)` differ at `x₀ = 3`: accepted. -/
example : inequivalenceOfSimpleFunctionsPlusModDec
    (bitEncode ((1, [(0, 0, 0)], [(5, 2, 0), (0, 0, 0)]) :
      InequivalenceOfSimpleFunctionsPlusModInstance)) = true :=
  (dec_bitEncode _).2 ⟨⟨⟨⟨⟨.var 0, tokens_var 0⟩, by decide⟩,
      ⟨⟨.mod (.var 0) 2,
        by rw [tokens_mod, tokens_var]⟩, by decide⟩⟩, by decide⟩,
    ⟨.var 0, .mod (.var 0) 2, tokens_var 0,
      by rw [tokens_mod, tokens_var], fun _ => 3,
      by rw [eval_mod, eval_var]; decide⟩⟩

/-- `x₀` and `x₀` agree everywhere: the well-formed instance is rejected. -/
example : WellFormed ((1, [(0, 0, 0)], [(0, 0, 0)]) : Inst) ∧
    inequivalenceOfSimpleFunctionsPlusModDec
      (bitEncode ((1, [(0, 0, 0)], [(0, 0, 0)]) : Inst)) = false := by
  refine ⟨⟨⟨⟨⟨.var 0, tokens_var 0⟩, by decide⟩, ⟨⟨.var 0, tokens_var 0⟩, by decide⟩⟩, by decide⟩,
    ?_⟩
  cases h : inequivalenceOfSimpleFunctionsPlusModDec
    (bitEncode ((1, [(0, 0, 0)], [(0, 0, 0)]) : Inst))
  · rfl
  · obtain ⟨-, f, g, hf, hg, a, ha⟩ := (dec_bitEncode _).1 h
    rw [eq_var_zero f hf, eq_var_zero g hg] at ha
    exact absurd rfl ha

/-- The parent accepts `x₀` against `s(x₀)`, but `s` is not one of `plus`, `mod`: malformed. -/
example : InequivalenceOfSimpleFunctions.WellFormed
      ((1, [(0, 0, 0)], [(1, 0, 0), (0, 0, 0)]) : InequivalenceOfSimpleFunctionsPlusModInstance) ∧
    InequivalenceOfSimpleFunctionsPlusModFeasible ((1, [(0, 0, 0)], [(1, 0, 0), (0, 0, 0)])) ∧
    ¬ WellFormed ((1, [(0, 0, 0)], [(1, 0, 0), (0, 0, 0)]) :
      InequivalenceOfSimpleFunctionsPlusModInstance) :=
  ⟨⟨⟨⟨.var 0, tokens_var 0⟩, by decide⟩, ⟨⟨.succ (.var 0), by rw [tokens_succ, tokens_var]⟩,
      by decide⟩⟩,
    ⟨.var 0, .succ (.var 0), tokens_var 0, by rw [tokens_succ, tokens_var], fun _ => 0,
      by rw [eval_succ, eval_var]; decide⟩,
    fun h => absurd h.2 (by decide)⟩

/-- With no variables, `x₀` and `x₁` are still separated, but they are not expressions over
`X`: malformed. -/
example : InequivalenceOfSimpleFunctionsPlusModFeasible ((0, [(0, 0, 0)], [(0, 1, 0)])) ∧
    ¬ WellFormed ((0, [(0, 0, 0)], [(0, 1, 0)]) : InequivalenceOfSimpleFunctionsPlusModInstance) :=
  ⟨⟨.var 0, .var 1, tokens_var 0, tokens_var 1, fun k => k, by rw [eval_var, eval_var]; decide⟩,
    fun h => absurd h.1.1.2 (by decide)⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : inequivalenceOfSimpleFunctionsPlusModDec [true] = false := by
  have h : bitDecode (α := InequivalenceOfSimpleFunctionsPlusModInstance) [true] = none := rfl
  simp [inequivalenceOfSimpleFunctionsPlusModDec, h]

end MetaMathlibExt.Complexity.NPComplete.InequivalenceOfSimpleFunctionsPlusMod
