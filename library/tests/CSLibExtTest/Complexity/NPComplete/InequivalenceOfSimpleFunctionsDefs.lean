/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.InequivalenceOfSimpleFunctionsDefs

namespace MetaMathlibExt.Complexity.NPComplete.InequivalenceOfSimpleFunctions

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : InequivalenceOfSimpleFunctionsInstance) :
    inequivalenceOfSimpleFunctionsDec (bitEncode i) = true ↔
      WellFormed i ∧ InequivalenceOfSimpleFunctionsFeasible i := by
  simp [inequivalenceOfSimpleFunctionsDec, bitDecode_bitEncode]

/-- `tokens` of a variable. -/
private theorem tokens_var (k : ℕ) : (SimpleExpr.var k).tokens = [(0, k, 0)] := by
  unfold SimpleExpr.tokens; rw [WellFounded.fix_eq]

/-- `tokens` of `s`. -/
private theorem tokens_succ (e : SimpleExpr) :
    (SimpleExpr.succ e).tokens = (1, 0, 0) :: e.tokens := by
  unfold SimpleExpr.tokens; rw [WellFounded.fix_eq]

/-- `tokens` of `plus`. -/
private theorem tokens_plus (e e' : SimpleExpr) :
    (SimpleExpr.plus e e').tokens = (3, 0, 0) :: (e.tokens ++ e'.tokens) := by
  unfold SimpleExpr.tokens; rw [WellFounded.fix_eq]

/-- `tokens` of `div`. -/
private theorem tokens_div (e : SimpleExpr) (t : ℕ) :
    (SimpleExpr.div e t).tokens = (4, t, 0) :: e.tokens := by
  unfold SimpleExpr.tokens; rw [WellFounded.fix_eq]

/-- `eval` of a variable. -/
private theorem eval_var (a : ℕ → ℕ) (k : ℕ) : (SimpleExpr.var k).eval a = a k := by
  unfold SimpleExpr.eval; rw [WellFounded.fix_eq]

/-- `eval` of `s`. -/
private theorem eval_succ (a : ℕ → ℕ) (e : SimpleExpr) :
    (SimpleExpr.succ e).eval a = e.eval a + 1 := by
  unfold SimpleExpr.eval; rw [WellFounded.fix_eq]

/-- `eval` of `p`. -/
private theorem eval_pred (a : ℕ → ℕ) (e : SimpleExpr) :
    (SimpleExpr.pred e).eval a = e.eval a - 1 := by
  unfold SimpleExpr.eval; rw [WellFounded.fix_eq]

/-- `eval` of `div`. -/
private theorem eval_div (a : ℕ → ℕ) (e : SimpleExpr) (t : ℕ) :
    (SimpleExpr.div e t).eval a = e.eval a / t := by
  unfold SimpleExpr.eval; rw [WellFounded.fix_eq]

/-- `eval` of `mod`. -/
private theorem eval_mod (a : ℕ → ℕ) (e : SimpleExpr) (t : ℕ) :
    (SimpleExpr.mod e t).eval a = e.eval a % t := by
  unfold SimpleExpr.eval; rw [WellFounded.fix_eq]

/-- `eval` of `w`. -/
private theorem eval_w (a : ℕ → ℕ) (e e' : SimpleExpr) :
    (SimpleExpr.w e e').eval a = if e'.eval a = 0 then e.eval a else 0 := by
  unfold SimpleExpr.eval; rw [WellFounded.fix_eq]
  simp

/-- `eval` of `select`. -/
private theorem eval_select (a : ℕ → ℕ) (i : ℕ) (es : List SimpleExpr) :
    (SimpleExpr.select i es).eval a = (es.map fun e => e.eval a).getD (i - 1) 0 := by
  unfold SimpleExpr.eval; rw [WellFounded.fix_eq]
  simp

/-- The only expression with token list `[(0, 0, 0)]` is `x₀`. -/
private theorem eq_var_zero (f : SimpleExpr) (h : f.tokens = [(0, 0, 0)]) : f = .var 0 := by
  cases f <;> unfold SimpleExpr.tokens at h <;> rw [WellFounded.fix_eq] at h <;> simp_all

/-- No expression has the empty token list. -/
private theorem tokens_ne_nil (f : SimpleExpr) : f.tokens ≠ [] := by
  cases f <;> unfold SimpleExpr.tokens <;> rw [WellFounded.fix_eq] <;> simp

/-- The operators evaluate as documented: `p` stops at `0`, `div` and `mod` are floor division and
remainder, `w` tests its second argument, and `select` is `1`-based. -/
example : (SimpleExpr.pred (.var 0)).eval (fun _ => 0) = 0 ∧
    (SimpleExpr.div (.var 0) 2).eval (fun _ => 7) = 3 ∧
    (SimpleExpr.mod (.var 0) 2).eval (fun _ => 7) = 1 ∧
    (SimpleExpr.w (.var 0) (.var 1)).eval (fun k => k + 5) = 0 ∧
    (SimpleExpr.select 2 [.var 0, .var 1]).eval (fun k => k + 5) = 6 := by
  simp [eval_pred, eval_div, eval_mod, eval_w, eval_select, eval_var]

/-- Token lists are prefix lists: `plus(x₀, s(x₁))` lists the operator, then its operands. -/
example : (SimpleExpr.plus (.var 0) (.succ (.var 1))).tokens =
    [(3, 0, 0), (0, 0, 0), (1, 0, 0), (0, 1, 0)] := by
  simp [tokens_plus, tokens_succ, tokens_var]

/-- `x₀` and `s(x₀)` differ everywhere: accepted. -/
example : inequivalenceOfSimpleFunctionsDec
    (bitEncode ((1, [(0, 0, 0)], [(1, 0, 0), (0, 0, 0)]) :
      InequivalenceOfSimpleFunctionsInstance)) = true :=
  (dec_bitEncode _).2 ⟨⟨⟨⟨.var 0, tokens_var 0⟩, by decide⟩,
      ⟨⟨.succ (.var 0), by rw [tokens_succ, tokens_var]⟩, by decide⟩⟩,
    ⟨.var 0, .succ (.var 0), tokens_var 0, by rw [tokens_succ, tokens_var], fun _ => 0,
      by rw [eval_succ, eval_var]; decide⟩⟩

/-- `x₀` and `x₀` agree everywhere: the well-formed instance is rejected. -/
example : WellFormed ((1, [(0, 0, 0)], [(0, 0, 0)]) : InequivalenceOfSimpleFunctionsInstance) ∧
    inequivalenceOfSimpleFunctionsDec
      (bitEncode ((1, [(0, 0, 0)], [(0, 0, 0)]) : InequivalenceOfSimpleFunctionsInstance)) =
        false := by
  refine ⟨⟨⟨⟨.var 0, tokens_var 0⟩, by decide⟩, ⟨⟨.var 0, tokens_var 0⟩, by decide⟩⟩, ?_⟩
  cases h : inequivalenceOfSimpleFunctionsDec
    (bitEncode ((1, [(0, 0, 0)], [(0, 0, 0)]) : InequivalenceOfSimpleFunctionsInstance))
  · rfl
  · obtain ⟨-, f, g, hf, hg, a, ha⟩ := (dec_bitEncode _).1 h
    rw [eq_var_zero f hf, eq_var_zero g hg] at ha
    exact absurd rfl ha

/-- With no variables, `x₀` and `x₁` are still separated, but they are not expressions over
`X`: malformed. -/
example : InequivalenceOfSimpleFunctionsFeasible ((0, [(0, 0, 0)], [(0, 1, 0)])) ∧
    ¬ WellFormed ((0, [(0, 0, 0)], [(0, 1, 0)]) : InequivalenceOfSimpleFunctionsInstance) :=
  ⟨⟨.var 0, .var 1, tokens_var 0, tokens_var 1, fun k => k, by rw [eval_var, eval_var]; decide⟩,
    fun h => absurd h.1.2 (by decide)⟩

/-- Division by `0` is malformed, although `div(x₀, 0)` is the constant `0`, unlike `x₀`. -/
example : InequivalenceOfSimpleFunctionsFeasible ((1, [(4, 0, 0), (0, 0, 0)], [(0, 0, 0)])) ∧
    ¬ WellFormed ((1, [(4, 0, 0), (0, 0, 0)], [(0, 0, 0)]) :
      InequivalenceOfSimpleFunctionsInstance) :=
  ⟨⟨.div (.var 0) 0, .var 0, by rw [tokens_div, tokens_var], tokens_var 0, fun _ => 1,
      by rw [eval_div, eval_var]; decide⟩,
    fun h => absurd h.1.2 (by decide)⟩

/-- Selector index `0` is malformed (selectors are `1`-based). -/
example : ¬ WellFormed ((1, [(7, 0, 1), (0, 0, 0)], [(0, 0, 0)]) :
    InequivalenceOfSimpleFunctionsInstance) := fun h => absurd h.1.2 (by decide)

/-- The empty token list is the token list of no expression, so it is never feasible. -/
example : ¬ InequivalenceOfSimpleFunctionsFeasible ((1, [], [(0, 0, 0)])) :=
  fun ⟨f, _, hf, _⟩ => tokens_ne_nil f hf

/-- A lone continuation bit is a truncated instance encoding. -/
example : inequivalenceOfSimpleFunctionsDec [true] = false := by
  have h : bitDecode (α := InequivalenceOfSimpleFunctionsInstance) [true] = none := rfl
  simp [inequivalenceOfSimpleFunctionsDec, h]

end MetaMathlibExt.Complexity.NPComplete.InequivalenceOfSimpleFunctions
