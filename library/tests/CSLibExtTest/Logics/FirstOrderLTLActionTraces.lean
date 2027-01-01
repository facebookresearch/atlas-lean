/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.FirstOrderLTLActionTraces
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Fintype.Basic

/-!
# Tests for `CSLibExt.Logics.FirstOrderLTLActionTraces`

A signature with one sort, no function symbols, one unary uninterpreted operator and no
interpreted operators, and a temporal structure over it with the set `ℕ` and a trace of length
one whose event is empty. On it, `¬ X φ` holds for every `φ` (there is no next position), every
quantified formula `∀(x) : p. φ` holds (there is no action), and the sentence `∃(x) : p. p(x)`
does not hold. Binding the variable of `p` to the argument of an action gives it that value, so
`∀(x) : p. p(x)` holds wherever the event at `0` is a single action.
-/

namespace CSLibExtTest.Logics.FirstOrderLTLActionTraces

open Cslib.FirstOrderLTL

/-- The test signature: one sort, no function symbols, one unary uninterpreted operator, no
interpreted operators. -/
private def Γ₀ : Signature where
  Srt := Unit
  Fn := Empty
  UOp := Unit
  IOp := Empty
  finite_srt := inferInstance
  nonempty_srt := inferInstance
  finite_fn := inferInstance
  finite_uop := inferInstance
  finite_iop := inferInstance
  fnArgs := Empty.elim
  fnRes := Empty.elim
  uopArgs _ := [()]
  iopArgs := Empty.elim

/-- The test temporal structure: the set `ℕ` and a trace of length one with an empty event. -/
private def M₀ : TemporalStructure Γ₀ where
  dom _ := ℕ
  enc _ := inferInstance
  nonempty _ := inferInstance
  fn f := f.elim
  fn_computable f := f.elim
  rel _ r := r.elim
  rel_computable _ r := r.elim
  len := ((1 : ℕ) : ℕ∞)
  len_pos := ENat.natCast_lt_natCast.mpr Nat.one_pos
  ev _ := ∅
  ev_finite _ := Set.finite_empty

example (φ : Formula Γ₀) : M₀.Satisfies (.not (.next φ)) := by
  rintro v ⟨h, -⟩
  exact absurd (ENat.natCast_lt_natCast.mp h) (by omega)

example (ks : Fin 1 → ℕ) (φ : Formula Γ₀) : M₀.Satisfies (.forallAct () ks φ) := by
  intro v d hd
  exact absurd hd (Set.notMem_empty _)

/-- The sentence `∃(x) : p. p(x)`. -/
private def someAction : Formula Γ₀ :=
  .existsAct () (fun _ => 0) (.uatom () fun _ => .var _ 0)

example : someAction.IsSentence := by
  ext x
  simp [someAction, Formula.existsAct, Formula.freeVars, Term.vars, Γ₀]
  exact Iff.rfl

example : ¬ M₀.Satisfies someAction := by
  intro h
  have h0 := h fun _ _ => (0 : ℕ)
  simp only [someAction, Formula.existsAct, Formula.Holds] at h0
  exact h0 fun d hd => absurd hd (Set.notMem_empty _)

/-- The sentence `∀(x) : p. p(x)`, with `x` the variable `((), 0)`. -/
private def allActionsHold : Formula Γ₀ :=
  .forallAct () (fun _ => 0) (.uatom () fun _ => .var _ 0)

/-- Binding the one variable of the unary operator to the argument of an action gives that variable
the argument's value. -/
private theorem bind_self (M : TemporalStructure Γ₀) (v : M.Valuation)
    (d : (i : Fin 1) → M.dom ()) : (v.bind () (fun _ => 0) d) () 0 = d 0 := by
  change ((List.finRange 1).foldl (fun w j => w.update () 0 (d j)) v) () 0 = d 0
  simp only [List.finRange, List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil]
  simp [TemporalStructure.Valuation.update]
  exact fun h => absurd rfl h

example (M : TemporalStructure Γ₀) (a : Action Γ₀ M.dom) (hev : M.ev 0 = {a}) :
    M.Satisfies allActionsHold := by
  intro v
  show ∀ d, (⟨(), d⟩ : Action Γ₀ M.dom) ∈ M.ev 0 → _
  intro d hd
  -- the only action is `a`; binding `x` to its argument makes `p(x)` the action `a` again
  rw [hev, Set.mem_singleton_iff] at hd
  subst hd
  change (⟨(), fun j => M.evalTerm (v.bind () (fun _ => 0) d) (.var _ 0)⟩ : Action Γ₀ M.dom) ∈
    M.ev 0
  rw [hev, Set.mem_singleton_iff]
  have hj : (fun j : Fin 1 => M.evalTerm (v.bind () (fun _ => 0) d) (.var _ 0)) = d := by
    funext j
    obtain rfl : j = 0 := Subsingleton.elim j 0
    exact bind_self M v d
  exact congrArg (Sigma.mk ()) hj

end CSLibExtTest.Logics.FirstOrderLTLActionTraces
