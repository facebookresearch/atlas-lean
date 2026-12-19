/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Computability.TuringMachine.Program

/-! # An exact labelled return for Boolean-stack TM2 programs -/

@[expose] public section

namespace Cslib.Complexity.Internal.TM2Callable

open _root_.Turing Function MetaMathlibExt.TM2Program

set_option autoImplicit false

/- Keep each original statement action, redirecting every halt to a caller-owned label. -/
def returning {K A : Type} (done : Option A) :
    TM2.Stmt (fun _ : K => Bool) A Bool → TM2.Stmt (fun _ : K => Bool) (Option A) Bool
  | .push k f s => .push k f (returning done s)
  | .peek k f s => .peek k f (returning done s)
  | .pop k f s => .pop k f (returning done s)
  | .load f s => .load f (returning done s)
  | .branch f s t => .branch f (returning done s) (returning done t)
  | .goto f => .goto fun v => some (f v)
  | .halt => .goto fun _ => done

/- A live return label represents the original halted configuration with the same tapes. -/
def returnCfg {K A : Type} (done : Option A)
    (c : TM2.Cfg (fun _ : K => Bool) A Bool) : TM2.Cfg (fun _ : K => Bool) (Option A) Bool :=
  ⟨some (c.l.elim done some), c.var, c.stk⟩

/- The callable version has one new halt label, `none` in its live label type. -/
def returnProg {K A : Type} (M : A → TM2.Stmt (fun _ : K => Bool) A Bool) :
    Option A → TM2.Stmt (fun _ : K => Bool) (Option A) Bool
  | some l => returning none (M l)
  | none => .halt

private theorem returning_aux {K A : Type} [DecidableEq K]
    (s : TM2.Stmt (fun _ : K => Bool) A Bool) (v : Bool) (S : K → List Bool) :
    TM2.stepAux (returning none s) v S = returnCfg none (TM2.stepAux s v S) := by
  induction s generalizing v S with
  | push k f s ih => exact ih _ _
  | peek k f s ih => exact ih _ _
  | pop k f s ih => exact ih _ _
  | load f s ih => exact ih _ _
  | branch f s t ih₁ ih₂ =>
    cases h : f v <;>
      simp only [returning, TM2.stepAux, h, Bool.cond_true, Bool.cond_false, ih₁, ih₂]
  | goto f => rfl
  | halt => rfl

/- Redirecting halts into a labelled return changes neither the step count nor the tapes. -/
theorem return_runLe {K A : Type} [DecidableEq K]
    {M : A → TM2.Stmt (fun _ : K => Bool) A Bool} {B : ℕ}
    {c e : TM2.Cfg (fun _ : K => Bool) A Bool} (hr : RunLe M B c e) :
    RunLe (returnProg M) B (returnCfg none c) (returnCfg none e) := by
  obtain ⟨n, hn, h⟩ := hr
  refine ⟨n, hn, ?_⟩
  induction n generalizing c with
  | zero =>
    have he : c = e := Option.some.inj h
    subst e
    exact Run.zero _
  | succ n ih =>
    unfold Run at h
    rw [iterate_succ_apply] at h
    obtain ⟨l, v, S⟩ := c
    cases l with
    | none =>
      change (flip bind (TM2.step M))^[n] none = some e at h
      rw [iter_none] at h
      contradiction
    | some l =>
      have ht : Run M n (TM2.stepAux (M l) v S) e := h
      have hr := ih (Nat.le_of_succ_le hn) ht
      apply Run.head _ hr
      exact congrArg some (returning_aux (M l) v S)

end Cslib.Complexity.Internal.TM2Callable
