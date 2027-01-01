/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Machine.BlockClock
import Mathlib.Tactic

/-! # Soundness and time of the structured boundary evaluator

If a uniform block is laid out in the program with a rejecting failure exit, every successful
boundary evaluation is realized by the tape machine from a matching ready configuration. Its
instruction polynomial at the local loop fuel, times the cost of one clock unit, bounds the
physical transitions to the reported outcome.
-/

public section

namespace Cslib.Complexity.USTCON.Machine

open _root_.Turing Cslib.Complexity.FOTC.Internal Polynomial

variable {R : ℕ} {L : Type} {x : List Bool}
local notation "RC" => Cfg R Bool (CompState R L) x

private theorem loop_steps (C : ClockEnv R L x) (F : ℕ) (op : Op R) (a : Code R)
    (guard body next : L) (U : UniformOp (@op)) (hi : C.prog.inst guard = op body next)
    (bodyOK : ∀ {s : Frame R x} {c : RC} {z}, AtFrame C.positive C.prog body s c →
      a.eval C.coins F s = some z → C.Done (c, s.used) (a.bill.eval F) (atLabel guard z))
    (fuel : ℕ) {s : Frame R x} {c : RC} {z} (ready : AtFrame C.positive C.prog guard s c)
    (eval : whileEval (fun u => tick C.coins u (op true false)) (a.eval C.coins F) fuel s =
      some z) :
    C.Done (c, s.used) (fuel * (1 + a.bill.eval F)) (atLabel next z) := by
  induction fuel generalizing s c z with
  | zero => simp [whileEval] at eval
  | succ t ih =>
    rw [whileEval] at eval
    cases h : tick C.coins s (op true false) with
    | none => simp [h, thenExit] at eval
    | some o =>
      have g := C.select ready hi U h
      cases o with
      | error b =>
        obtain rfl : Except.error b = z := by simpa only [h, thenExit, Option.some.injEq] using eval
        exact g.mono (by rw [Nat.succ_mul]; omega)
      | ok pair =>
        obtain ⟨tag, s'⟩ := pair
        cases tag with
        | false =>
          obtain rfl : Except.ok s' = z := by simpa [h, thenExit] using eval
          exact g.mono (by rw [Nat.succ_mul]; omega)
        | true =>
          simp only [h, thenExit, ite_true] at eval
          cases hbody : a.eval C.coins F s' with
          | none => simp [hbody] at eval
          | some res =>
            cases res with
            | error b =>
              obtain rfl : Except.error b = z := by simpa [hbody] using eval
              have head : C.Done (c, s.used) 1 (.ok (body, s')) := g
              exact (head.thenDo fun _ h' => bodyOK h' hbody).mono (by rw [Nat.succ_mul]; omega)
            | ok s'' =>
              have he := by simpa only [hbody] using eval
              have head : C.Done (c, s.used) 1 (.ok (body, s')) := g
              apply (head.thenDo (j := a.bill.eval F + t * (1 + a.bill.eval F)) ?_).mono
              · rw [Nat.succ_mul]; omega
              · intro _ h'
                have bodySeg := bodyOK h' hbody
                exact bodySeg.thenDo fun _ h'' => ih h'' he

/-- **Physical execution of a successfully evaluated block.** Suppose the block is laid out
in the given register program, its two-exit instructions are uniform in their destinations,
and its failure exit rejects. Every certified normal or halting outcome is realized on the
actual table, with the reported frame and logical cursor on a normal exit. The transition
bound is the block's instruction polynomial evaluated at the local loop fuel, multiplied
by the clock unit for this input. -/
theorem Code.executes_eval (C : ClockEnv R L x) (F : ℕ) (code : Code R) (uniform : code.Uniform)
    (lab : ℕ → L) (next bad : L) (layout : code.LaidOut C.prog lab next bad)
    (reject : C.prog.inst bad = .reject) {s : Frame R x} {c : RC} {z}
    (ready : AtFrame C.positive C.prog (lab 0) s c) (eval : code.eval C.coins F s = some z) :
    C.Done (c, s.used) (code.bill.eval F) (atLabel next z) := by
  induction code generalizing lab next s c z with
  | atom op =>
    change UniformOp (@op) at uniform
    have inst : C.prog.inst (lab 0) = op next bad := layout 0 (by simp [slots])
    simp only [Code.eval] at eval
    simp only [bill, Polynomial.eval_ofNat]
    cases h : tick C.coins s (op true false) with
    | none => simp [h, thenExit] at eval
    | some o =>
      have hit := C.select ready inst uniform h
      cases o with
      | error b =>
        obtain rfl : Except.error b = z := by simpa [h, thenExit] using eval
        exact hit.mono (by decide)
      | ok pair =>
        obtain ⟨b, u⟩ := pair
        cases b with
        | true =>
          obtain rfl : Except.ok u = z := by simpa [h, thenExit] using eval
          exact hit.mono (by decide)
        | false =>
          obtain rfl : Except.error false = z := by simpa [h, thenExit] using eval
          have seg : C.Done (c, s.used) 1 (.ok (bad, u)) := hit
          exact seg.thenDo fun _ h' => C.rejectAt h' reject
  | seq a b ia ib =>
    simp only [Code.eval] at eval
    simp only [bill, Polynomial.eval_add]
    cases h : a.eval C.coins F s with
    | none => simp [h, thenExit] at eval
    | some o =>
      have seg := ia uniform.1 lab (lab a.slots) layout.seqLeft ready h
      cases o with
      | error v =>
        obtain rfl : Except.error v = z := by simpa [h, thenExit] using eval
        exact seg.mono (by omega)
      | ok u =>
        apply seg.thenDo
        intro d h'
        exact ib uniform.2 _ next layout.seqRight h' (by simpa [h, thenExit] using eval)
  | branch op a b ia ib =>
    have inst : C.prog.inst (lab 0) = op (lab 1) (lab (1+a.slots)) := layout 0 (by simp [slots])
    simp only [Code.eval] at eval
    simp only [bill, Polynomial.eval_add, Polynomial.eval_one]
    cases h : tick C.coins s (op true false) with
    | none => simp [h, thenExit] at eval
    | some o =>
      have seg := C.select ready inst uniform.1 h
      cases o with
      | error v =>
        obtain rfl : Except.error v = z := by simpa [h, thenExit] using eval
        exact seg.mono (by omega)
      | ok pair =>
        obtain ⟨tag, u⟩ := pair
        cases tag with
        | true =>
          have head : C.Done (c, s.used) 1 (.ok (lab 1, u)) := seg
          exact (head.thenDo fun _ h' => ia uniform.2.1 _ next layout.yes h'
            (by simpa [h, thenExit] using eval)).mono (by omega)
        | false =>
          have head : C.Done (c, s.used) 1 (.ok (lab (1+a.slots), u)) := seg
          exact (head.thenDo fun _ h' => ib uniform.2.2 _ next layout.no h'
            (by simpa [h, thenExit] using eval)).mono (by omega)
  | loop op a ih =>
    have inst : C.prog.inst (lab 0) = op (lab 1) next := layout 0 (by simp [slots])
    simp only [bill, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add,
      Polynomial.eval_one]
    exact loop_steps C F (@op) a _ _ _ uniform.1 inst
      (fun ready' ev => ih uniform.2 _ (lab 0) layout.loopBody ready' ev) F ready eval

end Cslib.Complexity.USTCON.Machine
