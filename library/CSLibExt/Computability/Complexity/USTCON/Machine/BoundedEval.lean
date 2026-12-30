/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Machine.BlockSound
public import CSLibExt.Computability.Complexity.USTCON.Machine.WalkUniform
public import CSLibExt.Computability.Complexity.USTCON.Machine.Verification
import Mathlib.Tactic

/-! # A single physical deadline for the walk's certified register executions

One polynomial in input length bounds the time to every certified verdict of the walk evaluator
on nonempty inputs with local fuel $2N+4$, and leaves room for the random word. Thus agreement
of that evaluator with the walk on every stream suffices for membership in randomized
logarithmic space.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON.Machine

open _root_.Turing Cslib.Complexity.FOTC.Internal Cslib.Complexity.Classes Polynomial
open MetaMathlibExt.Complexity.KeyTheorems.USTCONInL

/-- **Starting data frame.** All registers are zero, the input head is at the first bit,
and the initial logical coin cursor is zero. -/
def startFrame (x : List Bool) : Frame 48 x := ⟨fun _ => 0, 1, 0⟩

private abbrev label (code : Code 48) (j : ℕ) : Fin (code.slots + 1) :=
  ⟨min j code.slots, by omega⟩

private theorem topLayout (code : Code 48) :
    code.LaidOut code.program (label code) (label code code.slots) (label code code.slots) := by
  intro j hj
  simp [Code.program, label, Nat.min_eq_left hj.le, hj]

private theorem keep_halt {x : List Bool} (r : ℕ → Bool) (u : Cfg 48 Bool WalkState x × ℕ)
    (h : u.1.Halted) (t : ℕ) : (machineStep (by decide) walkCode.program r)^[t] u = u := by
  apply Function.iterate_fixed
  simp [machineStep, streamStep, readsCoin, Cslib.Turing.MultiTapeTM.stepWith, h]

private theorem padded_verdict {x : List Bool} (r : ℕ → Bool) {t T : ℕ} (le : t ≤ T) (b : Bool)
    (h : let u := (machineStep (by decide) walkCode.program r)^[t] ((Cfg.init .initScan x), 0)
         u.1.Halted ∧ u.1.output = [b]) :
    (logicalRun x T (fun i => r i)).output = [b] := by
  let f := machineStep (by decide) walkCode.program (x := x) r
  let u := f^[t] (Cfg.init .initScan x, 0)
  change u.1.Halted ∧ u.1.output = [b] at h
  have eq : logicalRun x T (fun i => r i) = (f^[T] (Cfg.init .initScan x, 0)).1 := by
    simpa [logicalRun, machineStep, walkTable, f] using onDemand_eq_stream readsCoin
      (fun (c : Cfg 48 Bool WalkState x) bit => Cslib.Turing.MultiTapeTM.stepWith (walkTable bit) c)
      r (.init .initScan x) 0 T
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [eq, Nat.add_comm t d, Function.iterate_add_apply]
  exact (congrArg (fun z => z.1.output) (keep_halt r u h.1 d)).trans h.2

/-- **Polynomial deadline for the concrete block evaluator.** There is a polynomial with
room for the entire random word such that every Boolean verdict certified by the walk code
with $2N+4$ guard tests per loop is the output of the on-demand machine by that deadline on
nonempty inputs of length $N$. The bound composes initialization, the block's instruction
polynomial, and the uniform transition budget for a register instruction. -/
theorem walk_eval_deadline : ∃ p : Polynomial ℕ, (∀ N, walkHorizon N * N.size < p.eval N) ∧
    ∀ {x : List Bool}, x ≠ [] → ∀ (r : ℕ → Bool) (b : Bool),
      walkCode.eval r (2 * x.length + 4) (startFrame x) = some (.error b) →
        (logicalRun x (p.eval x.length) (fun i => r i)).output = [b] := by
  let L := Fin (walkCode.slots + 1)
  obtain ⟨a, init⟩ := bounded_initialization (by decide : 0 < 48) L
  obtain ⟨c, core⟩ := exists_core_polynomial (by decide : 0 < 48) L
  let fuel : Polynomial ℕ := 2 * X + 4
  let words : Polynomial ℕ := 3 * ((2*X+1) * ((2*X+1)*(2*X+2))) * X
  let runtime := a + walkCode.bill.comp fuel * (c + X + 3)
  refine ⟨runtime + words + 1, fun N => ?_, fun {x} hx r b eval => ?_⟩
  · have le : N.size ≤ N := Nat.size_le.mpr Nat.lt_two_pow_self
    simp [words, walkHorizon]
    nlinarith only [Nat.mul_le_mul_left (walkHorizon N) le, Nat.zero_le (runtime.eval N),
      show walkHorizon N = 3 * ((2*N+1) * ((2*N+1)*(2*N+2))) from rfl]
  let N := x.length
  let C : ClockEnv 48 L x := ⟨by decide, walkCode.program, r, c.eval N, core _ _⟩
  obtain ⟨u, reachable, hq, hpos, hr, j, hj, enter⟩ := init walkCode.program x hx
  have ready : AtFrame C.positive C.prog (label walkCode 0) (startFrame x) u :=
    ⟨reachable, hq, hpos, fun _ => 0, fun _ => rfl, hr⟩
  have bad : C.prog.inst (label walkCode walkCode.slots) = .reject := by
    change walkCode.program.inst _ = _
    simp [label, Code.program]
  have block := walkCode.executes_eval C (2*N+4) walkCode_uniform _ _ _ (topLayout _) bad ready eval
  obtain ⟨k, hk, endpt⟩ := block
  have size : N.size ≤ N := Nat.size_le.mpr Nat.lt_two_pow_self
  have cost : k ≤ walkCode.bill.eval (2*N+4) * (c.eval N + N + 3) :=
    hk.trans (Nat.mul_le_mul_left _ (show C.unit ≤ c.eval N + N + 3 by
      change c.eval N + N.size + 3 ≤ _; omega))
  apply padded_verdict r (t := k + j) _ b
  · have initial : (machineStep (by decide) walkCode.program r)^[j]
        (Cfg.init .initScan x, 0) = (u, 0) := enter r 0
    rw [Function.iterate_add_apply, initial]
    exact endpt
  · simp [runtime, fuel, Polynomial.eval_comp]
    dsimp [N] at cost
    omega

/-- **Reduction to a total bounded register evaluation.** If on each nonempty input and
logical stream the concrete assembly evaluator with $2|x|+4$ local guard tests returns the
bit of the edge-list walk, then the compiled table witnesses randomized-logspace membership.
There is no time or space hypothesis on this implication. -/
theorem mem_rl_of_walk_eval (sim : ∀ {x : List Bool}, x ≠ [] → ∀ r : ℕ → Bool,
    walkCode.eval r (2*x.length+4) (startFrame x) = some (.error (runWalk x (fun i => r i)))) :
    ustconDec ∈ RL := by
  obtain ⟨p, wordLt, run⟩ := walk_eval_deadline
  apply mem_rl_of_output_refinement p (fun n => (wordLt n).le)
  intro x w
  let bits (j : ℕ) := if hj : j < p.eval x.length then w ⟨j, hj⟩ else false
  by_cases hx : x = []
  · subst x
    have hpos : 0 < p.eval 0 := by simpa [walkHorizon] using wordLt 0
    have h := padded_verdict (x := []) bits (t := 1) (T := p.eval 0) hpos false ⟨rfl, rfl⟩
    rw [runWalk_reject [] rfl]
    simpa [bits] using h
  · have h := run hx bits _ (sim hx bits)
    have ea (i : Fin (walkHorizon x.length * x.length.size)) :
        bits i = w (i.castLE (wordLt _).le) := by
      simp only [bits, dite_eq_left (i.isLt.trans (wordLt _))]
      rfl
    simpa only [ea, show (fun i : Fin (p.eval x.length) => bits i) = w by funext i; simp [bits]]
      using h

end Cslib.Complexity.USTCON.Machine
