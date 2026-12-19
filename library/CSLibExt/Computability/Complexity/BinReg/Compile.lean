/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.BinReg.Defs
public import MathlibExt.Computability.Complexity
public import Mathlib.Computability.Encoding
public import CSLibExt.Computability.Complexity.BinReg.Compile.Phases

/-!
# Binary register programs run in polynomial time

A binary register program that, started with `n` in its input register, halts within a number
of steps polynomial in the bit length of `n` decides, through its output register, a problem in
`P` on binary-encoded inputs.

The proof runs the program on a multi-stack machine (`Compile.mprog`) that keeps each register
as a stack of bits, least significant on top, and executes each primitive statement or condition
by a four-state transducer over the bits of its operands (`Compile.Bits`, `Compile.Instr`). A
statement lengthens a register by at most one bit, so a run of `t` program steps from registers
of at most `B` bits takes at most `t (8 (B + t) + 8)` machine steps (`Compile.sim`). The machine
is a component of the decider host `Host.isPolyTime_decider`, with input and output phases in
`Compile.Phases`.
-/

public section

namespace Cslib.Complexity.BinReg

open Compile in
/-- **Register programs with polynomially many steps decide problems in P.** Let $g$ be a function
from natural numbers to booleans. Suppose that some binary register program, started on each
natural number $n$ held in one register with $0$ in the others, terminates within $q(s)$ steps,
where $s$ is the number of binary digits of $n$ and $q$ is a fixed polynomial with natural
coefficients, with a fixed output register nonzero exactly when $g(n)$ is true. Then the decision
problem that accepts a bit string exactly when $g$ is true on the natural number Mathlib's binary
decoding assigns to it belongs to P.

Source: derived here. -/
theorem mem_P_of_exec {R : ℕ} (prog : Stmt R) (iIn iOut : Fin R) (g : ℕ → Bool)
    (q : Polynomial ℕ)
    (h : ∀ n, ∃ σ' steps, Exec prog (initRegs iIn n) σ' steps ∧
      steps ≤ q.eval (Nat.size n) ∧ g n = decide (σ' iOut ≠ 0)) :
    (fun x : List Bool => g (Computability.decodeNat x)) ∈ MetaMathlibExt.ComplexityTheory.P := by
  set N := size prog with hN
  set G := code prog 0 N with hGdef
  have hP : Placed G prog 0 N := placed_code prog 0 N
  have hGN : G N = none := code_eq_none prog 0 N N (Or.inr (by omega))
  set Qp : Polynomial ℕ := q.comp (Polynomial.X + 1) with hQp
  set p : Polynomial ℕ := Qp * (Polynomial.C 8 * (Polynomial.X + 1 + Qp) + 8) +
    Polynomial.C 3 * Polynomial.X + Qp + 6 with hp
  change MetaMathlibExt.ComplexityTheory.IsPolyTime _
  refine Host.isPolyTime_decider (c := comp N G iIn iOut) (cX := (Stk.X : Stk R))
    (cO := (Stk.O : Stk R)) (gX := id) (start := (Lab.inp1 : Lab N))
    (done := (Lab.done : Lab N)) (Equiv.refl Bool) _ p rfl (fun x => ?_)
  obtain ⟨σ', t, hE, ht, hg⟩ := h (Computability.decodeNat x)
  obtain ⟨v₁, S₁, r₁, hS₁⟩ := input_run (N := N) (G := G) (iIn := iIn) (iOut := iOut) x
  obtain ⟨v₂, S₂, r₂, hS₂⟩ := sim (iIn := iIn) (iOut := iOut) hE 0 N hP (by simp [N]) le_rfl S₁
    (x.length + 1) hS₁ v₁
  obtain ⟨v₃, S₃, r₃, hO⟩ := output_run (iIn := iIn) (iOut := iOut) hGN hS₂ v₂
  have htQ : t ≤ Qp.eval x.length := by
    rw [hQp, Polynomial.eval_comp]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    exact ht.trans (MetaMathlibExt.TM2Composition.eval_mono q (size_decodeNat_le x))
  have hcost : cost t (x.length + 1) ≤
      Qp.eval x.length * (8 * (x.length + 1 + Qp.eval x.length) + 8) :=
    Nat.mul_le_mul htQ (by omega)
  have hpe : p.eval x.length = Qp.eval x.length * (8 * (x.length + 1 + Qp.eval x.length) + 8) +
      3 * x.length + Qp.eval x.length + 6 := by
    simp only [hp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_ofNat]
  refine ⟨v₃, S₃, ?_, ?_⟩
  · have r := ((r₁.le le_rfl).trans r₂).trans r₃
    refine r.mono ?_
    rw [hpe]
    omega
  · rw [hO, hg]; rfl

end Cslib.Complexity.BinReg
