/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Machines.KorecRegisterMachine
import Mathlib.Computability.PartrecCode
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Korec's register machine model: tests

* The adder `R₀ := R₁ + R₂` has size `(3, 4)` and outputs `2` on the inputs `1` and `1`.
* A machine that only increments never halts, so it is not strongly universal.
* Mathlib's numbering of the codes of partial recursive functions is effective.
-/

namespace CSLibExtTest.Computability.Machines.KorecRegisterMachine

open Cslib.Computability.Machines.KorecRegisterMachine

-- The adder on 3 registers and the labels `Fin 5`, halting at `4`: `0 : SUB(1), 1, 2`,
-- `1 : ADD(0), 0`, `2 : SUB(2), 3, 4` and `3 : ADD(0), 2`.
private def adder : Machine 3 (Fin 5) where
  start := 0
  halt := 4
  prog j := ![.sub 1 1 2, .add 0 0, .sub 2 3 4, .add 0 2, .add 0 0] j.1

example : (korecRegisterMachines 3 (Fin 5)).1 adder = (3, 4) := by
  rw [korecRegisterMachines_eq]
  show adder.size = (3, 4)
  rw [Machine.size_eq]
  decide

-- A step of the adder at a label carrying `SUB(r), k, ℓ`.
private theorem adder_sub {j : Fin 5} (hj : j ≠ adder.halt) {r : Fin 3} {k ℓ : Fin 5}
    (hP : adder.prog ⟨j, hj⟩ = .sub r k ℓ) (R : Fin 3 → ℕ) {b : Fin 5 × (Fin 3 → ℕ)}
    (hb : (if R r = 0 then some (ℓ, R) else some (k, Function.update R r (R r - 1))) = some b) :
    b ∈ adder.step (j, R) :=
  ((Machine.step_sub adder hj hP R).trans hb).symm ▸ rfl

-- A step of the adder at a label carrying `ADD(r), k`.
private theorem adder_add {j : Fin 5} (hj : j ≠ adder.halt) {r : Fin 3} {k : Fin 5}
    (hP : adder.prog ⟨j, hj⟩ = .add r k) (R : Fin 3 → ℕ) {b : Fin 5 × (Fin 3 → ℕ)}
    (hb : some (k, Function.update R r (R r + 1)) = some b) : b ∈ adder.step (j, R) :=
  ((Machine.step_add adder hj hP R).trans hb).symm ▸ rfl

example : 2 ∈ (korecRegisterMachines 3 (Fin 5)).2.1 adder 1 1 := by
  rw [korecRegisterMachines_eq]
  show 2 ∈ adder.eval 1 1
  rw [Machine.mem_eval_iff]
  refine ⟨![2, 0, 0], ?_, rfl⟩
  have h0 : Machine.initRegs 3 1 1 = ![0, 1, 1] := by
    funext r
    fin_cases r <;> simp [Machine.initRegs_apply]
  rw [h0]
  refine .head (b := (1, ![0, 0, 1])) (adder_sub (j := 0) (by decide) rfl _ (by decide)) ?_
  refine .head (b := (0, ![1, 0, 1])) (adder_add (j := 1) (by decide) rfl _ (by decide)) ?_
  refine .head (b := (2, ![1, 0, 1])) (adder_sub (j := 0) (by decide) rfl _ (by decide)) ?_
  refine .head (b := (3, ![1, 0, 0])) (adder_sub (j := 2) (by decide) rfl _ (by decide)) ?_
  refine .head (b := (2, ![2, 0, 0])) (adder_add (j := 3) (by decide) rfl _ (by decide)) ?_
  refine .head (b := (4, ![2, 0, 0])) (adder_sub (j := 2) (by decide) rfl _ (by decide)) ?_
  exact .refl

-- A machine on one register that increments `R₀` forever at its start label `0`.
private def loop : Machine 1 (Fin 2) where
  start := 0
  halt := 1
  prog _ := .add 0 0

-- The machine `loop` never halts.
private theorem loop_eval (a b : ℕ) : loop.eval a b = Part.none := by
  refine Part.eq_none_iff.2 fun y hy => ?_
  obtain ⟨R, hR, -⟩ := (Machine.mem_eval_iff loop a b y).1 hy
  have key : ∀ c, StateTransition.Reaches loop.step (loop.start, Machine.initRegs 1 a b) c →
      c.1 = 0 := by
    intro c hc
    induction hc with
    | refl => rfl
    | @tail c d _ hst ih =>
      obtain ⟨j, S⟩ := c
      obtain rfl : j = 0 := ih
      rw [Machine.step_add loop (j := 0) (by decide) rfl] at hst
      obtain rfl := Option.mem_some_iff.1 hst
      rfl
  have h1 : (1 : Fin 2) = 0 := key _ hR
  exact absurd h1 (by decide)

example : ¬ (korecRegisterMachines 1 (Fin 2)).2.2 loop := by
  rw [korecRegisterMachines_eq]
  show ¬ loop.StronglyUniversal
  rw [Machine.stronglyUniversal_iff]
  rintro ⟨φ, g, hφ, -, hU⟩
  obtain ⟨e, he⟩ := ((isEffectiveNumbering_iff φ).1 hφ).2 (fun _ => Part.some 0)
    (Partrec.const' (Part.some 0))
  have h := hU e 0
  rw [loop_eval, he] at h
  exact Part.some_ne_none 0 h.symm

-- Mathlib's codes of partial recursive functions, numbered by `Denumerable.ofNat`.
example : IsEffectiveNumbering fun e => (Denumerable.ofNat Nat.Partrec.Code e).eval := by
  rw [isEffectiveNumbering_iff]
  refine ⟨Nat.Partrec.Code.eval_part.comp ((Primrec.ofNat _).to_comp.comp Computable.fst)
    Computable.snd, fun f hf => ?_⟩
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 hf)
  exact ⟨Encodable.encode c, by simp [hc]⟩

end CSLibExtTest.Computability.Machines.KorecRegisterMachine
