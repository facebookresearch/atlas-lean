/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.ProverCircuitWitness

open ComplexityTheory.ProverWitness Cslib.Circuits Finset

private abbrev Reply := Fin 1 → Bool
private abbrev Log := List (Bool × Reply)
-- Two input wires and one NAND gate: 00,00 are its arguments and 10 designates the gate.
private def neg : Description 1 1 2 := (fun _ _ ↦ 0, fun _ ↦ 2)
private def echoInput : Description 1 1 2 := (fun _ _ ↦ 0, fun _ ↦ 0)
private def badOut : Description 1 1 2 := (fun _ _ ↦ 0, fun _ ↦ 3)
private def badUnused : Description 1 1 2 := (fun _ _ ↦ 2, fun _ ↦ 0)
private def ask (r : Bool) : Log → Bool
  | [] => r
  | (_, last) :: _ => last 0
private def view (h : Log) (q : Bool) : Fin 2 → Bool := ![q, h.isEmpty]
private def honest (_ : Log) (q : Bool) : Reply := fun _ ↦ !q
private def checks (_ : Bool) (h : Log) := h.all (fun e ↦ e.2 0 != e.1)

#guard (unpack 2 neg).isSome
#guard (unpack 2 badUnused).isNone && (unpack 2 badOut).isNone
#guard verify neg 2 ask view checks false && verify neg 2 ask view checks true
#guard !(verify echoInput 2 ask view checks true)
#guard !(verify badUnused 0 ask view checks true)
#guard (history ask honest false 3).map (fun z ↦ (z.1, z.2 0)) =
  [(false, true), (true, false), (false, true)]

-- With an uninformative question, one fixed witness cannot predict both private tapes.
private def privateTapeCheck (D : Description 1 1 2) (r : Bool) :=
  verify D 1 (fun _ _ ↦ false) view (fun seed h ↦ h.any (fun e ↦ e.2 0 == seed)) r
#guard ∀ D : Description 1 1 2, (univ.filter (fun r ↦ privateTapeCheck D r)).card ≤ 1
#guard privateTapeCheck neg true && privateTapeCheck echoInput false

private def typed : Circuit (Signature.mk Unit (fun _ ↦ 2)) 2 1 :=
  ⟨.gate .empty ⟨(), fun _ ↦ .input 0⟩, fun _ ↦ .gate 0⟩

example : Fintype.card (Description 1 1 2) = 64 := (encodable typed).2

example : ∃ D : Description 1 1 2, ∀ r, verify D 3 ask view checks r =
    checks r (history ask honest r 3) := by
  apply one_message typed 3 ask view checks honest
  intro r i _; funext j
  let q := ask r (history ask honest r i)
  change (!(q && q)) = (!q)
  simp

-- With no communication of the private bit, even arbitrary large, possibly malformed messages
-- are bounded by one accepting tape. This instantiates soundness without an honest circuit.
example {s u : ℕ} (D : Description s 1 u) :
    (univ.filter (fun r : Bool ↦ verify D 1 (fun _ _ ↦ false) view
      (fun seed h ↦ h.any (fun e ↦ e.2 0 == seed)) r)).card ≤ 1 := by
  apply soundness; intro S
  cases he : S [] false 0 <;> simp [history, he] <;> decide
