/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Protocols.Garbling.PointAndPermute
import Mathlib.Data.Fin.VecNotation
/-! Tests for point-and-permute garbling: the pad and tweak of each row, and correctness. -/

namespace Cslib.Crypto.ProjectiveGarbling.PointAndPermute.Tests

open Cslib.Circuits

variable {k : ℕ} (F : (Fin k → Bool) → ℕ × Bool × Bool → Fin (k + 1) → Bool)

-- Row `(α, β)` of gate `g` is `F(W_a^{v_a}, (g, α, β)) ⊕ F(W_b^{v_b}, (g, α, β)) ⊕ (W_c ‖ colour)`
-- with `v_a = α ⊕ π_a`, `v_b = β ⊕ π_b`, for a noncommutative gate, with the gate number and the
-- row's own colours in the tweak; the public gate stores its number.
example (g : ℕ) (k₀ k₁ l₀ l₁ : Fin k → Bool) (out : WireCoins (Fin k → Bool)) :
    garbleGate F g (fun a b => a && !b)
      ⟨(fun b => if b then k₁ else k₀), true⟩ ⟨(fun b => if b then l₁ else l₀), false⟩ out =
    (g, ⟨fun i => F k₁ (g, false, false) i ^^ F l₀ (g, false, false) i ^^
          tokenBits (out.label true) i,
        fun i => F k₁ (g, false, true) i ^^ F l₁ (g, false, true) i ^^
          tokenBits (out.label false) i,
        fun i => F k₀ (g, true, false) i ^^ F l₀ (g, true, false) i ^^
          tokenBits (out.label false) i,
        fun i => F k₀ (g, true, true) i ^^ F l₁ (g, true, true) i ^^
          tokenBits (out.label false) i⟩) := rfl

-- A token is the label followed by its colour as the last bit.
example (W : Fin k → Bool) (c : Bool) :
    tokenBits (W, c) (Fin.last k) = c ∧ ∀ i : Fin k, tokenBits (W, c) i.castSucc = W i := by
  simp [tokenBits]

-- The gates of a program are numbered `0, 1, …` in order.
private abbrev basis := binaryBasis (Bool → Bool → Bool)

private def line {g : ℕ} (f : Bool → Bool → Bool) (left right : Wire 2 g) : Line basis 2 g :=
  ⟨f, fun i => if i.val = 0 then left else right⟩

private def fanout : Circuit basis 2 5 :=
  let p₀ := Program.gate .empty (line (fun a b => a && !b) (.input 0) (.input 1))
  let p₁ := p₀.gate (line (fun u a => !u && a) (.gate 0) (.input 0))
  let p₂ := p₁.gate (line (· || ·) (.gate 0) (.gate 1))
  ⟨p₂, ![.gate 2, .gate 0, .gate 1, .input 1, .gate 0]⟩

example (si : Fin 2 → WireCoins (Fin k → Bool)) (sg : Fin 3 → WireCoins (Fin k → Bool)) :
    match garbleProgram F si fanout.program sg with
    | .gate (.gate (.gate .empty l₀) l₁) l₂ => [l₀.op.1, l₁.op.1, l₂.op.1] = [0, 1, 2]
    | _ => False := by
  simp [garbleProgram, fanout, garbleGate]

-- Correctness for every pad function `F`: every sampled garbling decodes to the circuit's output.
theorem correct {n m : ℕ} :
    (pointAndPermute k F n m).Correct (fun c => c.eval clearEval) := by
  intro c d hd x
  change d ∈ (PMF.map (fromCoins F c) _).support at hd
  simp only [PMF.mem_support_map_iff, Cslib.Probability.PMF.uniformOfFintype,
    Cslib.Probability.PMF.mem_support_uniformOfFinset_iff, Finset.mem_univ, true_and] at hd
  obtain ⟨coins, rfl⟩ := hd
  funext j
  change (((garbleProgram F coins.1 c.program coins.2).trace (evalGate F)
    (select (fun i => (coins.1 i).label) x) (c.outputs j)).2 ^^
    (Wire.elim coins.1 coins.2 (c.outputs j)).2) = _
  rw [trace_garbleProgram]
  simp [WireCoins.label, Circuit.eval]

-- So the five outputs of the fan-out circuit decode correctly on all four inputs.
example (d) (hd : d ∈ ((pointAndPermute k F 2 5).garble fanout).support) :
    ∀ a b : Bool, List.ofFn ((pointAndPermute k F 2 5).decode d.decoder
      ((pointAndPermute k F 2 5).eval d.circuit (select d.labels ![a, b]))) =
        [a, a && !b, a && b, b, a && !b] := by
  intro a b
  rw [correct F fanout d hd]
  revert a b
  decide

-- The decoding information is the permute bit of each output wire.
example (c : Circuit basis 2 5) (coins) (j : Fin 5) :
    (fromCoins F c coins).decoder j = (Wire.elim coins.1 coins.2 (c.outputs j)).2 := rfl

end Cslib.Crypto.ProjectiveGarbling.PointAndPermute.Tests
