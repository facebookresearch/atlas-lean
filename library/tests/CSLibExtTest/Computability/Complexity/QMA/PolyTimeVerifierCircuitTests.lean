/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.PolyTimeVerifierCircuit
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Tests: quantum circuits for a polynomial-time predicate with fair coins

The predicate below reads one witness bit and one coin, so the circuits accept the witness `true`
with probability $1/2$ and never accept the witness `false`.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.PolyTimeVerifierCircuitTests

set_option autoImplicit false

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QMA
open MetaMathlibExt.ComplexityTheory

#print axioms exists_gates_of_isPolyTime

private theorem coin_probability (b : Bool) : ∀ p, p = 1 →
    (Set.ncard {r : Fin p → Bool | (b && (List.ofFn r).headD false) = true} : ℝ) / 2 ^ p =
      if b then 1 / 2 else 0 := by
  rintro _ rfl
  have h : Set.ncard {r : Fin 1 → Bool | (b && (List.ofFn r).headD false) = true} =
      if b then 1 else 0 := by
    rw [Set.ncard_eq_toFinset_card']
    revert b
    decide
  rw [h]
  cases b <;> norm_num

/-- Circuits that accept when the witness bit and the coin are both `1`: on every input, the
witness `true` is accepted with probability `1/2` and the witness `false` with probability `0`. -/
theorem exists_gates_witness_and_coin :
    ∃ (a : Polynomial ℕ) (gates : List Bool → List QGate), IsPolyTime gates ∧
      ∀ (x : List Bool) (b : Bool),
        acceptProb (applyCircuit (x.length + [b].length + a.eval x.length) (gates x)
          (initState x [b].length (a.eval x.length) (basisState [b]))) =
        if b then 1 / 2 else 0 := by
  have hhead : IsPolyTime fun w : List Bool => w.headD false :=
    Cslib.Complexity.PolynomialEncoding.FrameLoop.polyHead PolyTime.polyId
  have hR : IsPolyTime fun t : List Bool × List Bool × List Bool =>
      t.2.1.headD false && t.2.2.headD false :=
    (PolyTime.pair ((PolyTime.snd.comp PolyTime.fst).comp hhead)
      ((PolyTime.snd.comp PolyTime.snd).comp hhead)).comp PolyTime.band
  obtain ⟨a, s, gates, hpoly, -, -, h⟩ := exists_gates_of_isPolyTime hR 1 1
  refine ⟨a, gates, hpoly, fun x b => ?_⟩
  rw [h x [b] (by simp)]
  exact coin_probability b _ (by simp)

#print axioms exists_gates_witness_and_coin

end Cslib.Complexity.Classes.QMA.PolyTimeVerifierCircuitTests
