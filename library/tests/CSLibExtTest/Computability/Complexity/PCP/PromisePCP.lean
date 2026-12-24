/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PCP.PromisePCP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Logics.Propositional.CookReckhowProperties

namespace Cslib.Complexity.Classes

open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameLoop

-- An always-accepting verifier needs no resources, even for a partial promise.
example (Y : Set (List Bool)) : (Y, ∅) ∈ PromisePCP 0 0 := by
  refine ⟨by simp, fun _ => 0, isPolyTime_const 0, ⟨0, fun _ => Nat.zero_le _⟩,
    fun _ => [], fun _ => true, isPolyTime_const [], isPolyTime_const true,
    ⟨0, 0, 0, fun _ _ => ⟨Nat.zero_le _, fun _ => Nat.zero_le _⟩⟩, ?_⟩
  exact fun _ => ⟨fun _ => ⟨fun _ => false, fun _ => rfl⟩, fun h => h.elim⟩

-- Even with an exponential budget the same verifier works with a polynomial budget.
example {P : Set (List Bool) × Set (List Bool)} {q : ℕ → ℕ}
    (h : P ∈ PromisePCP (fun n => 2 ^ n) q) :
    ∃ p : Polynomial ℕ, P ∈ PromisePCP (fun n => p.eval n) q := by
  obtain ⟨hd, m, hm, ⟨p, hp⟩, Q, D, hQ, hD, ⟨_, d, n₀, hb⟩, hv⟩ := h
  refine ⟨p, hd, m, hm, ⟨p, hp⟩, Q, D, hQ, hD, ⟨1, d, n₀, ?_⟩, hv⟩
  exact fun x hx => ⟨by simpa using hp x.length, (hb x hx).2⟩

private def checkBit (t : List Bool × List Bool × List Bool) : Bool :=
  t.2.1.headD false || (t.1.headD false && t.2.2.headD false)

private theorem polyCheckBit : IsPolyTime checkBit := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyHead (polyFirstFrame.comp hu)
  have hc := polyHead ((polyAfterFrame.comp polyFirstFrame).comp hu)
  have ha := polyHead ((polyAfterFrame.comp polyAfterFrame).comp hu)
  apply polyEncoded ((IsPolyTime.combine Bool.or hc (IsPolyTime.combine Bool.and hx ha)).comp
    isPolyTime_singleton)
  rintro ⟨x, coins, answers⟩
  let s := delimit (bitEncode x) ++ (delimit (bitEncode coins) ++ bitEncode answers)
  change [(unframeBits (firstFrame (afterFrame s))).headD false ||
    ((unframeBits (firstFrame s)).headD false &&
      (unframeBits (afterFrame (afterFrame s))).headD false)] = [checkBit (x, coins, answers)]
  simp [s, unframeBits_encode, checkBit]

-- The proof can supply the required bit on the yes input. On the no input exactly one of
-- the two seeds succeeds, regardless of the proof. The query list counts both occurrences.
example : ({[true]}, {[]}) ∈ PromisePCP 1 1 := by
  refine ⟨by simp, fun _ => 1, isPolyTime_const 1, ⟨1, fun _ => by simp⟩,
    fun _ => [3, 3], checkBit, isPolyTime_const _, polyCheckBit,
    ⟨1, 2, 0, fun _ _ => ⟨le_rfl, fun _ => le_rfl⟩⟩, ?_⟩
  intro x
  constructor
  · rintro rfl
    exact ⟨fun _ => true, fun ρ => by simp [checkBit]⟩
  · rintro rfl π
    have hs : {ρ : Fin 1 → Bool | ρ 0 = true} = {fun _ => true} := by
      ext ρ
      change ρ 0 = true ↔ ρ = fun _ => true
      exact ⟨fun h => funext fun i => (congrArg ρ (Fin.eq_zero i)).trans h, fun h => congrFun h 0⟩
    simp [checkBit, List.ofFn_succ, hs]

end Cslib.Complexity.Classes
