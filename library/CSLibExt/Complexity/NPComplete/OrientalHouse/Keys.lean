/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.PortTags
import Mathlib.Tactic.FinCases

/-!
# Global keys of the local stops

Give every mark, outlet and mouth the name of its track. Number the seams
on each link from the signal toward the gate. Each side of each seam then
belongs to a unique signal, gate or intermediate spacer.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Plan

open Tile Net PortTags Connectors PortWalk

variable (P : Plan)

/-- Local labels on a core, signal, gate or spacer, respectively. -/
noncomputable def Label : P.Chunk → Type
  | .inl h => Fin (2 * P.span h) × Bool
  | .inr (.inl ⟨false, v⟩) => Sig (P.drawing.template (P.drawing.rep v)).shape
  | .inr (.inl ⟨true, v⟩) => Gate (P.drawing.template (P.drawing.rep v)).shape
  | .inr (.inr _) => Bool × Fin 5

abbrev Stop := Σ i : P.Chunk, P.Label i

theorem length_pos (a : P.Arm) : 0 < len P a := (geometry P a).1

noncomputable def last (a : P.Arm) : Fin (len P a) :=
  ⟨len P a - 1, by have := P.length_pos a; omega⟩

/-- Name the stop by track or by the seam to which it belongs. -/
noncomputable def key : P.Stop → P.Jack
  | ⟨.inl h, (j, b)⟩ => if b then .outlet (P.numbering ⟨h, j⟩) else .mark (P.numbering ⟨h, j⟩)
  | ⟨.inr (.inl ⟨false, v⟩), (i, .inl t)⟩ => .mouth (P.drawing.addresses false ⟨v, i⟩, t)
  | ⟨.inr (.inl ⟨false, v⟩), (i, .inr k)⟩ =>
    let a := P.drawing.addresses false ⟨v, i⟩
    .jack a k ⟨0, P.length_pos a⟩ false
  | ⟨.inr (.inl ⟨true, v⟩), (i, k)⟩ =>
    let a := P.drawing.addresses true ⟨v, i⟩
    .jack a k (P.last a) true
  | ⟨.inr (.inr ⟨a, j⟩), (b, k)⟩ =>
    if b then .jack a k ⟨j.val - 1, by omega⟩ true else .jack a k ⟨j.val, j.property.2⟩ false

/-- Recover the actual fragment by testing whether the side is at an endpoint. -/
noncomputable def decodeStop : P.Jack → P.Stop
  | .mark a => let s := P.numbering.symm a; ⟨.inl s.1, (s.2, false)⟩
  | .outlet a => let s := P.numbering.symm a; ⟨.inl s.1, (s.2, true)⟩
  | .mouth (a, t) =>
    let z := (P.drawing.addresses false).symm a
    ⟨.inr (.inl ⟨false, z.1⟩), (z.2, .inl t)⟩
  | .jack a k i false => if h : i.val = 0 then
      let z := (P.drawing.addresses false).symm a
      ⟨.inr (.inl ⟨false, z.1⟩), (z.2, .inr k)⟩
    else ⟨.inr (.inr ⟨a, ⟨i.val, by omega⟩⟩), (false, k)⟩
  | .jack a k i true => if h : i.val + 1 < len P a then
      ⟨.inr (.inr ⟨a, ⟨i.val + 1, by omega⟩⟩), (true, k)⟩
    else
      let z := (P.drawing.addresses true).symm a
      ⟨.inr (.inl ⟨true, z.1⟩), (z.2, k)⟩

theorem key_bijective : Function.Bijective P.key := by
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨P.decodeStop, ?_, ?_⟩
  · rintro ⟨h | (⟨(_ | _), v⟩ | ⟨a, j⟩), x⟩
    · rcases x with ⟨i, b⟩
      let pack (z : Σ h, Fin (2 * P.span h)) : P.Stop := ⟨.inl z.1, (z.2, b)⟩
      have he := congrArg pack (P.numbering.symm_apply_apply ⟨h, i⟩)
      cases b <;> exact he
    · rcases x with ⟨i, r⟩
      let pack (z : Σ v : P.drawing.Station false, (P.drawing.template (P.drawing.rep v)).Index) :
          P.Stop := ⟨.inr (.inl ⟨false, z.1⟩), (z.2, r)⟩
      have he := congrArg pack ((P.drawing.addresses false).symm_apply_apply ⟨v, i⟩)
      cases r <;> exact he
    · rcases x with ⟨i, k⟩
      let pack (z : Σ v : P.drawing.Station true, (P.drawing.template (P.drawing.rep v)).Index) :
          P.Stop := ⟨.inr (.inl ⟨true, z.1⟩), (z.2, k)⟩
      have last (a) : ¬(P.last a).val + 1 < len P a := by dsimp only [Plan.last]; omega
      simp only [key, decodeStop, last, dite_false]
      exact congrArg pack ((P.drawing.addresses true).symm_apply_apply ⟨v, i⟩)
    · rcases x with ⟨(_ | _), k⟩
      · simp [key, decodeStop, j.property.1.ne']
      · have e : j.val - 1 + 1 = j.val := by omega
        have lt : j.val - 1 + 1 < len P a := e.symm ▸ j.property.2
        simp only [key, decodeStop, ite_true, lt, dite_true]
        exact congrArg (fun z : {n : ℕ // 0 < n ∧ n < len P a} =>
          (⟨.inr (.inr ⟨a, z⟩), (true, k)⟩ : P.Stop)) (Subtype.ext e)
  rintro (j | j | ⟨a, t⟩ | ⟨a, k, i, (_ | _)⟩)
  · simp [decodeStop, key]
  · simp [decodeStop, key]
  · simp [decodeStop, key]
  · rw [decodeStop]
    split
    · next h =>
      let zero (a) : P.Jack := .jack a k ⟨0, P.length_pos a⟩ false
      exact (congrArg zero ((P.drawing.addresses false).apply_symm_apply a)).trans
        (congrArg (fun i => Port.jack a k i false) (Fin.ext h.symm))
    · rfl
  rw [decodeStop]
  split
  · rfl
  · let endAt (a) : P.Jack := .jack a k (P.last a) true
    exact (congrArg endAt ((P.drawing.addresses true).apply_symm_apply a)).trans
      (congrArg (fun i => Port.jack a k i true) (Fin.ext (by dsimp only [Plan.last]; omega)))

/-- The closed step on labels, before crossing to other pieces. -/
noncomputable def successor : ∀ i, P.Label i → P.Label i
  | .inl _, (j, b) => (j, !b)
  | .inr (.inl ⟨false, _⟩), t => signalNext _ t
  | .inr (.inl ⟨true, _⟩), t => gateNext _ t
  | .inr (.inr _), (b, k) => (!b, k)

noncomputable def turn : P.Jack → P.Jack := by
  classical
  exact PortWalk.turn P.drawing.circuit.expand.net (len P) P.length_pos

theorem successor_key (i) (t : P.Label i) :
    P.turn (P.key ⟨i, t⟩) = P.key ⟨i, P.successor i t⟩ := by
  classical
  rcases i with h | (⟨(_ | _), v⟩ | ⟨a, j⟩)
  · rcases t with ⟨x, _ | _⟩ <;> rfl
  · rcases t with ⟨x, t | k⟩
    · cases t <;> rfl
    · rfl
  · rcases t with ⟨x, k⟩
    let T := P.drawing.template (P.drawing.rep v)
    let A := fun i : T.Index => P.drawing.addresses true ⟨v, i⟩
    let N := P.drawing.circuit.expand.net
    have nxt (i) : N.gate (A i) = A (finRotate _ i) := by
      have e := P.drawing.arms_next (P.drawing.rep v) i
      rw [(P.drawing.rep_spec v).2] at e
      exact e.symm
    have prev (i) : N.gate.symm (A i) = A ((finRotate _).symm i) := by
      rw [Equiv.symm_apply_eq, nxt, Equiv.apply_symm_apply]
    have inj : Function.Injective A := P.drawing.arms_inj _
    let exit (a : P.Arm) (k) : P.Jack := .jack a k (P.last a) true
    have final (a) : ¬(P.last a).val + 1 < len P a := by dsimp only [Plan.last]; omega
    have step : P.turn (exit (A x) k) =
        let u := N.circles (A x, PortWalk.track k)
        exit u.1 ((lane u.2).getD 0) := by
      unfold turn exit
      rw [PortWalk.turn, dite_eq_right (final _)]
      rfl
    refine step.trans ?_
    change _ = exit (A (gateNext T.shape (x, k)).1) (gateNext T.shape (x, k)).2
    change T.Index at x
    fin_cases k <;> by_cases e : finRotate (centers T.shape).length x = x <;>
      simp [gateNext, circles, PortWalk.track, lane, prev, nxt, inj.eq_iff, e,
        -finRotate_apply]
  · rcases t with ⟨(_ | _), k⟩
    · simp only [turn, key, successor, PortWalk.turn, Bool.false_eq_true, ite_false,
        j.property.1.ne', dite_false, Bool.not_false, ite_true]
    · have e : j.val - 1 + 1 = j.val := by omega
      simp only [turn, key, successor, PortWalk.turn, ite_true, e, j.property.2, dite_true,
        Bool.not_true, Bool.false_eq_true, ite_false]

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Plan
