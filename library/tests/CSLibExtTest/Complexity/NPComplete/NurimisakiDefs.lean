/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.NurimisakiDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.Nurimisaki

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : NurimisakiInstance) :
    nurimisakiDec (bitEncode i) = true ↔ WellFormed i ∧ NurimisakiFeasible i := by
  simp [nurimisakiDec, bitDecode_bitEncode]

/-- Two circled cells side by side. -/
private abbrev pair : NurimisakiInstance := [[(true, 0), (true, 0)]]

/-- One circled cell. -/
private abbrev single : NurimisakiInstance := [[(true, 0)]]

/-- In a grid of one row and one column, no cell has a neighbor. -/
private theorem no_adj {i : NurimisakiInstance} (hr : rows i = 1) (hc : cols i = 1)
    (x w : Fin (rows i) × Fin (cols i)) : ¬ (Grid i).Adj x w := by
  have := x.1.isLt; have := x.2.isLt; have := w.1.isLt; have := w.2.isLt
  rw [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj]
  omega

/-- A grid of one cell has connected white cells when its cell is white. -/
private theorem one_connected {i : NurimisakiInstance} (hr : rows i = 1) (hc : cols i = 1) :
    ((Grid i).induce {x | (fun _ _ => false : ℕ → ℕ → Bool) x.1 x.2 = false}).Connected := by
  have e : ∀ a b : Fin (rows i) × Fin (cols i), a = b := fun a b =>
    Prod.ext (Fin.ext (by have := a.1.isLt; have := b.1.isLt; omega))
      (Fin.ext (by have := a.2.isLt; have := b.2.isLt; omega))
  have : Nonempty {x : Fin (rows i) × Fin (cols i) |
      (fun _ _ => false : ℕ → ℕ → Bool) x.1 x.2 = false} :=
    ⟨⟨(⟨0, by omega⟩, ⟨0, by omega⟩), rfl⟩⟩
  exact SimpleGraph.Connected.mk fun a b => by rw [show a = b from Subtype.ext (e a.1 b.1)]

/-- With both cells white each is a Misaki: its one white neighbor is the other cell. -/
private theorem pair_feasible : NurimisakiFeasible pair := by
  have adj : ∀ x w : Fin (rows pair) × Fin (cols pair), (Grid pair).Adj x w ↔ x ≠ w := by
    intro x w
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := x
    obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := w
    change a < 1 at ha
    change b < 2 at hb
    change c < 1 at hc
    change d < 2 at hd
    simp only [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, ne_eq, Prod.mk.injEq,
      Fin.ext_iff]
    omega
  refine ⟨fun _ _ => false, fun x => ?_, fun x _ hpos => ?_, ?_, fun r c hr => ?_⟩
  · have hx : (clue pair x).1 = true := by revert x; decide
    refine ⟨fun _ => ⟨rfl, ?_⟩, fun _ => hx⟩
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := x
    have hb' : b < 2 := hb
    let o : Fin (rows pair) × Fin (cols pair) :=
      (⟨0, by decide⟩, ⟨1 - b, by change 1 - b < 2; omega⟩)
    refine ⟨o, ⟨(adj _ _).2 fun h => by simp [o, Prod.ext_iff] at h; omega, rfl⟩, fun w hw => ?_⟩
    obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := w
    have hne := (adj _ _).1 hw.1
    have : a = 0 := by have : a < 1 := ha; omega
    have : c = 0 := by have : c < 1 := hc; omega
    have : d < 2 := hd
    simp only [o, ne_eq, Prod.mk.injEq, Fin.mk.injEq, not_and] at hne ⊢
    omega
  · have : (clue pair x).2 = 0 := by revert x; decide
    omega
  · have : Nonempty {x : Fin (rows pair) × Fin (cols pair) |
        (fun _ _ => false : ℕ → ℕ → Bool) x.1 x.2 = false} :=
      ⟨⟨(⟨0, by decide⟩, ⟨0, by decide⟩), rfl⟩⟩
    refine SimpleGraph.Connected.mk fun a b => ?_
    by_cases h : a = b
    · rw [h]
    · exact SimpleGraph.Adj.reachable (G := (Grid pair).induce _)
        ((adj a.1 b.1).2 fun h' => h (Subtype.ext h'))
  · exact absurd hr (by simp [rows])

/-- The one circled cell has no neighbor, so it is not a Misaki. -/
private theorem single_not_feasible : ¬ NurimisakiFeasible single := by
  rintro ⟨p, h1, -⟩
  obtain ⟨-, w, ⟨hw, -⟩, -⟩ := (h1 (⟨0, by decide⟩, ⟨0, by decide⟩)).1 rfl
  exact no_adj rfl rfl _ _ hw

/-- The decision problem accepts two circled cells side by side. -/
example : nurimisakiDec (bitEncode pair) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed rows cols; decide, pair_feasible⟩

/-- It rejects one circled cell, a well-formed instance. -/
example : WellFormed single ∧ nurimisakiDec (bitEncode single) = false :=
  ⟨by unfold WellFormed rows cols; decide, by
    simp [nurimisakiDec, bitDecode_bitEncode, single_not_feasible]⟩

/-- It rejects a number outside a circle: the one cell, left white without neighbors, is not a
Misaki and needs not be, so the instance is feasible, and only well formedness rejects it. -/
example : NurimisakiFeasible ([[(false, 3)]] : NurimisakiInstance) ∧
    nurimisakiDec (bitEncode ([[(false, 3)]] : NurimisakiInstance)) = false := by
  have hw : ¬ WellFormed ([[(false, 3)]] : NurimisakiInstance) := by
    unfold WellFormed rows cols; decide
  refine ⟨⟨fun _ _ => false, fun x => ⟨fun h => ?_, fun ⟨_, w, ⟨hw, _⟩, _⟩ =>
    absurd hw (no_adj rfl rfl _ _)⟩, fun x h => ?_, one_connected rfl rfl,
    fun r c hr => absurd hr (by simp [rows])⟩, by simp [nurimisakiDec, bitDecode_bitEncode, hw]⟩
  · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := x
    obtain rfl : a = 0 := by have : a < 1 := ha; omega
    obtain rfl : b = 0 := by have : b < 1 := hb; omega
    simp [clue] at h
  · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := x
    obtain rfl : a = 0 := by have : a < 1 := ha; omega
    obtain rfl : b = 0 := by have : b < 1 := hb; omega
    simp [clue] at h

/-- A lone continuation bit is a truncated instance encoding. -/
example : nurimisakiDec [true] = false := by
  have h : bitDecode (α := NurimisakiInstance) [true] = none := rfl
  simp [nurimisakiDec, h]

end MetaMathlibExt.Complexity.NPComplete.Nurimisaki
