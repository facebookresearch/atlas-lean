/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PlanarSpinGlassFieldDefs

namespace MetaMathlibExt.Complexity.NPComplete.PlanarSpinGlassField

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open Cslib.Complexity.Karp (edgeGraph)
open MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalIsingSpinGlass (intOf spin)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : PlanarSpinGlassFieldInstance) :
    planarSpinGlassFieldDec (bitEncode i) = true ↔ WellFormed i ∧ PlanarSpinGlassFieldFeasible i := by
  simp [planarSpinGlassFieldDec, bitDecode_bitEncode]

/-- One vertex, no edge, field `h` and bound `K`. -/
private abbrev single (h K : ℕ × ℕ) : PlanarSpinGlassFieldInstance := (1, [], [h], K)

/-- The graph with one vertex and no edge is planar. -/
private theorem single_planar (h K : ℕ × ℕ) : (Graph (single h K)).IsPlanar :=
  Or.inr ⟨fun _ => (0, 0), fun a b _ => Fin.ext (by
    have ha : (a : ℕ) < 1 := a.isLt
    have hb : (b : ℕ) < 1 := b.isLt
    omega),
    fun v w hvw => by simp [Graph, edgeGraph, endpoints] at hvw,
    fun v w _ _ hvw => by simp [Graph, edgeGraph, endpoints] at hvw⟩

/-- With one vertex and no edge the energy is `-h · s`. -/
private theorem single_energy (h K : ℕ × ℕ) (s : Fin (single h K).1 → Bool) :
    energy (single h K) s = -(intOf h * spin (s 0)) := by
  simp [energy]

/-- The decision problem accepts field `0` with bound `0`: the energy is `0`. -/
example : planarSpinGlassFieldDec (bitEncode (single (0, 0) (0, 0))) = true :=
  (dec_bitEncode _).2 ⟨⟨⟨by decide, by simp⟩, rfl, single_planar _ _⟩, fun _ => true, by
    rw [single_energy]; simp [intOf]⟩

/-- It rejects field `1` with bound `-2`, a well-formed instance: the energy is `-1` or `1`. -/
example : WellFormed (single (1, 0) (0, 2)) ∧
    planarSpinGlassFieldDec (bitEncode (single (1, 0) (0, 2))) = false := by
  have hf : ¬ PlanarSpinGlassFieldFeasible (single (1, 0) (0, 2)) := by
    rintro ⟨s, hs⟩
    rw [single_energy] at hs
    simp [intOf, spin] at hs
    split_ifs at hs <;> omega
  exact ⟨⟨⟨by decide, by simp⟩, rfl, single_planar _ _⟩, by
    simp [planarSpinGlassFieldDec, bitDecode_bitEncode, hf]⟩

/-- It rejects a missing field value: it is read as `0`, so the energy is `0` and the instance
is feasible, and only the field-count check rejects it. -/
example : PlanarSpinGlassFieldFeasible ((1, [], [], (0, 0)) : PlanarSpinGlassFieldInstance) ∧
    planarSpinGlassFieldDec (bitEncode ((1, [], [], (0, 0)) :
      PlanarSpinGlassFieldInstance)) = false := by
  have hw : ¬ WellFormed ((1, [], [], (0, 0)) : PlanarSpinGlassFieldInstance) := fun h =>
    absurd h.2.1 (by decide)
  exact ⟨⟨fun _ => true, by simp [energy, intOf]⟩, by
    simp [planarSpinGlassFieldDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : planarSpinGlassFieldDec [true] = false := by
  have h : bitDecode (α := PlanarSpinGlassFieldInstance) [true] = none := rfl
  simp [planarSpinGlassFieldDec, h]

end MetaMathlibExt.Complexity.NPComplete.PlanarSpinGlassField
