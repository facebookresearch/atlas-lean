/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Assembly
public import CSLibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Check
public import CSLibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Layers
public import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Complexity.NPComplete.TotalColoringRegularBipartite.Scans
import Mathlib.Data.List.ProdSigma

/-!
# Polynomial-time access to gate templates

The unary word specifies one symbol per variable lane. Each axis of the slot and site scans has
a linear bound in the encoded input length. The scans enumerate Cartesian products of these
axes. Sign masks can be arbitrarily large, so the finite table lookup uses the normalized gate.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Emit

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop PolyRaw
open Logic Layout Diagram

/-- A word that determines the layout width, paired with the sheet of gates. -/
abbrev Key := Word × Sheet

/-- A layout key and a row and column index. -/
abbrev Slot := Key × Index

/-- The sheet width, seven times the successor of the word length. -/
def cols (q : Key) := width q.1.length

/-- The layout margin, 300 times the sum of width, height, and one. -/
def gap (q : Key) := margin (cols q) q.2.length

/-- The side length of the square, twice the margin. -/
def side (q : Key) := 2 * gap q

/-- All index pairs below the sheet height and the width specified by the key. -/
def slots (q : Key) := indices (cols q) q.2.length

/-- The gate at the slot index, or a blank if either index is out of bounds. -/
def center (z : Slot) := gate z.1.2 z.2.1 z.2.2

/-- Gate lookup by row and column, with a blank default, takes raw polynomial time. -/
theorem gateRaw : PolyRaw (fun z : Sheet × Index => gate z.1 z.2.1 z.2.2) :=
  PolyRaw.getD_comp (PolyRaw.getD_comp fst snd_fst ([] : Row)) snd_snd blank

/-- Reading the gate at a slot takes raw polynomial time. -/
theorem centerRaw : PolyRaw center :=
  comp (f := fun z : Slot => (z.1.2, z.2)) (pair (comp fst snd) snd) gateRaw

private theorem normRaw : PolyRaw normGate := by
  have hi : PolyRaw (fun t : Gate => min t.1 8) := by
    refine (PolyRaw.ite (comp (pair (fst (α := ℕ) (β := Bool × ℕ)) (const 8)) natLt)
      fst (const 8)).congr fun t => ?_
    simp only [decide_eq_true_eq]
    split <;> omega
  have hm : PolyRaw (fun t : Gate => t.2.2 % 16) :=
    comp (pair snd_snd (const 16)) BinaryNatArith.natMod_raw
  exact pair hi (pair snd_fst hm)

/-- A function from gates to a type with a bitstring encoding is raw polynomial-time
if its value at every gate agrees with its value at the normalized gate. -/
theorem tableRaw {α : Type} [BitstringEncoding α] (f : Gate → α)
    (hf : ∀ t, f (normGate t) = f t) : PolyRaw f := by
  have part (l : List Gate) : ∃ g : Gate → α, PolyRaw g ∧ ∀ t ∈ l, g t = f t := by
    induction l with
    | nil => exact ⟨_, const (f blank), by simp⟩
    | cons a l ih =>
      obtain ⟨g, hg, he⟩ := ih
      refine ⟨_, PolyRaw.ite (PolyRaw.decide_eq PolyRaw.id (const a)) (const (f a)) hg,
        fun t ht => ?_⟩
      by_cases ht' : t = a
      · subst t; simp
      · simp [ht', he t ((List.mem_cons.mp ht).resolve_left ht')]
  obtain ⟨g, hg, he⟩ := part (List.range 9 ×ˢ ([false, true] ×ˢ List.range 16))
  refine (normRaw.comp hg).congr fun t => (he _ ?_).trans (hf t)
  rw [normGate, List.mem_product, List.mem_product, List.mem_range, List.mem_range]
  refine ⟨by omega, ?_, Nat.mod_lt _ (by decide)⟩
  cases t.2.1 <;> simp

/-- `cols` is raw polynomial-time by `PolyRaw.length`, `PolyRaw.natAdd` and `PolyRaw.natMul`. -/
private theorem colsRaw : PolyRaw cols :=
  natMul (const 7) (natAdd (comp fst PolyRaw.length) (const 1))

/-- Computing the margin from the column count and the length of the sheet takes raw polynomial
time. -/
theorem gapRaw : PolyRaw gap :=
  natMul (const 300) (natAdd (natAdd colsRaw (comp snd PolyRaw.length)) (const 1))

/-- Doubling the margin is raw polynomial-time by `gapRaw` and `PolyRaw.natMul`. -/
private theorem sideRaw : PolyRaw side := natMul (const 2) gapRaw

private theorem bound (q : Key) : side q + 1 ≤ 10000 * ((bitEncode q).length + 1) := by
  have ha := length_le_encode_list q.1
  have hb := length_le_encode_list q.2
  rw [encode_prod, List.length_append, length_delimit]
  unfold side gap margin cols width
  omega

/-- Listing all row and column indices for the sheet height and encoded width takes
raw polynomial time. -/
theorem slotsRaw : PolyRaw slots := by
  have hw : PolyRaw (fun q => List.range (cols q)) := by
    refine PolyRaw.range colsRaw (Polynomial.C 10000 * (Polynomial.X + 1)) fun q => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one]
    have h := bound q
    unfold side gap margin at h
    omega
  exact TotalColoringRegularBipartite.Scan.product (comp (f := Prod.snd) snd rangeLength) hw

/-- Listing the grid points from zero through `side q` on both axes takes raw polynomial time. -/
theorem squareRaw : PolyRaw (fun q => square (side q)) := by
  have hn := PolyRaw.range (natAdd sideRaw (const 1))
    (Polynomial.C 10000 * (Polynomial.X + 1)) (by
      intro q
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one]
      exact bound q)
  exact TotalColoringRegularBipartite.Scan.product hn hn

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Emit
