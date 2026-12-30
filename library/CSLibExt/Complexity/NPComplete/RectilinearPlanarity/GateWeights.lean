/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Circuit
public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.RawArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# Computing individual gate weights

Use the quotient and remainder of a row index to locate its gate
and its position. Only the name and polarity at the selected slot
are inspected to determine the horizontal weight.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open Cslib.Complexity.PolynomialEncoding BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop

variable {A : Type} [BitstringEncoding A] {x r c : A → ℕ} {g : A → Gate}

/-- A raw polynomial lookup of the indexed gate with the default tuple
on failure, using `PolyRaw.dropTakeOne` and `polyFirstFrame`. -/
theorem rawGateAt : PolyRaw (fun p : List Gate × ℕ => gateAt p.1 p.2) := by
  have get : PolyRaw (fun gs : List Gate => gs.head?.getD default) := by
    refine ⟨_, polyIte polyIsEmpty
      (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst (bitEncode (default : Gate)))
      polyFirstFrame, ?_⟩
    rintro (_ | ⟨g,gs⟩)
    · rfl
    · have he : (delimit (bitEncode g) ++ bitEncode gs).isEmpty = false := by
        rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff, List.length_append, length_delimit]
        omega
      simp [PolyRaw.encode_cons, he]
  refine (PolyRaw.dropTakeOne.comp get).congr ?_
  intro p
  simp [gateAt, List.head?_eq_getElem?]

private theorem rawSlot (hg : PolyRaw g) (hr : PolyRaw r) :
    PolyRaw (fun a => activeSlot (g a) (r a)) := by
  have s := hg.comp PolyRaw.snd
  have t := s.comp PolyRaw.snd
  exact (RawTest.ltNat hr (PolyRaw.const 3)).branch (hg.comp PolyRaw.fst)
    ((RawTest.ltNat hr (PolyRaw.const 6)).branch (s.comp PolyRaw.fst)
      ((RawTest.ltNat hr (PolyRaw.const 9)).branch (t.comp PolyRaw.fst) (t.comp PolyRaw.snd)))

private theorem rawTap {l : A → Lit} (hl : PolyRaw l) (hx : PolyRaw x) (hr : PolyRaw r) :
    PolyRaw (fun a => tapWeight (l a) (x a) (r a)) := by
  have h := hl.comp PolyRaw.fst
  have b := (hl.comp PolyRaw.snd).ite (PolyRaw.const 2) (PolyRaw.const 0)
  exact (RawTest.eqNat hr (PolyRaw.const 1)).branch
    ((RawTest.ltNat h hx).branch (PolyRaw.const 2) (PolyRaw.const 0))
    (((RawTest.eqNat hr b).both (RawTest.leNat hx h)).branch (PolyRaw.const 2) (PolyRaw.const 0))

/-- Vertical gate weights at raw polynomial column counts, columns,
and row indices are raw polynomial. -/
theorem rawGateWV (hc : PolyRaw c) (hx : PolyRaw x) (hr : PolyRaw r) :
    PolyRaw (fun a => gateWV (c a) (x a) (r a)) := by
  have band (m n : ℕ) :=
    (RawTest.leNat (PolyRaw.const m) hr).both (RawTest.leNat hr (PolyRaw.const n))
  exact (RawTest.ltNat hx hc).branch (PolyRaw.const 1)
    ((((RawTest.eqNat hx hc).both (band 2 7)).either
      ((RawTest.eqNat hx (hc.comp PolyRaw.succ)).both (band 5 10))).branch
        (PolyRaw.const 2) (PolyRaw.const 0))

/-- Horizontal gate weights are raw polynomial in a raw polynomial
column count, gate tuple, column, and row index. -/
theorem rawGateWH (hc : PolyRaw c) (hg : PolyRaw g) (hx : PolyRaw x) (hr : PolyRaw r) :
    PolyRaw (fun a => gateWH (c a) (g a) (x a) (r a)) := by
  have row (k : ℕ) := RawTest.eqNat hr (PolyRaw.const k)
  have d := PolyRaw.const (α := A) (3 : ℕ)
  have tap : PolyRaw (fun a => r a % 3) :=
    (hr.natSub (d.natMul (hr.natDiv d))).congr fun _ => Nat.mod_eq_sub_mul_div.symm
  exact (RawTest.leNat hx hc).branch (rawTap (rawSlot hg hr) hx tap)
    (((RawTest.eqNat hx (hc.comp PolyRaw.succ)).both ((row 4).either (row 10))).branch
      (PolyRaw.const 2) (PolyRaw.const 0))

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
