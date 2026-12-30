/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Draw

/-!
# Checking the edge conditions before emitting the instance

The geometric cost proof assumes that neighboring gates agree on which ports are active.
When each row has the width specified by the key, the edge check is equivalent to
alignment. If the check fails, the reduction returns an instance with zero budget.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Emit

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding PolyRaw
open Logic Layout Diagram

/-- Test that west and north boundary ports are absent where applicable and that east and south
port activity matches the neighboring ports, regardless of the carried bits. -/
def edgeTest (z : Slot) : Bool :=
  let i := z.2.1
  let j := z.2.2
  let p := Flat z.1.2
  (!decide (j = 0) || !(p i j).w.isSome) &&
  (!decide (i = 0) || !(p i j).n.isSome) &&
  ((p i j).e.isSome == (p i (j+1)).w.isSome) &&
  ((p i j).s.isSome == (p (i+1) j).n.isSome)

/-- Test the boundary and neighboring port activity conditions at every slot of the key. -/
def check (q : Key) := (slots q).all fun ij => edgeTest (q, ij)

/-- Emit the computed instance if every slot passes, or an empty list with budget zero. -/
def select (q : Key) := if check q then output q else ([], 0)

private theorem edgeRaw : PolyRaw edgeTest := by
  have act (f : Pins → Port) : PolyRaw (fun t => (f (ports t)).isSome) := by
    apply tableRaw
    intro t
    simp only [ports, choices_norm]
  have hr : PolyRaw (fun z : Slot => gate z.1.2 z.2.1 (z.2.2 + 1)) :=
    comp (f := fun z : Slot => (z.1.2, z.2.1, z.2.2 + 1))
      (pair (comp fst snd) (pair snd_fst (natAdd snd_snd (const 1)))) gateRaw
  have hd : PolyRaw (fun z : Slot => gate z.1.2 (z.2.1 + 1) z.2.2) :=
    comp (f := fun z : Slot => (z.1.2, z.2.1 + 1, z.2.2))
      (pair (comp fst snd) (pair (natAdd snd_fst (const 1)) snd_snd)) gateRaw
  have hw : PolyRaw (fun z : Slot => !decide (z.2.2 = 0) || !(ports (center z)).w.isSome) :=
    boolOp (fun a b => !a || !b) (comp (pair snd_snd (const 0)) natEq) (centerRaw.comp (act Pins.w))
  have hn : PolyRaw (fun z : Slot => !decide (z.2.1 = 0) || !(ports (center z)).n.isSome) :=
    boolOp (fun a b => !a || !b) (comp (pair snd_fst (const 0)) natEq) (centerRaw.comp (act Pins.n))
  exact boolOp Bool.and (boolOp Bool.and (boolOp Bool.and hw hn)
    (boolOp (· == ·) (centerRaw.comp (act Pins.e)) (hr.comp (act Pins.w))))
    (boolOp (· == ·) (centerRaw.comp (act Pins.s)) (hd.comp (act Pins.n)))

/-- Choosing between the emitted instance and the zero-budget fallback takes raw polynomial time. -/
theorem selectRaw : PolyRaw select := by
  have hc : PolyRaw check :=
    PolyRaw.all_comp (p := fun q ij => edgeTest (q, ij)) slotsRaw edgeRaw
  exact PolyRaw.ite hc outputRaw (const ([], 0))

/-- If every row in the sheet has length `cols q`, the edge check succeeds exactly when
the sheet is aligned. -/
theorem check_iff {q : Key} (h : Rect (cols q) q.2) : check q = true ↔ Aligned q.2 := by
  have test (i j : ℕ) : edgeTest (q, (i, j)) = true ↔
      (((j ≠ 0 ∨ (Flat q.2 i j).w = none) ∧ (i ≠ 0 ∨ (Flat q.2 i j).n = none)) ∧
        (Flat q.2 i j).e.isSome = (Flat q.2 i (j+1)).w.isSome) ∧
        (Flat q.2 i j).s.isSome = (Flat q.2 (i+1) j).n.isSome := by
    simp only [edgeTest, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      ← Bool.not_eq_true, decide_eq_true_eq, Option.isSome_iff_ne_none, not_not, beq_iff_eq]
  rw [check, List.all_eq_true]
  constructor
  · intro ht
    have he (i j : ℕ) : edgeTest (q, (i, j)) = true := by
      by_cases hi : i < q.2.length ∧ j < cols q
      · exact ht _ (mem_indices.mpr hi)
      rw [test]
      have hs {a b : ℕ} (ho : q.2.length ≤ a ∨ cols q ≤ b) := outside h (flat_perm q.2) ho
      rw [hs (by omega : q.2.length ≤ i ∨ cols q ≤ j),
        hs (by omega : q.2.length ≤ i ∨ cols q ≤ j + 1),
        hs (by omega : q.2.length ≤ i + 1 ∨ cols q ≤ j)]
      simp [silent]
    have hall (i j : ℕ) := (test i j).mp (he i j)
    exact ⟨fun i => (hall i 0).1.1.1.resolve_left (by simp),
      fun j => (hall 0 j).1.1.2.resolve_left (by simp), fun i j => (hall i j).1.2,
      fun i j => (hall i j).2⟩
  · rintro ha ⟨i,j⟩ _
    apply (test i j).mpr
    refine ⟨⟨⟨or_iff_not_imp_left.mpr ?_, or_iff_not_imp_left.mpr ?_⟩, ha.horiz i j⟩, ha.vert i j⟩
    · intro hj; rw [not_not.mp hj, ha.west]
    · intro hi; rw [not_not.mp hi, ha.north]

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Emit
