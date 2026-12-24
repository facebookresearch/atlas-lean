/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.Oredango
import CSLibExt.Complexity.NPComplete.Oredango.Hardness
import CSLibExt.Complexity.NPComplete.Oredango.Membership

/-!
# Tests for the NP-completeness of side-adjacent OREDANGO

`oredangoDec` (from `CSLibExt.Complexity.NPComplete.OredangoDefs`) models the orthogonal-only
variant in which consecutive circles on a skewer satisfy `SideAdjacent`, rather than the general
puzzle with diagonal skewer links in Takahata, Minamikawa and Okuno (arXiv:2503.10393v1,
Section 1, Figure 1, p. 2).
-/

namespace MetaMathlibExt.Complexity.NPComplete.Oredango

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

-- The theorem statement, with its exact type.
example :
    oredangoDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L oredangoDec :=
  oredango_npComplete

example : oredangoDec ∈ MetaMathlibExt.ComplexityTheory.NP :=
  oredangoDec_mem_NP

example (L : MetaMathlibExt.ComplexityTheory.DecisionProblem)
    (hL : L ∈ MetaMathlibExt.ComplexityTheory.NP) :
    Cslib.CookLevin.PolyManyOneRed L oredangoDec :=
  oredangoDec_npHard L hL

private theorem dec_bitEncode_iff (i : OredangoInstance) :
    oredangoDec (bitEncode i) = true ↔ WellFormed i ∧ OredangoFeasible i := by
  simp [oredangoDec, bitDecode_bitEncode]

private theorem rejects_malformed (i : OredangoInstance) (h : ¬ WellFormed i) :
    oredangoDec (bitEncode i) = false := by
  simp [oredangoDec, bitDecode_bitEncode, h]

/-- Empty and truncated bitstrings fail to decode and are rejected. -/
example : oredangoDec [] = false := by
  have h : bitDecode (α := OredangoInstance) [] = none := rfl
  simp [oredangoDec, h]

example : oredangoDec [true] = false := by
  have h : bitDecode (α := OredangoInstance) [true] = none := rfl
  simp [oredangoDec, h]

/-- A grid with zero rows or zero columns is malformed and rejected. -/
example : oredangoDec (bitEncode ((0, 1, []) : OredangoInstance)) = false :=
  rejects_malformed _ (by rintro ⟨h, -⟩; exact Nat.lt_irrefl 0 h)

example : oredangoDec (bitEncode ((1, 0, []) : OredangoInstance)) = false :=
  rejects_malformed _ (by rintro ⟨-, h, -⟩; exact Nat.lt_irrefl 0 h)

/-- A valid grid with no skewers is vacuously feasible and accepted. -/
example : oredangoDec (bitEncode ((1, 1, []) : OredangoInstance)) = true :=
  (dec_bitEncode_iff _).2
    ⟨⟨Nat.one_pos, Nat.one_pos, by simp, by simp [circles], by simp [circles]⟩,
      ⟨fun _ => false, by simp, by simp, fun _ _ _ h => by have h1 := h.1; simp [circles] at h1,
        fun _ _ _ h => by have h1 := h.1; simp [circles] at h1⟩⟩

/-- A skewer with no circles is malformed and rejected. -/
example : oredangoDec (bitEncode ((1, 1, [([], false, 0)]) : OredangoInstance)) = false :=
  rejects_malformed _ (by
    rintro ⟨-, -, hs, -⟩
    exact (hs ([], false, 0) (by simp)).1 rfl)

/-- A diagonal skewer is malformed under the orthogonal-only `SideAdjacent` predicate and rejected
by `oredangoDec`, even when rules (a)-(d) admit a valid coloring (contrast Takahata, Minamikawa and
Okuno, arXiv:2503.10393v1, Section 1, Figure 1, p. 2, which allows diagonal links). -/
example : oredangoDec
    (bitEncode ((2, 2, [([(0, 0), (1, 1)], false, 0)]) : OredangoInstance)) = false :=
  rejects_malformed _ (by
    rintro ⟨-, -, hs, -⟩
    have h := (hs ([(0, 0), (1, 1)], false, 0) (by simp)).2
    have h0 := (List.isChain_iff_getElem.1 h) 0 (by decide)
    simp [SideAdjacent] at h0)

/-- On a `2 × 2` grid, a single diagonal skewer joining `(0, 0)` and `(1, 1)` with clue `1`
satisfies `OredangoFeasible` (color `(0, 0)` black and `(1, 1)` white), yet `oredangoDec` rejects
it as malformed because `SideAdjacent` requires sharing a side. -/
example :
    OredangoFeasible ((2, 2, [([(0, 0), (1, 1)], true, 1)]) : OredangoInstance) ∧
      oredangoDec
        (bitEncode ((2, 2, [([(0, 0), (1, 1)], true, 1)]) : OredangoInstance)) = false := by
  refine ⟨⟨fun p => decide (p = (0, 0)), ?_, ?_, ?_, ?_⟩, rejects_malformed _ ?_⟩
  · intro s hs _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst hs; rfl
  · intro s hs k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst hs; simp at hk
  · rintro a b c ⟨ha, hb, hc, -, -, hab_c, hbc_c, -⟩
    simp only [circles, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons,
      List.not_mem_nil, or_false] at ha hb hc
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      rcases hc with rfl | rfl <;> omega
  · rintro a b c ⟨ha, hb, hc, -, -, hab_r, hbc_r, -⟩
    simp only [circles, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons,
      List.not_mem_nil, or_false] at ha hb hc
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      rcases hc with rfl | rfl <;> omega
  · rintro ⟨-, -, hs, -⟩
    have h := (hs ([(0, 0), (1, 1)], true, 1) (by simp)).2
    have h0 := (List.isChain_iff_getElem.1 h) 0 (by decide)
    simp [SideAdjacent] at h0

/-- Two skewers sharing a circle violate `Nodup` and are rejected. -/
example : oredangoDec
    (bitEncode ((1, 1, [([(0, 0)], false, 0), ([(0, 0)], false, 0)]) : OredangoInstance)) =
    false :=
  rejects_malformed _ (by
    rintro ⟨-, -, -, -, hnd⟩
    simp [circles] at hnd)

/-- A horizontal skewer of three circles numbered `1` is feasible (color the middle cell black). -/
example : oredangoDec
    (bitEncode ((1, 3, [([(0, 0), (0, 1), (0, 2)], true, 1)]) : OredangoInstance)) = true := by
  refine (dec_bitEncode_iff _).2 ⟨?_, ?_⟩
  · refine ⟨Nat.one_pos, by decide, ?_, ?_, by simp [circles]⟩
    · intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      subst hs
      exact ⟨by simp, by simp [SideAdjacent]⟩
    · intro c hc
      simp only [circles, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> decide
  · refine ⟨fun p => decide (p.2 = 1), ?_, ?_, ?_, ?_⟩
    · intro s hs _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      subst hs; rfl
    · intro s hs k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      subst hs
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0; simp
    · intro a b c hrc
      obtain ⟨ha, hb, hc, -, -, hab, hbc, -⟩ := hrc
      simp only [circles, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons,
        List.not_mem_nil, or_false] at ha hb hc
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl <;> first | decide | omega
    · intro a b c hcc
      obtain ⟨ha, hb, -, -, -, hab, -⟩ := hcc
      simp only [circles, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons,
        List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> omega

/-- Three circles in a row all forced black fail rule (c) and are rejected. -/
example : oredangoDec
    (bitEncode ((1, 3, [([(0, 0)], true, 1), ([(0, 1)], true, 1), ([(0, 2)], true, 1)]) :
      OredangoInstance)) = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨-, black, ha, -, hc, -⟩ := (dec_bitEncode_iff _).1 h
  have hb0 : black (0, 0) = true := by
    have := ha ([(0, 0)], true, 1) (by simp) rfl
    cases h' : black (0, 0) <;> simp [h'] at this ⊢
  have hb1 : black (0, 1) = true := by
    have := ha ([(0, 1)], true, 1) (by simp) rfl
    cases h' : black (0, 1) <;> simp [h'] at this ⊢
  have hb2 : black (0, 2) = true := by
    have := ha ([(0, 2)], true, 1) (by simp) rfl
    cases h' : black (0, 2) <;> simp [h'] at this ⊢
  refine hc (0, 0) (0, 1) (0, 2) ⟨by simp [circles], by simp [circles], by simp [circles],
    rfl, rfl, by decide, by decide, fun d hd _ => by
      simp only [circles, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> decide⟩
    ⟨hb0.trans hb1.symm, hb1.trans hb2.symm⟩

end MetaMathlibExt.Complexity.NPComplete.Oredango
