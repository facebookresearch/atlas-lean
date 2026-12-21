/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PeriodicEventSchedulingDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap

/-!
# SAT reduces to PERIODIC EVENT SCHEDULING

Use the SAT-to-GRAPH COLORING construction, which always produces a well-formed graph with
color bound three, even on undecodable input. Read the colors as event times modulo three.
Giving each edge a tension in `[1, 2]` forbids exactly equal colors at its ends. On encoded
graphs a finite-state scan inside each edge frame inserts the activity bounds.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PeriodicEventScheduling

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.Karp GraphColoring.Hardness GraphColoring.Transducer
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameMap

private def asActivity (e : ℕ × ℕ) : ℕ × ℕ × (ℕ × ℕ) × (ℕ × ℕ) :=
  (e.1, e.2, (1, 0), (2, 0))

private theorem tension_iff {i j : ℕ} (hi : i < 3) (hj : j < 3) :
    (∃ x : ℤ, 1 ≤ x ∧ x ≤ 2 ∧ x ≡ (j : ℤ) - i [ZMOD 3]) ↔ i ≠ j := by
  unfold Int.ModEq
  constructor
  · rintro ⟨x, hx, hy, hz⟩
    omega
  · intro h
    refine ⟨((j : ℤ) - i) % 3, ?_, ?_, ?_⟩ <;> omega

private theorem schedule_iff {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    periodicEventSchedulingDec (bitEncode (n, (3 : ℕ), es.map asActivity)) = true ↔
      (edgeGraph n es).Colorable 3 := by
  have hw : WellFormed (n, 3, es.map asActivity) := by
    refine ⟨Nat.succ_pos 2, ?_⟩
    simpa only [List.forall_mem_map, asActivity] using hb
  rw [colorable_iff_exists_colProper hb]
  simp only [periodicEventSchedulingDec, bitDecode_bitEncode, decide_eq_true_eq]
  simp only [hw, true_and, PeriodicEventSchedulingFeasible, List.forall_mem_map, asActivity,
    Nat.cast_ofNat, Nat.cast_zero, sub_zero, ColProper]
  constructor
  · rintro ⟨t, ht, ha⟩
    refine ⟨fun v => Fin.ofNat 3 (t v), fun e he h => ?_⟩
    obtain ⟨hu, hv, -⟩ := hb e he
    apply (tension_iff (ht _ hu) (ht _ hv)).mp (ha e he)
    have heq : t e.1 % 3 = t e.2 % 3 := congrArg Fin.val h
    rwa [Nat.mod_eq_of_lt (ht _ hu), Nat.mod_eq_of_lt (ht _ hv)] at heq
  · rintro ⟨c, hc⟩
    exact ⟨fun v => (c v).val, fun v _ => (c v).isLt, fun e he =>
      (tension_iff (c e.1).isLt (c e.2).isLt).mpr (fun h => hc e he (Fin.ext h))⟩

-- An edge payload consists of a framed first endpoint and a bare second endpoint.
-- `some false` expects a frame marker, `some true` a data bit and `none` the second endpoint.
private def edgeStep : Option Bool → Bool → Option Bool × List Bool
  | some false, true => (some true, [true])
  | some false, false => (none, [false])
  | some true, b => (some false, [b])
  | none, b => (none, [true, b])

private def edgeEnd (_ : Option Bool) : List Bool :=
  false :: bitEncode (((1, 0), (2, 0)) : (ℕ × ℕ) × (ℕ × ℕ))

private theorem scan_edge (e : ℕ × ℕ) :
    scan edgeStep edgeEnd (some false) (bitEncode e) = bitEncode (asActivity e) := by
  let bounds := bitEncode (((1, 0), (2, 0)) : (ℕ × ℕ) × (ℕ × ℕ))
  have second (v : List Bool) : scan edgeStep edgeEnd none v = delimit v ++ bounds := by
    induction v with
    | nil => rfl
    | cons b v ih => simp only [scan, edgeStep, ih, delimit, List.cons_append, List.nil_append]
  have both (u v : List Bool) : scan edgeStep edgeEnd (some false) (delimit u ++ v) =
      delimit u ++ (delimit v ++ bounds) := by
    induction u with
    | nil => simp only [delimit, List.cons_append, List.nil_append, scan, edgeStep, second]
    | cons b u ih => simp only [delimit, List.cons_append, scan, edgeStep, List.nil_append, ih]
  exact both (bitEncode e.1) (bitEncode e.2)

-- Read the vertex count, move the color bound ahead of the edge list as the period,
-- and replace each framed edge by its framed activity.
private def scheduleBits (x : List Bool) : List Bool :=
  delimit (field true false x) ++ (delimit (field false true (field false true x)) ++
    frameMap edgeStep edgeEnd (some false) (field true false (field false true x)))

private theorem poly_scheduleBits : IsPolyTime scheduleBits :=
  polyAppend ((polyField true false).comp polyDelimit)
    (polyAppend (((polyField false true).comp (polyField false true)).comp polyDelimit)
      (((polyField false true).comp (polyField true false)).comp
        (polyFrameMap edgeStep edgeEnd (some false))))

private theorem scheduleBits_encode (n : ℕ) (es : List (ℕ × ℕ)) :
    scheduleBits (bitEncode (n, es, (3 : ℕ))) = bitEncode (n, (3 : ℕ), es.map asActivity) := by
  change scheduleBits (delimit (bitEncode n) ++ (delimit (bitEncode es) ++ bitEncode (3 : ℕ))) =
    delimit (bitEncode n) ++ (delimit (bitEncode (3 : ℕ)) ++ bitEncode (es.map asActivity))
  simp only [scheduleBits, field_delimit, Bool.false_eq_true, ↓reduceIte, List.append_nil,
    List.nil_append]
  congr 2
  change frameMap _ _ _ ((es.map bitEncode).map delimit).flatten =
    (((es.map asActivity).map bitEncode).map delimit).flatten
  rw [frameMap_frames]
  simp only [List.map_map, Function.comp_def, scan_edge]

/-- **SAT reduces to PERIODIC EVENT SCHEDULING.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Serafini and Ukovich (1989). -/
public theorem satDec_polyManyOneRed_periodicEventScheduling :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec periodicEventSchedulingDec := by
  refine ⟨scheduleBits ∘ convF ∘ reduceCol,
    (isPolyTime_reduceCol.comp isPolyTime_convF).comp poly_scheduleBits, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hw := (wellFormed_target hr).2
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, hx, convF_encodeE,
    Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right hr, ← colorable_target_iff hb]
  unfold target
  rw [scheduleBits_encode]
  exact (schedule_iff (fun e he => ⟨(hw e he).1, (hw e he).2.1, (hw e he).2.2.1⟩)).symm

end MetaMathlibExt.Complexity.NPComplete.PeriodicEventScheduling
