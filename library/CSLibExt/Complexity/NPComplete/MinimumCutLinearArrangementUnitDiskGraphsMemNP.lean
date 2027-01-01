/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MinimumCutLinearArrangementUnitDiskGraphsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.Preimage
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decode
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp

/-!
# MINIMUM CUT LINEAR ARRANGEMENT on unit disk graphs belongs to NP

This module proves `minimumCutLinearArrangementUnitDiskGraphs_mem_NP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementUnitDiskGraphs

open MetaMathlibExt BitstringEncoding ComplexityTheory Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.Complexity.NPComplete.PlanarKMeans (RatCode point)
open MetaMathlibExt.Complexity.NPComplete.UnitDiskDominatingSet (unitDiskGraph)
open MinimumCutLinearArrangement
  (MinimumCutLinearArrangementInstance minimumCutLinearArrangementDec)

/-! ### Closeness of two centers -/

-- The two parts `u` and `v` of the numerator `u - v` of the difference of the coordinates `r` and
-- `s` over the denominator `r.2 * s.2`, packed as `(u² + v², 2uv)`, so that the squared numerator
-- is the first component minus the second.
private def gapSq (r s : RatCode) : ℕ × ℕ :=
  let u := r.1.1 * s.2 + s.1.2 * r.2
  let v := s.1.1 * r.2 + r.1.2 * s.2
  (u * u + v * v, u * v + u * v)

-- The squared product of the denominators of two coordinates.
private def denSqN (r s : RatCode) : ℕ := r.2 * s.2 * (r.2 * s.2)

-- Two centers at Euclidean distance at most `1`, with the denominators cleared.
private abbrev Close (p q : RatCode × RatCode) : Prop :=
  (gapSq p.1 q.1).1 * denSqN p.2 q.2 + (gapSq p.2 q.2).1 * denSqN p.1 q.1 ≤
    denSqN p.1 q.1 * denSqN p.2 q.2 + (gapSq p.1 q.1).2 * denSqN p.2 q.2 +
      (gapSq p.2 q.2).2 * denSqN p.1 q.1

-- The squared difference of two coordinates with positive denominators, over the squared product
-- of the denominators.
private theorem sq_sub_val {r s : RatCode} (hr : 0 < r.2) (hs : 0 < s.2) :
    (r.val - s.val) ^ 2 = (((gapSq r s).1 : ℚ) - (gapSq r s).2) / (denSqN r s : ℚ) := by
  have hr' : (r.2 : ℚ) ≠ 0 := by exact_mod_cast hr.ne'
  have hs' : (s.2 : ℚ) ≠ 0 := by exact_mod_cast hs.ne'
  simp only [RatCode.val, gapSq, denSqN]
  push_cast
  field_simp
  ring

private theorem close_iff {p q : RatCode × RatCode} (hp : 0 < p.1.2 ∧ 0 < p.2.2)
    (hq : 0 < q.1.2 ∧ 0 < q.2.2) : Close p q ↔ dist (point p) (point q) ≤ 1 := by
  have hx : (0 : ℚ) < (denSqN p.1 q.1 : ℚ) := by
    have : 0 < p.1.2 * q.1.2 := Nat.mul_pos hp.1 hq.1
    exact_mod_cast Nat.mul_pos this this
  have hy : (0 : ℚ) < (denSqN p.2 q.2 : ℚ) := by
    have : 0 < p.2.2 * q.2.2 := Nat.mul_pos hp.2 hq.2
    exact_mod_cast Nat.mul_pos this this
  have hdist : dist (point p) (point q) ≤ 1 ↔
      (p.1.val - q.1.val) ^ 2 + (p.2.val - q.2.val) ^ 2 ≤ 1 := by
    rw [EuclideanSpace.dist_eq, Real.sqrt_le_one, Fin.sum_univ_two]
    simp only [point, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.dist_eq, sq_abs]
    exact_mod_cast Iff.rfl
  rw [hdist, sq_sub_val hp.1 hq.1, sq_sub_val hp.2 hq.2, div_add_div _ _ hx.ne' hy.ne',
    div_le_one (mul_pos hx hy), Close]
  rw [← Nat.cast_le (α := ℚ)]
  push_cast
  constructor <;> intro h <;> linarith

-- Two coordinates with positive denominators have the same value exactly when the two components of
-- `gapSq` agree.
private theorem same_iff {r s : RatCode} (hr : 0 < r.2) (hs : 0 < s.2) :
    (gapSq r s).1 = (gapSq r s).2 ↔ r.val = s.val := by
  have h : (denSqN r s : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos (Nat.mul_pos hr hs) (Nat.mul_pos hr hs)).ne'
  rw [← sub_eq_zero (b := s.val), ← sq_eq_zero_iff, sq_sub_val hr hs, div_eq_zero_iff,
    or_iff_left h, sub_eq_zero, Nat.cast_inj]

/-! ### The unit disk test -/

-- An instance passes the test: positive denominators, distinct centers, and its edge list is the
-- unit disk graph of the centers.
private def Disk (i : MinimumCutLinearArrangementUnitDiskGraphsInstance) : Prop :=
  (∀ p ∈ i.1, 0 < p.1.2 ∧ 0 < p.2.2) ∧ (i.1.map fun p => (p.1.val, p.2.val)).Nodup ∧
    Cslib.Complexity.Karp.edgeGraph i.1.length i.2.1 = unitDiskGraph i.1

-- The test on two centers `p` and `q` with positive denominators at the positions `a` and `b`:
-- unless `a = b`, the centers are distinct, and an entry of the edge list `E` joins `a` and `b`, in
-- either order, exactly when the centers are close.
private def pairOk (E : List (ℕ × ℕ)) (a b : ℕ) (p q : RatCode × RatCode) : Bool :=
  decide (a = b) || !(decide ((gapSq p.1 q.1).1 = (gapSq p.1 q.1).2) &&
    decide ((gapSq p.2 q.2).1 = (gapSq p.2 q.2).2)) &&
      decide ((decide ((a, b) ∈ E) || decide ((b, a) ∈ E)) = decide (Close p q))

-- The test of `Disk`: positive denominators, and `pairOk` at any two positions.
private def diskB (i : MinimumCutLinearArrangementUnitDiskGraphsInstance) : Bool :=
  i.1.all (fun p => decide (0 < p.1.2) && decide (0 < p.2.2)) &&
    (List.range i.1.length).all fun a => (List.range i.1.length).all fun b =>
      pairOk i.2.1 a b (i.1.getD a default) (i.1.getD b default)

private theorem pairOk_iff {p q : RatCode × RatCode} (hp : 0 < p.1.2 ∧ 0 < p.2.2)
    (hq : 0 < q.1.2 ∧ 0 < q.2.2) (E : List (ℕ × ℕ)) (a b : ℕ) :
    pairOk E a b p q = true ↔ a ≠ b → (p.1.val, p.2.val) ≠ (q.1.val, q.2.val) ∧
      ((a, b) ∈ E ∨ (b, a) ∈ E ↔ dist (point p) (point q) ≤ 1) := by
  simp only [pairOk, ← Bool.decide_or, ← Bool.decide_and, ← decide_not, decide_eq_decide,
    decide_eq_true_eq, same_iff hp.1 hq.1, same_iff hp.2 hq.2, close_iff hp hq,
    or_iff_not_imp_left, ne_eq, Prod.mk.injEq]

private theorem diskB_iff (i : MinimumCutLinearArrangementUnitDiskGraphsInstance) :
    diskB i = true ↔ Disk i := by
  obtain ⟨P, E, K⟩ := i
  simp only [diskB, Disk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range]
  refine and_congr_right fun hpos => ?_
  have hok {a b : ℕ} (ha : a < P.length) (hb : b < P.length) :=
    pairOk_iff (hpos _ (List.getElem_mem ha)) (hpos _ (List.getElem_mem hb)) E a b
  rw [List.nodup_iff_injective_getElem, SimpleGraph.ext_iff]
  simp only [Function.Injective, funext_iff, eq_iff_iff, Cslib.Complexity.Karp.edgeGraph,
    unitDiskGraph, SimpleGraph.fromRel_adj, ne_eq, Fin.ext_iff, Fin.forall_iff, List.length_map,
    List.getElem_map, Fin.getElem_fin, dist_comm, or_self, and_congr_right_iff]
  constructor
  · intro h
    replace h {a b : ℕ} (ha : a < P.length) (hb : b < P.length) := by
      simpa only [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb, hok ha hb] using
        h a ha b hb
    exact ⟨fun a ha b hb hv => by_contra fun hne => (h ha hb hne).1 hv,
      fun a ha b hb hne => (h ha hb hne).2⟩
  · rintro ⟨hn, hg⟩ a ha b hb
    rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb, hok ha hb]
    exact fun hne => ⟨fun hv => hne (hn a ha b hb hv), hg a ha b hb hne⟩

/-! ### The reduction -/

-- An instance that passes the unit disk test goes to `(|P|, E, K)`; any other one goes to a fixed
-- instance whose bound `0` is not positive.
private def target (i : MinimumCutLinearArrangementUnitDiskGraphsInstance) :
    MinimumCutLinearArrangementInstance :=
  if diskB i then toMinimumCutLinearArrangement i else (0, [], 0)

-- The reduction on bit strings; one that does not decode is read as the default instance
-- `([], [], 0)`, whose bound is not positive either.
private def reduce (x : List Bool) : List Bool := bitEncode (target (decodeD x))

private theorem polyReduce : IsPolyTime reduce := by
  refine PolyDecode.isPolyTime_raw (PolyRaw.isPolyTime ?_)
  unfold target diskB pairOk Close gapSq denSqN toMinimumCutLinearArrangement
  simp only [← Nat.not_lt, decide_not]
  fun_prop

private theorem reduce_correct (x : List Bool) :
    minimumCutLinearArrangementUnitDiskGraphsDec x = minimumCutLinearArrangementDec (reduce x) := by
  cases hx : bitDecode (α := MinimumCutLinearArrangementUnitDiskGraphsInstance) x with
  | none =>
    have h : target default = (0, [], 0) := by rw [target]; exact ite_self _
    simp [minimumCutLinearArrangementUnitDiskGraphsDec, hx, reduce, minimumCutLinearArrangementDec,
      decodeD, h, MinimumCutLinearArrangement.WellFormed]
  | some i =>
    have hi := diskB_iff i
    simp only [minimumCutLinearArrangementUnitDiskGraphsDec, hx, reduce, decodeD,
      minimumCutLinearArrangementDec, target, bitDecode_bitEncode, Option.getD_some,
      WellFormed, MinimumCutLinearArrangementUnitDiskGraphsFeasible]
    refine decide_eq_decide.mpr ?_
    split_ifs with h
    · obtain ⟨hp, hn, hg⟩ := hi.mp h
      tauto
    · refine iff_of_false (fun hw => h (hi.mpr ⟨hw.1.1, hw.1.2.1, hw.1.2.2.2⟩)) fun hw => ?_
      exact Nat.lt_irrefl 0 hw.1.2

/-- **MINIMUM CUT LINEAR ARRANGEMENT (CUTWIDTH) on unit disk graphs belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem minimumCutLinearArrangementUnitDiskGraphs_mem_NP :
    minimumCutLinearArrangementUnitDiskGraphsDec ∈ Cslib.Complexity.NP :=
  mem_NP_of_polyManyOneRed MinimumCutLinearArrangement.minimumCutLinearArrangement_mem_NP
    ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementUnitDiskGraphs
