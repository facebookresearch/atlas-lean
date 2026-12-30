/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.KClusteringSumDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Complexity.NPComplete.ZeroForcingNumberHardness
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# SAT reduces to K-CLUSTERING SUM

The polynomial-time many-one reduction maps SAT to metric K-CLUSTERING SUM with three
nonempty parts. It preserves the decision on every bit string, including malformed inputs.

Source: the reduction from three-coloring and its proof are derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.KClusteringSum

open Cslib.Complexity.Karp
open Clustering (ClusteringInstance distance)
open ClusteringSumOfDistances (ClusteringSumOfDistancesFeasible)
open BitstringEncoding ComplexityTheory Finset
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polySize)
open ZeroForcingNumber (polyLength)

/-! ### Reading ordered edges -/

-- This mirrors the private edge test in CoveringByCliquesHardness, using a binary search key.
private def edgeStep : Fin 3 → Bool → Fin 3 × Bits
  | 0, b => (if b then 0 else 1, [])
  | 1, true => (1, [true, true, true, true])
  | 1, false => (2, [true, false])
  | 2, true => (2, [true, true])
  | 2, false => (1, [false])

private def edgeWord (e : ℕ × ℕ) : Bits :=
  delimit (List.replicate e.1 true) ++ List.replicate e.2 true

private theorem scan_edges (n : ℕ) (es : List (ℕ × ℕ)) :
    scan edgeStep (fun _ => []) 0 (encodeE n es) = ((es.map edgeWord).map delimit).flatten := by
  let run := scan edgeStep (fun _ => [])
  have skip (r : Bits) : run 0 (List.replicate n true ++ false :: r) = run 1 r := by
    induction n with
    | zero => rfl
    | succ n ih => exact ih
  have row (u v : ℕ) (r : Bits) : run 1 (List.replicate u true ++ false ::
      (List.replicate v true ++ false :: r)) = delimit (edgeWord (u, v)) ++ run 1 r := by
    induction u with
    | succ u ih => exact congrArg (fun t => true :: true :: true :: true :: t) ih
    | zero =>
      suffices run 2 (List.replicate v true ++ false :: r) =
          delimit (List.replicate v true) ++ run 1 r from
        congrArg (fun t => true :: false :: t) this
      induction v with
      | zero => rfl
      | succ v ih => exact congrArg (fun t => true :: true :: t) ih
  change run 0 (encodeE n es) = _
  rw [encodeE_eq, skip]
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [edgeBits, List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append,
      List.map_cons, List.flatten_cons] at ih ⊢
    rw [row, ih]

private def matchPair (key w : Bits) : Bool :=
  decide (Computability.decodeNat (firstFrame key) = (firstFrame w).length) &&
    decide (Computability.decodeNat (afterFrame key) = (afterFrame w).length)

private def present (s : Bits) (u v : ℕ) : Bool :=
  anyF matchPair (delimit (bitEncode u) ++ bitEncode v) (scan edgeStep (fun _ => []) 0 s)

private theorem present_encode (n u v : ℕ) (es : List (ℕ × ℕ)) :
    present (encodeE n es) u v = decide ((u, v) ∈ es) := by
  rw [present, scan_edges, anyF, undelimitBlocks_flatten_delimit]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_map, List.any_eq_true, Function.comp_apply, decide_eq_true_eq]
  have test (e : ℕ × ℕ) :
      matchPair (delimit (bitEncode u) ++ bitEncode v) (edgeWord e) = true ↔ (u, v) = e := by
    simp [matchPair, edgeWord, Computability.decode_encodeNat, Prod.ext_iff]
  simp only [test]
  exact ⟨fun ⟨_, he, h⟩ => h.symm ▸ he, fun he => ⟨_, he, rfl⟩⟩

private theorem polyPresent {s u v : Bits → Bits} (hs : IsPolyTime s) (hu : IsPolyTime u)
    (hv : IsPolyTime v) : IsPolyTime (fun x => present (s x) (u x).length (v x).length) := by
  refine polyAnyF (P := matchPair) ?_ (polyPack (hu.comp polyLength) (hv.comp polyLength))
    (hs.comp (polyScan edgeStep (fun _ => []) 0))
  have h (f g : Bits → Bits) (hf : IsPolyTime f) (hg : IsPolyTime g) :
      IsPolyTime fun t => decide (Computability.decodeNat (f t) = (g t).length) := by
    simpa only [Function.comp_def, Computability.decode_encodeNat] using
      polyNatEq hf (hg.comp polyLength)
  exact IsPolyTime.combine Bool.and
    (h _ _ (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
    (h _ _ (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame))

/-! ### The metric matrix -/

private def extra (s : List Bool) (x y : ℕ) : ℕ :=
  if x = y then 0 else if present s x y || present s y x then 1 else 0

private def weight (s : List Bool) (x y : ℕ) : ℕ :=
  (if x = y then 0 else 1) + extra s x y

private def target (s : List Bool) (d : ℕ) : ClusteringInstance :=
  ((List.range (3 * d)).map fun x => (List.range (3 * d)).map (weight s x),
    3, 3 * d * (d - 1))

private theorem entry (s : List Bool) {d x y : ℕ} (hx : x < 3 * d) (hy : y < 3 * d) :
    distance (target s d) x y = weight s x y := by
  simp [distance, target, List.getD_eq_getElem?_getD, hx, hy]

private theorem metric (s : List Bool) {d : ℕ} (hd : 2 ≤ d) : WellFormed (target s d) := by
  have hsize : (target s d).1.length = 3 * d := by simp [target]
  have bounds (x y : ℕ) (h : x ≠ y) : 1 ≤ weight s x y ∧ weight s x y ≤ 2 := by
    simp only [weight, extra, ite_eq_right h]
    split <;> decide
  have hbudget : 0 < 3 * d * (d - 1) := Nat.mul_pos (by omega) (by omega)
  simp only [WellFormed, Clustering.WellFormed, hsize]
  refine ⟨⟨?_, ?_, ?_, Nat.zero_lt_succ 2, hbudget⟩, ?_, ?_⟩
  · simp [target]
  · intro x hx y hy
    rw [entry s hx hy, entry s hy hx]
    simp only [weight, extra, eq_comm (a := x), Bool.or_comm (present s x y)]
  · intro x hx
    simp [entry s hx hx, weight, extra]
  · intro x hx y hy
    rw [entry s hx hy]
    by_cases h : x = y
    · simp [weight, extra, h]
    · exact iff_of_false (Nat.ne_of_gt (bounds x y h).1) h
  · intro x hx y hy z hz
    rw [entry s hx hz, entry s hx hy, entry s hy hz]
    by_cases h : x = y
    · subst y; exact Nat.le_add_left _ _
    by_cases h' : y = z
    · subst z; exact Nat.le_add_right _ _
    by_cases h'' : x = z
    · simp [weight, extra, h'']
    exact (bounds x z h'').2.trans (Nat.add_le_add (bounds x y h).1 (bounds y z h').1)

/-! ### Counting ordered pairs -/

private def part {m : ℕ} (c : Fin m → Fin 3) (j : Fin 3) := univ.filter fun x => c x = j

private theorem total {m : ℕ} (c : Fin m → Fin 3) : ∑ j, (part c j).card = m := by
  simp [part, sum_card_fiberwise_eq_card_filter]

private theorem lower {d : ℕ} (c : Fin (3 * d) → Fin 3) :
    3 * d ^ 2 ≤ ∑ j, (part c j).card ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin 3 => 1) (fun j => (part c j).card)
  simp only [one_mul, total, one_pow, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one, mul_pow] at h
  omega

private theorem part_cost (s : List Bool) {m : ℕ} (t : Finset (Fin m)) :
    (∑ x ∈ t, ∑ y ∈ t, weight s x y) + t.card =
      t.card ^ 2 + ∑ x ∈ t, ∑ y ∈ t, extra s x y := by
  have row (x : Fin m) (hx : x ∈ t) :
      (∑ y ∈ t, weight s x y) + 1 = t.card + ∑ y ∈ t, extra s x y := by
    calc
      _ = ∑ y ∈ t, (weight s x y + if x = y then 1 else 0) := by
        simp [sum_add_distrib, hx]
      _ = ∑ y ∈ t, (1 + extra s x y) := by
        apply sum_congr rfl
        intro y _
        by_cases h : x = y <;> simp [weight, Fin.val_inj, h, add_comm]
      _ = _ := by simp [sum_add_distrib]
  simpa [sum_add_distrib, sq] using sum_congr (s₁ := t) rfl row

private theorem feasible_iff (s : List Bool) {d : ℕ} (hd : 0 < d) :
    ClusteringSumOfDistancesFeasible (target s d) ↔
      ∃ c : Fin (3 * d) → Fin 3, Function.Surjective c ∧
        (∑ j, (part c j).card ^ 2) +
          (∑ j, ∑ x ∈ part c j, ∑ y ∈ part c j, extra s x y) ≤ 3 * d ^ 2 := by
  have hsize : (target s d).1.length = 3 * d := by simp [target]
  rw [ClusteringSumOfDistancesFeasible, hsize, show (target s d).2.1 = 3 from rfl]
  refine exists_congr fun c => and_congr_right fun _ => ?_
  change (∑ j, ∑ x ∈ part c j, ∑ y ∈ part c j, distance (target s d) x y) ≤
    3 * d * (d - 1) ↔ _
  have h (x y : Fin (3 * d)) := entry s x.isLt y.isLt
  have hb : 3 * d * (d - 1) + 3 * d = 3 * d ^ 2 := by
    rw [← Nat.mul_succ, show (d - 1).succ = d by omega, mul_assoc, sq]
  have hc := sum_congr (s₁ := univ) rfl (fun j _ => part_cost s (part c j))
  simp only [sum_add_distrib] at hc
  simp only [h]
  rw [← hc, total c, ← hb, Nat.add_le_add_iff_right]

/-! ### Padding a coloring and recovering it -/

private theorem balanced (d : ℕ) (f : ℕ → Fin 3) :
    ∃ c : Fin (3 * d) → Fin 3, (∀ x, x.val < d → c x = f x) ∧ ∀ j, (part c j).card = d := by
  let e : Fin 3 × Fin d ≃ Fin (3 * d) := finProdFinEquiv
  let c (x : Fin (3 * d)) := (e.symm x).1 + f (e.symm x).2
  refine ⟨c, ?_, ?_⟩
  · intro x hx
    have he : e (0, ⟨x.val, hx⟩) = x := by ext; simp [e]
    have hc : c (e (0, ⟨x.val, hx⟩)) = f x := by simp [c]
    rwa [he] at hc
  · intro j
    rw [part, card_filter, ← Equiv.sum_comp e, Fintype.sum_prod_type_right]
    simp [c, ← eq_sub_iff_add_eq]

private theorem feasible_encode {d n : ℕ} {es : List (ℕ × ℕ)} (hd : 0 < d) (hn : n ≤ d)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    ClusteringSumOfDistancesFeasible (target (encodeE n es) d) ↔ (edgeGraph n es).Colorable 3 := by
  rw [feasible_iff _ hd, colorable_iff_exists_colProper hb]
  constructor
  · rintro ⟨c, -, h⟩
    have hz : (∑ j, ∑ x ∈ part c j, ∑ y ∈ part c j, extra (encodeE n es) x y) = 0 := by
      have := lower c
      omega
    simp only [sum_eq_zero_iff] at hz
    refine ⟨fun x => if h : x < 3 * d then c ⟨x, h⟩ else 0, ?_⟩
    rintro ⟨x, y⟩ he
    obtain ⟨hx, hy, hxy⟩ := hb _ he
    dsimp only at hx hy hxy ⊢
    have hx' : x < 3 * d := by omega
    have hy' : y < 3 * d := by omega
    rw [dite_eq_left hx', dite_eq_left hy']
    intro hc
    have := hz (c ⟨y, hy'⟩) (mem_univ _) ⟨x, hx'⟩ (mem_filter.mpr ⟨mem_univ _, hc⟩)
      ⟨y, hy'⟩ (mem_filter.mpr ⟨mem_univ _, rfl⟩)
    simp [extra, present_encode, hxy, he] at this
  · rintro ⟨f, hf⟩
    obtain ⟨c, cold, hcard⟩ := balanced d f
    refine ⟨c, ?_, ?_⟩
    · intro j
      obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (part c j).card by rwa [hcard])
      exact ⟨x, (mem_filter.mp hx).2⟩
    · have sep (x y : Fin (3 * d)) (hc : c x = c y) : (x.val, y.val) ∉ es := by
        intro he
        obtain ⟨hx, hy, -⟩ := hb _ he
        exact hf _ he ((cold x (hx.trans_le hn)).symm.trans (hc.trans (cold y (hy.trans_le hn))))
      have hz : (∑ j, ∑ x ∈ part c j, ∑ y ∈ part c j, extra (encodeE n es) x y) = 0 := by
        refine sum_eq_zero fun j _ => sum_eq_zero fun x hx => sum_eq_zero fun y hy => ?_
        have hc := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
        simp [extra, present_encode, sep x y hc, sep y x hc.symm]
      simp [hz, hcard]

/-! ### Polynomial time on bit strings -/

private theorem polyWeight {s x y : Bits → Bits} (hs : IsPolyTime s) (hx : IsPolyTime x)
    (hy : IsPolyTime y) :
    IsPolyTime (fun a => bitEncode (weight (s a) (x a).length (y a).length)) := by
  have edge := IsPolyTime.combine Bool.or (polyPresent hs hx hy) (polyPresent hs hy hx)
  have diag := polyNatEq (hx.comp polyLength) (hy.comp polyLength)
  simp only [Function.comp_def, Computability.decode_encodeNat] at diag
  convert polyIte diag (polyConst (bitEncode (0 : ℕ)))
    (polyIte edge (polyConst (bitEncode (2 : ℕ))) (polyConst (bitEncode (1 : ℕ)))) using 2 with a
  simp only [weight, extra, decide_eq_true_eq]
  split_ifs <;> rfl

private theorem polyList {α : Type} [BitstringEncoding α] (f : Bits → ℕ → α) {n : Bits → ℕ}
    (hn : IsPolyTime (fun s => List.replicate (n s) false))
    (hf : ∀ {c i : Bits → Bits}, IsPolyTime c → IsPolyTime i →
      IsPolyTime (fun s => bitEncode (f (c s) (i s).length))) :
    IsPolyTime (fun s => bitEncode ((List.range (n s)).map (f s))) := by
  have h := polyFlatMapRange (f := fun s x => delimit (bitEncode (f s x))) hn
    ((hf polyAfterFrame polyFirstFrame).comp polyDelimit)
  simpa only [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_map] using h

private def convertGraph (s : Bits) := bitEncode (target s (s.length + 2))

private theorem polyConvert : IsPolyTime convertGraph := by
  let size (s : Bits) := 3 * (s.length + 2)
  have hn : IsPolyTime (fun s => List.replicate (size s) false) := by
    convert polySize (Polynomial.C 3 * (Polynomial.X + Polynomial.C 2)) using 2 with s
    simp [size]
  have hb : IsPolyTime (fun s => bitEncode (size s * (s.length + 2 - 1))) := by
    convert (polySize (Polynomial.C 3 * (Polynomial.X + Polynomial.C 2) *
      (Polynomial.X + 1))).comp polyLength using 2 with s
    simp [size]
  refine polyPack ?_ (polyPack (polyConst (bitEncode (3 : ℕ))) hb)
  apply polyList (fun s x => (List.range (size s)).map (weight s x)) hn
  intro c i hc hi
  apply polyList (fun s => weight (c s) (i s).length) (n := fun s => size (c s)) (hc.comp hn)
  exact fun ht hj => polyWeight (ht.comp hc) (ht.comp hi) hj

/-- **SAT reduces to K-CLUSTERING SUM.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Crescenzi and Kann, MINIMUM K-CLUSTERING SUM; Fernandez de
la Vega and Kenyon (2001). -/
public theorem satDec_polyManyOneRed_kClusteringSum :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec kClusteringSumDec := by
  refine ⟨convertGraph ∘ reduceCol, isPolyTime_reduceCol.comp polyConvert, fun x => ?_⟩
  obtain ⟨n, es, he, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  have hn : n ≤ (encodeE n es).length + 2 := by simp [encodeE_eq]; omega
  have hd : 2 ≤ (encodeE n es).length + 2 := by omega
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, he, Bool.eq_iff_iff,
    col3Dec_encodeE_eq_true]
  simp only [convertGraph, kClusteringSumDec, bitDecode_bitEncode, decide_eq_true_eq,
    metric _ hd, feasible_encode (by omega) hn hb, true_and]
  exact and_iff_right fun e he => ⟨(hb e he).1, (hb e he).2.1⟩

end MetaMathlibExt.Complexity.NPComplete.KClusteringSum
