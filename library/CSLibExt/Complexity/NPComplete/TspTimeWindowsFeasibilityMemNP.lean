/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# TRAVELING SALESMAN WITH TIME WINDOWS: FEASIBILITY belongs to NP

The certificate lists the tour in order and the service times in vertex order. The latter fit
in polynomial space because the windows bound them. To check that the path is a permutation,
check its length, its start at zero and closure under successor below the length. We can then
loop over this same list to enumerate both vertices and positions, even for checking the
triangle inequality. All indexing and arithmetic use decoded values, since distinct binary
payloads can name the same natural number.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TspTimeWindowsFeasibility

/-- An instance: the travel times as `n + 2` rows of `n + 2` entries (`t_ij` is entry `j` of
row `i`), and one time window `(e_i, l_i)` per vertex `i = 0, …, n + 1`. -/
abbrev TspTimeWindowsFeasibilityInstance := List (List ℕ) × List (ℕ × ℕ)

/-- The number of vertices, `n + 2`: one per listed time window. -/
def numVertices (i : TspTimeWindowsFeasibilityInstance) : ℕ := i.2.length

/-- The travel time `t_ab`: entry `b` of row `a` (`0` outside the matrix). -/
def travelTime (i : TspTimeWindowsFeasibilityInstance) (a b : ℕ) : ℕ :=
  (i.1.getD a []).getD b 0

/-- The earliest service time `e_a` of vertex `a`. -/
def earliest (i : TspTimeWindowsFeasibilityInstance) (a : ℕ) : ℕ :=
  (i.2.getD a (0, 0)).1

/-- The latest service time `l_a` of vertex `a`. -/
def latest (i : TspTimeWindowsFeasibilityInstance) (a : ℕ) : ℕ :=
  (i.2.getD a (0, 0)).2

/-- Well-formedness of an instance: there are at least two vertices (the origin `0` and the
destination `n + 1`), the travel-time matrix has one row per vertex and one entry per vertex
in each row, and it is symmetric, `t_ab = t_ba`, and satisfies the triangle inequality,
`t_ac ≤ t_ab + t_bc`. -/
def WellFormed (i : TspTimeWindowsFeasibilityInstance) : Prop :=
  2 ≤ numVertices i ∧ i.1.length = numVertices i ∧
    (∀ row ∈ i.1, row.length = numVertices i) ∧
    (∀ a < numVertices i, ∀ b < numVertices i, travelTime i a b = travelTime i b a) ∧
    ∀ a < numVertices i, ∀ b < numVertices i, ∀ c < numVertices i,
      travelTime i a c ≤ travelTime i a b + travelTime i b c

/-- A feasible tour exists: a path listing every vertex exactly once, from the origin `0` to
the destination `n + 1`, and service times `D` within every vertex's window with
`D_a + t_ab ≤ D_b` for each pair `a, b` of consecutive vertices on the path. -/
def TspTimeWindowsFeasible (i : TspTimeWindowsFeasibilityInstance) : Prop :=
  ∃ path : List ℕ, path.Perm (List.range (numVertices i)) ∧ path.head? = some 0 ∧
    path.getLast? = some (numVertices i - 1) ∧
    ∃ D : ℕ → ℕ, (∀ a < numVertices i, earliest i a ≤ D a ∧ D a ≤ latest i a) ∧
      ∀ p ∈ path.zip path.tail, D p.1 + travelTime i p.1 p.2 ≤ D p.2

open Classical in
/-- TRAVELING SALESMAN WITH TIME WINDOWS: FEASIBILITY as a decision problem over bitstrings. -/
noncomputable def tspTimeWindowsFeasibilityDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := TspTimeWindowsFeasibilityInstance) x with
  | some i => decide (WellFormed i ∧ TspTimeWindowsFeasible i)
  | none => false

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.Complexity.NPComplete.Partition (reduceToSubsetSum)

private abbrev Bits := List Bool
private abbrev Certificate := List ℕ × List ℕ

/-! ### The verifier on raw bits -/

-- The target field of the PARTITION reduction is the sum of the input list.
private def plusBits (a b : Bits) : Bits :=
  firstFrame (reduceToSubsetSum (delimit a ++ delimit b))

private theorem plusBits_spec (a b : Bits) :
    decodeNat (plusBits a b) = decodeNat a + decodeNat b := by
  have h : bitDecode (α := List ℕ) (delimit a ++ delimit b) =
      some [decodeNat a, decodeNat b] := by
    rw [decode_list_delimit, show delimit b = delimit b ++ [] by simp, decode_list_delimit]
    rfl
  rw [plusBits, reduceToSubsetSum, h]
  simp only [Cslib.Complexity.Karp.encodeSS, firstFrame_delimit, List.sum_cons, List.sum_nil,
    Nat.add_zero]
  exact Option.some.inj (bitDecode_bitEncode (decodeNat a + decodeNat b))

private def sameCount (xs ys : Bits) : Bool := all2 (fun _ _ _ => true) [] xs ys

private def closedAt (path a : Bits) : Bool :=
  !frameLt (plusBits a [true]) path ||
    anyF (fun j v => decide (decodeNat j = decodeNat v)) (plusBits a [true]) path

private def distance (rows a b : Bits) : Bits := frameAt b (frameAt a rows)

-- The outer loops pass the matrix, the path and the vertices already chosen as framed data.
private def triangle (ctx c : Bits) : Bool :=
  let a := firstFrame ctx
  let b := firstFrame (afterFrame ctx)
  let rows := afterFrame (afterFrame ctx)
  !decide (decodeNat (plusBits (distance rows a b) (distance rows b c)) <
    decodeNat (distance rows a c))

private def metricPair (ctx b : Bits) : Bool :=
  let a := firstFrame ctx
  let rows := firstFrame (afterFrame ctx)
  let path := afterFrame (afterFrame ctx)
  decide (decodeNat (distance rows a b) = decodeNat (distance rows b a)) &&
    allF triangle (delimit a ++ (delimit b ++ rows)) path

private def metricRow (ctx a : Bits) : Bool :=
  allF metricPair (delimit a ++ ctx) (afterFrame ctx)

private def inWindow (ctx a : Bits) : Bool :=
  let win := frameAt a (firstFrame ctx)
  let time := frameAt a (afterFrame ctx)
  !decide (decodeNat time < decodeNat (firstFrame win)) &&
    !decide (decodeNat (afterFrame win) < decodeNat time)

-- At the last position the vertex must be the position itself, i.e. the destination.
private def step (ctx j : Bits) : Bool :=
  let rows := firstFrame ctx
  let path := firstFrame (afterFrame ctx)
  let times := afterFrame (afterFrame ctx)
  let k := plusBits j [true]
  let a := frameAt j path
  let b := frameAt k path
  if frameLt k path then
    !decide (decodeNat (frameAt b times) <
      decodeNat (plusBits (frameAt a times) (distance rows a b)))
  else decide (decodeNat a = decodeNat j)

private def checkTour (x w : Bits) : Bool :=
  let rows := firstFrame x
  let wins := afterFrame x
  let path := firstFrame w
  let times := afterFrame w
  frameLt [true] wins && sameCount rows wins && allF (fun ws r => sameCount r ws) wins rows &&
    sameCount path wins && sameCount times wins && decide (decodeNat (frameAt [] path) = 0) &&
    allF closedAt path path && allF metricRow (delimit rows ++ path) path &&
    allF inWindow (delimit wins ++ times) path && allF step (delimit rows ++ w) path

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := TspTimeWindowsFeasibilityInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkTour q.1 q.2

/-! ### Reading the loops -/

private theorem sameCount_spec {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {x y : Bits} {xs : List α} {ys : List β} (hx : bitDecode x = some xs)
    (hy : bitDecode y = some ys) : sameCount x y = decide (xs.length = ys.length) := by
  rw [sameCount, all2_decode (Q := fun _ _ => true) hx hy (by intros; rfl)]
  simp

private theorem lookup_nat {x : Bits} {xs : List ℕ} (hx : bitDecode x = some xs) (j : Bits) :
    decodeNat (frameAt j x) = xs.getD (decodeNat j) 0 := by
  rw [decode_list_nat] at hx
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hx
  simp only [frameAt, hb]
  exact (List.getD_map bs [] decodeNat).symm

private theorem closedAt_spec {x : Bits} {p : List ℕ} (hx : bitDecode x = some p) :
    allF closedAt x x = true ↔ ∀ a ∈ p, a + 1 < p.length → a + 1 ∈ p := by
  rw [allF_decode (Q := fun a => !decide (a + 1 < p.length) ||
      p.any fun v => decide (a + 1 = v)) hx]
  · simp [imp_iff_not_or]
  intro b a hb
  have ha : decodeNat b = a := Option.some.inj hb
  rw [closedAt, frameLt_decode hx, plusBits_spec, ha]
  congr 1
  apply anyF_decode hx
  intro v n hv
  have hn : decodeNat v = n := Option.some.inj hv
  rw [plusBits_spec, ha, hn]
  rfl

private theorem tour_perm {p : List ℕ} (h0 : p.head? = some 0)
    (hs : ∀ a ∈ p, a + 1 < p.length → a + 1 ∈ p) : p.Perm (List.range p.length) := by
  have h : ∀ a < p.length, a ∈ p := by
    intro a ha
    induction a with
    | zero => exact List.mem_of_mem_head? h0
    | succ a ih => exact hs a (ih (by omega)) ha
  have sub := List.subperm_of_subset List.nodup_range fun _ ha => h _ (List.mem_range.mp ha)
  exact (sub.perm_of_length_le (by simp)).symm

-- Once the path has passed the permutation test it serves as a loop over the whole range.
private theorem loop_iff {x ctx : Bits} {p : List ℕ} {n : ℕ} (hx : bitDecode x = some p)
    (hp : p.Perm (List.range n)) {f : Bits → Bits → Bool} {P : ℕ → Prop}
    (hf : ∀ b, decodeNat b < n → (f ctx b = true ↔ P (decodeNat b))) :
    allF f ctx x = true ↔ ∀ j < n, P j := by
  rw [decode_list_nat] at hx
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hx
  simp only [allF, hb, List.all_eq_true]
  constructor
  · intro h j hj
    obtain ⟨b, hm, rfl⟩ := List.mem_map.mp (hp.mem_iff.mpr (List.mem_range.mpr hj))
    exact (hf b hj).mp (h b hm)
  · intro h b hm
    have hj := List.mem_range.mp (hp.mem_iff.mp (List.mem_map_of_mem hm))
    exact (hf b hj).mpr (h _ hj)

private theorem distance_spec {rows : Bits} {i : TspTimeWindowsFeasibilityInstance}
    (hr : bitDecode rows = some i.1) (a b : Bits) (ha : decodeNat a < i.1.length) :
    decodeNat (distance rows a b) = travelTime i (decodeNat a) (decodeNat b) := by
  rw [distance, lookup_nat (frameAt_decode hr ha), travelTime, List.getD_eq_getElem _ _ ha]

private theorem metric_spec {rows path : Bits} {i : TspTimeWindowsFeasibilityInstance}
    {p : List ℕ} (hr : bitDecode rows = some i.1) (hl : i.1.length = numVertices i)
    (hpath : bitDecode path = some p) (hp : p.Perm (List.range (numVertices i))) :
    allF metricRow (delimit rows ++ path) path = true ↔
      ∀ a < numVertices i, ∀ b < numVertices i, travelTime i a b = travelTime i b a ∧
        ∀ c < numVertices i, travelTime i a c ≤ travelTime i a b + travelTime i b c := by
  refine loop_iff hpath hp fun a ha => ?_
  simp only [metricRow, afterFrame_delimit]
  refine loop_iff hpath hp fun b hb => ?_
  have da := fun c => distance_spec (i := i) hr a c (hl.symm ▸ ha)
  have db := fun c => distance_spec (i := i) hr b c (hl.symm ▸ hb)
  simp only [metricPair, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
    decide_eq_true_eq, da, db]
  refine and_congr_right fun _ => loop_iff hpath hp fun c _ => ?_
  simp only [triangle, firstFrame_delimit, afterFrame_delimit, plusBits_spec, da, db,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt]

private theorem window_spec {wins times path : Bits} {i : TspTimeWindowsFeasibilityInstance}
    {p d : List ℕ} (hw : bitDecode wins = some i.2) (hd : bitDecode times = some d)
    (hpath : bitDecode path = some p) (hp : p.Perm (List.range (numVertices i))) :
    allF inWindow (delimit wins ++ times) path = true ↔
      ∀ a < numVertices i, earliest i a ≤ d.getD a 0 ∧ d.getD a 0 ≤ latest i a := by
  refine loop_iff hpath hp fun a ha => ?_
  obtain ⟨he, hl⟩ := decode_pair_fields (frameAt_decode hw ha)
  have he' : decodeNat (firstFrame (frameAt a wins)) = i.2[decodeNat a].1 := Option.some.inj he
  have hl' : decodeNat (afterFrame (frameAt a wins)) = i.2[decodeNat a].2 := Option.some.inj hl
  simp only [inWindow, earliest, latest, firstFrame_delimit, afterFrame_delimit,
    lookup_nat hd, List.getD_eq_getElem i.2 _ ha, he', hl', Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt]

-- Reading a list by consecutive indices gives the same constraints as zipping it with its tail.
private theorem consecutive_iff {p : List ℕ} (hn : 2 ≤ p.length) (R : ℕ → ℕ → Prop) :
    (∀ j < p.length, if j + 1 < p.length then R (p.getD j 0) (p.getD (j + 1) 0)
      else p.getD j 0 = j) ↔
    p.getLast? = some (p.length - 1) ∧ ∀ q ∈ p.zip p.tail, R q.1 q.2 := by
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some.injEq]
  constructor
  · intro h
    constructor
    · simpa only [ite_eq_right (show ¬p.length - 1 + 1 < p.length by omega),
        List.getD_eq_getElem p _ (show p.length - 1 < p.length by omega)] using
        h (p.length - 1) (by omega)
    · intro q hq
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
      have hk : j + 1 < p.length := by simp only [List.length_zip, List.length_tail] at hj; omega
      rw [List.getElem_zip, List.getElem_tail]
      simpa only [ite_eq_left hk, List.getD_eq_getElem p _ hk,
        List.getD_eq_getElem p _ (show j < p.length by omega)] using h j (by omega)
  · rintro ⟨hl, h⟩ j hj
    rw [List.getD_eq_getElem _ _ hj]
    split
    · next hk =>
      have hz : j < (p.zip p.tail).length := by
        simp only [List.length_zip, List.length_tail]; omega
      rw [List.getD_eq_getElem _ _ hk]
      simpa only [List.getElem_zip, List.getElem_tail] using h _ (List.getElem_mem hz)
    · have he : j = p.length - 1 := by omega
      subst j
      exact hl

private theorem step_spec {rows w : Bits} {i : TspTimeWindowsFeasibilityInstance}
    {p d : List ℕ} (hr : bitDecode rows = some i.1) (hl : i.1.length = numVertices i)
    (hw : bitDecode w = some (p, d)) (hp : p.Perm (List.range (numVertices i)))
    (hn : 2 ≤ numVertices i) :
    allF step (delimit rows ++ w) (firstFrame w) = true ↔
      p.getLast? = some (numVertices i - 1) ∧
        ∀ q ∈ p.zip p.tail, d.getD q.1 0 + travelTime i q.1 q.2 ≤ d.getD q.2 0 := by
  obtain ⟨hpath, hd⟩ := decode_pair_fields hw
  have hlen : p.length = numVertices i := by simpa using hp.length_eq
  rw [← hlen, ← consecutive_iff (by omega) (fun a b => d.getD a 0 + travelTime i a b ≤ d.getD b 0)]
  refine loop_iff hpath (hlen.symm ▸ hp : p.Perm (List.range p.length)) fun j hj => ?_
  have ha : decodeNat (frameAt j (firstFrame w)) < i.1.length := by
    rw [lookup_nat hpath, List.getD_eq_getElem _ _ hj, hl]
    exact List.mem_range.mp (hp.mem_iff.mp (List.getElem_mem hj))
  have h1 : decodeNat [true] = 1 := rfl
  simp only [step, firstFrame_delimit, afterFrame_delimit, frameLt_decode hpath,
    plusBits_spec, h1, decide_eq_true_eq, distance_spec (i := i) hr _ _ ha, lookup_nat hd,
    lookup_nat hpath]
  split <;> simp

private def Valid (i : TspTimeWindowsFeasibilityInstance) (p d : List ℕ) : Prop :=
  WellFormed i ∧ p.Perm (List.range (numVertices i)) ∧ p.head? = some 0 ∧
    p.getLast? = some (numVertices i - 1) ∧ d.length = numVertices i ∧
    (∀ a < numVertices i, earliest i a ≤ d.getD a 0 ∧ d.getD a 0 ≤ latest i a) ∧
    ∀ q ∈ p.zip p.tail, d.getD q.1 0 + travelTime i q.1 q.2 ≤ d.getD q.2 0

private theorem verify_spec {x w : Bits} {i : TspTimeWindowsFeasibilityInstance} {p d : List ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some (p, d)) :
    verify (x, w) = true ↔ Valid i p d := by
  obtain ⟨hr, hwin⟩ := decode_pair_fields hx
  obtain ⟨hpath, hd⟩ := decode_pair_fields hw
  have hrows := allF_decode (P := fun ws r => sameCount r ws) (c := afterFrame x)
    (Q := fun r => decide (r.length = numVertices i)) hr (fun _ _ h => sameCount_spec h hwin)
  have h1 : decodeNat [true] = 1 := rfl
  have h0 : decodeNat [] = 0 := rfl
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, checkTour,
    frameLt_decode hwin, h1, sameCount_spec hr hwin, hrows, sameCount_spec hpath hwin,
    sameCount_spec hd hwin, lookup_nat hpath, h0, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, closedAt_spec hpath, and_assoc]
  constructor
  · rintro ⟨hn, hl, hs, hp, hdlen, hz, hc, hm, hwins, hstep⟩
    have hh : p.head? = some 0 := by
      have hpos : 0 < p.length := by omega
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos, Option.some.injEq,
        ← List.getD_eq_getElem _ 0 hpos]
      exact hz
    have perm : p.Perm (List.range (numVertices i)) := by
      rw [numVertices, ← hp]
      exact tour_perm hh hc
    have metric := (metric_spec (i := i) hr hl hpath perm).mp hm
    obtain ⟨last, steps⟩ := (step_spec (i := i) hr hl hw perm hn).mp hstep
    exact ⟨⟨hn, hl, hs, fun a ha b hb => (metric a ha b hb).1,
      fun a ha b hb => (metric a ha b hb).2⟩, perm, hh, last, hdlen,
      (window_spec (i := i) hwin hd hpath perm).mp hwins, steps⟩
  · rintro ⟨⟨hn, hl, hs, symm, tri⟩, perm, hh, last, hdlen, hwins, steps⟩
    have hp : p.length = numVertices i := by simpa using perm.length_eq
    refine ⟨hn, hl, hs, hp, hdlen, ?_, ?_, (metric_spec (i := i) hr hl hpath perm).mpr
      (fun a ha b hb => ⟨symm a ha b hb, tri a ha b hb⟩),
      (window_spec (i := i) hwin hd hpath perm).mpr hwins,
      (step_spec (i := i) hr hl hw perm hn).mpr ⟨last, steps⟩⟩
    · rw [List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?, hh]; rfl
    · intro a _ ha
      exact perm.mem_iff.mpr (List.mem_range.mpr (hp ▸ ha))

/-! ### Polynomial running time -/

private theorem polyPlus {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => plusBits (a s) (b s) :=
  ((polyPack ha (hb.comp StreamScan.polyDelimit)).comp
    Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp polyFirstFrame

private theorem polyCount {x y : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime fun s => sameCount (x s) (y s) :=
  polyAll2 (P := fun _ _ _ => true) ((polyConst []).comp polyIsEmpty) (polyConst []) hx hy

private theorem polyDistance {r a b : Bits → Bits} (hr : IsPolyTime r) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => distance (r s) (a s) (b s) :=
  polyFrameAt hb (polyFrameAt ha hr)

private theorem polyMetric : IsPolyTime fun s => metricRow (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have a := f.comp f
  have b := (f.comp g).comp f
  have r := (f.comp g).comp g
  have ht : IsPolyTime fun s => triangle (firstFrame s) (afterFrame s) :=
    polyNotB (polyNatLt (polyPlus (polyDistance r a b) (polyDistance r b g)) (polyDistance r a g))
  have hp : IsPolyTime fun s => metricPair (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (polyDistance b a g) (polyDistance b g a))
      (polyAllF ht (polyPack a (polyPack g b)) r)
  exact polyAllF hp (polyPack g f) (f.comp g)

private theorem polyStep : IsPolyTime fun s => step (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have path := (f.comp g).comp f
  have times := (f.comp g).comp g
  have k := polyPlus g (polyConst [true])
  have a := polyFrameAt g path
  have b := polyFrameAt k path
  exact polyIteB (polyFrameLt k path) (polyNotB (polyNatLt (polyFrameAt b times)
    (polyPlus (polyFrameAt a times) (polyDistance (f.comp f) a b)))) (polyNatEq a g)

private theorem polyTour {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => checkTour (x s) (w s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have rows := hx.comp f
  have wins := hx.comp g
  have p := hw.comp f
  have d := hw.comp g
  have n := polyPlus g (polyConst [true])
  have hc : IsPolyTime fun s => closedAt (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyFrameLt n f))
      (polyAnyF (P := fun j v => decide (decodeNat j = decodeNat v)) (polyNatEq f g) n f)
  have win := polyFrameAt g (f.comp f)
  have time := polyFrameAt g (f.comp g)
  have hi : IsPolyTime fun s => inWindow (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNotB (polyNatLt time (win.comp f)))
      (polyNotB (polyNatLt (win.comp g) time))
  have shape := combine Bool.and (combine Bool.and (polyFrameLt (polyConst [true]) wins)
    (polyCount rows wins)) (polyAllF (P := fun ws r => sameCount r ws) (polyCount g f) wins rows)
  have lens := combine Bool.and (combine Bool.and shape (polyCount p wins)) (polyCount d wins)
  have start := combine Bool.and lens (polyNatEq (polyFrameAt (polyConst []) p) (polyConst []))
  have metric := combine Bool.and (combine Bool.and start (polyAllF hc p p))
    (polyAllF polyMetric (polyPack rows p) p)
  exact combine Bool.and (combine Bool.and metric (polyAllF hi (polyPack wins d) p))
    (polyAllF polyStep (polyPack rows hw) p)

private theorem polyVerify : IsPolyTime verify := by
  have readBits : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp readBits
  have w := polyAfterFrame.comp readBits
  have listNat := polyDecodable_list polyDecodable_nat
  have inst : PolyDecodable TspTimeWindowsFeasibilityInstance :=
    polyDecodable_prod (polyDecodable_list listNat)
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have cert : PolyDecodable Certificate := polyDecodable_prod listNat listNat
  refine polyFromRaw (combine Bool.and (combine Bool.and (inst _ x) (cert _ w))
    (polyTour x w)) ?_
  rintro ⟨s, t⟩
  have h : bitEncode (s, t) = delimit (bitEncode s) ++ bitEncode t := rfl
  simp only [h, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-! ### A short certificate -/

private theorem certificate_exists {i : TspTimeWindowsFeasibilityInstance} (hi : WellFormed i)
    (hf : TspTimeWindowsFeasible i) : ∃ p d, Valid i p d := by
  obtain ⟨p, hp, h0, hl, D, hw, hs⟩ := hf
  let d := List.ofFn fun a : Fin (numVertices i) => D a.val
  have hd : ∀ a < numVertices i, d.getD a 0 = D a := by
    intro a ha
    rw [List.getD_eq_getElem _ _ (by simpa [d] using ha)]
    simp [d]
  refine ⟨p, d, hi, hp, h0, hl, by simp [d], fun a ha => ?_, fun q hq => ?_⟩
  · rw [hd a ha]
    exact hw a ha
  · obtain ⟨ha, hb⟩ := List.of_mem_zip hq
    rw [hd _ (List.mem_range.mp (hp.mem_iff.mp ha)),
      hd _ (List.mem_range.mp (hp.mem_iff.mp (List.mem_of_mem_tail hb)))]
    exact hs q hq

-- Even a noncanonical deadline payload needs at least its binary size minus one bits.
-- The delimiter of the earliest time supplies the extra bit for each window.
private theorem deadline_bound {x : Bits} {i : TspTimeWindowsFeasibilityInstance}
    (hx : bitDecode x = some i) {a : ℕ} (ha : a < numVertices i) :
    (latest i a).size ≤ x.length := by
  obtain ⟨rows, wins, rfl, _, hw⟩ := decoded_pair_parts hx
  have hsum := sum_le_of_decode (fun w : ℕ × ℕ => w.2.size) (fun b w hb => by
    obtain ⟨e, l, rfl, _, deadline⟩ := decoded_pair_parts hb
    have he : decodeNat l = w.2 := Option.some.inj deadline
    have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le l
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, he,
      BinaryNatEncoding.length_encodeNat] at h
    rw [List.length_append, length_delimit]
    omega) hw
  rw [latest, List.getD_eq_getElem _ _ ha, List.length_append]
  exact (List.le_sum_of_mem (List.mem_map_of_mem (f := fun w : ℕ × ℕ => w.2.size)
    (List.getElem_mem ha))).trans (hsum.trans (Nat.le_add_left _ _))

private theorem certificate_bound {x : Bits} {i : TspTimeWindowsFeasibilityInstance}
    {p d : List ℕ} (hx : bitDecode x = some i) (hv : Valid i p d) :
    (bitEncode (p, d)).length ≤ 6 * (x.length + 1) ^ 2 := by
  obtain ⟨_, hp, _, _, hd, hw, _⟩ := hv
  have hn : numVertices i ≤ x.length := decoded_snd_list_length_le hx
  have hlen : p.length = numVertices i := by simpa using hp.length_eq
  have bp := bounded_nat_list_encode_length_le p x.length (hlen.le.trans hn)
    fun a ha => (List.mem_range.mp (hp.mem_iff.mp ha)).trans_le hn
  have bd := list_nat_encode_length_le d x.length fun t ht => by
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem ht
    have ha' : a < numVertices i := hd ▸ ha
    rw [← List.getD_eq_getElem _ 0 ha]
    exact (Nat.size_le_size (hw a ha').2).trans (deadline_bound hx ha')
  have hm := Nat.mul_le_mul_right (2 * x.length + 1) (hd.le.trans hn)
  change (delimit (bitEncode p) ++ bitEncode d).length ≤ _
  rw [List.length_append, length_delimit]
  nlinarith

/-- **TRAVELING SALESMAN WITH TIME WINDOWS: FEASIBILITY belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem tspTimeWindowsFeasibility_mem_NP :
    tspTimeWindowsFeasibilityDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 6 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := TspTimeWindowsFeasibilityInstance) x with
  | none => simp [tspTimeWindowsFeasibilityDec, hx, verify]
  | some i =>
    simp only [tspTimeWindowsFeasibilityDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hi, hf⟩
      obtain ⟨p, d, hv⟩ := certificate_exists hi hf
      refine ⟨bitEncode (p, d), ?_, (verify_spec hx (bitDecode_bitEncode (p, d))).mpr hv⟩
      simpa using certificate_bound hx hv
    · rintro ⟨w, _, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some cert =>
        obtain ⟨p, d⟩ := cert
        obtain ⟨hi, hp, h0, hl, _, hwin, hstep⟩ := (verify_spec hx hw).mp hv
        exact ⟨hi, p, hp, h0, hl, fun a => d.getD a 0, hwin, hstep⟩

end MetaMathlibExt.Complexity.NPComplete.TspTimeWindowsFeasibility
