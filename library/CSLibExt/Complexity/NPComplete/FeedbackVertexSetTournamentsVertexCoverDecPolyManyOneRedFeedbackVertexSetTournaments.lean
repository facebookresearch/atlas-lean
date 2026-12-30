/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.Clique
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetTournamentsDefs

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.CliqueCorrect
import CSLibExt.Computability.Complexity.Karp.CliqueVerify
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# Vertex Cover reduces to Feedback Vertex Set on tournaments

Place an auxiliary vertex immediately after each vertex of the input graph. Orient the
tournament in increasing order except that each graph edge is oriented backwards between its
original vertices. The auxiliary vertex of the earlier endpoint then completes a directed
triangle. A vertex cover removes all backward arcs, and a feedback vertex set projects to a
cover by sending each auxiliary vertex to its original vertex.

The reduction uses the unary graph headers to enumerate the tournament pairs in polynomial
time, rejects invalid encodings and oversized bounds, and handles bound zero by testing
whether the graph has any edges.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetTournaments

open FeedbackVertexSetDirectedDegreeTwo (Arc FeedbackVertexSetDirectedInstance SimpleArcs
  FeedbackVertexSetDirectedFeasible)

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal (markedEdges)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect (cliqueToDensest edgesOfBits)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons)
open KeyTheorems.PHCollapse (Bits polyConst)

private def reverses (es : List (ℕ × ℕ)) (p : ℕ × ℕ) : Prop :=
  p.1 % 2 = 0 ∧ p.2 % 2 = 0 ∧ (p.1 / 2, p.2 / 2) ∈ es

private instance instDecidableReverses (es : List (ℕ × ℕ)) (p : ℕ × ℕ) :
    Decidable (reverses es p) := by
  unfold reverses
  infer_instance

private def orient (es : List (ℕ × ℕ)) (p : ℕ × ℕ) : ℕ × ℕ :=
  if reverses es p then p.swap else p

private def tournament (n k : ℕ) (es : List (ℕ × ℕ)) : FeedbackVertexSetDirectedInstance :=
  (2 * n, (pairs (2 * n)).reverse.map (orient es), k)

private def ordered (p : ℕ × ℕ) : ℕ × ℕ := (min p.1 p.2, max p.1 p.2)

private theorem ordered_orient (es : List (ℕ × ℕ)) (p : ℕ × ℕ) (hp : p.1 < p.2) :
    ordered (orient es p) = p := by
  obtain ⟨a, b⟩ := p
  by_cases h : reverses es (a, b) <;>
    simp [orient, h, ordered, min_eq_left hp.le, max_eq_right hp.le, min_comm b a, max_comm b a]

private theorem arc_of_lt {n k : ℕ} {es : List (ℕ × ℕ)} {u v : ℕ}
    (huv : u < v) (hv : v < 2 * n) :
    ((u, v) ∈ (tournament n k es).2.1 ↔ ¬ reverses es (u, v)) ∧
      ((v, u) ∈ (tournament n k es).2.1 ↔ reverses es (u, v)) := by
  have hm : (u, v) ∈ (pairs (2 * n)).reverse := List.mem_reverse.mpr (mem_pairs.mpr ⟨huv, hv⟩)
  have unique (q : ℕ × ℕ) (hq : q ∈ (pairs (2 * n)).reverse) (p : ℕ × ℕ)
      (hp : ordered p = (u, v)) (he : orient es q = p) : q = (u, v) :=
    (ordered_orient es q (mem_pairs.mp (List.mem_reverse.mp hq)).1).symm.trans
      ((congrArg ordered he).trans hp)
  constructor
  · change ((u, v) ∈ (pairs (2 * n)).reverse.map (orient es)) ↔ _
    rw [List.mem_map]
    constructor
    · rintro ⟨q, hq, h⟩
      have hq' := unique q hq (u, v) (by simp [ordered, huv.le]) h
      subst q
      intro hr
      rw [orient, ite_eq_left hr] at h
      exact huv.ne (congrArg Prod.snd h)
    · intro h
      exact ⟨_, hm, ite_eq_right h⟩
  · change ((v, u) ∈ (pairs (2 * n)).reverse.map (orient es)) ↔ _
    rw [List.mem_map]
    constructor
    · rintro ⟨q, hq, h⟩
      have hq' := unique q hq (v, u)
        (by simp [ordered, min_eq_right huv.le, max_eq_left huv.le]) h
      subst q
      by_contra hn
      rw [orient, ite_eq_right hn] at h
      exact huv.ne (congrArg Prod.fst h)
    · intro h
      exact ⟨_, hm, ite_eq_left h⟩

private theorem tournament_simpleArcs (n k : ℕ) (es : List (ℕ × ℕ)) :
    SimpleArcs (tournament n k es) := by
  constructor
  · change ((pairs (2 * n)).reverse.map (orient es)).Nodup
    refine (List.nodup_reverse.mpr (pairs_nodup _)).map_on ?_
    intro p hp q hq h
    rw [← ordered_orient es p (mem_pairs.mp (List.mem_reverse.mp hp)).1,
      ← ordered_orient es q (mem_pairs.mp (List.mem_reverse.mp hq)).1, h]
  · intro p hp
    change p ∈ (pairs (2 * n)).reverse.map (orient es) at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hlt, hq⟩ := mem_pairs.mp (List.mem_reverse.mp hq)
    change (orient es q).1 < 2 * n ∧ (orient es q).2 < 2 * n ∧
      (orient es q).1 ≠ (orient es q).2
    by_cases h : reverses es q
    · rw [orient, ite_eq_left h]
      exact ⟨hq, hlt.trans hq, hlt.ne.symm⟩
    · rw [orient, ite_eq_right h]
      exact ⟨hlt.trans hq, hq, hlt.ne⟩

private theorem tournament_wellFormed {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (es : List (ℕ × ℕ)) : WellFormed (tournament n k es) := by
  refine ⟨tournament_simpleArcs n k es, ?_, hk, by change k ≤ 2 * n; omega⟩
  intro u hu v hv hne
  rcases lt_or_gt_of_ne hne with h | h
  · rw [(arc_of_lt h hv).1, (arc_of_lt h hv).2]
  · rw [(arc_of_lt h hu).2, (arc_of_lt h hu).1, not_not]

private def original {n : ℕ} (v : Fin n) : Fin (2 * n) :=
  ⟨2 * v.val, by have := v.isLt; omega⟩

private def auxiliary {n : ℕ} (v : Fin n) : Fin (2 * n) :=
  ⟨2 * v.val + 1, by have := v.isLt; omega⟩

private def projectVertex {n : ℕ} (v : Fin (2 * n)) : Fin n :=
  ⟨v.val / 2, by have := v.isLt; omega⟩

private theorem project_original {n : ℕ} (v : Fin n) : projectVertex (original v) = v := by
  apply Fin.ext
  change 2 * v.val / 2 = v.val
  omega

private theorem project_auxiliary {n : ℕ} (v : Fin n) : projectVertex (auxiliary v) = v := by
  apply Fin.ext
  change (2 * v.val + 1) / 2 = v.val
  omega

private theorem feasible_of_cover {n k : ℕ} {es : List (ℕ × ℕ)} (s : Finset (Fin n))
    (hs : s.card ≤ k)
    (hcover : ∀ u v : Fin n, (u.val, v.val) ∈ es → u ∈ s ∨ v ∈ s) :
    FeedbackVertexSetDirectedFeasible (tournament n k es) := by
  classical
  refine ⟨s.image original, Finset.card_image_le.trans hs, fun m f hf => ?_⟩
  by_contra! h
  have increasing : StrictMono f := Fin.strictMono_iff_lt_succ.mpr fun j => by
    let u := f j.castSucc
    let v := f j.succ
    have ha : (u.val, v.val) ∈ (tournament n k es).2.1 := hf.2 j
    have huw := (tournament_simpleArcs n k es).2 (u.val, v.val) ha
    rcases lt_or_gt_of_ne huw.2.2 with huv | hvu
    · exact huv
    · have hr := (arc_of_lt hvu u.isLt).2.mp ha
      obtain ⟨hve, hue, he⟩ := hr
      have un : original (projectVertex u) = u := Fin.ext (by
        change 2 * (u.val / 2) = u.val
        omega)
      have vn : original (projectVertex v) = v := Fin.ext (by
        change 2 * (v.val / 2) = v.val
        omega)
      rcases hcover (projectVertex v) (projectVertex u) he with hv | hu
      · exact (h j.succ (Finset.mem_image.mpr ⟨_, hv, vn⟩)).elim
      · exact (h j.castSucc (Finset.mem_image.mpr ⟨_, hu, un⟩)).elim
  have hzero : (0 : Fin (m + 2)) < Fin.last (m + 1) := by
    change 0 < m + 1
    omega
  exact (increasing hzero).ne hf.1

private theorem triangle {n k : ℕ} {es : List (ℕ × ℕ)} {u v : Fin n} (huv : u < v)
    (he : (u.val, v.val) ∈ es) :
    SimpleGraph.IsDirectedCycle (Arc (tournament n k es)) 2
      ![original u, auxiliary u, original v, original u] := by
  have huv' : u.val < v.val := huv
  have hu : 2 * u.val + 1 < 2 * n := (auxiliary u).isLt
  have hv : 2 * v.val < 2 * n := (original v).isLt
  refine ⟨rfl, ?_⟩
  intro j
  fin_cases j
  · change ((2 * u.val, 2 * u.val + 1) ∈ (tournament n k es).2.1)
    exact (arc_of_lt (by omega) hu).1.mpr (by simp [reverses])
  · change ((2 * u.val + 1, 2 * v.val) ∈ (tournament n k es).2.1)
    exact (arc_of_lt (by omega) hv).1.mpr (by simp [reverses])
  · change ((2 * v.val, 2 * u.val) ∈ (tournament n k es).2.1)
    apply (arc_of_lt (by omega) hv).2.mpr
    simpa [reverses] using he

private theorem edge_covered_by_projection {n k : ℕ} {es : List (ℕ × ℕ)}
    {s : Finset (Fin (2 * n))}
    (hs : ∀ (m : ℕ) (f : Fin (m + 2) → Fin (2 * n)),
      SimpleGraph.IsDirectedCycle (Arc (tournament n k es)) m f → ∃ j, f j ∈ s)
    {u v : Fin n} (huv : u < v) (he : (u.val, v.val) ∈ es) :
    u ∈ s.image projectVertex ∨ v ∈ s.image projectVertex := by
  obtain ⟨j, hj⟩ := hs 2 _ (triangle huv he)
  fin_cases j
  · exact Or.inl (Finset.mem_image.mpr ⟨original u, hj, project_original u⟩)
  · exact Or.inl (Finset.mem_image.mpr ⟨auxiliary u, hj, project_auxiliary u⟩)
  · exact Or.inr (Finset.mem_image.mpr ⟨original v, hj, project_original v⟩)
  · exact Or.inl (Finset.mem_image.mpr ⟨original u, hj, project_original u⟩)

private theorem mem_marked {ps : List (ℕ × ℕ)} {bits : Bits} {p : ℕ × ℕ} :
    p ∈ markedEdges ps bits ↔ (p, true) ∈ ps.zip bits := by
  simp only [markedEdges, List.mem_filterMap]
  constructor
  · rintro ⟨⟨q, b⟩, h, hb⟩
    cases b <;> simp_all
  · exact fun h => ⟨(p, true), h, rfl⟩

private theorem edge_iff {n : ℕ} {bits : Bits} (hb : bits.length = (pairs n).length)
    {u v : Fin n} (huv : u < v) :
    (u.val, v.val) ∈ edgesOfBits n bits ↔ (toGraph n bits).Adj u v := by
  let p := (u.val, v.val)
  have hkeys : ((pairs n).zip bits).map Prod.fst = pairs n := List.map_fst_zip hb.ge
  have hp : p ∈ ((pairs n).zip bits).map Prod.fst := by
    rw [hkeys]
    exact mem_pairs.mpr ⟨huv, v.isLt⟩
  obtain ⟨⟨q, b⟩, hmem, heq⟩ := List.mem_map.mp hp
  change q = p at heq
  subst q
  have lookup (c : Bool) (hc : (p, c) ∈ (pairs n).zip bits) :
      adjBits n bits u v = c := by
    have hlt : u.val < v.val := huv
    rw [adjBits, min_eq_left hlt.le, max_eq_right hlt.le,
      KGVerify.lookup_of_mem (by rw [hkeys]; exact pairs_nodup n) hc]
    rfl
  change p ∈ markedEdges (pairs n) bits ↔ u ≠ v ∧ adjBits n bits u v = true
  rw [mem_marked]
  exact ⟨fun h => ⟨huv.ne, lookup true h⟩,
    fun h => (lookup b hmem).symm.trans h.2 ▸ hmem⟩

private theorem edge_bounds {n : ℕ} {bits : Bits} {p : ℕ × ℕ} (h : p ∈ edgesOfBits n bits) :
    p.1 < p.2 ∧ p.2 < n :=
  mem_pairs.mp (List.of_mem_zip (mem_marked.mp h)).1

private theorem feasible_iff_cover {n k : ℕ} {bits : Bits}
    (hb : bits.length = (pairs n).length) (hkn : k ≤ n) :
    FeedbackVertexSetDirectedFeasible (tournament n k (edgesOfBits n bits)) ↔
      ∃ s : Finset (Fin n), s.card = k ∧ (toGraph n bits).IsVertexCover (s : Set (Fin n)) := by
  classical
  constructor
  · rintro ⟨s, hs, hcycles⟩
    let t := s.image projectVertex
    have ht : t.card ≤ k := Finset.card_image_le.trans hs
    obtain ⟨w, htw, _, hw⟩ :=
      Finset.exists_subsuperset_card_eq (Finset.subset_univ t) ht (by simpa using hkn)
    refine ⟨w, hw, fun {u v} huv => ?_⟩
    rcases lt_or_gt_of_ne huv.1 with h | h
    · exact (edge_covered_by_projection hcycles h ((edge_iff hb h).mpr huv)).imp
        (@htw _) (@htw _)
    · exact ((edge_covered_by_projection hcycles h ((edge_iff hb h).mpr huv.symm)).imp
        (@htw _) (@htw _)).symm
  · rintro ⟨s, rfl, hs⟩
    refine feasible_of_cover s le_rfl fun u v he => hs ((edge_iff hb ?_).mp he)
    exact (edge_bounds he).1

private theorem cover_zero_iff {n : ℕ} {bits : Bits}
    (hb : bits.length = (pairs n).length) :
    (∃ s : Finset (Fin n), s.card = 0 ∧ (toGraph n bits).IsVertexCover (s : Set (Fin n))) ↔
      edgesOfBits n bits = [] := by
  constructor
  · rintro ⟨s, hs, hc⟩
    obtain rfl := Finset.card_eq_zero.mp hs
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨u, v⟩ he
    obtain ⟨hlt, hv⟩ := edge_bounds he
    let i : Fin n := ⟨u, hlt.trans hv⟩
    let j : Fin n := ⟨v, hv⟩
    have hadj := (edge_iff hb (u := i) (v := j) hlt).mp he
    simpa using hc hadj
  · intro he
    refine ⟨∅, rfl, fun {u v} hadj => ?_⟩
    rcases lt_or_gt_of_ne hadj.1 with h | h
    · have := (edge_iff hb h).mpr hadj
      simp [he] at this
    · have := (edge_iff hb h).mpr hadj.symm
      simp [he] at this

/-! ### Polynomial-time enumeration and orientation -/

-- Read past the bound and the vertex count. One scan produces the doubled vertex count.
-- The other contributes one pair per vertex and four pairs per original pair.
private def enumerationStep (header : Bool) : Option Bool → Bool → Option Bool × Bits
  | none, true => (none, [])
  | none, false => (some false, if header then [false] else [])
  | some false, true => (some false, if header then [true, true] else [true])
  | some false, false => (some true, if header then [false] else [])
  | some true, _ => (some true, if header then [] else [true, true, true, true])

private def enumerationInput (x : Bits) : Bits :=
  scan (enumerationStep true) (fun _ => []) none x ++
    scan (enumerationStep false) (fun _ => []) none x

private theorem poly_enumerationInput : IsPolyTime enumerationInput :=
  polyAppend (polyScan _ _ _) (polyScan _ _ _)

private theorem enumerationInput_encode (k n : ℕ) (bits : Bits) :
    enumerationInput (encodeKG k n bits) =
      encodeKG 0 (2 * n) (List.replicate (n + 4 * bits.length) true) := by
  have tail (b : Bool) :
      scan (enumerationStep b) (fun _ => []) (some true) bits =
        if b then [] else List.replicate (4 * bits.length) true := by
    induction bits with
    | nil => cases b <;> rfl
    | cons x xs ih =>
      have hlen : 4 * (xs.length + 1) = 4 + 4 * xs.length := by omega
      cases b <;> simp [scan, enumerationStep, ih, hlen, List.replicate_add]
  have middle (b : Bool) (m : ℕ) :
      scan (enumerationStep b) (fun _ => []) (some false)
        (List.replicate m true ++ false :: bits) =
        if b then List.replicate (2 * m) true ++ [false]
        else List.replicate (m + 4 * bits.length) true := by
    induction m with
    | zero => cases b <;> simp [scan, enumerationStep, tail]
    | succ m ih =>
      cases b
      · change true :: scan (enumerationStep false) (fun _ => []) (some false)
          (List.replicate m true ++ false :: bits) = List.replicate (m + 1 + 4 * bits.length) true
        rw [ih]
        change true :: List.replicate (m + 4 * bits.length) true = _
        rw [show m + 1 + 4 * bits.length = m + 4 * bits.length + 1 by omega, List.replicate_succ]
      · change true :: true :: scan (enumerationStep true) (fun _ => []) (some false)
          (List.replicate m true ++ false :: bits) = List.replicate (2 * (m + 1)) true ++ [false]
        rw [ih]
        change true :: true :: (List.replicate (2 * m) true ++ [false]) = _
        rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, List.replicate_succ, List.replicate_succ]
        rfl
  have start (b : Bool) (m : ℕ) :
      scan (enumerationStep b) (fun _ => []) none (encodeKG m n bits) =
        if b then false :: (List.replicate (2 * n) true ++ [false])
        else List.replicate (n + 4 * bits.length) true := by
    induction m with
    | zero =>
      change (if b then [false] else []) ++ scan _ _ (some false) _ = _
      rw [middle]
      cases b <;> rfl
    | succ m ih => simpa [encodeKG, List.replicate_succ, scan, enumerationStep] using ih
  unfold enumerationInput
  rw [start true, start false]
  simp [encodeKG, List.append_assoc]

private theorem length_pairs_double (n : ℕ) :
    (pairs (2 * n)).length = n + 4 * (pairs n).length := by
  cases n with
  | zero => rfl
  | succ n =>
    have h := two_mul_length_pairs (n + 1)
    have hd := two_mul_length_pairs (2 * (n + 1))
    rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega] at hd
    simp only [Nat.add_sub_cancel] at h
    nlinarith

private theorem edges_all (n : ℕ) :
    edgesOfBits n (List.replicate (pairs n).length true) = pairs n := by
  unfold edgesOfBits
  generalize pairs n = ps
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simpa [markedEdges, List.replicate_succ] using congrArg (p :: ·) ih

private def matchesEdge (p e : Bits) : Bool :=
  decide (decodeNat (firstFrame p).tail = decodeNat (firstFrame e)) &&
    decide (decodeNat (afterFrame p).tail = decodeNat (afterFrame e))

private theorem poly_matchesEdge : IsPolyTime fun s => matchesEdge (firstFrame s) (afterFrame s) :=
  IsPolyTime.combine Bool.and
    (polyNatEq ((polyFirstFrame.comp polyFirstFrame).comp polyTail)
      (polyAfterFrame.comp polyFirstFrame))
    (polyNatEq ((polyFirstFrame.comp polyAfterFrame).comp polyTail)
      (polyAfterFrame.comp polyAfterFrame))

private def orientFrame (es p : Bits) : Bits :=
  if !(firstFrame p).headD false && !(afterFrame p).headD false && anyF matchesEdge p es then
    delimit (afterFrame p) ++ firstFrame p
  else p

private theorem poly_orientFrame {es p : Bits → Bits} (hes : IsPolyTime es) (hp : IsPolyTime p) :
    IsPolyTime fun s => orientFrame (es s) (p s) := by
  have ha := hp.comp polyFirstFrame
  have hb := hp.comp polyAfterFrame
  exact polyIte (IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and (polyNotB (polyHead ha)) (polyNotB (polyHead hb)))
    (polyAnyF poly_matchesEdge hp hes)) (polyPack hb ha) hp

private theorem head_encodeNat (n : ℕ) : (encodeNat n).headD false = decide (n % 2 = 1) := by
  by_cases h : n % 2 = 1
  · rw [congrArg encodeNat (show n = 2 * (n / 2) + 1 by omega), Emit3.encodeNat_bit1]
    simp [h]
  · by_cases hz : n = 0
    · subst n
      rfl
    · rw [congrArg encodeNat (show n = 2 * (n / 2) by omega), Emit3.encodeNat_bit0 _ (by omega)]
      simp [h]

private theorem tail_encodeNat (n : ℕ) : (encodeNat n).tail = encodeNat (n / 2) := by
  by_cases h : n % 2 = 1
  · rw [congrArg encodeNat (show n = 2 * (n / 2) + 1 by omega), Emit3.encodeNat_bit1]
    simp
  · by_cases hz : n = 0
    · subst n
      rfl
    · rw [congrArg encodeNat (show n = 2 * (n / 2) by omega), Emit3.encodeNat_bit0 _ (by omega)]
      simp

private theorem orientFrame_encode (es : List (ℕ × ℕ)) (p : ℕ × ℕ) :
    orientFrame (bitEncode es) (bitEncode p) = bitEncode (orient es p) := by
  obtain ⟨u, v⟩ := p
  have fields (a b : ℕ) : bitEncode (a, b) = delimit (encodeNat a) ++ encodeNat b := rfl
  have hmatch : anyF matchesEdge (bitEncode (u, v)) (bitEncode es) =
      es.any (fun e => decide ((u / 2, v / 2) = e)) := by
    apply anyF_decode (bitDecode_bitEncode es)
    rintro w ⟨a, b⟩ hw
    -- Canonical naturals may be read even when a decoded payload has trailing zero bits.
    obtain ⟨ha, hb⟩ := decode_pair_fields hw
    change some (decodeNat (firstFrame w)) = some a at ha
    change some (decodeNat (afterFrame w)) = some b at hb
    apply Bool.eq_iff_iff.mpr
    simp [matchesEdge, fields, tail_encodeNat, decode_encodeNat, Option.some.inj ha,
      Option.some.inj hb, Prod.mk.injEq, Bool.and_eq_true]
  rw [orientFrame, hmatch, fields, firstFrame_delimit, afterFrame_delimit,
    head_encodeNat, head_encodeNat]
  have hcond :
      (!decide (u % 2 = 1) && !decide (v % 2 = 1) &&
        es.any (fun e => decide ((u / 2, v / 2) = e))) = true ↔ reverses es (u, v) := by
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      List.any_eq_true, decide_eq_true_eq, reverses]
    have hu : ¬u % 2 = 1 ↔ u % 2 = 0 := by omega
    have hv : ¬v % 2 = 1 ↔ v % 2 = 0 := by omega
    rw [hu, hv]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, e, he, rfl⟩
      exact ⟨h₁, h₂, he⟩
    · rintro ⟨h₁, h₂, he⟩
      exact ⟨⟨h₁, h₂⟩, (u / 2, v / 2), he, rfl⟩
  by_cases h : reverses es (u, v)
  · simp [hcond.mpr h, orient, h, fields]
  · have hn := Bool.eq_false_iff.mpr (fun ht => h (hcond.mp ht))
    simp [hn, orient, h, fields]

-- Keep the graph edges in the first field, the pending pairs in the second, and the
-- oriented arcs in reverse order in the suffix.
private def orientationState (es pending output : Bits) : Bits :=
  delimit es ++ (delimit pending ++ output)

private def orientationStep (s : Bits) : Bits :=
  let rest := afterFrame s
  let pending := firstFrame rest
  if pending.isEmpty then s
  else
    let edges := firstFrame s
    let arc := orientFrame edges (firstFrame pending)
    orientationState edges (afterFrame pending) (delimit arc ++ afterFrame rest)

private theorem poly_orientationStep : IsPolyTime orientationStep := by
  have hid : IsPolyTime (fun x : Bits => x) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hp := polyAfterFrame.comp polyFirstFrame
  exact polyIte (hp.comp polyIsEmpty) hid
    (polyPack polyFirstFrame (polyPack (hp.comp polyAfterFrame)
      (polyPack (poly_orientFrame polyFirstFrame (hp.comp polyFirstFrame))
        (polyAfterFrame.comp polyAfterFrame))))

-- The pending pairs have an extra delimiter layer, which pays for swapping the fields
-- even on malformed states.
private theorem orientationStep_bound (s : Bits) :
    (orientationStep s).length ≤ s.length + 5 := by
  let es := firstFrame s
  let t := afterFrame s
  let pending := firstFrame t
  let p := firstFrame pending
  have h₁ := length_frames s
  have h₂ := length_frames t
  have h₃ := length_frames pending
  have h₄ := length_frames p
  have he : (orientFrame es p).length ≤ 2 * p.length + 1 := by
    unfold orientFrame
    split
    · simp only [List.length_append, length_delimit]
      omega
    · omega
  change 2 * es.length + t.length ≤ s.length at h₁
  change 2 * pending.length + (afterFrame t).length ≤ t.length at h₂
  change 2 * p.length + (afterFrame pending).length ≤ pending.length at h₃
  change 2 * (firstFrame p).length + (afterFrame p).length ≤ p.length at h₄
  change (if pending.isEmpty then s else orientationState es (afterFrame pending)
    (delimit (orientFrame es p) ++ afterFrame t)).length ≤ _
  split
  · omega
  · simp only [orientationState, List.length_append, length_delimit]
    dsimp only [es, t, pending, p] at h₁ h₂ h₃ he ⊢
    omega

private theorem orientation_iterate (es pending output : List (ℕ × ℕ)) (fuel : ℕ)
    (hf : pending.length ≤ fuel) :
    orientationStep^[fuel]
        (orientationState (bitEncode es) (bitEncode pending) (bitEncode output)) =
      orientationState (bitEncode es) []
        (bitEncode (pending.reverse.map (orient es) ++ output)) := by
  induction fuel generalizing pending output with
  | zero =>
    have hp : pending = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hf)
    subst pending
    rfl
  | succ fuel ih =>
    rw [Function.iterate_succ_apply]
    cases pending with
    | nil =>
      have hnil : bitEncode ([] : List (ℕ × ℕ)) = [] := rfl
      simpa [orientationStep, orientationState, hnil] using ih [] output (by simp)
    | cons p ps =>
      have hne : (delimit (bitEncode p) ++ bitEncode ps).isEmpty = false := by
        cases bitEncode p <;> rfl
      simp only [orientationStep, orientationState, firstFrame_delimit, afterFrame_delimit,
        bitEncode_cons p ps, hne, Bool.false_eq_true, ↓reduceIte, orientFrame_encode]
      change orientationStep^[fuel]
        (orientationState (bitEncode es) (bitEncode ps) (bitEncode (orient es p :: output))) = _
      rw [ih ps _ (by simpa using hf)]
      simp [orientationState, List.reverse_cons, List.append_assoc]

private def orientAll (s : Bits) : Bits :=
  afterFrame (afterFrame (orientationStep^[(bitEncode s).length + 1] s))

private theorem poly_orientAll : IsPolyTime orientAll :=
  (IsPolyTime.iterate poly_orientationStep 15 (fun s => by
    simp only [length_bitEncode_bits]
    have := orientationStep_bound s
    omega)).comp (polyAfterFrame.comp polyAfterFrame)

private theorem orientAll_encode (es pending : List (ℕ × ℕ)) :
    orientAll (orientationState (bitEncode es) (bitEncode pending) []) =
      bitEncode (pending.reverse.map (orient es)) := by
  have hp := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le
    (bitDecode_bitEncode pending)
  have hf : pending.length ≤
      (bitEncode (orientationState (bitEncode es) (bitEncode pending) [])).length + 1 := by
    simp only [length_bitEncode_bits, orientationState, List.length_append, length_delimit]
    omega
  have hi := orientation_iterate es pending [] _ hf
  simp only [show bitEncode ([] : List (ℕ × ℕ)) = [] from rfl, List.append_nil] at hi
  unfold orientAll
  rw [hi]
  simp only [orientationState, afterFrame_delimit]

private def yesInstance : FeedbackVertexSetDirectedInstance := (1, [], 1)

private theorem accepts_yes : feedbackVertexSetTournamentsDec (bitEncode yesInstance) = true := by
  simp only [feedbackVertexSetTournamentsDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨⟨by simp [yesInstance], by simp [yesInstance]⟩, ?_, by decide, by decide⟩,
    ∅, by change (∅ : Finset (Fin 1)).card ≤ 1; simp, ?_⟩
  · intro u hu v hv hne
    change u < 1 at hu
    change v < 1 at hv
    omega
  · intro m f hf
    have ha := hf.2 0
    change (_, _) ∈ ([] : List (ℕ × ℕ)) at ha
    simp at ha

private def assemble (src full : Bits) : Bits :=
  let n := firstFrame src
  let edges := firstFrame (afterFrame src)
  let k := firstFrame (afterFrame (afterFrame src))
  if src.isEmpty || decide (decodeNat n < decodeNat k) then []
  else if k.isEmpty then
    if edges.isEmpty then bitEncode yesInstance else []
  else
    let pending := firstFrame (afterFrame full)
    delimit (firstFrame full) ++ (delimit (orientAll (orientationState edges pending [])) ++ k)

private theorem poly_assemble {src full : Bits → Bits}
    (hsrc : IsPolyTime src) (hfull : IsPolyTime full) :
    IsPolyTime fun x => assemble (src x) (full x) := by
  have htail := hsrc.comp polyAfterFrame
  have hedges := htail.comp polyFirstFrame
  have hbound := (htail.comp polyAfterFrame).comp polyFirstFrame
  have hpairs := (hfull.comp polyAfterFrame).comp polyFirstFrame
  have hstate := polyPack hedges (polyPack hpairs (polyConst []))
  have htournament := polyPack (hfull.comp polyFirstFrame)
    (polyPack (hstate.comp poly_orientAll) hbound)
  have hreject := IsPolyTime.combine Bool.or (hsrc.comp polyIsEmpty)
    (polyNatLt (hsrc.comp polyFirstFrame) hbound)
  exact polyIte hreject (polyConst []) (polyIte (hbound.comp polyIsEmpty)
    (polyIte (hedges.comp polyIsEmpty) (polyConst (bitEncode yesInstance)) (polyConst []))
    htournament)

private def reduce (x : Bits) : Bits :=
  assemble (cliqueToDensest x) (cliqueToDensest (enumerationInput x))

private theorem assemble_empty (full : Bits) : assemble [] full = [] := by
  simp [assemble]

private theorem assemble_encoded (n k : ℕ) (es : List (ℕ × ℕ)) :
    assemble (bitEncode (n, es, k, k.choose 2)) (bitEncode (2 * n, pairs (2 * n), 0, 0)) =
      if n < k then [] else if k = 0 then
        if es = [] then bitEncode yesInstance else []
      else bitEncode (tournament n k es) := by
  let src := bitEncode (n, es, k, k.choose 2)
  have hsrc : src.isEmpty = false := by
    change (delimit (encodeNat n) ++ _).isEmpty = false
    cases encodeNat n <;> rfl
  have h₀ : (encodeNat k).isEmpty = decide (k = 0) := by
    cases k with
    | zero => rfl
    | succ k =>
      have hne : encodeNat (k + 1) ≠ [] := by simp [Emit3.encodeNat_eq_nil]
      simp [hne]
  have he : (bitEncode es).isEmpty = decide (es = []) := by
    cases es with
    | nil => rfl
    | cons p ps =>
      rw [bitEncode_cons]
      cases bitEncode p <;> rfl
  have hs (m a b : ℕ) (ps : List (ℕ × ℕ)) :
      bitEncode (m, ps, a, b) =
        delimit (encodeNat m) ++ (delimit (bitEncode ps) ++
          (delimit (encodeNat a) ++ encodeNat b)) := rfl
  change assemble src _ = _
  simp only [assemble, hsrc, Bool.false_or]
  simp only [src, hs, firstFrame_delimit, afterFrame_delimit, decode_encodeNat, h₀, he,
    orientAll_encode, decide_eq_true_eq]
  rfl

private theorem reduce_correct (x : Bits) :
    vertexCoverDec x = feedbackVertexSetTournamentsDec (reduce x) := by
  cases hx : decodeKG x with
  | none =>
    rw [vertexCoverDec, kgDec_of_decodeKG_eq_none hx, reduce]
    have hsrc : cliqueToDensest x = [] := by simp [cliqueToDensest, hx]
    rw [hsrc, assemble_empty]
    rfl
  | some data =>
    obtain ⟨k, n, bits⟩ := data
    rw [decodeKG_eq_some_iff] at hx
    subst x
    apply Bool.eq_iff_iff.mpr
    rw [vertexCoverDec, kgDec_encodeKG_eq_true]
    by_cases hb : bits.length = (pairs n).length
    · have hsrc : cliqueToDensest (encodeKG k n bits) =
          bitEncode (n, edgesOfBits n bits, k, k.choose 2) := by
        simp [cliqueToDensest, hb]
      have hfull : cliqueToDensest (enumerationInput (encodeKG k n bits)) =
          bitEncode (2 * n, pairs (2 * n), (0 : ℕ), (0 : ℕ)) := by
        rw [enumerationInput_encode, hb, ← length_pairs_double]
        simp [cliqueToDensest, edges_all]
      simp only [hb, true_and, reduce, hsrc, hfull, assemble_encoded]
      by_cases hk : k ≤ n
      · rw [ite_eq_right (not_lt_of_ge hk)]
        by_cases hz : k = 0
        · subst k
          rw [ite_eq_left rfl, cover_zero_iff hb]
          by_cases he : edgesOfBits n bits = [] <;>
            simp [he, accepts_yes, show feedbackVertexSetTournamentsDec [] = false from rfl]
        · rw [ite_eq_right hz]
          simp only [feedbackVertexSetTournamentsDec, bitDecode_bitEncode, decide_eq_true_eq,
            tournament_wellFormed (Nat.pos_of_ne_zero hz) hk, true_and]
          exact (feasible_iff_cover hb hk).symm
      · rw [ite_eq_left (Nat.lt_of_not_ge hk)]
        simp only [show feedbackVertexSetTournamentsDec [] = false from rfl,
          Bool.false_eq_true, iff_false]
        rintro ⟨s, hs, _⟩
        exact hk (by simpa [hs] using Finset.card_le_univ s)
    · have hsrc : cliqueToDensest (encodeKG k n bits) = [] := by
        simp [cliqueToDensest, hb]
      simp [hb, reduce, hsrc, assemble_empty,
        show feedbackVertexSetTournamentsDec [] = false from rfl]

/-- **VERTEX COVER reduces to FEEDBACK VERTEX SET on tournaments.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT7]; Speckenmeyer (1990);
Mnich, Vassilevska Williams and Végh (2015). -/
public theorem vertexCoverDec_polyManyOneRed_feedbackVertexSetTournaments :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.vertexCoverDec feedbackVertexSetTournamentsDec := by
  have h := Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction.isPolyTime_cliqueToDensest
  exact ⟨reduce, poly_assemble h (poly_enumerationInput.comp h), reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetTournaments
