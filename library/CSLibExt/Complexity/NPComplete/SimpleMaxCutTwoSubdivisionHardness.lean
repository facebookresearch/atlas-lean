/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaxCutDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SimpleMaxCutTwoSubdivisionDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaxCutSatDecPolyManyOneRedMaxCut
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to SIMPLE MAX CUT on 2-subdivision graphs

`satDec_polyManyOneRed_simpleMaxCutTwoSubdivision` states that SAT reduces to SIMPLE MAX CUT on
2-subdivision graphs.
-/

-- The reduction from SAT to MAXIMUM CUT is composed with one from MAXIMUM CUT to this problem: an
-- instance `(n, E, K)` goes to the 2-subdivision of its graph with the bound `K + 2 |E|`.

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutTwoSubdivision

open MetaMathlibExt BitstringEncoding Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance)
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification (ok gcCheck isPolyTime_gcCheck)
open MetaMathlibExt.Complexity.NPComplete.MaxCut (MaxCutInstance MaxCutFeasible maxCutDec
  satDec_polyManyOneRed_maxCut)
open MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementTwoSubdivisionPlanar
  (IsTwoSubdivision twoSubdivisionEdges)

/-! ### Cuts counted along an edge list -/

-- An edge crosses a side assignment `s` when its two ends are on different sides.
private def crossB (s : ℕ → Bool) (e : ℕ × ℕ) : Bool := s e.1 != s e.2

private theorem crossB_mem_iff (S : Finset ℕ) (e : ℕ × ℕ) :
    crossB (fun v => decide (v ∈ S)) e = true ↔ (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S) := by
  by_cases h₁ : e.1 ∈ S <;> by_cases h₂ : e.2 ∈ S <;> simp [crossB, h₁, h₂]

-- The question of MAXIMUM CUT, with the cut list replaced by the number of crossing edges.
private theorem feasible_iff (i : MaxCutInstance) :
    MaxCutFeasible i ↔ ∃ S : Finset ℕ, (∀ v ∈ S, v < i.1) ∧
      i.2.2 ≤ i.2.1.countP (crossB fun v => decide (v ∈ S)) := by
  constructor
  · rintro ⟨S, hS, cut, hsub, hlen, hcross⟩
    refine ⟨S, hS, hlen.trans ?_⟩
    rw [List.countP_eq_length_filter]
    have hc : cut.filter (crossB fun v => decide (v ∈ S)) = cut :=
      List.filter_eq_self.2 fun e he => (crossB_mem_iff S e).2 (hcross e he)
    have := (hsub.filter (crossB fun v => decide (v ∈ S))).length_le
    rwa [hc] at this
  · rintro ⟨S, hS, hle⟩
    refine ⟨S, hS, i.2.1.filter (crossB fun v => decide (v ∈ S)), List.filter_sublist, ?_, ?_⟩
    · rwa [← List.countP_eq_length_filter]
    · intro e he
      exact (crossB_mem_iff S e).1 (List.of_mem_filter he)

/-! ### The paths of the 2-subdivision -/

-- The path `u - (n + 2 j) - (n + 2 j + 1) - v` that replaces the edge `(u, v)` numbered `j`.
private def block (n : ℕ) (ej : (ℕ × ℕ) × ℕ) : List (ℕ × ℕ) :=
  [(ej.1.1, n + 2 * ej.2), (n + 2 * ej.2, n + 2 * ej.2 + 1), (n + 2 * ej.2 + 1, ej.1.2)]

private theorem twoSubdivisionEdges_eq (n : ℕ) (E : List (ℕ × ℕ)) :
    twoSubdivisionEdges n E = E.zipIdx.flatMap (block n) := rfl

private theorem mem_block {n : ℕ} {ej : (ℕ × ℕ) × ℕ} {f : ℕ × ℕ} :
    f ∈ block n ej ↔ f = (ej.1.1, n + 2 * ej.2) ∨ f = (n + 2 * ej.2, n + 2 * ej.2 + 1) ∨
      f = (n + 2 * ej.2 + 1, ej.1.2) := by
  simp [block]

private theorem block_countP (n : ℕ) (s : ℕ → Bool) (ej : (ℕ × ℕ) × ℕ) :
    (block n ej).countP (crossB s) =
      [(s ej.1.1, s (n + 2 * ej.2)), (s (n + 2 * ej.2), s (n + 2 * ej.2 + 1)),
        (s (n + 2 * ej.2 + 1), s ej.1.2)].countP (fun p => p.1 != p.2) :=
  rfl

-- A path cuts at most two of its edges more than its two ends are cut: the number of cut edges
-- has the parity of the cut between the ends.
private theorem path_countP_le (a b c d : Bool) :
    [(a, b), (b, c), (c, d)].countP (fun p => p.1 != p.2) ≤ 2 + if (a != d) then 1 else 0 := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem path_countP_extend (a d : Bool) :
    [(a, !a), (!a, a), (a, d)].countP (fun p => p.1 != p.2) = 2 + if (a != d) then 1 else 0 := by
  cases a <;> cases d <;> decide

private theorem block_countP_le (n : ℕ) (s : ℕ → Bool) (ej : (ℕ × ℕ) × ℕ) :
    (block n ej).countP (crossB s) ≤ 2 + if crossB s ej.1 then 1 else 0 := by
  rw [block_countP]
  exact path_countP_le _ _ _ _

private theorem sum_two_add (s : ℕ → Bool) (E : List (ℕ × ℕ)) (k : ℕ) :
    ((E.zipIdx k).map fun ej => 2 + if crossB s ej.1 then 1 else 0).sum =
      2 * E.length + E.countP (crossB s) := by
  induction E generalizing k with
  | nil => rfl
  | cons e E ih =>
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons, ih, List.countP_cons, List.length_cons]
    ring

private theorem countP_le (n : ℕ) (E : List (ℕ × ℕ)) (s : ℕ → Bool) :
    (twoSubdivisionEdges n E).countP (crossB s) ≤ 2 * E.length + E.countP (crossB s) := by
  rw [twoSubdivisionEdges_eq, List.countP_flatMap, ← sum_two_add s E 0]
  exact List.sum_le_sum fun ej _ => block_countP_le n s ej

-- Sides for the new vertices: the first new vertex of the edge `j` goes opposite the first end of
-- that edge and the second one goes with it, so its path cuts `2` edges plus the edge itself.
private def extend (n : ℕ) (E : List (ℕ × ℕ)) (s : ℕ → Bool) (v : ℕ) : Bool :=
  if v < n then s v else
    match E[(v - n) / 2]? with
    | some e => if (v - n) % 2 = 0 then !s e.1 else s e.1
    | none => false

private theorem extend_lt {n v : ℕ} (h : v < n) (E : List (ℕ × ℕ)) (s : ℕ → Bool) :
    extend n E s v = s v := by
  simp [extend, h]

private theorem extend_first {n j : ℕ} {E : List (ℕ × ℕ)} {e : ℕ × ℕ} (h : E[j]? = some e)
    (s : ℕ → Bool) : extend n E s (n + 2 * j) = !s e.1 := by
  have h₁ : ¬n + 2 * j < n := by omega
  simp [extend, h₁, h]

private theorem extend_second {n j : ℕ} {E : List (ℕ × ℕ)} {e : ℕ × ℕ} (h : E[j]? = some e)
    (s : ℕ → Bool) : extend n E s (n + 2 * j + 1) = s e.1 := by
  have h₁ : ¬n + 2 * j + 1 < n := by omega
  have h₂ : (n + 2 * j + 1 - n) / 2 = j := by omega
  have h₃ : ¬(n + 2 * j + 1 - n) % 2 = 0 := by omega
  simp [extend, h₁, h₂, h₃, h]

private theorem countP_extend (n : ℕ) (E : List (ℕ × ℕ)) (s : ℕ → Bool)
    (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n) :
    (twoSubdivisionEdges n E).countP (crossB (extend n E s)) =
      2 * E.length + E.countP (crossB s) := by
  rw [twoSubdivisionEdges_eq, List.countP_flatMap, ← sum_two_add s E 0]
  congr 1
  refine List.map_congr_left fun ej hej => ?_
  have hget : E[ej.2]? = some ej.1 := List.mem_zipIdx_iff_getElem?.1 hej
  obtain ⟨h₁, h₂⟩ := hE _ (List.fst_mem_of_mem_zipIdx hej)
  rw [Function.comp_apply, block_countP, extend_lt h₁, extend_lt h₂, extend_first hget,
    extend_second hget]
  exact path_countP_extend _ _

private theorem endpoints_lt {n : ℕ} {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n)
    {f : ℕ × ℕ} (hf : f ∈ twoSubdivisionEdges n E) :
    f.1 < n + 2 * E.length ∧ f.2 < n + 2 * E.length := by
  rw [twoSubdivisionEdges_eq, List.mem_flatMap] at hf
  obtain ⟨ej, hej, hf⟩ := hf
  have hm := List.fst_mem_of_mem_zipIdx hej
  have hj : ej.2 < E.length := by simpa using List.snd_lt_of_mem_zipIdx hej
  obtain ⟨h₁, h₂⟩ := hE _ hm
  rcases mem_block.1 hf with rfl | rfl | rfl <;> simp <;> omega

/-! ### The reduction on instances -/

-- The 2-subdivision instance: two new vertices and two more cut edges for every edge.
private def target (i : MaxCutInstance) : MaxCutInstance :=
  (i.1 + 2 * i.2.1.length, twoSubdivisionEdges i.1 i.2.1, i.2.2 + 2 * i.2.1.length)

private theorem feasible_target {i : MaxCutInstance} (hE : ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1) :
    MaxCutFeasible (target i) ↔ MaxCutFeasible i := by
  obtain ⟨n, E, K⟩ := i
  rw [feasible_iff, feasible_iff]
  simp only [target]
  constructor
  · rintro ⟨S', -, hle⟩
    refine ⟨S'.filter (· < n), fun v hv => (Finset.mem_filter.1 hv).2, ?_⟩
    have h₁ := countP_le n E (fun v => decide (v ∈ S'))
    have h₂ : E.countP (crossB fun v => decide (v ∈ S')) =
        E.countP (crossB fun v => decide (v ∈ S'.filter (· < n))) := by
      refine List.countP_congr fun e he => ?_
      obtain ⟨he₁, he₂⟩ := hE e he
      simp [crossB, Finset.mem_filter, he₁, he₂]
    omega
  · rintro ⟨S, -, hle⟩
    have h₁ := countP_extend n E (fun v => decide (v ∈ S)) hE
    set s' := extend n E (fun v => decide (v ∈ S)) with hs'
    refine ⟨(Finset.range (n + 2 * E.length)).filter (fun v => s' v = true),
      fun v hv => Finset.mem_range.1 (Finset.mem_filter.1 hv).1, ?_⟩
    have hmem : ∀ v < n + 2 * E.length,
        decide (v ∈ (Finset.range (n + 2 * E.length)).filter (fun v => s' v = true)) = s' v := by
      intro v hv
      cases h : s' v <;> simp [Finset.mem_filter, Finset.mem_range, hv, h]
    have h₂ : (twoSubdivisionEdges n E).countP (crossB fun v =>
          decide (v ∈ (Finset.range (n + 2 * E.length)).filter (fun v => s' v = true))) =
        (twoSubdivisionEdges n E).countP (crossB s') := by
      refine List.countP_congr fun f hf => ?_
      obtain ⟨hf₁, hf₂⟩ := endpoints_lt hE hf
      simp only [crossB, hmem _ hf₁, hmem _ hf₂]
    omega

private theorem key_of_mem_block {n : ℕ} {ej : (ℕ × ℕ) × ℕ} (h₁ : ej.1.1 < n) {f : ℕ × ℕ}
    (hf : f ∈ block n ej) : (if n ≤ f.1 then (f.1 - n) / 2 else (f.2 - n) / 2) = ej.2 := by
  rcases mem_block.1 hf with rfl | rfl | rfl <;> split_ifs <;> omega

private theorem nodup_target {n : ℕ} {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n) :
    (twoSubdivisionEdges n E).Nodup := by
  rw [twoSubdivisionEdges_eq, List.nodup_flatMap]
  refine ⟨fun ej hej => ?_, ?_⟩
  · obtain ⟨h₁, h₂⟩ := hE _ (List.fst_mem_of_mem_zipIdx hej)
    simp only [block]
    refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, List.nodup_singleton _⟩⟩
    · intro h
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
      omega
    · intro h
      simp only [List.mem_singleton, Prod.mk.injEq] at h
      omega
  · have hnd : (E.zipIdx.map Prod.snd).Nodup := by
      rw [List.zipIdx_map_snd]
      exact List.nodup_range'
    refine (List.pairwise_map.1 hnd).imp_of_mem fun {a b} ha hb hab => ?_
    intro f hfa hfb
    exact hab ((key_of_mem_block (hE _ (List.fst_mem_of_mem_zipIdx ha)).1 hfa).symm.trans
      (key_of_mem_block (hE _ (List.fst_mem_of_mem_zipIdx hb)).1 hfb))

private theorem maxCut_wellFormed_target {i : MaxCutInstance}
    (hE : ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1) : MaxCut.WellFormed (target i) := by
  obtain ⟨n, E, K⟩ := i
  refine ⟨nodup_target hE, fun f hf => ?_⟩
  simp only [target] at hf ⊢
  obtain ⟨hf₁, hf₂⟩ := endpoints_lt hE hf
  rw [twoSubdivisionEdges_eq, List.mem_flatMap] at hf
  obtain ⟨ej, hej, hf⟩ := hf
  obtain ⟨h₁, h₂⟩ := hE _ (List.fst_mem_of_mem_zipIdx hej)
  refine ⟨hf₁, hf₂, ?_, fun hr => ?_⟩
  · rcases mem_block.1 hf with rfl | rfl | rfl <;> simp <;> omega
  · rw [twoSubdivisionEdges_eq, List.mem_flatMap] at hr
    obtain ⟨fk, hfk, hr⟩ := hr
    obtain ⟨h₃, h₄⟩ := hE _ (List.fst_mem_of_mem_zipIdx hfk)
    rcases mem_block.1 hf with rfl | rfl | rfl <;> rcases mem_block.1 hr with h | h | h <;>
      simp only [Prod.mk.injEq] at h <;> omega

private theorem isTwoSubdivision_target {i : MaxCutInstance} (hw : MaxCut.WellFormed i) :
    IsTwoSubdivision (Cslib.Complexity.Karp.edgeGraph (target i).1 (target i).2.1) :=
  ⟨i.1, i.2.1, hw, ⟨SimpleGraph.Iso.refl⟩⟩

private theorem wellFormed_target {i : MaxCutInstance} (hw : MaxCut.WellFormed i)
    (hK : 0 < i.2.2) : WellFormed (target i) := by
  refine ⟨maxCut_wellFormed_target fun e he => ⟨(hw.2 e he).1, (hw.2 e he).2.1⟩,
    isTwoSubdivision_target hw, ?_⟩
  simp only [target]
  omega

-- The instances that the reduction writes for a malformed source instance, and for a well-formed
-- one with `K = 0`: the 2-subdivision of one edge with `K = 3`.
private def noI : MaxCutInstance := (0, [(0, 0)], 1)

private def yesI : MaxCutInstance := target (2, [(0, 1)], 1)

private theorem not_wellFormed_noI : ¬MaxCut.WellFormed noI := fun h =>
  absurd (h.2 (0, 0) (by simp [noI])).1 (by simp [noI])

private theorem wellFormed_yesI : WellFormed yesI ∧ MaxCutFeasible yesI := by
  have hw : MaxCut.WellFormed ((2, [(0, 1)], 1) : MaxCutInstance) := by
    unfold MaxCut.WellFormed
    decide
  refine ⟨wellFormed_target hw (by decide), (feasible_target fun e he => ?_).2 ?_⟩
  · exact ⟨(hw.2 e he).1, (hw.2 e he).2.1⟩
  · exact ⟨{0}, by simp, [(0, 1)], List.Sublist.refl _, le_refl _, by simp⟩

/-! ### The well-formedness test -/

-- The well-formedness test is the GRAPH COLORING certificate check with the identity coloring,
-- which gives every vertex its own color: the conditions on the colors then repeat those on the
-- edges.
private theorem ok_iff (i : MaxCutInstance) :
    ok i.1 i.1 i.2.1 i.2.1 = true ↔ MaxCut.WellFormed i := by
  obtain ⟨n, E, K⟩ := i
  refine ⟨fun h => (GraphColoring.Verification.sound h).1, fun ⟨hnd, hw⟩ => ?_⟩
  have hr : GraphColoring.Verification.recs E E = E.map fun e => (e.1, e.2, e.1, e.2) := by
    simpa using GraphColoring.Verification.recs_map E id
  have hsingle : ∀ e ∈ E, GraphColoring.Verification.single n n (e.1, e.2, e.1, e.2) = true :=
    fun e he => (GraphColoring.Verification.single_iff ..).2
      ⟨(hw e he).1, (hw e he).2.1, (hw e he).1, (hw e he).2.1, (hw e he).2.2.1, (hw e he).2.2.1⟩
  have hpairs : (E.map fun e => (e.1, e.2, e.1, e.2)).Pairwise
      fun r t => GraphColoring.Verification.pairOk r t = true := by
    refine List.pairwise_map.2 (hnd.imp_of_mem fun {e f} he hf hne => ?_)
    refine (GraphColoring.Verification.pairOk_iff ..).2 ⟨fun h => hne (Prod.ext h.1 h.2),
      fun h => (hw e he).2.2.2 ?_, id, id, id, id⟩
    rwa [show (e.2, e.1) = f from Prod.ext h.2 h.1]
  simp only [ok, hr, beq_self_eq_true, Bool.true_and, Bool.and_eq_true,
    List.all_eq_true, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, GraphColoring.Verification.allPairs_iff]
  refine ⟨⟨?_, hsingle⟩, hpairs⟩
  by_cases h : n = 0 <;> simp [h]

-- The test on raw strings: the instance `(n, E, n)` of GRAPH COLORING and the certificate `E`
-- are read off the encoding of `(n, E, K)`.
private theorem raw_ok : PolyRaw (fun i : MaxCutInstance => ok i.1 i.1 i.2.1 i.2.1) := by
  refine ⟨fun s => [gcCheck (delimit (firstFrame s) ++
      (delimit (firstFrame (afterFrame s)) ++ firstFrame s)) (firstFrame (afterFrame s))],
    polyBit (MetaMathlibExt.ComplexityTheory.IsPolyTime.comp
      (polyPair (polyAppend (polyFirstFrame.comp polyDelimit)
        (polyAppend ((polyAfterFrame.comp polyFirstFrame).comp polyDelimit) polyFirstFrame))
        (polyAfterFrame.comp polyFirstFrame)) isPolyTime_gcCheck), fun i => ?_⟩
  obtain ⟨n, E, K⟩ := i
  have hs : bitEncode ((n, E, K) : MaxCutInstance) =
      delimit (bitEncode n) ++ (delimit (bitEncode E) ++ bitEncode K) := rfl
  have hx : delimit (bitEncode n) ++ (delimit (bitEncode E) ++ bitEncode n) =
      bitEncode ((n, E, n) : GraphColoringInstance) := rfl
  simp only [hs, afterFrame_delimit, firstFrame_delimit, hx]
  simp only [gcCheck, bitDecode_bitEncode]
  rfl

/-! ### The reduction is polynomial-time -/

private theorem raw_twoSubdivisionEdges :
    PolyRaw (fun i : MaxCutInstance => twoSubdivisionEdges i.1 i.2.1) := by
  have hm : PolyRaw (fun q : MaxCutInstance × ((ℕ × ℕ) × ℕ) => q.1.1 + 2 * q.2.2) :=
    PolyRaw.natAdd (PolyRaw.comp PolyRaw.fst PolyRaw.fst)
      (PolyRaw.natMul (PolyRaw.const 2) (PolyRaw.comp PolyRaw.snd PolyRaw.snd))
  have hm₁ : PolyRaw (fun q : MaxCutInstance × ((ℕ × ℕ) × ℕ) => q.1.1 + 2 * q.2.2 + 1) :=
    PolyRaw.comp hm PolyRaw.succ
  have hb : PolyRaw (fun q : MaxCutInstance × ((ℕ × ℕ) × ℕ) => block q.1.1 q.2) :=
    PolyRaw.cons (PolyRaw.pair (PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.fst) PolyRaw.fst) hm)
      (PolyRaw.cons (PolyRaw.pair hm hm₁) (PolyRaw.singleton
        (PolyRaw.pair hm₁ (PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.fst) PolyRaw.snd))))
  exact (PolyRaw.listFlatMapIdx (f := fun i ej => block i.1 ej)
    (PolyRaw.comp PolyRaw.snd PolyRaw.fst) hb).congr fun i =>
      (twoSubdivisionEdges_eq i.1 i.2.1).symm

-- The reduction on decoded instances.
private def red (i : MaxCutInstance) : MaxCutInstance :=
  if ok i.1 i.1 i.2.1 i.2.1 then (if decide (i.2.2 = 0) then yesI else target i) else noI

private theorem raw_red : PolyRaw red := by
  have hlen : PolyRaw (fun i : MaxCutInstance => 2 * i.2.1.length) :=
    PolyRaw.natMul (PolyRaw.const 2)
      (PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.fst) PolyRaw.length)
  have ht : PolyRaw target :=
    PolyRaw.pair (PolyRaw.natAdd PolyRaw.fst hlen)
      (PolyRaw.pair raw_twoSubdivisionEdges
        (PolyRaw.natAdd (PolyRaw.comp PolyRaw.snd PolyRaw.snd) hlen))
  have hK : PolyRaw (fun i : MaxCutInstance => decide (i.2.2 = 0)) :=
    PolyRaw.comp (PolyRaw.pair (PolyRaw.comp PolyRaw.snd PolyRaw.snd) (PolyRaw.const 0))
      PolyRaw.natEq
  exact PolyRaw.ite raw_ok (PolyRaw.ite hK (PolyRaw.const yesI) ht) (PolyRaw.const noI)

-- The reduction on bit strings: undecodable strings go to the malformed instance.
private def reduce (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := MaxCutInstance) x).elim noI red)

private theorem polyReduce : ComplexityTheory.IsPolyTime reduce := by
  have hc : PolyCanonical MaxCutInstance :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
      polyCanonical_nat)
  have hd : FrameLoop.PolyDecodable MaxCutInstance :=
    FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_prod
      (FrameLoop.polyDecodable_list
        (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat))
      FrameLoop.polyDecodable_nat)
  exact MetaMathlibExt.ComplexityTheory.IsPolyTime.comp (PolyRaw.decodeElim hc hd raw_red noI)
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

/-! ### Correctness -/

open Classical in
private theorem maxCutDec_eq (x : List Bool) :
    maxCutDec x = simpleMaxCutTwoSubdivisionDec (reduce x) := by
  unfold reduce
  simp only [simpleMaxCutTwoSubdivisionDec, bitDecode_bitEncode]
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  cases hx : bitDecode (α := MaxCutInstance) x with
  | none =>
    simp only [maxCutDec, hx, Option.elim_none, Bool.false_eq_true, false_iff]
    exact fun h => not_wellFormed_noI h.1.1
  | some i =>
    simp only [maxCutDec, hx, Option.elim_some, decide_eq_true_eq]
    by_cases hw : MaxCut.WellFormed i
    · have hb : ok i.1 i.1 i.2.1 i.2.1 = true := (ok_iff i).2 hw
      have hE : ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 :=
        fun e he => ⟨(hw.2 e he).1, (hw.2 e he).2.1⟩
      by_cases hK : i.2.2 = 0
      · have hf : MaxCutFeasible i :=
          ⟨∅, by simp, [], List.nil_sublist _, by simp [hK], by simp⟩
        have hr : red i = yesI := by simp [red, hb, hK]
        rw [hr]
        exact ⟨fun _ => wellFormed_yesI, fun _ => ⟨hw, hf⟩⟩
      · have hr : red i = target i := by simp [red, hb, hK]
        rw [hr, feasible_target hE]
        exact ⟨fun h => ⟨wellFormed_target hw (Nat.pos_of_ne_zero hK), h.2⟩,
          fun h => ⟨hw, h.2⟩⟩
    · have hb : ok i.1 i.1 i.2.1 i.2.1 = false := by
        cases h : ok i.1 i.1 i.2.1 i.2.1
        · rfl
        · exact absurd ((ok_iff i).1 h) hw
      have hr : red i = noI := by simp [red, hb]
      rw [hr]
      exact ⟨fun h => absurd h.1 hw, fun h => absurd h.1.1 not_wellFormed_noI⟩

private theorem maxCut_polyManyOneRed :
    Cslib.Complexity.PolyManyOneRed maxCutDec simpleMaxCutTwoSubdivisionDec :=
  ⟨reduce, polyReduce, maxCutDec_eq⟩

/-- **SAT reduces to SIMPLE MAX CUT on 2-subdivision graphs.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: ISGCI, class gc_472, reference [1648]; Garey, Johnson and
Stockmeyer (1976); Garey and Johnson (1979), [ND16]. -/
public theorem satDec_polyManyOneRed_simpleMaxCutTwoSubdivision :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec simpleMaxCutTwoSubdivisionDec :=
  Cslib.Complexity.PolyManyOneRed.trans satDec_polyManyOneRed_maxCut maxCut_polyManyOneRed

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutTwoSubdivision
