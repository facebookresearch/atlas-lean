/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IndependentSetDuallyChordalDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.DuallyChordalRaw
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# INDEPENDENT SET on dually chordal graphs belongs to NP

Proves `independentSetDuallyChordal_mem_NP`. Membership is derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetDuallyChordal

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open Computability (decodeNat encodeNat)
open MetaMathlibExt.Complexity.NPComplete.TriangleFreeIndependentSet
  (TriangleFreeIndependentSetInstance Graph TriangleFreeIndependentSetFeasible)
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.Top (decode_nat)
open MetaMathlibExt.Complexity.NPComplete.DuallyChordalRaw (Row Joined OrderingOK)

/-! ### The check on decoded data -/

-- A certificate is a GRAPH COLORING certificate for the edge list with as many colors as
-- vertices, rows of a maximum neighbourhood ordering of the vertices on an edge
-- (`DuallyChordalRaw.OrderingOK`), the numbers `a` and `b`, and a list `S` of vertices of the
-- rows. The independent set is `S` together with every vertex without a row; `a` counts the
-- vertices without a row and `b` the whole set.

private def Good (n : ℕ) (es : List (ℕ × ℕ)) (k : ℕ) (cs : List (ℕ × ℕ)) (rs : List Row)
    (a b : ℕ) (S : List ℕ) : Prop :=
  GraphColoring.Verification.ok n n es cs = true ∧ OrderingOK n es rs ∧ a + rs.length = n ∧
    a + S.length = b ∧ k ≤ b ∧ 0 < k ∧ k ≤ n ∧ S.Nodup ∧ (∀ v ∈ S, v ∈ rs.map (·.2.1)) ∧
    ∀ u ∈ S, ∀ v ∈ S, ¬Joined es u v

private abbrev Simple (n : ℕ) (es : List (ℕ × ℕ)) : Prop :=
  es.Nodup ∧ ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es

private theorem graph_adj {n k : ℕ} {es : List (ℕ × ℕ)} (u v : Fin n) :
    (Graph (n, es, k)).Adj u v ↔ u ≠ v ∧ Joined es u v := by
  rw [DuallyChordalRaw.joined_iff]
  rfl

-- The vertices whose numbers lie in a list without repetitions below `n`.
private theorem card_filter_mem {n : ℕ} {l : List ℕ} (hnd : l.Nodup) (hl : ∀ v ∈ l, v < n) :
    ((Finset.univ : Finset (Fin n)).filter fun x => x.val ∈ l).card = l.length := by
  classical
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij (fun x _ => x.val) (fun x hx => List.mem_toFinset.mpr
    (Finset.mem_filter.mp hx).2) (fun _ _ _ _ h => Fin.ext h) fun v hv => ?_
  have hv' := List.mem_toFinset.mp hv
  exact ⟨⟨v, hl v hv'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'⟩, rfl⟩

private theorem card_filter_not_mem {n : ℕ} {l : List ℕ} (hnd : l.Nodup) (hl : ∀ v ∈ l, v < n) :
    ((Finset.univ : Finset (Fin n)).filter fun x => x.val ∉ l).card = n - l.length := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun x => x.val ∈ l)
  rw [card_filter_mem hnd hl, Finset.card_univ, Fintype.card_fin] at h
  omega

private theorem joined_ne {n : ℕ} {es : List (ℕ × ℕ)} (hs : Simple n es) {u v : ℕ}
    (h : Joined es u v) : u ≠ v := by
  rcases DuallyChordalRaw.joined_iff.mp h with h | h
  · exact (hs.2 _ h).2.2.1
  · exact fun e => (hs.2 _ h).2.2.1 e.symm

private theorem good_sound {n k a b : ℕ} {es cs : List (ℕ × ℕ)} {rs : List Row} {S : List ℕ}
    (h : Good n es k cs rs a b S) :
    WellFormed (n, es, k) ∧ TriangleFreeIndependentSetFeasible (n, es, k) := by
  classical
  obtain ⟨hok, hord, ha, hb, hkb, hk0, hkn, hSnd, hSv, hSind⟩ := h
  change 0 < k at hk0
  have hs : Simple n es := (GraphColoring.Verification.sound hok).1
  have hvnd := DuallyChordalRaw.nodup_vertices hord
  have hvlt : ∀ v ∈ rs.map (·.2.1), v < n := fun v hv => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
    exact ((DuallyChordalRaw.orderingOK_iff.mp hord).2.1 r hr).2
  refine ⟨⟨hs, DuallyChordalRaw.duallyChordal_of_orderingOK hs hord, hk0, hkn⟩, ?_⟩
  let A : Finset (Fin n) := Finset.univ.filter fun x => x.val ∈ S
  let B : Finset (Fin n) := Finset.univ.filter fun x => x.val ∉ rs.map (·.2.1)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    exact (Finset.mem_filter.mp hxB).2 (hSv _ (Finset.mem_filter.mp hxA).2)
  refine ⟨A ∪ B, ?_, ?_⟩
  · change k ≤ _
    rw [Finset.card_union_of_disjoint hdisj, card_filter_mem hSnd fun v hv => hvlt v (hSv v hv),
      card_filter_not_mem hvnd hvlt, List.length_map]
    omega
  · intro x hx y hy hxy hadj
    have hx' := Finset.mem_coe.mp hx
    have hy' := Finset.mem_coe.mp hy
    by_cases hxv : x.val ∈ rs.map (·.2.1)
    · by_cases hyv : y.val ∈ rs.map (·.2.1)
      · have hxS : x.val ∈ S := by
          rcases Finset.mem_union.mp hx' with h | h
          · exact (Finset.mem_filter.mp h).2
          · exact absurd hxv (Finset.mem_filter.mp h).2
        have hyS : y.val ∈ S := by
          rcases Finset.mem_union.mp hy' with h | h
          · exact (Finset.mem_filter.mp h).2
          · exact absurd hyv (Finset.mem_filter.mp h).2
        exact hSind _ hxS _ hyS ((graph_adj x y).mp hadj).2
      · exact DuallyChordalRaw.not_adj_of_not_mem hord hyv x hadj.symm
    · exact DuallyChordalRaw.not_adj_of_not_mem hord hxv y hadj

private theorem good_complete {n k : ℕ} {es : List (ℕ × ℕ)} (hw : WellFormed (n, es, k))
    (hf : TriangleFreeIndependentSetFeasible (n, es, k)) :
    ∃ cs rs a b S, Good n es k cs rs a b S ∧ cs.length = es.length ∧
      (∀ c ∈ cs, c.1 < 2 * es.length ∧ c.2 < 2 * es.length) ∧ rs.length ≤ 2 * es.length ∧
      (∀ r ∈ rs, r.1 < n ∧ r.2.1 < n ∧ r.2.2.1 < n ∧ r.2.2.2 < n) ∧ a ≤ n ∧ b ≤ n ∧
      S.length ≤ 2 * es.length ∧ ∀ v ∈ S, v < n := by
  classical
  obtain ⟨hs, hdc, hk0, hkn⟩ := hw
  obtain ⟨I, hkI, hI⟩ := hf
  change 0 < k at hk0
  change k ≤ n at hkn
  change k ≤ I.card at hkI
  change List (ℕ × ℕ) at es
  obtain ⟨rs, hord, hrl, hrb⟩ := DuallyChordalRaw.exists_orderingOK hs hdc
  replace hrl : rs.length ≤ 2 * es.length := hrl
  have hgc : GraphColoring.WellFormed (n, es, n) := hs
  have hcol : GraphColoring.GraphColoringFeasible (n, es, n) := by
    have := (Cslib.Complexity.Karp.edgeGraph n es).selfColoring.colorable
    rwa [Fintype.card_fin] at this
  obtain ⟨cs, hok, hcsl, hcsb⟩ := GraphColoring.Verification.complete hgc hcol
  let vs := rs.map (·.2.1)
  have hvnd : vs.Nodup := DuallyChordalRaw.nodup_vertices hord
  have hvlt : ∀ v ∈ vs, v < n := fun v hv => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
    exact (hrb r hr).2.1
  have hvn : vs.length ≤ n := by
    have := card_filter_mem hvnd hvlt
    have := Finset.card_le_univ ((Finset.univ : Finset (Fin n)).filter fun x => x.val ∈ vs)
    simp only [Fintype.card_fin] at this
    omega
  let S := vs.filter fun v => ∃ h : v < n, (⟨v, h⟩ : Fin n) ∈ I
  have hSnd : S.Nodup := hvnd.filter _
  have hSv : ∀ v ∈ S, v ∈ vs := fun v hv => (List.mem_filter.mp hv).1
  have hSI : ∀ v ∈ S, ∃ h : v < n, (⟨v, h⟩ : Fin n) ∈ I := fun v hv => by
    simpa using (List.mem_filter.mp hv).2
  have hSl : S.length ≤ vs.length := List.length_filter_le _ _
  have hvl : vs.length = rs.length := List.length_map _
  -- `k ≤ |I| ≤ |S| + (n - |vs|)`.
  have hIle : I.card ≤ S.length + (n - vs.length) := by
    have h := Finset.card_filter_add_card_filter_not (s := I) (fun x => x.val ∈ vs)
    have h1 : (I.filter fun x => x.val ∈ vs).card ≤ S.length := by
      rw [← card_filter_mem hSnd fun v hv => hvlt v (hSv v hv)]
      refine Finset.card_le_card fun x hx => ?_
      obtain ⟨hxI, hxv⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.mem_filter.mpr ⟨hxv, by simp [hxI]⟩⟩
    have h2 : (I.filter fun x => x.val ∉ vs).card ≤ n - vs.length := by
      rw [← card_filter_not_mem hvnd hvlt]
      exact Finset.card_le_card fun x hx =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
    omega
  refine ⟨cs, rs, n - rs.length, n - rs.length + S.length, S, ⟨hok, hord, by omega, rfl,
    by omega, hk0, hkn, hSnd, hSv, ?_⟩, hcsl, hcsb, hrl, hrb, by omega, by omega, by omega,
    fun v hv => hvlt v (hSv v hv)⟩
  intro u hu v hv hj
  obtain ⟨hu', huI⟩ := hSI u hu
  obtain ⟨hv', hvI⟩ := hSI v hv
  have hne := joined_ne hs hj
  exact hI huI hvI (fun e => hne (congrArg Fin.val e))
    ((graph_adj (k := k) _ _).mpr ⟨fun e => hne (congrArg Fin.val e), hj⟩)

/-! ### The check on raw bit strings

Numbers are compared after decoding, so noncanonical payloads are read correctly. In each loop
the first argument is the context and the second the current frame. -/

private def eqN (a b : Bits) : Bool := decide (decodeNat a = decodeNat b)
private def ltN (a b : Bits) : Bool := decide (decodeNat a < decodeNat b)

-- `M` is `A` plus the number of frames of `L`, checked with the SUBSET SUM verifier on the
-- numbers `A, 1, …, 1`, all selected.
private def sumRaw (M A L : Bits) : Bool :=
  Cslib.Complexity.Karp.SSVerify.ssCheck
    (delimit (Cslib.Complexity.FramedCNF.normalizeNat M) ++
      (delimit (Cslib.Complexity.FramedCNF.normalizeNat A) ++ marks (delimit (encodeNat 1)) L))
    (marks [true] (delimit [] ++ L))

-- The vertex `v` is the vertex of some row of `R`.
private def hasRow (v ρ : Bits) : Bool := eqN (firstFrame (afterFrame ρ)) v

private def inRows (R v : Bits) : Bool := anyF hasRow v R

private def joinedRaw (E a b : Bits) : Bool :=
  MaximumLeafSpanningTree.inListRaw E (delimit a ++ b) ||
    MaximumLeafSpanningTree.inListRaw E (delimit b ++ a)

-- The context is `delimit u ++ E`.
private def apart₂ (c v : Bits) : Bool := !joinedRaw (afterFrame c) (firstFrame c) v

-- The context is `delimit E ++ S`.
private def apart (c u : Bits) : Bool := allF apart₂ (delimit u ++ firstFrame c) (afterFrame c)

private def check (N E K C R A B S : Bits) : Bool :=
  (bitDecode (α := List (ℕ × ℕ)) C).isSome && (bitDecode (α := List Row) R).isSome &&
    (bitDecode (α := List ℕ) S).isSome &&
    GraphColoring.Verification.gcCheck (MaximumLeafSpanningTree.gcInst N E) C &&
    DuallyChordalRaw.orderingRaw N E R && sumRaw N A R && sumRaw B A S && !ltN B K &&
    ltN [] K && !ltN N K && BanksWinner.nodupRaw true S && allF inRows R S &&
    allF apart (delimit E ++ S) S

private def verify (q : Bits × Bits) : Bool :=
  let x := q.1
  let w := q.2
  (bitDecode (α := TriangleFreeIndependentSetInstance) x).isSome &&
    check (firstFrame x) (firstFrame (afterFrame x)) (afterFrame (afterFrame x)) (firstFrame w)
      (firstFrame (afterFrame w)) (firstFrame (afterFrame (afterFrame w)))
      (firstFrame (afterFrame (afterFrame (afterFrame w))))
      (afterFrame (afterFrame (afterFrame (afterFrame w))))

/-! ### The raw check reads the decoded data -/

private theorem of_decode {b : Bits} {a : ℕ} (h : bitDecode b = some a) : decodeNat b = a :=
  Option.some.inj h

private theorem pick_all : ∀ as : List ℕ,
    Cslib.Complexity.Karp.SSVerify.pick as (List.replicate as.length true) = as
  | [] => rfl
  | a :: as => by
    simp [Cslib.Complexity.Karp.SSVerify.pick, List.replicate_succ, pick_all as]

private theorem sumRaw_eq {α : Type} [BitstringEncoding α] {L : Bits} {l : List α}
    (hL : bitDecode L = some l) (M A : Bits) :
    sumRaw M A L = decide (decodeNat A + l.length = decodeNat M) := by
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hL
  have hL' := blocks_decode_sound hb
  have hlen := length_eq_of_mapM_eq_some _ hm
  have hx : delimit (Cslib.Complexity.FramedCNF.normalizeNat M) ++
      (delimit (Cslib.Complexity.FramedCNF.normalizeNat A) ++ marks (delimit (encodeNat 1)) L) =
      Cslib.Complexity.Karp.encodeSS (decodeNat A :: List.replicate bs.length 1)
        (decodeNat M) := by
    rw [hL', marks_frames, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, Cslib.Complexity.Karp.encodeSS,
      List.flatMap_cons, List.flatMap_def, List.map_replicate]
  have hw : marks [true] (delimit [] ++ L) =
      List.replicate (decodeNat A :: List.replicate bs.length 1).length true := by
    rw [hL', show delimit [] ++ (bs.map delimit).flatten = (([] :: bs).map delimit).flatten
      from rfl, marks_frames, List.flatten_replicate_singleton]
    simp
  rw [sumRaw, hx, hw, Bool.eq_iff_iff, Cslib.Complexity.Karp.SSVerify.ssCheck_encode, pick_all]
  simp only [List.sum_cons, List.sum_replicate, smul_eq_mul, mul_one, hlen, decide_eq_true_eq]

private theorem inList_eq {E : Bits} {es : List (ℕ × ℕ)} (hE : bitDecode E = some es)
    (a b : Bits) :
    MaximumLeafSpanningTree.inListRaw E (delimit a ++ b) =
      decide ((decodeNat a, decodeNat b) ∈ es) := by
  rw [MaximumLeafSpanningTree.inListRaw, anyF_decode
    (Q := fun q => decide ((decodeNat a, decodeNat b) = q)) hE fun f q hf => by
      obtain ⟨h1, h2⟩ := decode_pair_fields hf
      rw [Bool.eq_iff_iff]
      simp [MaximumLeafSpanningTree.pairEqRaw, of_decode h1, of_decode h2, Prod.ext_iff]]
  rw [Bool.eq_iff_iff]
  simp

open Classical in
private theorem joinedRaw_eq {E : Bits} {es : List (ℕ × ℕ)} (hE : bitDecode E = some es)
    (a b : Bits) : joinedRaw E a b = decide (Joined es (decodeNat a) (decodeNat b)) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, DuallyChordalRaw.joined_iff]
  simp [joinedRaw, inList_eq hE]

private theorem inRows_eq {R v : Bits} {rs : List Row} (hR : bitDecode R = some rs) :
    inRows R v = decide (decodeNat v ∈ rs.map (·.2.1)) := by
  rw [inRows, anyF_decode (Q := fun r => decide (r.2.1 = decodeNat v)) hR fun ρ r hρ => by
    rw [hasRow, eqN, of_decode (decode_pair_fields (decode_pair_fields hρ).2).1]]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, List.any_eq_true, List.mem_map]
  simp only [decide_eq_true_eq]

open Classical in
private theorem apart_eq {E S u : Bits} {es : List (ℕ × ℕ)} {ss : List ℕ}
    (hE : bitDecode E = some es) (hS : bitDecode S = some ss) :
    apart (delimit E ++ S) u = decide (∀ v ∈ ss, ¬Joined es (decodeNat u) v) := by
  simp only [apart, firstFrame_delimit, afterFrame_delimit]
  rw [allF_decode (Q := fun v => decide (¬Joined es (decodeNat u) v)) hS fun b v hb => by
    simp only [apart₂, firstFrame_delimit, afterFrame_delimit, joinedRaw_eq hE, of_decode hb,
      decide_not]]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, List.all_eq_true]
  exact forall₂_congr fun _ _ => decide_eq_true_iff

private theorem check_iff {N E K C R A B S : Bits} {es cs : List (ℕ × ℕ)} {rs : List Row}
    {ss : List ℕ} (hE : bitDecode E = some es) (hC : bitDecode C = some cs)
    (hR : bitDecode R = some rs) (hS : bitDecode S = some ss) :
    check N E K C R A B S = true ↔
      Good (decodeNat N) es (decodeNat K) cs rs (decodeNat A) (decodeNat B) ss := by
  classical
  have h0 : decodeNat ([] : Bits) = 0 := rfl
  have hg := MaximumLeafSpanningTree.gcCheck_eq (decode_nat N) hE hC
  have hin : allF inRows R S = true ↔ ∀ v ∈ ss, v ∈ rs.map (·.2.1) := by
    rw [allF_decode hS fun b v hb => by rw [inRows_eq hR, of_decode hb], List.all_eq_true]
    exact forall₂_congr fun _ _ => decide_eq_true_iff
  have hap : allF apart (delimit E ++ S) S = true ↔ ∀ u ∈ ss, ∀ v ∈ ss, ¬Joined es u v := by
    rw [allF_decode hS fun b v hb => by rw [apart_eq hE hS, of_decode hb], List.all_eq_true]
    exact forall₂_congr fun _ _ => decide_eq_true_iff
  unfold check Good
  rw [hC, hR, hS, hg, sumRaw_eq hR, sumRaw_eq hS, BanksWinner.nodupRaw_nat hS]
  simp only [Option.isSome_some, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, ltN, h0,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt, hin, hap, and_assoc,
    DuallyChordalRaw.orderingRaw_iff hE hR]

/-! ### The verifier is polynomial-time -/

section Poly

variable {X Y Z : Bits → Bits}

private theorem polySum (hX : IsPolyTime X) (hY : IsPolyTime Y) (hZ : IsPolyTime Z) :
    IsPolyTime fun s => sumRaw (X s) (Y s) (Z s) := by
  have hmarks (b : Bits) : IsPolyTime (marks b) := polyBlocks _ _ _
  have norm := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  exact (polyPair (polyAppend ((hX.comp norm).comp polyDelimit) (polyAppend
    ((hY.comp norm).comp polyDelimit) (hZ.comp (hmarks (delimit (encodeNat 1))))))
    ((polyAppend (polyConst (delimit [])) hZ).comp (hmarks [true]))).comp
    Cslib.Complexity.Karp.isPolyTime_ssCheck

private theorem polyJoined (hX : IsPolyTime X) (hY : IsPolyTime Y) (hZ : IsPolyTime Z) :
    IsPolyTime fun s => joinedRaw (X s) (Y s) (Z s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hp : IsPolyTime fun s =>
      MaximumLeafSpanningTree.pairEqRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (f.comp f) (a.comp f)) (polyNatEq (f.comp a) (a.comp a))
  exact combine Bool.or (polyAnyF hp (polyAppend (hY.comp polyDelimit) hZ) hX)
    (polyAnyF hp (polyAppend (hZ.comp polyDelimit) hY) hX)

private theorem polyCheck {N E K C R A B S : Bits → Bits} (hN : IsPolyTime N)
    (hE : IsPolyTime E) (hK : IsPolyTime K) (hC : IsPolyTime C) (hR : IsPolyTime R)
    (hA : IsPolyTime A) (hB : IsPolyTime B) (hS : IsPolyTime S) :
    IsPolyTime fun s => check (N s) (E s) (K s) (C s) (R s) (A s) (B s) (S s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hn := polyDecodable_nat
  have pairs := polyDecodable_prod hn hn
  have rows := polyDecodable_prod hn (polyDecodable_prod hn (polyDecodable_prod hn hn))
  have hd := combine Bool.and (combine Bool.and (polyDecodable_list pairs _ hC)
    (polyDecodable_list rows _ hR)) (polyDecodable_list hn _ hS)
  have hgc := (polyPair (polyAppend (polyAppend (hN.comp polyDelimit) (hE.comp polyDelimit)) hN)
    hC).comp GraphColoring.Verification.isPolyTime_gcCheck
  have hhas : IsPolyTime fun s => hasRow (firstFrame s) (afterFrame s) :=
    polyNatEq ((a.comp a).comp f) f
  have hin : IsPolyTime fun s => inRows (firstFrame s) (afterFrame s) := polyAnyF hhas a f
  have hap₂ : IsPolyTime fun s => apart₂ (firstFrame s) (afterFrame s) :=
    polyNotB (polyJoined (f.comp a) (f.comp f) a)
  have hap : IsPolyTime fun s => apart (firstFrame s) (afterFrame s) :=
    polyAllF hap₂ (polyAppend (a.comp polyDelimit) (f.comp f)) (f.comp a)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and hd hgc) (DuallyChordalRaw.polyOrderingRaw hN hE hR)) (polySum hN hA hR))
    (polySum hB hA hS)) (polyNotB (polyNatLt hB hK))) (polyNatLt (polyConst []) hK))
    (polyNotB (polyNatLt hN hK))) (BanksWinner.polyNodupRaw true hS)) (polyAllF hin hR hS))
    (polyAllF hap (polyAppend (hE.comp polyDelimit) hS) hS)

private theorem polyVerify : IsPolyTime verify := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := f.comp hu
  have w := a.comp hu
  have hn := polyDecodable_nat
  have hd : PolyDecodable TriangleFreeIndependentSetInstance :=
    polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn hn)) hn)
  have w1 := w.comp a
  have w2 := w1.comp a
  have w3 := w2.comp a
  have h := combine Bool.and (hd _ x) (polyCheck (x.comp f) ((x.comp a).comp f)
    ((x.comp a).comp a) (w.comp f) (w1.comp f) (w2.comp f) (w3.comp f) (w3.comp a))
  apply polyFromRaw h
  rintro ⟨x, w⟩
  simp only [Function.comp_apply, show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w
    from rfl, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify]

end Poly

/-! ### The certificate bound and membership -/

private noncomputable def bound : Polynomial ℕ := Polynomial.C 100 * (Polynomial.X + 2) ^ 2

private theorem cert_size {L n a b : ℕ} {es cs : List (ℕ × ℕ)} {rs : List Row} {S : List ℕ}
    (hL : es.length ≤ L) (hn : n.size ≤ L + 1) (hcsl : cs.length = es.length)
    (hcsb : ∀ c ∈ cs, c.1 < 2 * es.length ∧ c.2 < 2 * es.length) (hrl : rs.length ≤ 2 * es.length)
    (hrb : ∀ r ∈ rs, r.1 < n ∧ r.2.1 < n ∧ r.2.2.1 < n ∧ r.2.2.2 < n) (ha : a ≤ n) (hb : b ≤ n)
    (hSl : S.length ≤ 2 * es.length) (hSb : ∀ v ∈ S, v < n) :
    (delimit (bitEncode cs) ++ (delimit (bitEncode rs) ++ (delimit (bitEncode a) ++
      (delimit (bitEncode b) ++ bitEncode S)))).length ≤ bound.eval L := by
  have hs : ∀ v, v ≤ n → (bitEncode v).length ≤ L + 1 := fun v hv => by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le_size hv).trans hn
  have hC := GraphColoring.Verification.witness_length_le cs (2 * es.length) hcsb
  have hR := DuallyChordalRaw.length_bitEncode_rows_le hrb
  have hS := MaximumLeafSpanningTree.length_encode_list_le S (B := L + 1) fun v hv =>
    hs v (hSb v hv).le
  have hA := hs a ha
  have hB := hs b hb
  rw [hcsl] at hC
  simp only [List.length_append, length_delimit, bound, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
  have h1 : es.length * (6 * (2 * es.length) + 3) ≤ L * (12 * L + 3) := by nlinarith
  have h2 : rs.length * (14 * n.size + 7) ≤ 2 * L * (14 * (L + 1) + 7) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h3 : S.length * (2 * (L + 1) + 1) ≤ 2 * L * (2 * (L + 1) + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  nlinarith

private theorem check_decodes {N E K C R A B S : Bits} (h : check N E K C R A B S = true) :
    (bitDecode (α := List (ℕ × ℕ)) C).isSome ∧ (bitDecode (α := List Row) R).isSome ∧
      (bitDecode (α := List ℕ) S).isSome := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  tauto

/-- **INDEPENDENT SET on dually chordal graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem independentSetDuallyChordal_mem_NP :
    independentSetDuallyChordalDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨bound, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := TriangleFreeIndependentSetInstance) x with
  | none => simp [independentSetDuallyChordalDec, verify, hx]
  | some i =>
    obtain ⟨n, es, k⟩ := i
    obtain ⟨N, t, rfl, hN, ht⟩ := decoded_pair_parts hx
    obtain ⟨E, K, rfl, hE, hK⟩ := decoded_pair_parts ht
    obtain rfl : decodeNat N = n := of_decode hN
    obtain rfl : decodeNat K = k := of_decode hK
    simp only [independentSetDuallyChordalDec, hx, decide_eq_true_eq, verify, Option.isSome_some,
      Bool.true_and, firstFrame_delimit, afterFrame_delimit]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨cs, rs, a, b, S, hgood, hcsl, hcsb, hrl, hrb, ha, hb, hSl, hSb⟩ :=
        good_complete hw hf
      refine ⟨delimit (bitEncode cs) ++ (delimit (bitEncode rs) ++ (delimit (bitEncode a) ++
        (delimit (bitEncode b) ++ bitEncode S))), cert_size ?_ ?_ hcsl hcsb hrl hrb ha hb hSl
        hSb, ?_⟩
      · have := decoded_list_length_le hE
        simp only [List.length_append, length_delimit]
        omega
      · have := MinimumEquivalentDigraph.size_decodeNat_le N
        simp only [List.length_append, length_delimit]
        omega
      · have hA : decodeNat (bitEncode a) = a := Computability.decode_encodeNat a
        have hB : decodeNat (bitEncode b) = b := Computability.decode_encodeNat b
        have hc := (check_iff (N := N) (K := K) (A := bitEncode a) (B := bitEncode b) hE
          (bitDecode_bitEncode cs) (bitDecode_bitEncode rs) (bitDecode_bitEncode S)).mpr
          (by rwa [hA, hB])
        simpa only [firstFrame_delimit, afterFrame_delimit] using hc
    · rintro ⟨w, -, hc⟩
      obtain ⟨hC, hR, hS⟩ := check_decodes hc
      obtain ⟨cs, hC⟩ := Option.isSome_iff_exists.mp hC
      obtain ⟨rs, hR⟩ := Option.isSome_iff_exists.mp hR
      obtain ⟨ss, hS⟩ := Option.isSome_iff_exists.mp hS
      exact good_sound ((check_iff hE hC hR hS).mp hc)

end MetaMathlibExt.Complexity.NPComplete.IndependentSetDuallyChordal
