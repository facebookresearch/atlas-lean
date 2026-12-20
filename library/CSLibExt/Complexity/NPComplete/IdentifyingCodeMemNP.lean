/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IdentifyingCodeDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# IDENTIFYING CODE belongs to NP

The certificate consists of a coloring to check the simple edge list, a table of vertex numbers
and depths to certify connectivity, and a list of codewords. The verifier scans the table rather
than enumerating up to a binary input number. Strictly increasing keys below `n`, with `n` rows,
ensure coverage. Every vertex other than zero must have a lower-depth neighbour. On a connected
graph the radius-one test is just equality or an edge in either orientation.

For completeness, distances from zero supply the depths. Every nonzero vertex is an endpoint,
so the table and the code have length at most twice the edge count plus one. The raw verifier
uses loops over frames and compares decoded numbers, including on noncanonical encodings.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IdentifyingCode

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MaximumLeafSpanningTree (ascending ascending_iff mem_of_pairwise gcInst)

private abbrev Certificate := List (ℕ × ℕ) × List (ℕ × ℕ) × List ℕ

private def near (E : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  decide (a = b) || E.any fun e => decide (e = (a, b)) || decide (e = (b, a))

private theorem near_iff {n : ℕ} {E : List (ℕ × ℕ)} (a b : Fin n) :
    near E a b = true ↔ a = b ∨ (Cslib.Complexity.Karp.edgeGraph n E).Adj a b := by
  simp only [near, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
    Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, Fin.ext_iff]
  grind

private theorem near_dist {n : ℕ} {E : List (ℕ × ℕ)}
    (hc : (Cslib.Complexity.Karp.edgeGraph n E).Connected) (a b : Fin n) :
    near E a b = true ↔ (Cslib.Complexity.Karp.edgeGraph n E).dist a b ≤ 1 := by
  rw [near_iff, Nat.le_one_iff_eq_zero_or_eq_one, hc.dist_eq_zero_iff,
    SimpleGraph.dist_eq_one_iff_adj]

private def check (i : IdentifyingCodeInstance) (w : Certificate) : Bool :=
  let E := i.2.1
  let D := w.2.1
  let C := w.2.2
  GraphColoring.Verification.ok i.1 i.1 E w.1 && !decide (i.1 < i.2.2) &&
    decide (D.length = i.1) && ascending Prod.fst D (i.1, 0) &&
    (D.all fun p => decide (p.1 = 0) || D.any fun q => decide (q.2 < p.2) && near E p.1 q.1) &&
    !decide (i.2.2 < C.length) && (C.all fun c => decide (c < i.1)) &&
    (D.all fun p => C.any fun c => near E c p.1) &&
    D.all fun p => D.all fun q => decide (p.1 = q.1) || C.any fun c => near E c p.1 != near E c q.1

private theorem check_sound {n K : ℕ} {E : List (ℕ × ℕ)} {w : Certificate}
    (h : check (n, E, K) w = true) :
    WellFormed (n, E, K) ∧ IdentifyingCodeFeasible (n, E, K) := by
  obtain ⟨g, D, C⟩ := w
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, not_lt, List.all_eq_true, List.any_eq_true, bne_iff_ne, and_assoc] at h
  obtain ⟨hg, hK, hl, ha, hp, hlen, hb, hcover, hsep⟩ := h
  obtain ⟨hne, hsort, hlt⟩ := ascending_iff.mp ha
  have hn : 0 < n := hl ▸ List.length_pos_iff.mpr hne
  let root : Fin n := ⟨0, hn⟩
  have rows (v : Fin n) : ∃ p ∈ D, p.1 = v.val := by
    apply (List.mem_map (f := Prod.fst) (l := D) (b := v.val)).mp
    refine mem_of_pairwise hsort ?_ (by simp [hl]) v.isLt
    rintro a ha
    obtain ⟨p, h, rfl⟩ := List.mem_map.mp ha
    exact hlt p h
  have hc : (Cslib.Complexity.Karp.edgeGraph n E).Connected := by
    have reach (d : ℕ) (v : Fin n) (hv : (v.val, d) ∈ D) :
        (Cslib.Complexity.Karp.edgeGraph n E).Reachable v root := by
      induction d using Nat.strong_induction_on generalizing v with
      | _ d ih =>
        rcases hp _ hv with hz | ⟨⟨u, e⟩, hu, hed, hadj⟩
        · rw [show v = root from Fin.ext hz]
        · let z : Fin n := ⟨u, hlt _ hu⟩
          have hz := ih e hed z hu
          rcases (near_iff v z).mp hadj with he | he
          · exact he ▸ hz
          · exact he.reachable.trans hz
    have allReach (v : Fin n) : (Cslib.Complexity.Karp.edgeGraph n E).Reachable v root := by
      obtain ⟨⟨a, d⟩, ha, he⟩ := rows v
      change a = v.val at he
      exact reach d v (he ▸ ha)
    have : Nonempty (Fin n) := ⟨root⟩
    exact ⟨fun u v => (allReach u).trans (allReach v).symm⟩
  let S := Finset.univ.filter fun v : Fin n => v.val ∈ C
  have mem (v : Fin n) : v ∈ S ↔ v.val ∈ C := by simp [S]
  refine ⟨⟨(GraphColoring.Verification.sound hg).1, hc, hK⟩, S, ?_, ?_, ?_⟩
  · refine le_trans ?_ ((List.toFinset_card_le C).trans hlen)
    exact Finset.card_le_card_of_injOn Fin.val (fun v hv => List.mem_toFinset.mpr ((mem v).mp hv))
      Fin.val_injective.injOn
  · intro v
    obtain ⟨p, hp, he⟩ := rows v
    obtain ⟨c, hc', hnear⟩ := hcover p hp
    rw [he] at hnear
    let z : Fin n := ⟨c, hb c hc'⟩
    exact ⟨z, (mem z).mpr hc', (near_dist hc z v).mp hnear⟩
  · intro u v huv
    obtain ⟨p, hp, ep⟩ := rows u
    obtain ⟨q, hq, eq⟩ := rows v
    have hs := hsep p hp q hq
    rw [ep, eq] at hs
    obtain ⟨c, hc', hd⟩ := hs.resolve_left (fun e => huv (Fin.ext e))
    let z : Fin n := ⟨c, hb c hc'⟩
    exact ⟨z, (mem z).mpr hc', fun h => hd (Bool.eq_iff_iff.mpr
      ((near_dist hc z u).trans (h.trans (near_dist hc z v).symm)))⟩

-- A binary vertex count cannot force a long certificate: all vertices except zero occur in E.
private theorem vertex_bound {n : ℕ} {E : List (ℕ × ℕ)}
    (hc : (Cslib.Complexity.Karp.edgeGraph n E).Connected) : n ≤ 2 * E.length + 1 := by
  let r : Fin n := ⟨0, hc.nonempty.some.pos⟩
  let L := 0 :: (E.map Prod.fst ++ E.map Prod.snd)
  have h : (Finset.univ : Finset (Fin n)).card ≤ L.toFinset.card := by
    refine Finset.card_le_card_of_injOn Fin.val (fun v _ => ?_) Fin.val_injective.injOn
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_cons, List.mem_append]
    by_cases hv : v = r
    · exact Or.inl (congrArg Fin.val hv)
    obtain ⟨p, hp, -⟩ := SimpleGraph.exists_parent hc hv
    rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hp
    rcases hp.2 with he | he
    · exact Or.inr (Or.inl (List.mem_map.mpr ⟨_, he, rfl⟩))
    · exact Or.inr (Or.inr (List.mem_map.mpr ⟨_, he, rfl⟩))
  simpa [L, two_mul] using h.trans (List.toFinset_card_le L)

private theorem check_complete {x : List Bool} {n K : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode x = some ((n, E, K) : IdentifyingCodeInstance))
    (hw : WellFormed (n, E, K)) (hf : IdentifyingCodeFeasible (n, E, K)) :
    ∃ w : Certificate, check (n, E, K) w = true ∧
      (bitEncode w).length ≤ 110 * (x.length + 1) ^ 2 := by
  obtain ⟨hE, hc, hk⟩ := hw
  obtain ⟨S, hs, hcover, hsep⟩ := hf
  simp only [Graph] at hc hk hs hcover hsep
  have color : GraphColoring.GraphColoringFeasible (n, E, n) := by
    simpa [GraphColoring.GraphColoringFeasible, GraphColoring.Graph] using
      (Cslib.Complexity.Karp.edgeGraph n E).colorable_of_fintype
  obtain ⟨g, hg, hgl, hgb⟩ := GraphColoring.Verification.complete (K := n) hE color
  let r : Fin n := ⟨0, hc.nonempty.some.pos⟩
  let row (v : Fin n) := (v.val, (Cslib.Complexity.Karp.edgeGraph n E).dist r v)
  let D := (List.finRange n).map row
  let C := S.toList.map Fin.val
  have hD : D.length = n := by simp [D]
  have hC : C.length ≤ K := by simpa [C] using hs
  have hb : ∀ c ∈ C, c < n := by
    intro c h
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp h
    exact v.isLt
  have mem (c : Fin n) (h : c ∈ S) : c.val ∈ C :=
    List.mem_map.mpr ⟨c, Finset.mem_toList.mpr h, rfl⟩
  refine ⟨(g, D, C), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, not_lt, List.all_eq_true, List.any_eq_true, bne_iff_ne, and_assoc]
    refine ⟨hg, hk, hD, ascending_iff.mpr ⟨?_, ?_, ?_⟩, ?_, hC, hb, ?_, ?_⟩
    · exact List.length_pos_iff.mp (hD.symm ▸ r.pos)
    · rw [List.map_map]
      change ((List.finRange n).map Fin.val).Pairwise (· < ·)
      rw [List.map_coe_finRange_eq_range]
      exact List.pairwise_lt_range
    · intro p hp
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hp
      exact v.isLt
    · intro p hp
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hp
      by_cases hv : v = r
      · exact Or.inl (congrArg Fin.val hv)
      obtain ⟨u, hu, hd⟩ := SimpleGraph.exists_parent hc hv
      exact Or.inr ⟨row u, List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩,
        Nat.lt_of_succ_le hd.le, (near_iff v u).mpr (Or.inr hu)⟩
    · intro p hp
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hp
      obtain ⟨c, h, hd⟩ := hcover v
      exact ⟨c, mem c h, (near_dist hc c v).mpr hd⟩
    · intro p hp q hq
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp hp
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hq
      by_cases he : u = v
      · exact Or.inl (congrArg Fin.val he)
      obtain ⟨c, h, hd⟩ := hsep u v he
      exact Or.inr ⟨c, mem c h, fun heq => hd ((near_dist hc c u).symm.trans
        ((Bool.eq_iff_iff.mp heq).trans (near_dist hc c v)))⟩
  · have he : E.length ≤ x.length := decoded_middle_list_length_le hx
    have hn := vertex_bound hc
    have eg := GraphColoring.Verification.witness_length_le g (2 * E.length) hgb
    have ed := GraphColoring.Verification.witness_length_le D n (by
      intro p hp
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hp
      obtain ⟨w, hw, hl⟩ := hc.exists_path_of_dist r v
      exact ⟨v.isLt, by simpa [hl, row] using hw.length_lt⟩)
    have ec := bounded_nat_list_encode_length_le C n (hC.trans hk) hb
    rw [hgl] at eg
    rw [hD] at ed
    change (delimit (bitEncode g) ++ (delimit (bitEncode D) ++ bitEncode C)).length ≤ _
    simp only [List.length_append, length_delimit]
    have hn' : n ≤ 2 * (x.length + 1) := by omega
    have bg : E.length * (6 * (2 * E.length) + 3) ≤ 15 * (x.length + 1) ^ 2 := by nlinarith
    have bd : n * (6 * n + 3) ≤ 30 * (x.length + 1) ^ 2 := by nlinarith
    have bc : n * (2 * n + 1) ≤ 10 * (x.length + 1) ^ 2 := by nlinarith
    nlinarith

/-! ### Verifying the raw bit strings -/

-- The context is the two vertices. Scan the edge list just once for both orientations.
private def joinsRaw (t e : List Bool) : Bool :=
  let a := decodeNat (firstFrame t)
  let b := decodeNat (afterFrame t)
  let x := decodeNat (firstFrame e)
  let y := decodeNat (afterFrame e)
  (decide (x = a) && decide (y = b)) || (decide (x = b) && decide (y = a))

private def nearRaw (E a b : List Bool) : Bool :=
  decide (decodeNat a = decodeNat b) || anyF joinsRaw (delimit a ++ b) E

private def earlierRaw (t q : List Bool) : Bool :=
  let p := afterFrame t
  decide (decodeNat (afterFrame q) < decodeNat (afterFrame p)) &&
    nearRaw (firstFrame t) (firstFrame p) (firstFrame q)

private def parentRaw (t p : List Bool) : Bool :=
  (firstFrame p).isEmpty || anyF earlierRaw (delimit (firstFrame t) ++ p) (afterFrame t)

private def seesRaw (t c : List Bool) : Bool := nearRaw (firstFrame t) c (afterFrame t)

private def coverRaw (t p : List Bool) : Bool :=
  anyF seesRaw (delimit (firstFrame t) ++ firstFrame p) (afterFrame t)

-- A codeword separates the two vertices packed after the edges in t.
private def differsRaw (t c : List Bool) : Bool :=
  nearRaw (firstFrame t) c (firstFrame (afterFrame t)) !=
    nearRaw (firstFrame t) c (afterFrame (afterFrame t))

private def compareRaw (t q : List Bool) : Bool :=
  let a := firstFrame t
  let b := firstFrame q
  decide (decodeNat a = decodeNat b) ||
    anyF differsRaw (delimit (firstFrame (afterFrame t)) ++ (delimit a ++ b))
      (afterFrame (afterFrame t))

private def separateRaw (t p : List Bool) : Bool :=
  allF compareRaw (delimit (firstFrame p) ++ afterFrame t) (firstFrame t)

private def checkFields (N E K G D C : List Bool) : Bool :=
  GraphColoring.Verification.gcCheck (gcInst N E) G && !decide (decodeNat N < decodeNat K) &&
    frameCountEq N D &&
    all2 (fun _ p q => decide (decodeNat (firstFrame p) < decodeNat (firstFrame q))) [] D
      (afterFrame D ++ delimit (delimit N)) &&
    allF parentRaw (delimit E ++ D) D && !frameLt K C &&
    allF (fun n c => decide (decodeNat c < decodeNat n)) N C &&
    allF coverRaw (delimit E ++ C) D && allF separateRaw (delimit D ++ (delimit E ++ C)) D

private def raw (x w : List Bool) : Bool :=
  checkFields (firstFrame x) (firstFrame (afterFrame x)) (afterFrame (afterFrame x))
    (firstFrame w) (firstFrame (afterFrame w)) (afterFrame (afterFrame w))

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := IdentifyingCodeInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && raw q.1 q.2

private theorem nearRaw_eq {E : List Bool} {es : List (ℕ × ℕ)} (hE : bitDecode E = some es)
    (a b : List Bool) : nearRaw E a b = near es (decodeNat a) (decodeNat b) := by
  unfold nearRaw near
  congr 1
  refine anyF_decode hE fun e f he => ?_
  obtain ⟨hx, hy⟩ := decode_pair_fields he
  simp only [joinsRaw, firstFrame_delimit, afterFrame_delimit, Option.some.inj hx,
    Option.some.inj hy, Prod.ext_iff, Bool.decide_and]

-- The final comparison is against (n, 0). The frame of the first row is discarded even if
-- the table is empty, in which case the unequal lengths make the check fail.
private theorem ascendingRaw_eq {D : List Bool} {ds : List (ℕ × ℕ)}
    (hD : bitDecode D = some ds) (N : List Bool) :
    all2 (fun _ p q => decide (decodeNat (firstFrame p) < decodeNat (firstFrame q))) [] D
      (afterFrame D ++ delimit (delimit N)) = ascending Prod.fst ds (decodeNat N, 0) := by
  have hlast : bitDecode (α := ℕ × ℕ) (delimit N) = some (decodeNat N, 0) := by
    rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      ← List.append_nil (delimit N), undelimit_delimit]
    rfl
  have htail : bitDecode (α := List (ℕ × ℕ)) (afterFrame D ++ delimit (delimit N)) =
      some (ds.tail ++ [(decodeNat N, 0)]) := by
    obtain ⟨bs, hbs, hmap⟩ := Option.bind_eq_some_iff.mp hD
    have ht : bs.tail.mapM (bitDecode (α := ℕ × ℕ)) = some ds.tail := by
      apply List.mapM_eq_some_iff_forall₂.mpr
      cases List.mapM_eq_some_iff_forall₂.mp hmap with
      | nil => exact .nil
      | cons _ h => exact h
    have he : afterFrame D ++ delimit (delimit N) =
        ((bs.tail ++ [delimit N]).map delimit).flatten := by
      rw [blocks_decode_sound hbs]
      cases bs <;> simp
    change (undelimitBlocks _).bind (List.mapM bitDecode) = _
    rw [he, undelimitBlocks_flatten_delimit, Option.bind_some, List.mapM_append, ht]
    simp [hlast]
  unfold ascending
  refine all2_decode (Q := fun a b => decide (a.1 < b.1)) hD htail fun p q a b hp hq => ?_
  rw [Option.some.inj (decode_pair_fields hp).1, Option.some.inj (decode_pair_fields hq).1]

private theorem raw_eq {x w : List Bool} {i : IdentifyingCodeInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : raw x w = check i c := by
  obtain ⟨n, es, k⟩ := i
  obtain ⟨g, ds, cs⟩ := c
  obtain ⟨hN, hrest⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hrest
  obtain ⟨hG, hrest'⟩ := decode_pair_fields hw
  obtain ⟨hD, hC⟩ := decode_pair_fields hrest'
  let N := firstFrame x
  let E := firstFrame (afterFrame x)
  let D := firstFrame (afterFrame w)
  let C := afterFrame (afterFrame w)
  have hgc : bitDecode (α := GraphColoring.GraphColoringInstance) (gcInst N E) =
      some (n, es, n) := by
    simp only [gcInst, List.append_assoc,
      Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, Option.bind_some, N, E, hN, hE, Option.map_some]
  have parents : allF parentRaw (delimit E ++ D) D = (ds.all fun p => decide (p.1 = 0) ||
      ds.any fun q => decide (q.2 < p.2) && near es p.1 q.1) := by
    refine allF_decode hD fun p a hp => ?_
    obtain ⟨ha, hd⟩ := decode_pair_fields hp
    simp only [parentRaw, firstFrame_delimit, afterFrame_delimit]
    congr 1
    · rw [Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_eq, ← decodeNat_eq_zero_iff,
        Option.some.inj ha]
    refine anyF_decode hD fun q b hq => ?_
    obtain ⟨hb, he⟩ := decode_pair_fields hq
    simp only [earlierRaw, firstFrame_delimit, afterFrame_delimit, E, nearRaw_eq hE,
      Option.some.inj ha, Option.some.inj hb, Option.some.inj hd, Option.some.inj he]
  have bounded : allF (fun v a => decide (decodeNat a < decodeNat v)) N C =
      (cs.all fun a => decide (a < n)) := by
    refine allF_decode hC fun p a hp => ?_
    rw [Option.some.inj hp, Option.some.inj hN]
  have covers : allF coverRaw (delimit E ++ C) D = (ds.all fun p => cs.any fun a =>
      near es a p.1) := by
    refine allF_decode hD fun p a hp => ?_
    simp only [coverRaw, firstFrame_delimit, afterFrame_delimit]
    refine anyF_decode hC fun z b hz => ?_
    simp only [seesRaw, firstFrame_delimit, afterFrame_delimit, E, nearRaw_eq hE,
      Option.some.inj hz, Option.some.inj (decode_pair_fields hp).1]
  have separates : allF separateRaw (delimit D ++ (delimit E ++ C)) D =
      (ds.all fun p => ds.all fun q => decide (p.1 = q.1) ||
        cs.any fun a => near es a p.1 != near es a q.1) := by
    refine allF_decode hD fun p a hp => ?_
    simp only [separateRaw, firstFrame_delimit, afterFrame_delimit]
    refine allF_decode hD fun q b hq => ?_
    have ha := Option.some.inj (decode_pair_fields hp).1
    have hb := Option.some.inj (decode_pair_fields hq).1
    simp only [compareRaw, firstFrame_delimit, afterFrame_delimit, ha, hb]
    congr 1
    refine anyF_decode hC fun z c hz => ?_
    simp only [differsRaw, firstFrame_delimit, afterFrame_delimit, E, nearRaw_eq hE,
      Option.some.inj hz, ha, hb]
  unfold raw checkFields check
  rw [GraphColoring.Verification.gcCheck, hgc, hG, parents, bounded, covers, separates,
    frameCountEq_decode hD, frameLt_decode hC, ascendingRaw_eq hD, Option.some.inj hN,
    Option.some.inj hK]

/-! ### Polynomial running time -/

open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private theorem polyNear {E a b : List Bool → List Bool} (hE : IsPolyTime E)
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime fun s => nearRaw (E s) (a s) (b s) := by
  have x := polyAfterFrame.comp polyFirstFrame
  have y := polyAfterFrame.comp polyAfterFrame
  have u := polyFirstFrame.comp polyFirstFrame
  have v := polyFirstFrame.comp polyAfterFrame
  have joins : IsPolyTime fun s => joinsRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.and (polyNatEq x u) (polyNatEq y v))
      (combine Bool.and (polyNatEq x v) (polyNatEq y u))
  exact combine Bool.or (polyNatEq ha hb) (polyAnyF joins (polyPack ha hb) hE)

private theorem polyFields {N E K G D C : List Bool → List Bool} (hN : IsPolyTime N)
    (hE : IsPolyTime E) (hK : IsPolyTime K) (hG : IsPolyTime G) (hD : IsPolyTime D)
    (hC : IsPolyTime C) : IsPolyTime fun s => checkFields (N s) (E s) (K s) (G s) (D s) (C s) := by
  have f := polyFirstFrame
  have r := polyAfterFrame
  have ef := f.comp f
  have rest := f.comp r
  have left := rest.comp f
  have right := rest.comp r
  have vertex := r.comp f
  have earlier : IsPolyTime fun s => earlierRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt (r.comp r) right) (polyNear ef left vertex)
  have parent : IsPolyTime fun s => parentRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (vertex.comp polyIsEmpty) (polyAnyF earlier (polyPack ef r) rest)
  have sees : IsPolyTime fun s => seesRaw (firstFrame s) (afterFrame s) := polyNear ef r rest
  have cover : IsPolyTime fun s => coverRaw (firstFrame s) (afterFrame s) :=
    polyAnyF sees (polyPack ef vertex) rest
  have differs : IsPolyTime fun s => differsRaw (firstFrame s) (afterFrame s) :=
    combine (· != ·) (polyNear ef r left) (polyNear ef r right)
  have cmp : IsPolyTime fun s => compareRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq ef vertex)
      (polyAnyF differs (polyPack left (polyPack ef vertex)) right)
  have sep : IsPolyTime fun s => separateRaw (firstFrame s) (afterFrame s) :=
    polyAllF cmp (polyPack vertex rest) ef
  have gc := (polyPair (polyAppend (polyAppend (hN.comp polyDelimit) (hE.comp polyDelimit)) hN)
    hG).comp GraphColoring.Verification.isPolyTime_gcCheck
  have asc := polyAll2 (P := fun _ p q => decide (decodeNat (firstFrame p) <
      decodeNat (firstFrame q))) (polyNatLt (vertex.comp f) ((r.comp r).comp f)) (polyConst []) hD
    (polyAppend (hD.comp r) ((hN.comp polyDelimit).comp polyDelimit))
  have bounds := polyAllF (P := fun n c => decide (decodeNat c < decodeNat n)) (polyNatLt r f) hN hC
  have graph := combine Bool.and gc (polyNotB (polyNatLt hN hK))
  have table := combine Bool.and (combine Bool.and graph (polyFrameCountEq hN hD)) asc
  have conn := combine Bool.and table (polyAllF parent (polyPack hE hD) hD)
  have code := combine Bool.and (combine Bool.and conn (polyNotB (polyFrameLt hK hC))) bounds
  exact combine Bool.and (combine Bool.and code (polyAllF cover (polyPack hE hC) hD))
    (polyAllF sep (polyPack hD (polyPack hE hC)) hD)

private theorem polyVerify : IsPolyTime verify := by
  have bits : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp bits
  have w := polyAfterFrame.comp bits
  have xr := x.comp polyAfterFrame
  have wr := w.comp polyAfterFrame
  have pairs := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have input : PolyDecodable IdentifyingCodeInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod pairs polyDecodable_nat)
  have cert : PolyDecodable Certificate :=
    polyDecodable_prod pairs (polyDecodable_prod pairs (polyDecodable_list polyDecodable_nat))
  have fields := polyFields (x.comp polyFirstFrame) (xr.comp polyFirstFrame)
    (xr.comp polyAfterFrame) (w.comp polyFirstFrame) (wr.comp polyFirstFrame)
    (wr.comp polyAfterFrame)
  have decodes := combine Bool.and (input _ x) (cert _ w)
  refine polyFromRaw (combine Bool.and decodes fields) ?_
  rintro ⟨a, b⟩
  simp only [show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify, raw]

/-- **IDENTIFYING CODE belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem identifyingCode_mem_NP :
    identifyingCodeDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 110 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := IdentifyingCodeInstance) x with
  | none => simp [identifyingCodeDec, hx, verify]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    simp only [identifyingCodeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨w, h, hlen⟩ := check_complete hx hw hf
      refine ⟨bitEncode w, by simpa using hlen, ?_⟩
      simp [verify, hx, raw_eq hx (bitDecode_bitEncode w), h]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        apply check_sound (w := c)
        simpa [verify, hx, hw, raw_eq hx hw] using hv

end MetaMathlibExt.Complexity.NPComplete.IdentifyingCode
