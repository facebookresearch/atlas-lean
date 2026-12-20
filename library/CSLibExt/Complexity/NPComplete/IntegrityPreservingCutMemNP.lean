/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IntegrityPreservingCutDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Chain

/-!
# INTEGRITY PRESERVING CUT belongs to NP

For each side of a feasible cut, list its vertices in increasing order with their distances
from a root on that side. The verifier need not check exact distances. It tries each record as
the root and requires every other vertex to have a neighbour on the same side of strictly smaller
depth. Disjointness and the total record count guarantee coverage without counting up to the
binary vertex count. Each list has at most one more entry than the number of edge endpoints,
since every non-root has a neighbour.

A GRAPH COLORING witness for the graph with as many colours as vertices certifies the simple
edge list. The required vertices are checked by membership in the respective lists, so repeated
requirements are harmless but out-of-range and conflicting ones are rejected.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IntegrityPreservingCut

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend polyDelimit polyPair)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Rows := List (ℕ × ℕ)

/-- Colour pairs for the edges, then the two lists of (vertex, depth) records. -/
private abbrev Certificate := Rows × Rows × Rows

private def keys (R : Rows) : List ℕ := R.map Prod.fst

/-- Check one side: ordered keys, inclusion of terminals and descent to some root. -/
private def side (n : ℕ) (E : Rows) (U : List ℕ) (R : Rows) : Bool :=
  decide ((keys R ++ [n]).Pairwise (· < ·)) && U.all (fun v => decide (v ∈ keys R)) &&
    R.any fun r => R.all fun a => decide (a.1 = r.1) || R.any fun b =>
      decide (b.2 < a.2) && (decide ((a.1, b.1) ∈ E) || decide ((b.1, a.1) ∈ E))

private def check (i : IntegrityPreservingCutInstance) (c : Certificate) : Bool :=
  GraphColoring.Verification.ok i.1 i.1 i.2.1 c.1 &&
    side i.1 i.2.1 i.2.2.1 c.2.1 && side i.1 i.2.1 i.2.2.2 c.2.2 &&
    c.2.1.all (fun a => !decide (a.1 ∈ keys c.2.2)) &&
    decide (c.2.1.length + c.2.2.length = i.1)

private theorem side_iff {n : ℕ} {E R : Rows} {U : List ℕ} :
    side n E U R = true ↔
      ((keys R).Pairwise (· < ·) ∧ (∀ v ∈ keys R, v < n)) ∧ U ⊆ keys R ∧
      ∃ r ∈ R, ∀ a ∈ R, a.1 = r.1 ∨ ∃ b ∈ R, b.2 < a.2 ∧
        ((a.1, b.1) ∈ E ∨ (b.1, a.1) ∈ E) := by
  simp only [side, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.any_eq_true, Bool.or_eq_true, List.pairwise_append, List.pairwise_singleton,
    true_and, List.mem_singleton, forall_eq, and_assoc, List.subset_def]

/-- Strict descent yields a path in the induced graph, not just in the original graph. -/
private theorem connected_of_side {n : ℕ} {E R : Rows} {U : List ℕ} {S : Finset (Fin n)}
    (h : side n E U R = true) (hs : ∀ v : Fin n, v ∈ S ↔ v.val ∈ keys R) :
    ((Cslib.Complexity.Karp.edgeGraph n E).induce (S : Set (Fin n))).Connected := by
  obtain ⟨⟨-, hb⟩, -, r, hr, step⟩ := side_iff.mp h
  let vertex (a : ℕ × ℕ) (ha : a ∈ R) : S :=
    let hm : a.1 ∈ keys R := List.mem_map_of_mem ha
    ⟨⟨a.1, hb _ hm⟩, (hs _).mpr hm⟩
  let G := (Cslib.Complexity.Karp.edgeGraph n E).induce (S : Set (Fin n))
  have reach (a : ℕ × ℕ) (ha : a ∈ R) : G.Reachable (vertex a ha) (vertex r hr) := by
    induction a using WellFounded.induction (measure (Prod.snd (α := ℕ) (β := ℕ))).wf with
    | h a ih =>
      rcases step a ha with he | ⟨b, hbr, hlt, he⟩
      · rw [show vertex a ha = vertex r hr from Subtype.ext (Fin.ext he)]
      have hop := ih b hlt hbr
      by_cases heq : vertex a ha = vertex b hbr
      · rwa [heq]
      have hadj : G.Adj (vertex a ha) (vertex b hbr) :=
        (SimpleGraph.fromRel_adj (fun x y : Fin n => (x.val, y.val) ∈ E) _ _).mpr
          ⟨fun e => heq (Subtype.ext e), he⟩
      exact hadj.reachable.trans hop
  have allReach (v : S) : G.Reachable v (vertex r hr) := by
    obtain ⟨a, ha, he⟩ := List.mem_map.mp ((hs _).mp v.2)
    exact (show vertex a ha = v from Subtype.ext (Fin.ext he)) ▸ reach a ha
  exact (SimpleGraph.connected_iff _).mpr
    ⟨fun u v => (allReach u).trans (allReach v).symm, ⟨vertex r hr⟩⟩

private theorem sound {i : IntegrityPreservingCutInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ IntegrityPreservingCutFeasible i := by
  obtain ⟨n, E, U, V⟩ := i
  obtain ⟨C, R, T⟩ := c
  simp only [check, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hg, hr⟩, ht⟩, hd⟩, hl⟩ := h
  obtain ⟨⟨pr, br⟩, hu, -⟩ := side_iff.mp hr
  obtain ⟨⟨pt, bt⟩, hv, -⟩ := side_iff.mp ht
  have dis : (keys R).Disjoint (keys T) := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact hd b hb
  have nd : (keys R ++ keys T).Nodup := List.nodup_append.mpr
    ⟨pr.imp ne_of_lt, pt.imp ne_of_lt, fun _ ha _ hb e => dis (e ▸ ha) hb⟩
  have cover : (keys R ++ keys T).Perm (List.range n) := by
    refine (List.subperm_of_subset nd ?_).perm_of_length_le (by simp [keys, hl])
    intro a ha
    exact List.mem_range.mpr ((List.mem_append.mp ha).elim (br a) (bt a))
  let S := Finset.univ.filter fun v : Fin n => v.val ∈ keys R
  have hs (v : Fin n) : v ∈ S ↔ v.val ∈ keys R := by simp [S]
  have hsc (v : Fin n) : v ∈ Sᶜ ↔ v.val ∈ keys T := by
    rw [Finset.mem_compl, hs]
    exact ⟨fun hn => (List.mem_append.mp (cover.mem_iff.mpr (List.mem_range.mpr v.2))).resolve_left
      hn, fun hvt hvr => dis hvr hvt⟩
  have hw := (GraphColoring.Verification.sound hg).1
  exact ⟨⟨hw.1, hw.2, fun u h => br u (hu h), fun v h => bt v (hv h),
    fun _ h k => dis (hu h) (hv k)⟩, S, fun v h => (hs v).mpr (hu h),
    fun v h => Finset.mem_compl.mp ((hsc v).mpr (hv h)), connected_of_side hr hs,
    connected_of_side ht hsc⟩

/-! ### Building short certificates -/

/-- Only the root can be absent from the edge list. In particular the length bound uses
`E.length`, even though `n` is written in binary. -/
private theorem rows_bound {n : ℕ} {E R : Rows} {U : List ℕ} (h : side n E U R = true) :
    R.length ≤ 2 * E.length + 1 := by
  obtain ⟨⟨hp, -⟩, -, r, -, hs⟩ := side_iff.mp h
  have sub : keys R ⊆ r.1 :: (keys E ++ E.map Prod.snd) := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    rcases hs a ha with he | ⟨b, -, -, he | he⟩
    · exact List.mem_cons.mpr (.inl he)
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, he, rfl⟩))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem he))
  simpa [keys, two_mul] using (List.subperm_of_subset (hp.imp ne_of_lt) sub).length_le

/-- List a side in vertex order, using distances in the induced graph as depths. -/
private theorem make_side {n : ℕ} {E : Rows} {U : List ℕ} {S : Finset (Fin n)}
    (hc : ((Cslib.Complexity.Karp.edgeGraph n E).induce (S : Set (Fin n))).Connected)
    (hu : ∀ u ∈ U, u < n) (hs : ∀ v : Fin n, v.val ∈ U → v ∈ S) :
    ∃ R : Rows, side n E U R = true ∧ R.length = S.card ∧
      (∀ v ∈ keys R, ∃ w : S, w.val.val = v) ∧
      ∀ a ∈ R, a.1 < n ∧ a.2 < R.length := by
  classical
  let G := (Cslib.Complexity.Karp.edgeGraph n E).induce (S : Set (Fin n))
  obtain ⟨r⟩ := hc.nonempty
  let row (v : S) := (v.val.val, G.dist r v)
  let R := S.attach.sort.map row
  have mem (v : S) : row v ∈ R := List.mem_map_of_mem (by simp)
  have len : R.length = S.card := by simp [R]
  refine ⟨R, side_iff.mpr ⟨⟨?_, ?_⟩, ?_, row r, mem r, ?_⟩, len, ?_, ?_⟩
  · rw [keys, List.pairwise_map, List.pairwise_map]
    exact S.attach.sortedLT_sort.pairwise
  · intro v hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp ha
    exact w.val.isLt
  · intro u h
    exact List.mem_map_of_mem (mem ⟨⟨u, hu _ h⟩, hs _ h⟩)
  · intro a ha
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
    by_cases he : v = r
    · exact .inl (by rw [he])
    obtain ⟨p, hp, hd⟩ := SimpleGraph.exists_parent hc he
    change (Cslib.Complexity.Karp.edgeGraph n E).Adj v.val p.val at hp
    rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hp
    exact .inr ⟨row p, mem p, Nat.succ_le_iff.mp hd.le, hp.2⟩
  · intro v hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp ha
    exact ⟨w, rfl⟩
  · intro a ha
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
    rw [len]
    refine ⟨v.val.isLt, ?_⟩
    obtain ⟨p, hp, hd⟩ := hc.exists_path_of_dist r v
    have hl : p.length < Fintype.card S := hp.length_lt
    rw [hd, Fintype.card_coe] at hl
    exact hl

private theorem complete {x : List Bool} {n : ℕ} {E : Rows} {U V : List ℕ}
    (hx : bitDecode x = some (n, E, U, V)) (hw : WellFormed (n, E, U, V))
    (hf : IntegrityPreservingCutFeasible (n, E, U, V)) :
    ∃ c : Certificate, check (n, E, U, V) c = true ∧
      (bitEncode c).length ≤ 400 * (x.length + 1) ^ 2 := by
  classical
  obtain ⟨S, hu, hv, hc, hd⟩ := hf
  obtain ⟨hnd, he, hb, hb', -⟩ := hw
  obtain ⟨R, hr, lr, mr, br⟩ := make_side (n := n) (E := E) hc hb hu
  obtain ⟨T, ht, lt, mt, bt⟩ := make_side (n := n) (E := E) hd hb'
    (fun v h => Finset.mem_compl.mpr (hv v h))
  have hsum : R.length + T.length = n := by
    rw [lr, lt, Finset.card_add_card_compl, Fintype.card_fin]
  have hcol : GraphColoring.GraphColoringFeasible (n, E, n) := by
    simpa [GraphColoring.GraphColoringFeasible, GraphColoring.Graph] using
      (Cslib.Complexity.Karp.edgeGraph n E).colorable_of_fintype
  obtain ⟨C, hg, lc, bc⟩ := GraphColoring.Verification.complete ⟨hnd, he⟩ hcol
  refine ⟨(C, R, T), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq]
    refine ⟨⟨⟨⟨hg, hr⟩, ht⟩, ?_⟩, hsum⟩
    intro a ha h
    obtain ⟨u, hu'⟩ := mr _ (List.mem_map_of_mem ha)
    obtain ⟨v, hv'⟩ := mt _ h
    have eq : u.val = v.val := Fin.ext (hu'.trans hv'.symm)
    exact Finset.mem_compl.mp v.2 (eq ▸ u.2)
  · have le : E.length ≤ x.length :=
      Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
    have hr' := rows_bound hr
    have ht' := rows_bound ht
    have hn : n ≤ 4 * (x.length + 1) := by omega
    have bound (A : Rows) (ha : A.length ≤ 2 * (x.length + 1))
        (hb : ∀ a ∈ A, a.1 < 4 * (x.length + 1) ∧ a.2 < 4 * (x.length + 1)) :
        (bitEncode A).length ≤ 54 * (x.length + 1) ^ 2 := by
      apply (GraphColoring.Verification.witness_length_le A _ hb).trans
      nlinarith
    have eC := bound C (by omega) fun a h => by have := bc a h; omega
    have eR := bound R (by omega) fun a h => by have := br a h; omega
    have eT := bound T (by omega) fun a h => by have := bt a h; omega
    change (delimit (bitEncode C) ++ (delimit (bitEncode R) ++ bitEncode T)).length ≤ _
    simp only [List.length_append, length_delimit]
    nlinarith

/-! ### Verifying raw bit strings -/

private abbrev Bits := List Bool

/-- Search a table of records for a vertex. -/
private def hasVertex (R v : Bits) : Bool :=
  anyF (fun u a => decide (decodeNat (firstFrame a) = decodeNat u)) v R

/-- Search the edge list for the ordered pair of vertices of records `a` and `b`. -/
private def arc (E a b : Bits) : Bool :=
  anyF (fun c e => decide (decodeNat (firstFrame (firstFrame c)) = decodeNat (firstFrame e)) &&
    decide (decodeNat (firstFrame (afterFrame c)) = decodeNat (afterFrame e))) (delimit a ++ b) E

/-- With context `(E, a)`, check a prospective parent `b` of `a`. -/
private def parent (c b : Bits) : Bool :=
  decide (decodeNat (afterFrame b) < decodeNat (afterFrame (afterFrame c))) &&
    (arc (firstFrame c) (afterFrame c) b || arc (firstFrame c) b (afterFrame c))

/-- With context `(r, E, R)`, check one record of the rooted side. -/
private def descent (c a : Bits) : Bool :=
  decide (decodeNat (firstFrame a) = decodeNat (firstFrame (firstFrame c))) ||
    anyF parent (delimit (firstFrame (afterFrame c)) ++ a) (afterFrame (afterFrame c))

/-- Compare each key with its successor, using the sentinel `(n, 0)` after the final row.
The last two scans check terminal inclusion and search for a root. -/
private def sideRaw (N E U R : Bits) : Bool :=
  all2 (fun _ a b => decide (decodeNat (firstFrame a) < decodeNat (firstFrame b))) [] R
      (afterFrame R ++ delimit (delimit N)) &&
    allF hasVertex R U &&
    anyF (fun c r => allF descent (delimit r ++ c) (afterFrame c)) (delimit E ++ R) R

private def fields (N E U V C R T : Bits) : Bool :=
  GraphColoring.Verification.gcCheck (delimit N ++ (delimit E ++ N)) C &&
    sideRaw N E U R && sideRaw N E V T &&
    allF (fun t a => !hasVertex t (firstFrame a)) T R && frameCountEq N (R ++ T)

private def raw (x w : Bits) : Bool :=
  let terminals := afterFrame (afterFrame x)
  fields (firstFrame x) (firstFrame (afterFrame x)) (firstFrame terminals) (afterFrame terminals)
    (firstFrame w) (firstFrame (afterFrame w)) (afterFrame (afterFrame w))

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := IntegrityPreservingCutInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && raw q.1 q.2

/-! ### Relating the checks, including on noncanonical encodings -/

private theorem append_decode {p q : Bits} {P Q : Rows}
    (hp : bitDecode p = some P) (hq : bitDecode q = some Q) :
    bitDecode (p ++ q) = some (P ++ Q) := by
  obtain ⟨ps, ep, mp⟩ := Option.bind_eq_some_iff.mp hp
  obtain ⟨qs, eq, mq⟩ := Option.bind_eq_some_iff.mp hq
  change (undelimitBlocks _).bind (List.mapM bitDecode) = _
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound ep,
    Cslib.Complexity.PolynomialEncoding.blocks_decode_sound eq, ← List.flatten_append,
    ← List.map_append, undelimitBlocks_flatten_delimit, Option.bind_some]
  exact List.mapM_eq_some_iff_forall₂.mpr (List.rel_append
    (List.mapM_eq_some_iff_forall₂.mp mp) (List.mapM_eq_some_iff_forall₂.mp mq))

private theorem tail_decode {p : Bits} {P : Rows} (hp : bitDecode p = some P) :
    bitDecode (afterFrame p) = some P.tail := by
  obtain ⟨ps, ep, mp⟩ := Option.bind_eq_some_iff.mp hp
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound ep]
  cases List.mapM_eq_some_iff_forall₂.mp mp with
  | nil => rfl
  | cons _ ht =>
    change (undelimitBlocks _).bind (List.mapM bitDecode) = _
    simp only [List.map_cons, List.flatten_cons, afterFrame_delimit,
      undelimitBlocks_flatten_delimit, Option.bind_some, List.tail_cons]
    exact List.mapM_eq_some_iff_forall₂.mpr ht

private theorem hasVertex_eq {R v : Bits} {rs : Rows} {u : ℕ}
    (hr : bitDecode R = some rs) (hv : bitDecode v = some u) :
    hasVertex R v = decide (u ∈ keys rs) := by
  unfold hasVertex
  rw [anyF_decode hr (Q := fun a => decide (a.1 = u)) fun b a hb => by
    rw [Option.some.inj (decode_pair_fields hb).1, Option.some.inj hv]]
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  simp [keys, List.mem_map]

private theorem arc_eq {E a b : Bits} {es : Rows} {x y : ℕ × ℕ}
    (he : bitDecode E = some es) (ha : bitDecode a = some x) (hb : bitDecode b = some y) :
    arc E a b = decide ((x.1, y.1) ∈ es) := by
  unfold arc
  rw [anyF_decode he (Q := fun e => decide ((x.1, y.1) = e)) fun z e hz => by
    obtain ⟨hu, hv⟩ := decode_pair_fields hz
    simp only [firstFrame_delimit, afterFrame_delimit, Option.some.inj (decode_pair_fields ha).1,
      Option.some.inj (decode_pair_fields hb).1, Option.some.inj hu, Option.some.inj hv,
      Prod.ext_iff, Bool.decide_and]]
  rw [Bool.eq_iff_iff]
  simp

private theorem sideRaw_eq {N E U R : Bits} {n : ℕ} {es rs : Rows} {us : List ℕ}
    (hn : bitDecode N = some n) (he : bitDecode E = some es)
    (hu : bitDecode U = some us) (hr : bitDecode R = some rs) :
    sideRaw N E U R = side n es us rs := by
  have sent : bitDecode (α := Rows) (delimit (delimit N)) = some [(n, 0)] := by
    have pair : bitDecode (α := ℕ × ℕ) (delimit N) = some (n, 0) := by
      rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
        ← List.append_nil (delimit N), undelimit_delimit, Option.bind_some, hn]
      rfl
    change (undelimitBlocks _).bind (List.mapM bitDecode) = _
    rw [← List.append_nil (delimit (delimit N)), Cslib.Complexity.PolynomialEncoding.blocks_delimit]
    change List.mapM bitDecode [delimit N] = some [(n, 0)]
    simp [pair]
  rw [sideRaw, side, all2_decode hr (append_decode (tail_decode hr) sent)
    (Q := fun a b => decide (a.1 < b.1)) fun p q a b hp hq => by
      rw [Option.some.inj (decode_pair_fields hp).1, Option.some.inj (decode_pair_fields hq).1],
    allF_decode hu fun _ _ h => hasVertex_eq hr h]
  have root : (anyF (fun c r => allF descent (delimit r ++ c) (afterFrame c))
      (delimit E ++ R) R) = (rs.any fun r => rs.all fun a => decide (a.1 = r.1) ||
        rs.any fun b => decide (b.2 < a.2) && (decide ((a.1, b.1) ∈ es) ||
          decide ((b.1, a.1) ∈ es))) := by
    refine anyF_decode hr fun r z hz => ?_
    rw [afterFrame_delimit]
    refine allF_decode hr fun a x hx => ?_
    simp only [descent, firstFrame_delimit, afterFrame_delimit,
      Option.some.inj (decode_pair_fields hx).1, Option.some.inj (decode_pair_fields hz).1]
    congr 1
    refine anyF_decode hr fun b y hy => ?_
    simp only [parent, afterFrame_delimit, firstFrame_delimit,
      Option.some.inj (decode_pair_fields hy).2, Option.some.inj (decode_pair_fields hx).2,
      arc_eq he hx hy, arc_eq he hy hx]
  rw [root]
  cases rs with
  | nil => simp
  | cons a t =>
    congr 2
    have eq : keys (a :: t) ++ [n] = ((a :: t) ++ [(n, 0)]).map Prod.fst := by simp [keys]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, eq, ← List.isChain_iff_pairwise,
      List.isChain_map, List.isChain_iff_forall₂, List.dropLast_concat, List.forall₂_iff_zip]
    simp

private theorem raw_eq {x w : Bits} {i : IntegrityPreservingCutInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : raw x w = check i c := by
  obtain ⟨hn, hrest⟩ := decode_pair_fields hx
  obtain ⟨he, huv⟩ := decode_pair_fields hrest
  obtain ⟨hu, hv⟩ := decode_pair_fields huv
  obtain ⟨hc, hrt⟩ := decode_pair_fields hw
  obtain ⟨hr, ht⟩ := decode_pair_fields hrt
  simp only [raw, fields, check, GraphColoring.Verification.gcCheck,
    Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
    Option.bind_some, hn, he, hc, Option.map_some, sideRaw_eq hn he hu hr, sideRaw_eq hn he hv ht,
    frameCountEq_decode (append_decode hr ht), List.length_append, Option.some.inj hn]
  rw [allF_decode hr fun a y ha => congrArg Bool.not (hasVertex_eq ht (decode_pair_fields ha).1)]

/-! ### Polynomial time on the actual encoding -/

private theorem polyVertex {R v : Bits → Bits} (hr : IsPolyTime R) (hv : IsPolyTime v) :
    IsPolyTime fun s => hasVertex (R s) (v s) := by
  unfold hasVertex
  refine polyAnyF ?_ hv hr
  exact polyNatEq (polyAfterFrame.comp polyFirstFrame) polyFirstFrame

private theorem polyArc {E a b : Bits → Bits} (he : IsPolyTime E) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => arc (E s) (a s) (b s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  unfold arc
  refine polyAnyF ?_ (polyPack ha hb) he
  exact combine Bool.and (polyNatEq ((f.comp f).comp f) (g.comp f))
    (polyNatEq ((f.comp g).comp f) (g.comp g))

private theorem polySide {N E U R : Bits → Bits} (hn : IsPolyTime N) (he : IsPolyTime E)
    (hu : IsPolyTime U) (hr : IsPolyTime R) :
    IsPolyTime fun s => sideRaw (N s) (E s) (U s) (R s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have hp : IsPolyTime fun s => parent (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt (g.comp g) ((f.comp g).comp g)) (combine Bool.or
      (polyArc (f.comp f) (f.comp g) g) (polyArc (f.comp f) g (f.comp g)))
  have hd : IsPolyTime fun s => descent (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq (g.comp f) ((f.comp f).comp f))
      (polyAnyF hp (polyPack ((f.comp g).comp f) g) ((f.comp g).comp g))
  unfold sideRaw
  refine combine Bool.and (combine Bool.and ?_
    (polyAllF (P := hasVertex) (polyVertex f g) hr hu)) ?_
  · refine polyAll2 ?_ (polyConst []) hr
      (polyAppend (hr.comp g) ((hn.comp polyDelimit).comp polyDelimit))
    exact polyNatLt ((g.comp f).comp f) ((g.comp g).comp f)
  · refine polyAnyF ?_ (polyPack he hr) hr
    exact polyAllF hd (polyPack g f) (f.comp g)

private theorem polyFields {N E U V C R T : Bits → Bits}
    (hn : IsPolyTime N) (he : IsPolyTime E) (hu : IsPolyTime U) (hv : IsPolyTime V)
    (hc : IsPolyTime C) (hr : IsPolyTime R) (ht : IsPolyTime T) :
    IsPolyTime fun s => fields (N s) (E s) (U s) (V s) (C s) (R s) (T s) := by
  have hgc := (polyPair (polyPack hn (polyPack he hn)) hc).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  unfold fields
  refine combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and hgc (polySide hn he hu hr)) (polySide hn he hv ht)) ?_)
    (polyFrameCountEq hn (polyAppend hr ht))
  refine polyAllF ?_ ht hr
  exact polyNotB (polyVertex polyFirstFrame (polyAfterFrame.comp polyFirstFrame))

private theorem polyVerify : IsPolyTime verify := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have unpack : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have x := f.comp unpack
  have w := g.comp unpack
  have rows : PolyDecodable Rows :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have terms := polyDecodable_list polyDecodable_nat
  have i := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod rows (polyDecodable_prod terms terms))
  have c := polyDecodable_prod rows (polyDecodable_prod rows rows)
  have uv := (x.comp g).comp g
  have h := polyFields (x.comp f) ((x.comp g).comp f) (uv.comp f) (uv.comp g)
    (w.comp f) ((w.comp g).comp f) ((w.comp g).comp g)
  refine polyFromRaw (combine Bool.and (combine Bool.and (i _ x) (c _ w)) h) ?_
  rintro ⟨p, q⟩
  rw [show bitEncode (p, q) = delimit (bitEncode p) ++ bitEncode q from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify, raw]

/-- **INTEGRITY PRESERVING CUT belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem integrityPreservingCut_mem_NP :
    integrityPreservingCutDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 400 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := IntegrityPreservingCutInstance) x with
  | none => simp [integrityPreservingCutDec, verify, hx]
  | some i =>
    simp only [integrityPreservingCutDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hl⟩ := complete hx hw hf
      exact ⟨bitEncode c, by simpa using hl, by
        simp [verify, hx, raw_eq hx (bitDecode_bitEncode c), hc]⟩
    · rintro ⟨w, -, h⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at h
      | some c => exact sound (c := c) (by simpa [verify, hx, hw, raw_eq hx hw] using h)

end MetaMathlibExt.Complexity.NPComplete.IntegrityPreservingCut
