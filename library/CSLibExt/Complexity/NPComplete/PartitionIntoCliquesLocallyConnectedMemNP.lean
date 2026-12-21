/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesLocallyConnectedDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# PARTITION INTO CLIQUES on locally connected graphs belongs to NP

Use the GRAPH COLORING verifier with `n` colours to validate the edge list. A second table
has a row for each vertex `v`: its index, its clique label and ranks for all vertices in the
neighbourhood of `v`. Check that equal labels on distinct vertices imply adjacency. Each
neighbourhood must contain a root such that every other neighbour has an adjacent neighbour
of smaller rank. Distances from the root supply such ranks.

Although `n` is binary, a yes-instance has no isolated vertex, so `n ≤ 2 |E|`. On arbitrary
inputs the verifier loops over supplied frames, never over a binary bound.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesLocallyConnected

open PartitionIntoCliques (PartitionIntoCliquesInstance Graph PartitionIntoCliquesFeasible)
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open GraphColoring.Verification (gcCheck)

private abbrev Bits := List Bool

private def pack (a b : Bits) : Bits := delimit a ++ b

private def frames (rs : List Bits) : Bits := (rs.map delimit).flatten

private def index (v : Bits) : ℕ := decodeNat (firstFrame v)

private def label (v : Bits) : Bits := firstFrame (afterFrame v)

-- Only comparisons of ranks matter; even a missing table entry gives a definite value.
private def rankBits (v u : Bits) : Bits := frameAt (firstFrame u) (afterFrame (afterFrame v))

-- Zip the rows with their successors, using `n` as the final sentinel. Strict increase
-- forces the `n` indices to be precisely `0, ..., n - 1` without computing that range.
private def numbered (n t : Bits) : Bool :=
  frameCountEq n t && all2 (fun _ a b => decide (index a < index b)) [] t
    (afterFrame t ++ delimit (pack n []))

private theorem chain_iff (a z : Bits) (rs : List Bits) :
    (((a :: rs).zip (rs ++ [z])).all fun p => decide (index p.1 < index p.2)) = true ↔
      List.IsChain (· < ·) ((a :: rs).map index ++ [index z]) := by
  induction rs generalizing a with
  | nil => simp [List.isChain_cons_cons]
  | cons b rs ih =>
    simp only [List.cons_append, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
      decide_eq_true_eq, List.map_cons, List.isChain_cons_cons]
    exact and_congr_right fun _ => ih b

private theorem numbered_iff {n t : Bits} (hn : 0 < decodeNat n) :
    numbered n t = true ↔ ∃ r : Fin (decodeNat n) → Bits,
      t = frames (List.ofFn r) ∧ ∀ v, index (r v) = v.val := by
  have aux (rs : List Bits) (hl : rs.length = decodeNat n) :
      numbered n (frames rs) = true ↔ rs.map index = List.range (decodeNat n) := by
    cases rs with
    | nil => simp at hl; omega
    | cons a rs =>
      let z := pack n []
      have ht : afterFrame (frames (a :: rs)) ++ delimit z = frames (rs ++ [z]) := by
        simp [frames]
      unfold numbered
      rw [ht]
      have hl' : (a :: rs).length = (rs ++ [z]).length := by simp
      simp only [all2, frameCountEq, frames, undelimitBlocks_flatten_delimit,
        Bool.and_eq_true, decide_eq_true_eq, hl, ← hl', true_and]
      rw [chain_iff, List.isChain_iff_pairwise]
      have hz : index z = decodeNat n := by simp only [index, z, pack, firstFrame_delimit]
      rw [hz]
      constructor
      · intro h
        obtain ⟨hs, -, hb⟩ := List.pairwise_append.mp h
        apply List.Perm.eq_of_pairwise' hs List.pairwise_lt_range
        apply List.Subperm.perm_of_length_le _ (by simp only [List.length_map, hl,
          List.length_range, le_refl])
        exact List.subperm_of_subset hs.nodup fun x hx => List.mem_range.mpr (hb x hx _ (by simp))
      · intro he
        rw [he, ← List.range_succ]
        exact List.pairwise_lt_range
  constructor
  · intro h
    have hc := (Bool.and_eq_true _ _).mp h |>.1
    unfold frameCountEq at hc
    cases hu : undelimitBlocks t with
    | none => simp [hu] at hc
    | some rs =>
      have hl : rs.length = decodeNat n := by simpa [hu] using hc
      have ht : t = frames rs := blocks_decode_sound hu
      rw [ht] at h ⊢
      have he := (aux rs hl).mp h
      refine ⟨fun i => rs[i.val]'(by omega), ?_, fun i => ?_⟩
      · congr 1
        apply List.ext_getElem (by simp [hl])
        intros; simp
      · have hi := congrArg (fun l => l[i.val]?) he
        simpa [List.getElem?_eq_getElem, show i.val < rs.length by omega, i.isLt] using hi
  · rintro ⟨r, rfl, hr⟩
    apply (aux _ List.length_ofFn).mpr
    apply List.ext_getElem (by simp)
    intro i hi hj
    rw [List.getElem_map, List.getElem_ofFn, hr, List.getElem_range]

private def every (t : Bits) (p : Bits → Bool) : Bool := allF (fun _ => p) [] t
private def seek (t : Bits) (p : Bits → Bool) : Bool := anyF (fun _ => p) [] t

private theorem every_rows {n : ℕ} (r : Fin n → Bits) (p : Bits → Bool) :
    every (frames (List.ofFn r)) p = true ↔ ∀ v, p (r v) = true := by
  simp only [every, allF, frames, undelimitBlocks_flatten_delimit]
  simp [List.all_eq_true, List.mem_ofFn]

private theorem seek_rows {n : ℕ} (r : Fin n → Bits) (p : Bits → Bool) :
    seek (frames (List.ofFn r)) p = true ↔ ∃ v, p (r v) = true := by
  simp only [seek, anyF, frames, undelimitBlocks_flatten_delimit]
  simp [List.any_eq_true, List.mem_ofFn]

private def edge (es v u : Bits) : Bool :=
  !decide (index v = index u) && seek es fun e =>
    (decide (index e = index v) && decide (decodeNat (afterFrame e) = index u)) ||
    (decide (index e = index u) && decide (decodeNat (afterFrame e) = index v))

private theorem edge_iff {i : PartitionIntoCliquesInstance} {es : Bits}
    (he : bitDecode es = some i.2.1) {r : Fin i.1 → Bits} (hr : ∀ v, index (r v) = v.val)
    (v u : Fin i.1) : edge es (r v) (r u) = true ↔ (Graph i).Adj v u := by
  unfold edge seek
  rw [hr, hr, anyF_decode (Q := fun e => decide (e = (v.val, u.val) ∨ e = (u.val, v.val))) he]
  · rw [show (Graph i).Adj v u ↔ v ≠ u ∧ ((v.val, u.val) ∈ i.2.1 ∨ (u.val, v.val) ∈ i.2.1)
        from SimpleGraph.fromRel_adj _ _ _]
    simp [List.any_eq_true, Fin.ext_iff, and_or_left, exists_or]
  · rintro b ⟨a, d⟩ hb
    obtain ⟨ha, hd⟩ := decode_pair_fields hb
    change some (index b) = some a at ha
    change some (decodeNat (afterFrame b)) = some d at hd
    simp [Option.some.inj ha, Option.some.inj hd]

private def localTest (es t v : Bits) : Bool :=
  seek t fun root => edge es v root && every t fun u =>
    !edge es v u || decide (index u = index root) || seek t fun p =>
      edge es v p && edge es u p && decide (decodeNat (rankBits v p) < decodeNat (rankBits v u))

private def tableTest (es k t : Bits) : Bool :=
  every t fun v => decide (decodeNat (label v) < decodeNat k) && localTest es t v &&
    every t fun u => decide (index v = index u) ||
      !decide (decodeNat (label v) = decodeNat (label u)) || edge es v u

private def Descent {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (d : Fin n → ℕ) : Prop :=
  ∃ root, G.Adj v root ∧ ∀ u, G.Adj v u → u ≠ root → ∃ p, G.Adj v p ∧ G.Adj u p ∧ d p < d u

private theorem table_iff {i : PartitionIntoCliquesInstance} {es k : Bits}
    (he : bitDecode es = some i.2.1) (hk : decodeNat k = i.2.2)
    {r : Fin i.1 → Bits} (hr : ∀ v, index (r v) = v.val) :
    tableTest es k (frames (List.ofFn r)) = true ↔ ∀ v,
      (decodeNat (label (r v)) < i.2.2 ∧
        Descent (Graph i) v (fun u => decodeNat (rankBits (r v) (r u)))) ∧
      ∀ u, v ≠ u → decodeNat (label (r v)) = decodeNat (label (r u)) → (Graph i).Adj v u := by
  simp only [tableTest, localTest, every_rows, seek_rows, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', ← Bool.not_eq_true, edge_iff he hr, decide_eq_true_eq, hr, hk,
    ← Fin.ext_iff, Descent, and_assoc, or_assoc]
  simp only [or_iff_not_imp_left, not_not, ne_eq]

private theorem connected_of_descent {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n}
    {d : Fin n → ℕ} (h : Descent G v d) : (G.induce (G.neighborSet v)).Connected := by
  obtain ⟨r, hr, hp⟩ := h
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨r, hr⟩, fun u => ?_⟩
  induction u using (measure fun w : G.neighborSet v => d w.val).wf.induction with
  | h u ih =>
    by_cases hu : u.val = r
    · exact (Subtype.ext hu : u = (⟨r, hr⟩ : G.neighborSet v)) ▸ SimpleGraph.Reachable.refl _
    obtain ⟨p, hvp, hup, hlt⟩ := hp u.val u.property hu
    exact (ih ⟨p, hvp⟩ hlt).trans (SimpleGraph.induce_adj.mpr hup.symm).reachable

private theorem ranks_of_connected {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n}
    (h : (G.induce (G.neighborSet v)).Connected) :
    ∃ d : Fin n → ℕ, (∀ u, d u < n) ∧ Descent G v d := by
  classical
  let H := G.induce (G.neighborSet v)
  obtain ⟨r⟩ := h.nonempty
  let d (u : Fin n) := if hu : u ∈ G.neighborSet v then H.dist r ⟨u, hu⟩ else 0
  refine ⟨d, fun u => ?_, r.val, r.property, fun u hu hne => ?_⟩
  · unfold d
    split
    · rename_i hu
      obtain ⟨p, hp, he⟩ := (h.preconnected r ⟨u, hu⟩).exists_path_of_dist
      rw [← he]
      exact hp.length_lt.trans_le ((Fintype.card_le_of_injective
        (fun x : G.neighborSet v => x.val) Subtype.val_injective).trans (by simp))
    · exact Nat.zero_lt_of_lt v.isLt
  · have ne : (⟨u, hu⟩ : G.neighborSet v) ≠ r := fun e => hne (congrArg Subtype.val e)
    obtain ⟨p, hp, he⟩ := SimpleGraph.exists_parent h ne
    refine ⟨p.val, p.property, hp, ?_⟩
    simp only [d, p.property, show u ∈ G.neighborSet v from hu, ↓reduceDIte]
    exact Nat.lt_of_succ_le he.le

-- Each row gives ranks for its own neighbourhood, indexed by the original vertex numbers.
-- The rank comparisons concern neighbours only, so the other slots can be filled with zero.
private def row {n : ℕ} (c : Fin n → ℕ) (d : Fin n → Fin n → ℕ) (v : Fin n) : Bits :=
  pack (encodeNat v.val) (pack (encodeNat (c v)) (frames (List.ofFn fun u => encodeNat (d v u))))

private theorem row_rank {n : ℕ} (c : Fin n → ℕ) (d : Fin n → Fin n → ℕ) (v u : Fin n) :
    decodeNat (rankBits (row c d v) (row c d u)) = d v u := by
  simp only [rankBits, row, pack, firstFrame_delimit, afterFrame_delimit, frameAt, frames,
    undelimitBlocks_flatten_delimit]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  simp

private theorem frames_bound {n : ℕ} (r : Fin n → Bits) (m : ℕ) (h : ∀ v, (r v).length ≤ m) :
    (frames (List.ofFn r)).length ≤ n * (2 * m + 1) := by
  rw [frames, List.length_flatten]
  apply le_trans (List.sum_le_length_nsmul _ (2 * m + 1) ?_)
  · simp
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hb
    rw [length_delimit]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (h v)) _

private theorem small_table {i : PartitionIntoCliquesInstance} {es n k : Bits}
    (he : bitDecode es = some i.2.1) (hn : decodeNat n = i.1) (hk : decodeNat k = i.2.2)
    (hw : WellFormed i) (hf : PartitionIntoCliquesFeasible i) :
    ∃ t, numbered n t = true ∧ tableTest es k t = true ∧
      t.length ≤ i.1 * (2 * (4 * i.1 + 2 + i.1 * (2 * i.1 + 1)) + 1) := by
  obtain ⟨j, hj, f, hf⟩ := hf
  let c (v : Fin i.1) := (f v).val
  have hc (v) : c v < i.2.2 := (f v).isLt.trans_le hj
  choose d hd using fun v => ranks_of_connected (hw.2 v)
  have hr (v) : index (row c d v) = v.val := by simp [index, row, pack]
  have hl (v) : decodeNat (label (row c d v)) = c v := by simp [label, row, pack]
  refine ⟨frames (List.ofFn (row c d)), ?_, ?_, ?_⟩
  · rw [numbered_iff (by rw [hn]; exact hw.1.2.1.trans_le hw.1.2.2), hn]
    exact ⟨_, rfl, hr⟩
  · apply (table_iff (i := i) he hk hr).mpr
    simp only [hl, row_rank]
    exact fun v => ⟨⟨hc v, (hd v).2⟩, fun u hne heq =>
      hf (f v) (show f v = f v from rfl) (show f u = f v from Fin.ext heq.symm) hne⟩
  · apply frames_bound
    intro v
    have enc (a : ℕ) (ha : a < i.1) : (encodeNat a).length ≤ i.1 := by
      rw [BinaryNatEncoding.length_encodeNat]
      exact Nat.size_le.mpr (ha.trans Nat.lt_two_pow_self)
    have hrow := frames_bound (fun u => encodeNat (d v u)) i.1 (fun u => enc _ ((hd v).1 u))
    have := enc _ v.isLt
    have := enc _ ((hc v).trans_le hw.1.2.2)
    simp only [row, pack, List.length_append, length_delimit]
    omega

/-! ## Running the checks on bitstrings -/

-- In a nested loop, pass the entire outer input as context for the body.
private theorem polyEvery {t : Bits → Bits} {p : Bits → Bits → Bool} (ht : IsPolyTime t)
    (hp : IsPolyTime fun s => p (firstFrame s) (afterFrame s)) :
    IsPolyTime fun s => every (t s) (p s) := by
  have hi : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  convert polyAllF (P := p) hp hi ht using 2 with s
  simp [every, allF]

private theorem polySeek {t : Bits → Bits} {p : Bits → Bits → Bool} (ht : IsPolyTime t)
    (hp : IsPolyTime fun s => p (firstFrame s) (afterFrame s)) :
    IsPolyTime fun s => seek (t s) (p s) := by
  have hi : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  convert polyAnyF (P := p) hp hi ht using 2 with s
  simp [seek, anyF]

private theorem polyEdge {es v u : Bits → Bits} (he : IsPolyTime es) (hv : IsPolyTime v)
    (hu : IsPolyTime u) : IsPolyTime fun s => edge (es s) (v s) (u s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  unfold edge
  refine combine Bool.and (polyNotB (polyNatEq (hv.comp f) (hu.comp f))) ?_
  apply polySeek he
  have x := f.comp (hv.comp f)
  have y := f.comp (hu.comp f)
  exact combine Bool.or
    (combine Bool.and (polyNatEq (a.comp f) x) (polyNatEq (a.comp a) y))
    (combine Bool.and (polyNatEq (a.comp f) y) (polyNatEq (a.comp a) x))

private theorem polyLocal {es t v : Bits → Bits} (he : IsPolyTime es) (ht : IsPolyTime t)
    (hv : IsPolyTime v) : IsPolyTime fun s => localTest (es s) (t s) (v s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  unfold localTest
  apply polySeek ht
  refine combine Bool.and (polyEdge (f.comp he) (f.comp hv) a) ?_
  apply polyEvery (f.comp ht)
  have e := f.comp (f.comp he)
  have w := f.comp (f.comp hv)
  refine combine Bool.or (combine Bool.or (polyNotB (polyEdge e w a))
    (polyNatEq (a.comp f) (f.comp (a.comp f)))) ?_
  apply polySeek (f.comp (f.comp ht))
  have ranks := f.comp ((w.comp a).comp a)
  exact combine Bool.and
    (combine Bool.and (polyEdge (f.comp e) (f.comp w) a) (polyEdge (f.comp e) (f.comp a) a))
    (polyNatLt (polyFrameAt (a.comp f) ranks) (polyFrameAt (f.comp (a.comp f)) ranks))

private theorem polyTable {es k t : Bits → Bits} (he : IsPolyTime es) (hk : IsPolyTime k)
    (ht : IsPolyTime t) : IsPolyTime fun s => tableTest (es s) (k s) (t s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have col := (a.comp a).comp f
  unfold tableTest
  apply polyEvery ht
  refine combine Bool.and (combine Bool.and (polyNatLt col (f.comp hk))
    (polyLocal (f.comp he) (f.comp ht) a)) ?_
  apply polyEvery (f.comp ht)
  exact combine Bool.or (combine Bool.or (polyNatEq (f.comp (a.comp f)) (a.comp f))
    (polyNotB (polyNatEq (f.comp col) col))) (polyEdge (f.comp (f.comp he)) (f.comp a) a)

private def graphInput (x : Bits) : Bits :=
  pack (firstFrame x) (pack (firstFrame (afterFrame x)) (firstFrame x))

private def checkTable (q : Bits × Bits) : Bool :=
  let n := firstFrame q.1
  let es := firstFrame (afterFrame q.1)
  let k := afterFrame (afterFrame q.1)
  (bitDecode (α := PartitionIntoCliquesInstance) q.1).isSome &&
    decide (0 < decodeNat k) && !decide (decodeNat n < decodeNat k) &&
    numbered n q.2 && tableTest es k q.2

-- The witness starts with a framed colouring certificate for `(n, E, n)`, followed by
-- the table. A distinct colour per vertex always works for a well-formed graph.
private def verify (q : Bits × Bits) : Bool :=
  gcCheck (graphInput q.1) (firstFrame q.2) && checkTable (q.1, afterFrame q.2)

private theorem polyCheckTable : IsPolyTime checkTable := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp hu
  have t := polyAfterFrame.comp hu
  have n := x.comp polyFirstFrame
  have k := (x.comp polyAfterFrame).comp polyAfterFrame
  have es := (x.comp polyAfterFrame).comp polyFirstFrame
  have nat := polyDecodable_nat
  have dec : PolyDecodable PartitionIntoCliquesInstance :=
    polyDecodable_prod nat
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod nat nat)) nat)
  have last := polyPack n (polyConst [])
  have shifted := StreamScan.polyAppend (t.comp polyAfterFrame) (polyPack last (polyConst []))
  have order := polyAll2 (P := fun _ a b => decide (index a < index b))
    (polyNatLt ((polyAfterFrame.comp polyFirstFrame).comp polyFirstFrame)
      ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame)) (polyConst []) t shifted
  have h := combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (dec _ x) (polyNatLt (polyConst []) k)) (polyNotB (polyNatLt n k)))
    (combine Bool.and (polyFrameCountEq n t) order)) (polyTable es k t)
  refine polyFromRaw h ?_
  rintro ⟨b, w⟩
  rw [show bitEncode (b, w) = delimit (bitEncode b) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, checkTable, numbered, pack, List.append_nil,
    show decodeNat [] = 0 from rfl]

private theorem polyVerify : IsPolyTime verify := by
  have hg : IsPolyTime graphInput := polyPack polyFirstFrame
    (polyPack (polyAfterFrame.comp polyFirstFrame) polyFirstFrame)
  have proj {p : Bits → Bits} (hp : IsPolyTime p) :
      IsPolyTime fun q : Bits × Bits => (q.1, p q.2) :=
    (isPolyTime_swap.comp hp.map_fst).comp isPolyTime_swap
  exact StreamScan.polyCombinePair
    (((proj polyFirstFrame).comp hg.map_fst).comp GraphColoring.Verification.isPolyTime_gcCheck)
    ((proj polyAfterFrame).comp polyCheckTable)

/-! ## Correctness and certificate size -/

private theorem fields {x : Bits} {i : PartitionIntoCliquesInstance} (hx : bitDecode x = some i) :
    decodeNat (firstFrame x) = i.1 ∧ bitDecode (firstFrame (afterFrame x)) = some i.2.1 ∧
    decodeNat (afterFrame (afterFrame x)) = i.2.2 ∧
    bitDecode (graphInput x) = some (i.1, i.2.1, i.1) := by
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hr
  refine ⟨Option.some.inj hn, he, Option.some.inj hk, ?_⟩
  simp only [graphInput, pack, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
    undelimit_delimit, Option.bind_some, hn, he, Option.map_some]

private theorem sound {x w : Bits} (hv : verify (x, w) = true) :
    partitionIntoCliquesLocallyConnectedDec x = true := by
  simp only [verify, checkTable, Bool.and_eq_true, Option.isSome_iff_exists, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, not_lt] at hv
  obtain ⟨hg, ⟨⟨⟨⟨⟨i, hx⟩, hpos⟩, hle⟩, hnum⟩, ht⟩⟩ := hv
  obtain ⟨hn, he, hk, hgraph⟩ := fields hx
  rw [hk] at hpos hle
  rw [hn] at hle
  have hnpos : 0 < decodeNat (firstFrame x) := hn.symm ▸ hpos.trans_le hle
  rw [numbered_iff hnpos, hn] at hnum
  obtain ⟨r, heq, hr⟩ := hnum
  rw [heq] at ht
  have h := (table_iff (i := i) he hk hr).mp ht
  unfold gcCheck at hg
  rw [hgraph] at hg
  cases hw : bitDecode (α := List (ℕ × ℕ)) (firstFrame w) with
  | none => simp [hw] at hg
  | some cs =>
    rw [hw] at hg
    unfold partitionIntoCliquesLocallyConnectedDec
    rw [hx]
    simp only [decide_eq_true_eq]
    let c : Fin i.1 → Fin i.2.2 := fun v => ⟨_, (h v).1.1⟩
    refine ⟨⟨⟨(GraphColoring.Verification.sound hg).1, hpos, hle⟩,
      fun v => connected_of_descent (h v).1.2⟩, i.2.2, le_rfl, c, ?_⟩
    intro j v hv u hu hne
    change c v = j at hv
    change c u = j at hu
    exact (h v).2 u hne (congrArg Fin.val (hv.trans hu.symm))

-- Connected neighbourhoods are nonempty, so every vertex occurs in the edge list.
private theorem vertex_bound {i : PartitionIntoCliquesInstance} (hw : WellFormed i) :
    i.1 ≤ 2 * i.2.1.length := by
  let ends := i.2.1.map Prod.fst ++ i.2.1.map Prod.snd
  have hs : Finset.range i.1 ⊆ ends.toFinset := by
    intro a ha
    let v : Fin i.1 := ⟨a, Finset.mem_range.mp ha⟩
    obtain ⟨u⟩ := (hw.2 v).nonempty
    have hu : (Graph i).Adj v u.val := u.property
    simp only [List.mem_toFinset, ends, List.mem_append, List.mem_map]
    rcases (SimpleGraph.fromRel_adj _ _ _).mp hu |>.2 with h | h
    · exact Or.inl ⟨_, h, rfl⟩
    · exact Or.inr ⟨_, h, rfl⟩
  simpa [ends, two_mul] using (Finset.card_le_card hs).trans (List.toFinset_card_le ends)

private theorem complete {x : Bits} (hx : partitionIntoCliquesLocallyConnectedDec x = true) :
    ∃ w : Bits, w.length ≤ 200 * (x.length + 1) ^ 3 ∧ verify (x, w) = true := by
  unfold partitionIntoCliquesLocallyConnectedDec at hx
  cases h : bitDecode (α := PartitionIntoCliquesInstance) x with
  | none => simp [h] at hx
  | some i =>
    rw [h] at hx
    simp only [decide_eq_true_eq] at hx
    obtain ⟨hw, hf⟩ := hx
    obtain ⟨hn, he, hk, hgraph⟩ := fields h
    obtain ⟨t, hnum, ht, hlen⟩ := small_table (i := i) he hn hk hw hf
    have hc : GraphColoring.GraphColoringFeasible (i.1, i.2.1, i.1) :=
      ⟨SimpleGraph.Coloring.mk id fun {_ _} hadj => hadj.ne⟩
    obtain ⟨cs, hok, hcs, hb⟩ := GraphColoring.Verification.complete (K := i.1) hw.1.1 hc
    refine ⟨pack (bitEncode cs) t, ?_, ?_⟩
    · have hsize := GraphColoring.Verification.witness_length_le cs _ hb
      rw [hcs] at hsize
      have hm : i.2.1.length ≤ x.length := decoded_middle_list_length_le h
      have hv := (vertex_bound hw).trans (Nat.mul_le_mul_left 2 hm)
      rw [pack, List.length_append, length_delimit]
      calc
        _ ≤ 2 * (x.length * (6 * (2 * x.length) + 3)) + 1 +
            2 * x.length * (2 * (4 * (2 * x.length) + 2 +
              2 * x.length * (2 * (2 * x.length) + 1)) + 1) := by
          apply Nat.add_le_add
          · apply Nat.add_le_add_right
            apply Nat.mul_le_mul_left
            apply hsize.trans
            gcongr
          · apply hlen.trans
            gcongr
        _ ≤ _ := by nlinarith [Nat.zero_le (x.length ^ 3)]
    · simp only [verify, pack, firstFrame_delimit, afterFrame_delimit, gcCheck, hgraph,
        bitDecode_bitEncode, hok, checkTable, h, Option.isSome_some, hnum, ht, hk, hn,
        hw.1.2.1, not_lt.mpr hw.1.2.2, decide_true, decide_false, Bool.not_false, Bool.and_self]

/-- **PARTITION INTO CLIQUES on locally connected graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem partitionIntoCliquesLocallyConnected_mem_NP :
    partitionIntoCliquesLocallyConnectedDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 200 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  exact ⟨complete, fun ⟨_, _, hv⟩ => sound hv⟩

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesLocallyConnected
