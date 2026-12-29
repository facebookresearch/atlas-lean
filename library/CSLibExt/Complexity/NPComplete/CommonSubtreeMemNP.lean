/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CommonSubtreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import MathlibExt.Computability.TuringMachine.Composition
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# COMMON SUBTREE belongs to NP

The certificate gives a tree and a table of vertex images for each input tree. To check
that a graph is a tree, check its edge count and use MAXIMUM LEAF SPANNING TREE with leaf
threshold zero. Each use of that verifier has its own witness and enforces its own length
bound, even on noncanonical inputs. The edge count then bounds the number of vertices by
one plus the input length, despite the binary encoding of the vertex count.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CommonSubtree

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod length_bitEncode_list_le size_le_self)
open DecodedInputTests

private abbrev Pairs := List (ℕ × ℕ)
private abbrev TreeData := ℕ × Pairs
private abbrev Test := Bits × Bits → Bool

private def Simple (t : TreeData) : Prop :=
  t.2.Nodup ∧ ∀ e ∈ t.2, e.1 < t.1 ∧ e.2 < t.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ t.2

private def Valid (t : TreeData) : Prop := Simple t ∧ (Graph t).IsTree

private theorem adj_iff (t : TreeData) (u v : Fin t.1) :
    (Graph t).Adj u v ↔ u ≠ v ∧ ((u.val, v.val) ∈ t.2 ∨ (v.val, u.val) ∈ t.2) := by
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]

private theorem edge_count {t : TreeData} (hs : Simple t) :
    t.2.length = Nat.card (Graph t).edgeSet := by
  classical
  have h e (he : e ∈ t.2.toFinset) := hs.2 e (List.mem_toFinset.mp he)
  rw [← List.toFinset_card_of_nodup hs.1, Nat.card_eq_fintype_card,
    ← SimpleGraph.edgeFinset_card]
  refine Finset.card_bij (fun e he => s(⟨e.1, (h e he).1⟩, ⟨e.2, (h e he).2.1⟩)) ?_ ?_ ?_
  · intro e he
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, adj_iff]
    exact ⟨fun eq => (h e he).2.2.1 (congrArg Fin.val eq), Or.inl (List.mem_toFinset.mp he)⟩
  · rintro ⟨a, b⟩ he ⟨c, d⟩ hf eq
    simp only [Sym2.eq_iff, Fin.mk.injEq] at eq
    rcases eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact ((h _ he).2.2.2 (List.mem_toFinset.mp hf)).elim
  · intro e
    induction e using Sym2.inductionOn with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, adj_iff]
      rintro ⟨-, huv | hvu⟩
      · exact ⟨_, List.mem_toFinset.mpr huv, rfl⟩
      · exact ⟨_, List.mem_toFinset.mpr hvu, Sym2.eq_swap⟩

private theorem tree_iff {t : TreeData} (hs : Simple t) :
    (Graph t).IsTree ↔ (Graph t).Connected ∧ t.2.length + 1 = t.1 := by
  rw [SimpleGraph.isTree_iff_connected_and_card, edge_count hs, Nat.card_fin]

private theorem present {m : ℕ} (G : SimpleGraph (Fin m)) (hg : G.IsTree) :
    ∃ es : Pairs, Valid (m, es) ∧ Graph (m, es) = G := by
  classical
  let arcs := Finset.univ.filter fun p : Fin m × Fin m => p.1 < p.2 ∧ G.Adj p.1 p.2
  let es := arcs.toList.map fun p => (p.1.val, p.2.val)
  have mem (a b : ℕ) : (a, b) ∈ es ↔
      ∃ u v : Fin m, (u < v ∧ G.Adj u v) ∧ u.val = a ∧ v.val = b := by
    simp [es, arcs, Prod.exists]
  have eq : Graph (m, es) = G := by
    ext u v
    rw [adj_iff]
    change u ≠ v ∧ ((u.val, v.val) ∈ es ∨ (v.val, u.val) ∈ es) ↔ G.Adj u v
    simp only [mem, Fin.val_inj]
    constructor
    · rintro ⟨-, ⟨_, _, ⟨-, ha⟩, rfl, rfl⟩ | ⟨_, _, ⟨-, ha⟩, rfl, rfl⟩⟩
      · exact ha
      · exact ha.symm
    · intro ha
      exact ⟨ha.ne, (lt_or_gt_of_ne ha.ne).imp (fun h => ⟨u, v, ⟨h, ha⟩, rfl, rfl⟩)
        (fun h => ⟨v, u, ⟨h, ha.symm⟩, rfl, rfl⟩)⟩
  refine ⟨es, ⟨⟨List.Nodup.map ?_ (Finset.nodup_toList _), ?_⟩, eq.symm ▸ hg⟩, eq⟩
  · rintro ⟨a, b⟩ ⟨c, d⟩ h
    simpa only [Prod.mk.injEq, Fin.val_inj] using h
  · rintro ⟨a, b⟩ he
    obtain ⟨u, v, ⟨huv, -⟩, rfl, rfl⟩ := (mem a b).mp he
    refine ⟨u.isLt, v.isLt, ne_of_lt huv, fun hr => ?_⟩
    obtain ⟨i, j, ⟨hij, -⟩, hi, hj⟩ := (mem _ _).mp hr
    exact not_lt_of_ge huv.le (Fin.ext hi ▸ Fin.ext hj ▸ hij)

/-! ## Testing a tree using a spanning tree witness -/

private def liftTree (b : Bits) : Bits := delimit (firstFrame b) ++ delimit (afterFrame b)

private def treeTest (p : Polynomial ℕ) (V : Test) (b w : Bits) : Bool :=
  frameCountEq (firstFrame b) (delimit [] ++ afterFrame b) &&
    decide (w.length ≤ (List.replicate (p.eval (liftTree b).length) false).length) &&
    V (liftTree b, w)

private def Spec (p : Polynomial ℕ) (V : Test) : Prop :=
  ∀ x, MaximumLeafSpanningTree.maximumLeafSpanningTreeDec x = true ↔
    ∃ w : Bits, w.length ≤ p.eval x.length ∧ V (x, w) = true

private theorem tree_spec {p : Polynomial ℕ} {V : Test} (hv : Spec p V)
    {b : Bits} {t : TreeData} (hb : bitDecode b = some t) :
    Valid t ↔ ∃ w, treeTest p V b w = true := by
  classical
  obtain ⟨n, es⟩ := t
  obtain ⟨hn, he⟩ := decode_pair_fields hb
  have hd : bitDecode (liftTree b) = some ((n, es, 0) : ℕ × Pairs × ℕ) := by
    rw [liftTree, ← List.append_nil (delimit (afterFrame b))]
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, hn, he, Option.bind_some]
    rfl
  have hc : frameCountEq (firstFrame b) (delimit [] ++ afterFrame b) =
      decide (es.length + 1 = n) := by
    obtain ⟨bs, hs, hm⟩ := Option.bind_eq_some_iff.mp he
    have hbs := blocks_decode_sound hs
    have hlen := length_eq_of_mapM_eq_some _ hm
    rw [hbs, hlen]
    change frameCountEq _ ((([] : Bits) :: bs).map delimit).flatten = _
    simp only [frameCountEq, undelimitBlocks_flatten_delimit, List.length_cons, Option.some.inj hn]
  have hm := hv (liftTree b)
  simp only [MaximumLeafSpanningTree.maximumLeafSpanningTreeDec, hd, decide_eq_true_eq] at hm
  simp only [treeTest, hc, List.length_replicate, Bool.and_eq_true, decide_eq_true_eq,
    and_assoc, exists_and_left, ← hm]
  constructor
  · rintro ⟨hs, ht⟩
    obtain ⟨hconn, hlen⟩ := (tree_iff hs).mp ht
    change es.length + 1 = n at hlen
    exact ⟨hlen, ⟨by change 0 < n; omega, hs⟩, es, List.Sublist.refl _, hs.1,
      by change es.length = n - 1; omega, hconn, ∅, Nat.zero_le _, by simp⟩
  · rintro ⟨hlen, ⟨-, hs⟩, T, hsub, -, heq, hconn, -⟩
    change T.length = n - 1 at heq
    have : T = es := hsub.eq_of_length (by change T.length = es.length; omega)
    subst T
    exact ⟨hs, (tree_iff (t := (n, es)) hs).mpr ⟨hconn, hlen⟩⟩

private theorem poly_tree {p : Polynomial ℕ} {V : Test} (hv : IsPolyTime V)
    {b w : Bits → Bits} (hb : IsPolyTime b) (hw : IsPolyTime w) :
    IsPolyTime fun s => treeTest p V (b s) (w s) := by
  have hl : IsPolyTime fun s => liftTree (b s) :=
    polyPack (hb.comp polyFirstFrame) ((hb.comp polyAfterFrame).comp polyDelimit)
  exact combine Bool.and (combine Bool.and
    (polyFrameCountEq (hb.comp polyFirstFrame) (polyPack (polyConst []) (hb.comp polyAfterFrame)))
    ((polyPair (hl.comp (polySize p)) hw).comp polyLengthLe)) ((polyPair hl hw).comp hv)

/-! ## Embeddings as tables of pairs -/

private def linked (es : Pairs) (a b : ℕ) : Bool :=
  !(decide (a = b)) && es.any fun e =>
    (decide (e.1 = a) && decide (e.2 = b)) || (decide (e.1 = b) && decide (e.2 = a))

private theorem linked_eq (es : Pairs) (a b : ℕ) : linked es a b = true ↔ joins es a b := by
  simp only [linked, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq, joins]
  simp [Prod.exists, and_or_left, exists_or]

private theorem linked_iff (t : TreeData) (u v : Fin t.1) :
    linked t.2 u v = true ↔ (Graph t).Adj u v := by
  exact (linked_eq _ _ _).trans (joins_iff u v)

private def hasKey (r : Pairs) (a : ℕ) : Bool := r.any fun e => decide (e.1 = a)

private def table (s t : TreeData) (r : Pairs) : Bool :=
  hasKey r 0 && (s.2.all fun e => hasKey r e.1 && hasKey r e.2) &&
    r.all fun a => decide (a.2 < t.1) && r.all fun b =>
      (!decide (a.2 = b.2) || decide (a.1 = b.1)) &&
        (linked s.2 a.1 b.1 == linked t.2 a.2 b.2)

private theorem table_sound {s t : TreeData} (hs : Valid s) {r : Pairs}
    (hr : table s t r = true) : Nonempty (Graph s ↪g Graph t) := by
  simp only [table, hasKey, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    beq_iff_eq] at hr
  obtain ⟨⟨hz, he⟩, hp⟩ := hr
  have cover (v : Fin s.1) : ∃ a ∈ r, a.1 = v.val := by
    by_cases hv : v.val = 0
    · rwa [hv]
    have hn : 0 < s.1 := Nat.zero_lt_of_lt v.isLt
    have : Nontrivial (Fin s.1) := ⟨v, ⟨0, hn⟩, fun h => hv (congrArg Fin.val h)⟩
    obtain ⟨u, hu⟩ := hs.2.connected.preconnected.exists_adj_of_nontrivial v
    rcases ((adj_iff _ _ _).mp hu).2 with h | h
    · exact (he _ h).1
    · exact (he _ h).2
  choose a ha hk using cover
  let f (v : Fin s.1) : Fin t.1 := ⟨(a v).2, (hp _ (ha v)).1⟩
  have hi : Function.Injective f := by
    intro u v huv
    exact Fin.ext ((hk u).symm.trans (((hp _ (ha u)).2 _ (ha v)).1.resolve_left
      (not_not.mpr (congrArg Fin.val huv)) |>.trans (hk v)))
  refine ⟨⟨⟨f, hi⟩, ?_⟩⟩
  intro u v
  change (Graph t).Adj (f u) (f v) ↔ (Graph s).Adj u v
  rw [← linked_iff, ← linked_iff, ← hk u, ← hk v, ((hp _ (ha u)).2 _ (ha v)).2]

private theorem table_complete {s t : TreeData} (hs : Valid s) (f : Graph s ↪g Graph t) :
    ∃ r : Pairs, table s t r = true ∧ r.length = s.1 ∧ ∀ a ∈ r, a.1 < s.1 ∧ a.2 < t.1 := by
  let r := (Finset.univ : Finset (Fin s.1)).toList.map fun u => (u.val, (f u).val)
  have key (x : ℕ) (hx : x < s.1) : hasKey r x = true := by
    apply List.any_eq_true.mpr
    exact ⟨_, List.mem_map_of_mem (a := (⟨x, hx⟩ : Fin s.1)) (by simp), decide_eq_true rfl⟩
  have hn := ((tree_iff hs.1).mp hs.2).2
  refine ⟨r, ?_, by simp [r], ?_⟩
  · simp only [table, Bool.and_eq_true, List.all_eq_true]
    refine ⟨⟨key 0 (by omega), fun e he =>
      ⟨key _ (hs.1.2 _ he).1, key _ (hs.1.2 _ he).2.1⟩⟩, ?_⟩
    simp only [r, List.forall_mem_map, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, beq_iff_eq]
    intro u _
    refine ⟨(f u).isLt, fun v _ => ⟨or_iff_not_imp_left.mpr fun h => ?_, ?_⟩⟩
    · exact congrArg Fin.val (f.injective (Fin.ext (not_not.mp h)))
    · rw [Bool.eq_iff_iff, linked_iff s, linked_iff t, f.map_rel_iff]
  · simp only [r, List.forall_mem_map]
    exact fun u _ => ⟨u.isLt, (f u).isLt⟩

/-! ## Checking the decoded certificate -/

private abbrev Entry := Bits × Pairs
private abbrev Cert := TreeData × Bits × List Entry

private def entry (p : Polynomial ℕ) (V : Test) (s t : TreeData) (e : Entry) : Prop :=
  treeTest p V (bitEncode t) e.1 = true ∧ table s t e.2 = true

-- Pair each input tree with its own spanning-tree witness and embedding table.
private def check (p : Polynomial ℕ) (V : Test) (i : CommonSubtreeInstance) (c : Cert) : Prop :=
  0 < i.1.length ∧ 0 < i.2 ∧ i.2 ≤ c.1.1 ∧ treeTest p V (bitEncode c.1) c.2.1 = true ∧
    i.1.length = c.2.2.length ∧ ∀ a ∈ i.1.zip c.2.2, entry p V c.1 a.1 a.2

section Tests

variable {α : Type} [eα : BitstringEncoding α]

-- The spanning-tree verifier can depend on the exact bits, not just their decoding.
-- Feed it the canonical tree and the actual witness, not the framing of the witness.
private theorem checkTree {p : Polynomial ℕ} {V : Test} (hv : IsPolyTime V)
    {t : α → TreeData} {w : α → Bits} (ht : Reads t) (hw : Reads w) :
    Checks (fun x => treeTest p V (bitEncode (t x)) (w x) = true) := by
  obtain ⟨T, hT, eT⟩ := ht
  obtain ⟨W, hW, eW⟩ := hw
  have hn := polyCanonical_nat
  obtain ⟨C, hC, eC⟩ := polyCanonical_prod hn (polyCanonical_list (polyCanonical_prod hn hn))
  obtain ⟨D, hD, eD⟩ := polyCanonical_list polyCanonical_bool
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  refine ⟨_, poly_tree (p := p) hv (hT.comp hC) ((hW.comp hD).comp hu), fun hx => ?_⟩
  simp only [Function.comp_apply, eC _ _ (eT hx), eD _ _ (eW hx), unframeBits_encode]

private theorem checkKey {r : α → Pairs} {a : α → ℕ} (hr : Reads r) (ha : Reads a) :
    Checks (fun x => hasKey (r x) (a x) = true) := by
  simp only [hasKey, List.any_eq_true, decide_eq_true_eq]
  apply Checks.any hr
  exact Checks.eq Reads.self.snd.fst ha.lift

private theorem checkTable {s t : α → TreeData} {r : α → Pairs} (hs : Reads s) (ht : Reads t)
    (hr : Reads r) : Checks (fun x => table (s x) (t x) (r x) = true) := by
  have cmp (a b : Bool) : (a == b) = true ↔ ((a = true → b = true) ∧ (b = true → a = true)) := by
    rw [beq_iff_eq, Bool.eq_iff_iff]
    exact iff_iff_implies_and_implies
  simp only [table, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, cmp, linked_eq]
  apply Checks.and
  · apply Checks.and (checkKey hr (Reads.const 0))
    apply Checks.all hs.snd
    exact (checkKey hr.lift Reads.self.snd.fst).and (checkKey hr.lift Reads.self.snd.snd)
  apply Checks.all hr
  apply Checks.and (Checks.lt Reads.self.snd.snd ht.fst.lift)
  apply Checks.all hr.lift
  have z : Reads (fun z : (α × (ℕ × ℕ)) × (ℕ × ℕ) => z) := Reads.self
  have a := z.fst.snd
  have b := z.snd
  have u := Checks.joins hs.snd.lift.lift a.fst b.fst
  have v := Checks.joins ht.snd.lift.lift a.snd b.snd
  exact ((Checks.eq a.snd b.snd).not.or (Checks.eq a.fst b.fst)).and ((u.imp v).and (v.imp u))

private theorem polyCheck {p : Polynomial ℕ} {V : Test} (hv : IsPolyTime V) :
    Checks (fun z : CommonSubtreeInstance × Cert => check p V z.1 z.2) := by
  have h : Reads (fun z : CommonSubtreeInstance × Cert => z) := Reads.self
  have s := h.snd.fst
  unfold check
  apply Checks.and (Checks.lt (Reads.const 0) (Decoded.Readable.len h.fst.fst))
  apply Checks.and (Checks.lt (Reads.const 0) h.fst.snd)
  apply Checks.and (Decoded.Test.le h.fst.snd s.fst)
  apply Checks.and (checkTree hv s h.snd.snd.fst)
  apply Checks.and (Checks.lengthEq h.fst.fst (Decoded.Readable.len h.snd.snd.snd))
  have pairs : Reads (fun z : CommonSubtreeInstance × Cert => z.1.1.zip z.2.2.2) := by
    have hn := polyCanonical_nat
    have hp := polyCanonical_list (polyCanonical_prod hn hn)
    have ht := polyCanonical_list (polyCanonical_prod hn hp)
    have he := polyCanonical_list (polyCanonical_prod (polyCanonical_list polyCanonical_bool) hp)
    obtain ⟨F, hF, eF⟩ := h.fst.fst.pair h.snd.snd.snd
    obtain ⟨C, hC, eC⟩ := polyCanonical_prod ht he
    obtain ⟨Z, hZ, eZ⟩ := PolyRaw.zip (δ := TreeData) (β := Entry)
    refine ⟨_, (hF.comp hC).comp hZ, fun hx => ?_⟩
    simp only [Function.comp_apply, eC _ _ (eF hx), eZ, bitDecode_bitEncode]
  apply Checks.all pairs
  apply Checks.and (checkTree hv Reads.self.snd.fst Reads.self.snd.snd.fst)
  exact checkTable s.lift Reads.self.snd.fst Reads.self.snd.snd.snd

end Tests

private theorem check_sound {p : Polynomial ℕ} {V : Test} (hv : Spec p V)
    {i : CommonSubtreeInstance} {c : Cert} (hc : check p V i c) :
    WellFormed i ∧ CommonSubtreeFeasible i := by
  obtain ⟨hne, hk, hle, htest, hlen, hall⟩ := hc
  have hs := (tree_spec hv (bitDecode_bitEncode c.1)).mpr ⟨_, htest⟩
  have fit (t) (ht : t ∈ i.1) : Valid t ∧ Nonempty (Graph c.1 ↪g Graph t) := by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ht
    have hz : k < (i.1.zip c.2.2).length := by simpa [List.length_zip, ← hlen] using hk
    have h := hall _ (List.getElem_mem hz)
    rw [List.getElem_zip] at h
    exact ⟨(tree_spec hv (bitDecode_bitEncode _)).mpr ⟨_, h.1⟩, table_sound hs h.2⟩
  refine ⟨⟨List.length_pos_iff.mp hne, ?_, hk⟩, c.1.1, hle, Graph c.1, hs.2,
    fun t ht => (fit t ht).2⟩
  intro t ht
  obtain ⟨⟨hn, he⟩, hg⟩ := (fit t ht).1
  exact ⟨hn, he, hg⟩

/-! ## Size bounds and the list of input trees -/

noncomputable section

open Polynomial (X C)

-- Bounds for a list of pairs and for a tree on at most `n + 1` vertices.
private def pairBound : Polynomial ℕ := (X + 1) * (C 6 * (X + 1) + C 3)

private def treeBound : Polynomial ℕ := C 2 * (X + 1) + 1 + pairBound

-- Each tree is canonically encoded before invoking the verifier. A witness stored as
-- a list of Booleans takes three bits per Boolean, including its frame delimiters.
private def witnessBound (p : Polynomial ℕ) := C 3 * p.comp (C 2 * treeBound + C 2)

private def entryBound (p : Polynomial ℕ) := C 2 * witnessBound p + 1 + pairBound

private def totalBound (p : Polynomial ℕ) :=
  C 2 * treeBound + 1 + (C 2 * witnessBound p + 1 + X * (C 2 * entryBound p + 1))

private theorem pairs_size {n : ℕ} {r : Pairs} (hl : r.length ≤ n + 1)
    (hr : ∀ e ∈ r, e.1 < n + 1 ∧ e.2 < n + 1) : (bitEncode r).length ≤ pairBound.eval n := by
  have h : ∀ e ∈ r, (bitEncode e).length ≤ 3 * (n + 1) + 1 := by
    intro e he
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have h₁ := (size_le_self e.1).trans (hr e he).1.le
    have h₂ := (size_le_self e.2).trans (hr e he).2.le
    omega
  apply (length_bitEncode_list_le h).trans
  simp only [pairBound, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one]
  exact Nat.mul_le_mul hl (by omega)

private theorem tree_size {t : TreeData} (ht : Valid t) {n : ℕ} (hn : t.1 ≤ n + 1) :
    (bitEncode t).length ≤ treeBound.eval n := by
  have hlen := ((tree_iff ht.1).mp ht.2).2
  have he := pairs_size (n := n) (r := t.2) (by omega) fun e h =>
    ⟨(ht.1.2 e h).1.trans_le hn, (ht.1.2 e h).2.1.trans_le hn⟩
  have hs := (size_le_self t.1).trans hn
  simp only [treeBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
    Polynomial.eval_C, Polynomial.eval_X, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  omega

private theorem tree_witness {p : Polynomial ℕ} {V : Test} (hv : Spec p V)
    {t : TreeData} (ht : Valid t) {n : ℕ} (hn : t.1 ≤ n + 1) :
    ∃ w, treeTest p V (bitEncode t) w = true ∧ (bitEncode w).length ≤ (witnessBound p).eval n := by
  obtain ⟨w, hw⟩ := (tree_spec hv (bitDecode_bitEncode t)).mp ht
  refine ⟨w, hw, ?_⟩
  simp only [treeTest, Bool.and_eq_true, List.length_replicate, decide_eq_true_eq] at hw
  rw [length_bitEncode_bits, witnessBound, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_comp]
  refine Nat.mul_le_mul_left _ (hw.1.2.trans (TM2Composition.eval_mono p ?_))
  have := length_frames (bitEncode t)
  have hb := tree_size ht hn
  simp only [liftTree, List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_mul]
  omega

private theorem check_complete {p : Polynomial ℕ} {V : Test} (hv : Spec p V)
    {x : Bits} {i : CommonSubtreeInstance} (hd : bitDecode x = some i) (hw : WellFormed i)
    (hf : CommonSubtreeFeasible i) :
    ∃ c, check p V i c ∧ (bitEncode c).length ≤ (totalBound p).eval x.length := by
  classical
  obtain ⟨hne, ht, hk⟩ := hw
  obtain ⟨m, hkm, G, hg, he⟩ := hf
  obtain ⟨es, hS, heq⟩ := present G hg
  subst G
  have bounds (t) (h : t ∈ i.1) : Valid t ∧ m ≤ t.1 ∧ t.1 ≤ x.length + 1 := by
    obtain ⟨hn, hr, htree⟩ := ht t h
    obtain ⟨f⟩ := he t h
    have hT : Valid t := ⟨⟨hn, hr⟩, htree⟩
    refine ⟨hT, by simpa using Fintype.card_le_of_injective f f.injective, ?_⟩
    have hsum := sum_le_of_decode (fun t : TreeData => t.2.length)
      (fun _ _ => decoded_snd_list_length_le) (decode_pair_fields hd).1
    have hb : t.2.length ≤ (firstFrame x).length :=
      (List.le_sum_of_mem (List.mem_map_of_mem h)).trans hsum
    have := length_frames x
    rw [← ((tree_iff hT.1).mp hT.2).2]
    omega
  obtain ⟨t, h⟩ := List.exists_mem_of_ne_nil i.1 hne
  have hm := (bounds t h).2.1.trans (bounds t h).2.2
  obtain ⟨v, htest, hvlen⟩ := tree_witness hv hS hm
  have perTree (t : {t // t ∈ i.1}) : ∃ e, entry p V (m, es) t.val e ∧
      (bitEncode e).length ≤ (entryBound p).eval x.length := by
    obtain ⟨hT, _, hn⟩ := bounds t.val t.property
    obtain ⟨w, hw, hlen⟩ := tree_witness hv hT hn
    obtain ⟨f⟩ := he t.val t.property
    obtain ⟨r, hr, hl, hrb⟩ := table_complete hS f
    have hb := pairs_size (n := x.length) (r := r) (hl.le.trans hm) fun a ha =>
      ⟨(hrb a ha).1.trans_le hm, (hrb a ha).2.trans_le hn⟩
    refine ⟨(w, r), ⟨hw, hr⟩, ?_⟩
    simp only [entryBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
      Polynomial.eval_C, length_bitEncode_prod]
    omega
  choose e he using perTree
  let entries := i.1.attach.map e
  have hlen : entries.length ≤ x.length := by
    simpa [entries] using decoded_fst_list_length_le hd
  have hsiz : (bitEncode entries).length ≤ x.length * (2 * (entryBound p).eval x.length + 1) := by
    apply le_trans _ (Nat.mul_le_mul_right _ hlen)
    apply length_bitEncode_list_le
    exact List.forall_mem_map.mpr fun a _ => (he a).2
  refine ⟨((m, es), v, entries), ⟨List.length_pos_iff.mpr hne, hk, hkm, htest, ?_, ?_⟩, ?_⟩
  · simp [entries]
  · have hz : i.1.zip entries = i.1.attach.map (fun a => (a.val, e a)) := by
      have hval : i.1.attach.map Subtype.val = i.1 :=
        (List.attach_map_val (l := i.1) (f := id)).trans (List.map_id _)
      simpa only [hval] using List.zip_map' (l := i.1.attach) (f := Subtype.val) (g := e)
    rw [hz]
    exact List.forall_mem_map.mpr fun a _ => (he a).1
  · have hsize := tree_size hS hm
    rw [length_bitEncode_prod, length_bitEncode_prod (v, entries)]
    simp only [totalBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one]
    omega

/-- **COMMON SUBTREE belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem commonSubtree_mem_NP : commonSubtreeDec ∈ Cslib.Complexity.NP := by
  obtain ⟨p, V, hV, hv⟩ := MaximumLeafSpanningTree.maximumLeafSpanningTree_mem_NP
  classical
  have hn := polyDecodable_nat
  have hp := polyDecodable_list (polyDecodable_prod hn hn)
  have ht : PolyDecodable TreeData := polyDecodable_prod hn hp
  have hi : PolyDecodable CommonSubtreeInstance := polyDecodable_prod (polyDecodable_list ht) hn
  have hw := polyDecodable_list polyDecodable_bool
  have hc : PolyDecodable Cert := polyDecodable_prod ht
    (polyDecodable_prod hw (polyDecodable_list (polyDecodable_prod hw hp)))
  refine mem_NP_of_checks (check := check p V)
    (good := fun i => WellFormed i ∧ CommonSubtreeFeasible i)
    hi hc (totalBound p) (fun x => ?_) (polyCheck hV) (fun _ _ h => check_sound hv h)
    (fun _ _ hx hg => check_complete hv hx hg.1 hg.2)
  cases hx : bitDecode (α := CommonSubtreeInstance) x <;> simp [commonSubtreeDec, hx]

end

end MetaMathlibExt.Complexity.NPComplete.CommonSubtree
