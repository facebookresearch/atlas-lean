/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CommonSubtreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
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

private theorem linked_iff (t : TreeData) (u v : Fin t.1) :
    linked t.2 u v = true ↔ (Graph t).Adj u v := by
  simp only [linked, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq, Fin.val_inj, adj_iff]
  constructor
  · rintro ⟨hne, ⟨a, b⟩, he, hab⟩
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hne, .inl he⟩
    · exact ⟨hne, .inr he⟩
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, _, h, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨hne, _, h, .inr ⟨rfl, rfl⟩⟩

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

/-! ## The table check on raw frames -/

private def hit (c e : Bits) : Bool :=
  (decide (decodeNat (firstFrame e) = decodeNat (firstFrame c)) &&
    decide (decodeNat (afterFrame e) = decodeNat (afterFrame c))) ||
  (decide (decodeNat (firstFrame e) = decodeNat (afterFrame c)) &&
    decide (decodeNat (afterFrame e) = decodeNat (firstFrame c)))

private def linkRaw (es a b : Bits) : Bool :=
  !decide (decodeNat a = decodeNat b) && anyF hit (delimit a ++ b) es

private def keyRaw (r a : Bits) : Bool :=
  anyF (fun x e => decide (decodeNat (firstFrame e) = decodeNat x)) a r

private def bothKeys (r e : Bits) : Bool := keyRaw r (firstFrame e) && keyRaw r (afterFrame e)

-- The context carries the first table entry and both edge lists.
private def compareRaw (c b : Bits) : Bool :=
  let a := firstFrame c
  (!decide (decodeNat (afterFrame a) = decodeNat (afterFrame b)) ||
    decide (decodeNat (firstFrame a) = decodeNat (firstFrame b))) &&
  (linkRaw (firstFrame (afterFrame c)) (firstFrame a) (firstFrame b) ==
    linkRaw (afterFrame (afterFrame c)) (afterFrame a) (afterFrame b))

-- The context carries the target size, the table and the two edge lists.
private def rowRaw (c a : Bits) : Bool :=
  decide (decodeNat (afterFrame a) < decodeNat (firstFrame c)) &&
    allF compareRaw (delimit a ++ afterFrame (afterFrame c)) (firstFrame (afterFrame c))

private def tableRaw (s t r : Bits) : Bool :=
  keyRaw r [] && allF bothKeys r (afterFrame s) &&
    allF rowRaw (delimit (firstFrame t) ++ (delimit r ++
      (delimit (afterFrame s) ++ afterFrame t))) r

private theorem link_eq {es : Bits} {E : Pairs} (he : bitDecode es = some E) (a b : Bits) :
    linkRaw es a b = linked E (decodeNat a) (decodeNat b) := by
  unfold linkRaw linked
  congr 1
  apply anyF_decode he
  rintro e ⟨u, v⟩ h
  obtain ⟨hu, hv⟩ := decode_pair_fields h
  simp only [hit, firstFrame_delimit, afterFrame_delimit, Option.some.inj hu, Option.some.inj hv]

private theorem key_eq {r : Bits} {R : Pairs} (hr : bitDecode r = some R) (a : Bits) :
    keyRaw r a = hasKey R (decodeNat a) := by
  apply anyF_decode hr
  rintro e ⟨u, v⟩ h
  rw [Option.some.inj (decode_pair_fields h).1]

private theorem table_eq {s t r : Bits} {S T : TreeData} {R : Pairs}
    (hs : bitDecode s = some S) (ht : bitDecode t = some T) (hr : bitDecode r = some R) :
    tableRaw s t r = table S T R := by
  obtain ⟨_, hE⟩ := decode_pair_fields hs
  obtain ⟨hn, hF⟩ := decode_pair_fields ht
  unfold tableRaw table
  rw [key_eq hr]
  congr 1
  · congr 1
    apply allF_decode hE
    rintro e ⟨u, v⟩ h
    obtain ⟨hu, hv⟩ := decode_pair_fields h
    rw [bothKeys, key_eq hr, key_eq hr, Option.some.inj hu, Option.some.inj hv]
  · apply allF_decode hr
    rintro a ⟨u, v⟩ ha
    obtain ⟨hu, hv⟩ := decode_pair_fields ha
    simp only [rowRaw, afterFrame_delimit, firstFrame_delimit, Option.some.inj hn,
      Option.some.inj hv]
    congr 1
    apply allF_decode hr
    rintro b ⟨i, j⟩ hb
    obtain ⟨hi, hj⟩ := decode_pair_fields hb
    simp only [compareRaw, firstFrame_delimit, afterFrame_delimit, link_eq hE, link_eq hF,
      Option.some.inj hu, Option.some.inj hv, Option.some.inj hi, Option.some.inj hj]

private theorem poly_link {e a b : Bits → Bits} (he : IsPolyTime e) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun x => linkRaw (e x) (a x) (b x) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have h : IsPolyTime fun x => hit (firstFrame x) (afterFrame x) :=
    combine Bool.or (combine Bool.and (polyNatEq (g.comp f) (f.comp f))
      (polyNatEq (g.comp g) (f.comp g))) (combine Bool.and (polyNatEq (g.comp f) (f.comp g))
      (polyNatEq (g.comp g) (f.comp f)))
  exact combine Bool.and (polyNotB (polyNatEq ha hb)) (polyAnyF h (polyPack ha hb) he)

private theorem poly_key {r a : Bits → Bits} (hr : IsPolyTime r) (ha : IsPolyTime a) :
    IsPolyTime fun x => keyRaw (r x) (a x) := by
  unfold keyRaw
  apply polyAnyF _ ha hr
  exact polyNatEq (polyAfterFrame.comp polyFirstFrame) polyFirstFrame

private theorem poly_table {s t r : Bits → Bits} (hs : IsPolyTime s) (ht : IsPolyTime t)
    (hr : IsPolyTime r) : IsPolyTime fun x => tableRaw (s x) (t x) (r x) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have hpair : IsPolyTime fun x => compareRaw (firstFrame x) (afterFrame x) :=
    combine Bool.and (combine Bool.or (polyNotB (polyNatEq ((f.comp f).comp g) (g.comp g)))
      (polyNatEq ((f.comp f).comp f) (g.comp f)))
      (combine (· == ·) (poly_link ((f.comp g).comp f) ((f.comp f).comp f) (g.comp f))
        (poly_link ((f.comp g).comp g) ((f.comp f).comp g) (g.comp g)))
  have hrow : IsPolyTime fun x => rowRaw (firstFrame x) (afterFrame x) :=
    combine Bool.and (polyNatLt (g.comp g) (f.comp f))
      (polyAllF hpair (polyPack g ((f.comp g).comp g)) ((f.comp g).comp f))
  have hkeys : IsPolyTime fun x => bothKeys (firstFrame x) (afterFrame x) :=
    combine Bool.and (poly_key f (g.comp f)) (poly_key f (g.comp g))
  exact combine Bool.and (combine Bool.and (poly_key hr (polyConst []))
    (polyAllF hkeys hr (hs.comp g))) (polyAllF hrow (polyPack (ht.comp f)
      (polyPack hr (polyPack (hs.comp g) (ht.comp g)))) hr)

/-! ## Size bounds and the list of input trees -/

noncomputable section

open Polynomial (X C)

-- Bounds for a list of pairs and for a tree on at most `n + 1` vertices.
private def pairBound : Polynomial ℕ := (X + 1) * (C 6 * (X + 1) + C 3)

private def treeBound : Polynomial ℕ := C 2 * (X + 1) + 1 + pairBound

private def witnessBound (p : Polynomial ℕ) := p.comp (C 2 * X + C 2)

private def entryBound (p : Polynomial ℕ) := C 2 * witnessBound p + 1 + pairBound

private def totalBound (p : Polynomial ℕ) :=
  C 2 * treeBound + 1 + (C 2 * (witnessBound p).comp treeBound + 1 +
    X * (C 2 * entryBound p + 1))

private theorem pairs_size {n : ℕ} {r : Pairs} (hl : r.length ≤ n + 1)
    (hr : ∀ e ∈ r, e.1 < n + 1 ∧ e.2 < n + 1) : (bitEncode r).length ≤ pairBound.eval n := by
  change ((r.map bitEncode).map delimit).flatten.length ≤ _
  rw [List.length_flatten]
  refine (List.sum_le_length_nsmul _ (6 * (n + 1) + 3) ?_).trans ?_
  · simp only [List.forall_mem_map, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length]
    intro e he
    have h₁ := Nat.size_le.mpr ((hr e he).1.trans Nat.lt_two_pow_self)
    have h₂ := Nat.size_le.mpr ((hr e he).2.trans Nat.lt_two_pow_self)
    omega
  · simpa [pairBound] using Nat.mul_le_mul_right (6 * (n + 1) + 3) hl

private theorem tree_size {t : TreeData} (ht : Valid t) {n : ℕ} (hn : t.1 ≤ n + 1) :
    (bitEncode t).length ≤ treeBound.eval n := by
  have hlen := ((tree_iff ht.1).mp ht.2).2
  have he := pairs_size (n := n) (r := t.2) (by omega) fun e h =>
    ⟨(ht.1.2 e h).1.trans_le hn, (ht.1.2 e h).2.1.trans_le hn⟩
  have hs : t.1.size ≤ n + 1 := Nat.size_le.mpr (hn.trans_lt Nat.lt_two_pow_self)
  change (delimit (bitEncode t.1) ++ bitEncode t.2).length ≤ _
  simp only [treeBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
    Polynomial.eval_C, Polynomial.eval_X, List.length_append, length_delimit,
    BinaryNatEncoding.length_bitEncode]
  omega

private theorem vertex_bound {t : TreeData} {b : Bits} (hb : bitDecode b = some t)
    (ht : Valid t) : t.1 ≤ b.length + 1 := by
  rw [← ((tree_iff ht.1).mp ht.2).2]
  exact Nat.succ_le_succ (decoded_snd_list_length_le hb)

private theorem tree_witness {p : Polynomial ℕ} {V : Test} (hv : Spec p V)
    {t : TreeData} {b : Bits} (hb : bitDecode b = some t) (ht : Valid t)
    {n : ℕ} (hn : b.length ≤ n) :
    ∃ w, treeTest p V b w = true ∧ w.length ≤ (witnessBound p).eval n := by
  obtain ⟨w, hw⟩ := (tree_spec hv hb).mp ht
  refine ⟨w, hw, ?_⟩
  simp only [treeTest, Bool.and_eq_true, List.length_replicate, decide_eq_true_eq] at hw
  rw [witnessBound, Polynomial.eval_comp]
  refine hw.1.2.trans (TM2Composition.eval_mono p ?_)
  have := length_frames b
  simp only [liftTree, List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_mul, Polynomial.eval_X]
  omega

private def entry (p : Polynomial ℕ) (V : Test) (s t w : Bits) : Bool :=
  treeTest p V t (firstFrame w) && (bitDecode (α := Pairs) (afterFrame w)).isSome &&
    tableRaw s t (afterFrame w)

private def Fits (s t : TreeData) : Prop := Valid t ∧ Nonempty (Graph s ↪g Graph t)

private theorem entry_sound {p : Polynomial ℕ} {V : Test} (hv : Spec p V)
    {s t : Bits} {S T : TreeData} (hs : bitDecode s = some S) (ht : bitDecode t = some T)
    (hS : Valid S) {w : Bits} (hw : entry p V s t w = true) : Fits S T := by
  simp only [entry, Bool.and_eq_true, Option.isSome_iff_exists] at hw
  obtain ⟨⟨h, r, hr⟩, htab⟩ := hw
  rw [table_eq hs ht hr] at htab
  exact ⟨(tree_spec hv ht).mpr ⟨_, h⟩, table_sound hS htab⟩

private theorem entry_complete {p : Polynomial ℕ} {V : Test} (hv : Spec p V)
    {s t : Bits} {S T : TreeData} (hs : bitDecode s = some S) (ht : bitDecode t = some T)
    (hS : Valid S) (h : Fits S T) {n : ℕ} (hn : t.length ≤ n) :
    ∃ w, entry p V s t w = true ∧ w.length ≤ (entryBound p).eval n := by
  obtain ⟨hT, ⟨f⟩⟩ := h
  have htn := (vertex_bound ht hT).trans (Nat.succ_le_succ hn)
  have hst : S.1 ≤ T.1 := by simpa using Fintype.card_le_of_injective f f.injective
  obtain ⟨r, hr, hlen, hrb⟩ := table_complete hS f
  have hrn := pairs_size (n := n) (r := r) (by omega) fun a ha =>
    ⟨(hrb a ha).1.trans_le (hst.trans htn), (hrb a ha).2.trans_le htn⟩
  obtain ⟨w, hw, hwb⟩ := tree_witness hv ht hT hn
  refine ⟨delimit w ++ bitEncode r, ?_, ?_⟩
  · simp only [entry, firstFrame_delimit, afterFrame_delimit, hw, bitDecode_bitEncode,
      table_eq hs ht (bitDecode_bitEncode _), hr, Option.isSome_some, Bool.and_self]
  · simp only [entryBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
      Polynomial.eval_C, List.length_append, length_delimit]
    omega

private theorem entries_sound {p : Polynomial ℕ} {V : Test} (hv : Spec p V)
    {s : Bits} {S : TreeData} (hs : bitDecode s = some S) (hS : Valid S)
    {x w : Bits} {ts : List TreeData} (hx : bitDecode x = some ts)
    (hw : all2 (entry p V) s x w = true) : ∀ t ∈ ts, Fits S t := by
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
  change undelimitBlocks x = some bs at hb
  rw [all2, hb] at hw
  cases hc : undelimitBlocks w with
  | none => simp [hc] at hw
  | some cs =>
    simp only [hc, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hw
    have he : List.Forall₂ (fun b c => entry p V s b c = true) bs cs :=
      List.forall₂_iff_zip.mpr ⟨hw.1, fun h => hw.2 _ h⟩
    have hf := List.mapM_eq_some_iff_forall₂.mp hm
    clear hw hb hc hx hm
    induction hf generalizing cs with
    | nil => simp
    | cons hd _ ih =>
      cases he with
      | cons h hrest =>
        exact List.forall_mem_cons.mpr ⟨entry_sound hv hs hd hS h, ih _ hrest⟩

private theorem entries_complete {p : Polynomial ℕ} {V : Test} (hv : Spec p V)
    {s : Bits} {S : TreeData} (hs : bitDecode s = some S) (hS : Valid S)
    {x : Bits} {ts : List TreeData} (hx : bitDecode x = some ts)
    (h : ∀ t ∈ ts, Fits S t) {n : ℕ} (hn : x.length ≤ n) :
    ∃ w, all2 (entry p V) s x w = true ∧ w.length ≤ n * (2 * (entryBound p).eval n + 1) := by
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
  have hl := (blocks_length_le hb).trans hn
  rw [blocks_decode_sound hb] at hn ⊢
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  clear hm hb hx
  suffices ∃ cs : List Bits, List.Forall₂ (fun b c => entry p V s b c = true) bs cs ∧
      (cs.map delimit).flatten.length ≤ bs.length * (2 * (entryBound p).eval n + 1) by
    obtain ⟨cs, hc, hlen⟩ := this
    refine ⟨_, ?_, hlen.trans (Nat.mul_le_mul_right _ hl)⟩
    rw [all2_frames]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨hc.length_eq, fun ⟨_, _⟩ ha => (List.forall₂_iff_zip.mp hc).2 ha⟩
  clear hl
  induction hf with
  | nil => exact ⟨[], .nil, by simp⟩
  | @cons b t bs ts hd _ ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit] at hn
    obtain ⟨c, hc, hcl⟩ := entry_complete hv hs hd hS (h t (by simp)) (n := n) (by omega)
    obtain ⟨cs, hcs, hcsl⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) (by omega)
    refine ⟨c :: cs, .cons hc hcs, ?_⟩
    simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit,
      List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-! ## The verifier -/

-- `w` consists of the proposed tree, its spanning tree witness and the list of entries.
private def verify (p : Polynomial ℕ) (V : Test) (q : Bits × Bits) : Bool :=
  let x := q.1
  let w := q.2
  let s := firstFrame w
  (bitDecode (α := CommonSubtreeInstance) x).isSome &&
    (bitDecode (α := TreeData) s).isSome && frameLt [] (firstFrame x) &&
    !((afterFrame x).isEmpty) && !decide (decodeNat (firstFrame s) < decodeNat (afterFrame x)) &&
    treeTest p V s (firstFrame (afterFrame w)) &&
    all2 (entry p V) s (firstFrame x) (afterFrame (afterFrame w))

private theorem poly_verify (p : Polynomial ℕ) {V : Test} (hv : IsPolyTime V) :
    IsPolyTime (verify p V) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := f.comp hu
  have w := g.comp hu
  have s := w.comp f
  have hP : PolyDecodable Pairs := polyDecodable_list (polyDecodable_prod polyDecodable_nat
    polyDecodable_nat)
  have hT : PolyDecodable TreeData := polyDecodable_prod polyDecodable_nat hP
  have hI : PolyDecodable CommonSubtreeInstance :=
    polyDecodable_prod (polyDecodable_list hT) polyDecodable_nat
  have he : IsPolyTime fun b => entry p V (firstFrame b) (firstFrame (afterFrame b))
      (afterFrame (afterFrame b)) :=
    combine Bool.and (combine Bool.and (poly_tree (p := p) hv (g.comp f) ((g.comp g).comp f))
      (hP _ ((g.comp g).comp g))) (poly_table f (g.comp f) ((g.comp g).comp g))
  have ha := combine Bool.and (combine Bool.and (hI _ x) (hT _ s))
    (polyFrameLt (polyConst []) (x.comp f))
  have hb := combine Bool.and (combine Bool.and ha (polyNotB ((x.comp g).comp polyIsEmpty)))
    (polyNotB (polyNatLt (s.comp f) (x.comp g)))
  have hc := combine Bool.and (combine Bool.and hb (poly_tree (p := p) hv s ((w.comp g).comp f)))
    (polyAll2 he s (x.comp f) ((w.comp g).comp g))
  refine polyFromRaw hc fun ⟨a, b⟩ => ?_
  have eq : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
  simp only [eq, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

private theorem verify_iff {p : Polynomial ℕ} {V : Test} {x w : Bits} {ts : List TreeData}
    {k : ℕ} {S : TreeData} (hx : bitDecode x = some (ts, k))
    (hs : bitDecode (firstFrame w) = some S) :
    verify p V (x, w) = true ↔ ts ≠ [] ∧ 0 < k ∧ k ≤ S.1 ∧
      treeTest p V (firstFrame w) (firstFrame (afterFrame w)) = true ∧
      all2 (entry p V) (firstFrame w) (firstFrame x) (afterFrame (afterFrame w)) = true := by
  obtain ⟨hts, hk⟩ := decode_pair_fields hx
  have hpos : (afterFrame x).isEmpty = false ↔ 0 < k := by
    rw [← Option.some.inj hk, Nat.pos_iff_ne_zero, ne_eq, decodeNat_eq_zero_iff]
    simp
  simp only [verify, hx, hs, Option.isSome_some, frameLt_decode hts, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, not_lt, hpos,
    Option.some.inj hk, Option.some.inj (decode_pair_fields hs).1, true_and, and_assoc]
  change 0 < ts.length ∧ _ ↔ _
  rw [List.length_pos_iff]

private theorem verify_sound {p : Polynomial ℕ} {V : Test} (hv : Spec p V)
    {x w : Bits} (hw : verify p V (x, w) = true) : commonSubtreeDec x = true := by
  classical
  have h := hw
  simp only [verify, Bool.and_eq_true, Option.isSome_iff_exists] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ts, k⟩, hx⟩, ⟨S, hs⟩⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  obtain ⟨hne, hk, hle, htest, hall⟩ := (verify_iff hx hs).mp hw
  have hS := (tree_spec hv hs).mpr ⟨_, htest⟩
  have ht := entries_sound hv hs hS (decode_pair_fields hx).1 hall
  simp only [commonSubtreeDec, hx, decide_eq_true_eq]
  exact ⟨⟨hne, fun t h => ⟨(ht t h).1.1.1, (ht t h).1.1.2, (ht t h).1.2⟩, hk⟩,
    S.1, hle, Graph S, hS.2, fun t h => (ht t h).2⟩

private theorem verify_complete {p : Polynomial ℕ} {V : Test} (hv : Spec p V) {x : Bits}
    (hx : commonSubtreeDec x = true) :
    ∃ w : Bits, w.length ≤ (totalBound p).eval x.length ∧ verify p V (x, w) = true := by
  classical
  cases hd : bitDecode (α := CommonSubtreeInstance) x with
  | none => simp [commonSubtreeDec, hd] at hx
  | some i =>
    obtain ⟨ts, k⟩ := i
    simp only [commonSubtreeDec, hd, decide_eq_true_eq] at hx
    change WellFormed (ts, k) ∧ CommonSubtreeFeasible (ts, k) at hx
    obtain ⟨⟨hne, ht, hk⟩, m, hkm, G, hg, he⟩ := hx
    obtain ⟨es, hS, heq⟩ := present G hg
    subst G
    have fit : ∀ t ∈ ts, Fits (m, es) t := by
      intro t h
      obtain ⟨hn, hr, htree⟩ := ht t h
      exact ⟨⟨⟨hn, hr⟩, htree⟩, he t h⟩
    have hts := (decode_pair_fields hd).1
    have hlen : (firstFrame x).length ≤ x.length := by have := length_frames x; omega
    have hm : m ≤ x.length + 1 := by
      obtain ⟨t, h⟩ := List.exists_mem_of_ne_nil ts hne
      obtain ⟨hvT, ⟨f⟩⟩ := fit t h
      have hmt : m ≤ t.1 := by simpa using Fintype.card_le_of_injective f f.injective
      have hsum := sum_le_of_decode (fun t : TreeData => t.2.length)
        (fun _ _ => decoded_snd_list_length_le) hts
      have hb : t.2.length ≤ x.length := (List.le_sum_of_mem
        (List.mem_map_of_mem h)).trans (hsum.trans hlen)
      have := ((tree_iff hvT.1).mp hvT.2).2
      omega
    have hs := bitDecode_bitEncode ((m, es) : TreeData)
    obtain ⟨v, htest, hvlen⟩ := tree_witness hv hs hS (tree_size hS hm)
    obtain ⟨ws, hall, hwlen⟩ := entries_complete hv hs hS hts fit hlen
    refine ⟨delimit (bitEncode (m, es)) ++ (delimit v ++ ws), ?_, ?_⟩
    · have hsize := tree_size hS hm
      simp only [List.length_append, length_delimit, totalBound, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_comp,
        Polynomial.eval_mul]
      omega
    · apply (verify_iff hd (S := (m, es)) (by rw [firstFrame_delimit]; exact hs)).mpr
      simp only [firstFrame_delimit, afterFrame_delimit]
      exact ⟨hne, hk, hkm, htest, hall⟩

/-- **COMMON SUBTREE belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem commonSubtree_mem_NP : commonSubtreeDec ∈ Cslib.Complexity.NP := by
  obtain ⟨p, V, hV, hv⟩ := MaximumLeafSpanningTree.maximumLeafSpanningTree_mem_NP
  exact ⟨totalBound p, verify p V, poly_verify p hV, fun _ =>
    ⟨verify_complete hv, fun ⟨_, _, h⟩ => verify_sound hv h⟩⟩

end

end MetaMathlibExt.Complexity.NPComplete.CommonSubtree
