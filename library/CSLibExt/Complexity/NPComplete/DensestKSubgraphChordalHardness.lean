/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Source:
D. G. Corneil and Y. Perl, "Clustering and domination in perfect graphs", Discrete Applied
Mathematics 9(1) (1984), 27-39, doi:10.1016/0166-218X(84)90088-X (not read; unverified).
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DensestKSubgraphChordalDefs
import CSLibExt.Computability.Complexity.Karp.UnaryGraph
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.Nat.Choose.Basic

/-!
# SAT reduces to DENSEST k-SUBGRAPH on chordal graphs

The decision problem uses the canonical encoding of the vertex count, edge list,
requested order and edge threshold.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DensestKSubgraphChordal

open MetaMathlibExt.Complexity.NPComplete.DensestKSubgraph
  (DensestKSubgraphInstance DensestKSubgraphFeasible)

open BitstringEncoding ComplexityTheory
open Cslib.CookLevin Cslib.Complexity.Karp
open Cslib.Complexity.Karp.UnaryGraph (header header_unary sourceEdges polySourceEdges)
open Cslib.Complexity.DensestKSubgraph.Internal CliqueCorrect CliqueReduction
open Cslib.Complexity.PolynomialEncoding FrameLoop FrameMap StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private abbrev Word := List Bool
private abbrev Edge := ℕ × ℕ
private abbrev Edges := List Edge

/-! ### The graph and thresholds -/

private def full (a t : ℕ) : Edges :=
  (List.range t).flatMap fun j => (List.range j).map fun i => (a + i, a + j)

private def star (u a t : ℕ) : Edges := (List.range t).map fun i => (u, a + i)

private def block (e : Edge) (a t : ℕ) : Edges :=
  full a t ++ (star e.1 a t ++ star e.2 a t)

private def graph (n t : ℕ) (es : Edges) : Edges :=
  full 0 n ++ (List.range es.length).flatMap fun i =>
    block (es.getD i (0, 0)) (n + i * t) t

private def width (n : ℕ) := 2 * n + 2
private def copies (k : ℕ) := 2 * k.choose 2
private def order (k t : ℕ) := k + copies k * t
private def threshold (k t : ℕ) := k.choose 2 + copies k * (t.choose 2 + 2 * t)

private def expand (n k : ℕ) (es : Edges) : DensestKSubgraphInstance :=
  let t := width n
  (n + (es ++ es).length * t, graph n t (es ++ es), order k t, threshold k t)

private def small : DensestKSubgraphInstance := (2, full 0 2, 2, 1)

/-! ### Polynomial-time encoding -/

private def emitStar (u : Word) (a t : ℕ) :=
  (List.range t).flatMap fun i => delimit (delimit u ++ bitEncode (a + i))

private def emitBlock (e : Word) (a t : ℕ) :=
  bitEncode (full a t) ++ (emitStar (firstFrame e) a t ++ emitStar (afterFrame e) a t)

private def emit (n k : ℕ) (es : Word) :=
  let t := width n
  let m := (frameMarks es).length
  let g := bitEncode (full 0 n) ++ (List.range m).flatMap fun i =>
    emitBlock (frameAt (bitEncode i) es) (n + i * t) t
  delimit (bitEncode (n + m * t)) ++ (delimit g ++
    (delimit (bitEncode (order k t)) ++ bitEncode (threshold k t)))

private def transform (x : Word) :=
  let k := (firstFrame (header x)).length
  let n := (firstFrame (header (afterFrame (header x)))).length
  let es := bitEncode (sourceEdges x)
  if decide (2 ≤ k) then emit n k (es ++ es)
  else if decide (k ≤ n) then bitEncode small else []

private theorem polyChoose {n : Word → ℕ} (hn : PolyCount n) :
    PolyCount fun x => (n x).choose 2 := by
  have h := polyFlatMapRange (f := fun _ i => List.replicate i false) hn
    (PolyCount.length polyFirstFrame)
  have he (m : ℕ) : (List.range m).flatMap (fun i => List.replicate i false) =
      List.replicate (m.choose 2) false := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, ih, Nat.choose_succ_succ, Nat.choose_one_right,
        Nat.add_comm, List.replicate_add]
      simp
  simpa only [he, PolyCount] using h

private theorem countTail {n : Word → ℕ} (hn : PolyCount n) : PolyCount fun x => n (afterFrame x) :=
  polyAfterFrame.comp hn

private theorem polyFull {a t : Word → ℕ} (ha : PolyCount a) (ht : PolyCount t) :
    IsPolyTime fun x => bitEncode (full (a x) (t x)) := by
  let row (x : Word) (j : ℕ) := (List.range j).flatMap fun i =>
    delimit (delimit (bitEncode (a x + i)) ++ bitEncode (a x + j))
  have hi := PolyCount.length polyFirstFrame
  have h := polyFlatMapRange (f := row) ht (polyFlatMapRange
    (f := fun s i => delimit (delimit (bitEncode (a (afterFrame s) + i)) ++
      bitEncode (a (afterFrame s) + (firstFrame s).length))) hi
    ((polyPack ((countTail (countTail ha)).add hi).binary
      ((countTail (countTail ha)).add (countTail hi)).binary).comp polyDelimit))
  simp only [full, PolyRaw.encode_flatMap]
  simpa only [PolyRaw.encode_list, List.map_map, List.flatMap_def, row, Function.comp_def,
    PolyRaw.encode_pair] using h

private theorem polyStar {u : Word → Word} {a t : Word → ℕ}
    (hu : IsPolyTime u) (ha : PolyCount a) (ht : PolyCount t) :
    IsPolyTime fun x => emitStar (u x) (a x) (t x) :=
  polyFlatMapRange (f := fun x i => delimit (delimit (u x) ++ bitEncode (a x + i))) ht
    ((polyPack (polyAfterFrame.comp hu)
      ((countTail ha).add (PolyCount.length polyFirstFrame)).binary).comp polyDelimit)

private theorem polyEmit {n k : Word → ℕ} {es : Word → Word}
    (hn : PolyCount n) (hk : PolyCount k) (he : IsPolyTime es) :
    IsPolyTime fun x => emit (n x) (k x) (es x) := by
  have ht : PolyCount (fun x => width (n x)) :=
    ((PolyCount.const 2).mul hn).add (PolyCount.const 2)
  have hm : PolyCount (fun x => (frameMarks (es x)).length) :=
    PolyCount.length (he.comp (polyScan marksStep _ false))
  have hc := (PolyCount.const 2).mul (polyChoose hk)
  have hi := PolyCount.length polyFirstFrame
  have ha := (countTail hn).add (hi.mul (countTail ht))
  have hed := polyFrameAt hi.binary (polyAfterFrame.comp he)
  have hg := polyFlatMapRange (f := fun x i =>
    emitBlock (frameAt (bitEncode i) (es x)) (n x + i * width (n x)) (width (n x))) hm
    (polyAppend (polyFull ha (countTail ht)) (polyAppend
      (polyStar (hed.comp polyFirstFrame) ha (countTail ht))
      (polyStar (hed.comp polyAfterFrame) ha (countTail ht))))
  exact polyPack (hn.add (hm.mul ht)).binary
    (polyPack (polyAppend (polyFull (PolyCount.const 0) hn) hg)
      (polyPack (hk.add (hc.mul ht)).binary
        ((polyChoose hk).add (hc.mul ((polyChoose ht).add ((PolyCount.const 2).mul ht)))).binary))

private theorem polyTransform : IsPolyTime transform := by
  have hh : IsPolyTime header := polyScan _ _ _
  have hk := PolyCount.length (hh.comp polyFirstFrame)
  have hn := PolyCount.length ((hh.comp polyAfterFrame).comp (hh.comp polyFirstFrame))
  exact polyIte ((PolyCount.const 2).le hk)
    (polyEmit hn hk (polyAppend polySourceEdges polySourceEdges))
    (polyIte (hk.le hn) (polyConst _) (polyConst []))

private theorem emit_eq (n k : ℕ) (es : Edges) :
    emit n k (bitEncode es) = bitEncode (n + es.length * width n,
      graph n (width n) es, order k (width n), threshold k (width n)) := by
  have hm : (frameMarks (bitEncode es)).length = es.length := by
    rw [PolyRaw.encode_list, frameMarks_frames, List.length_replicate, List.length_map]
  have hf (i : ℕ) (hi : i ∈ List.range es.length) :
      frameAt (bitEncode i) (bitEncode es) = bitEncode (es.getD i (0, 0)) := by
    rw [PolyRaw.encode_list, frameAt, undelimitBlocks_flatten_delimit, PolyRaw.encode_nat,
      Computability.decode_encodeNat]
    simp [List.getElem?_eq_getElem (List.mem_range.mp hi)]
  simp only [emit, hm, graph, PolyRaw.encode_pair, PolyRaw.encode_append, PolyRaw.encode_flatMap]
  congr 4
  apply List.flatMap_congr
  intro i hi
  rw [hf i hi, PolyRaw.encode_prod, emitBlock, firstFrame_delimit, afterFrame_delimit]
  simp only [block, PolyRaw.encode_append]
  simp only [star, PolyRaw.encode_list, List.map_map, List.flatMap_def, emitStar, Function.comp_def,
    PolyRaw.encode_pair]

private theorem transform_eq {n k : ℕ} {b : Word} (hb : b.length = (pairs n).length) :
    transform (encodeKG k n b) = if 2 ≤ k then bitEncode (expand n k (edgesOfBits n b))
      else if k ≤ n then bitEncode small else [] := by
  have he : sourceEdges (encodeKG k n b) = edgesOfBits n b := by
    simp only [sourceEdges, decodeKG_encodeKG, hb, ↓reduceIte]
  simp only [transform, he]
  simp only [encodeKG, header_unary, firstFrame_delimit, afterFrame_delimit,
    List.length_replicate, decide_eq_true_eq, ← PolyRaw.encode_append, emit_eq, expand]

/-! ### Simplicity and chordality -/

private theorem mem_full {i j a t : ℕ} :
    (i, j) ∈ full a t ↔ a ≤ i ∧ i < j ∧ j < a + t := by
  simp only [full, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨y, hy, x, hx, rfl, rfl⟩
    omega
  · rintro ⟨hi, hij, hj⟩
    exact ⟨j - a, by omega, i - a, by omega, by omega, by omega⟩

private theorem mem_star {i j u a t : ℕ} :
    (i, j) ∈ star u a t ↔ i = u ∧ a ≤ j ∧ j < a + t := by
  simp only [star, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨x, hx, rfl, rfl⟩
    omega
  · rintro ⟨rfl, hj, h⟩
    exact ⟨j - a, by omega, rfl, by omega⟩

private theorem full_succ (a t : ℕ) :
    full a (t + 1) = full a t ++ ((List.range t).map fun i => (a + i, a + t)) := by
  simp [full, List.range_succ]

private theorem full_nd (a t : ℕ) : (full a t).Nodup := by
  induction t with
  | zero => simp [full]
  | succ t ih =>
    rw [full_succ]
    refine ih.append (List.nodup_range.map (by intro i j h; simpa using h)) ?_
    rw [List.disjoint_left]
    rintro ⟨i, j⟩ h₁ h₂
    obtain ⟨x, _, h⟩ := List.mem_map.mp h₂
    have := (mem_full.mp h₁).2.2
    exact this.ne (congrArg Prod.snd h).symm

private theorem graph_snoc (n t : ℕ) (es : Edges) (e : Edge) :
    graph n t (es ++ [e]) = graph n t es ++ block e (n + es.length * t) t := by
  simp only [graph, List.length_append, List.length_singleton, List.range_succ,
    List.flatMap_append, List.flatMap_singleton, List.getD_eq_getElem?_getD,
    List.getElem?_concat_length, Option.getD_some, List.append_assoc]
  congr 2
  apply List.flatMap_congr
  intro i hi
  rw [List.getElem?_append_left (List.mem_range.mp hi)]

private def Increasing (n : ℕ) (es : Edges) : Prop := ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n

private structure Ordered (n : ℕ) (g : Edges) : Prop where
  nodup : g.Nodup
  inc : Increasing n g
  close : ∀ {i j w : ℕ}, i < j → (i, w) ∈ g → (j, w) ∈ g → (i, j) ∈ g

private theorem full_ordered (n : ℕ) : Ordered n (full 0 n) where
  nodup := full_nd _ _
  inc := by rintro ⟨i, j⟩ h; simpa using (mem_full.mp h).2
  close := by
    intro i j w h _ hj
    exact mem_full.mpr ⟨Nat.zero_le _, h, (mem_full.mp hj).2.1.trans (mem_full.mp hj).2.2⟩

private theorem attach {a t u v : ℕ} {g : Edges} (hg : Ordered a g) (huv : (u, v) ∈ g) :
    Ordered (a + t) (g ++ block (u, v) a t) := by
  obtain ⟨hu, hv⟩ : u < v ∧ v < a := hg.inc _ huv
  have hb (i j : ℕ) : (i, j) ∈ block (u, v) a t ↔
      a ≤ j ∧ j < a + t ∧ i < j ∧ (a ≤ i ∨ i = u ∨ i = v) := by
    simp only [block, List.mem_append, mem_full, mem_star]
    omega
  have hs (w : ℕ) : (star w a t).Nodup :=
    List.nodup_range.map (by intro i j h; simpa using h)
  refine ⟨hg.nodup.append ?_ ?_, ?_, ?_⟩
  · refine (full_nd _ _).append ((hs u).append (hs v) ?_) ?_
    · rw [List.disjoint_left]
      rintro ⟨i, j⟩ hi hj
      exact hu.ne ((mem_star.mp hi).1.symm.trans (mem_star.mp hj).1)
    · rw [List.disjoint_left]
      rintro ⟨i, j⟩ hi hj
      simp only [mem_full, List.mem_append, mem_star] at hi hj
      omega
  · rw [List.disjoint_left]
    rintro ⟨i, j⟩ hi hj
    exact (hg.inc _ hi).2.not_ge (hb i j |>.mp hj).1
  · rintro ⟨i, j⟩ hij
    rcases List.mem_append.mp hij with h | h
    · exact ⟨(hg.inc _ h).1, (hg.inc _ h).2.trans_le (Nat.le_add_right ..)⟩
    · exact ⟨((hb i j).mp h).2.2.1, ((hb i j).mp h).2.1⟩
  · intro i j w hij hi hj
    simp only [List.mem_append, hb] at hi hj ⊢
    have h (x : ℕ) (hx : (x, w) ∈ g) : w < a := (hg.inc _ hx).2
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact Or.inl (hg.close hij hi hj)
    · exact False.elim ((h i hi).not_ge hj.1)
    · exact False.elim ((h j hj).not_ge hi.1)
    · by_cases hx : a ≤ j
      · right; omega
      · have ei : i = u := by omega
        have ej : j = v := by omega
        exact Or.inl (ei.symm ▸ ej.symm ▸ huv)

private theorem graph_ordered {n : ℕ} (t : ℕ) {es : Edges} (he : Increasing n es) :
    Ordered (n + es.length * t) (graph n t es) := by
  induction es using List.reverseRecOn with
  | nil => simpa [graph] using full_ordered n
  | append_singleton es e ih =>
    obtain ⟨u, v⟩ := e
    have huv : u < v ∧ v < n := he (u, v) (by simp)
    have hm : (u, v) ∈ graph n t es := List.mem_append_left _
      (mem_full.mpr ⟨Nat.zero_le _, huv.1, by simpa using huv.2⟩)
    rw [graph_snoc, List.length_append, List.length_singleton, Nat.succ_mul, ← Nat.add_assoc]
    exact attach (ih (fun f hf => he f (List.mem_append_left _ hf))) hm

private theorem no_cycle {n : ℕ} {g : Edges} (hg : Ordered n g) :
    ∀ m, 4 ≤ m → ¬ (SimpleGraph.cycleGraph m).IsIndContained (edgeGraph n g) := by
  intro m hm ⟨f⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨w, _, hw⟩ := Finset.exists_max_image Finset.univ (fun j => (f j).val)
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin (r + 4))).Nonempty)
  have prev (i : Fin (r + 4)) (hi : (SimpleGraph.cycleGraph (r + 4)).Adj w i) :
      ((f i).val, (f w).val) ∈ g := by
    have h : (edgeGraph n g).Adj (f w) (f i) := f.map_rel_iff.mpr hi
    change f w ≠ f i ∧ (((f w).val, (f i).val) ∈ g ∨ ((f i).val, (f w).val) ∈ g) at h
    exact h.2.resolve_left fun he => (hg.inc _ he).1.not_ge (hw i (Finset.mem_univ _))
  have adj (i j : Fin (r + 4)) (hi : (SimpleGraph.cycleGraph (r + 4)).Adj w i)
      (hj : (SimpleGraph.cycleGraph (r + 4)).Adj w j) (hne : i ≠ j) :
      (SimpleGraph.cycleGraph (r + 4)).Adj i j := by
    have h : f i ≠ f j := f.injective.ne hne
    apply f.map_rel_iff.mp
    change f i ≠ f j ∧ (((f i).val, (f j).val) ∈ g ∨ ((f j).val, (f i).val) ∈ g)
    refine ⟨h, ?_⟩
    rcases lt_or_gt_of_ne (mt Fin.ext h) with hl | hl
    · exact Or.inl (hg.close hl (prev i hi) (prev j hj))
    · exact Or.inr (hg.close hl (prev j hj) (prev i hi))
  have hne : w - 1 ≠ w + 1 := by
    rw [ne_eq, sub_eq_iff_eq_add, add_assoc, left_eq_add]
    exact ne_of_beq_false rfl
  have h := adj (w - 1) (w + 1) (by simp [SimpleGraph.cycleGraph_adj])
    (by simp [SimpleGraph.cycleGraph_adj]) hne
  rcases SimpleGraph.cycleGraph_adj.mp h with h | h
  · rw [sub_eq_iff_eq_add', sub_eq_iff_eq_add, add_assoc w, add_assoc w, left_eq_add] at h
    exact (show (1 : Fin (r + 4)) + 1 + 1 ≠ 0 from ne_of_beq_false rfl) h
  · rw [sub_eq_iff_eq_add', sub_add_cancel, add_eq_left] at h
    exact one_ne_zero h

private theorem wf_of_ordered {n k m : ℕ} {g : Edges} (hg : Ordered n g)
    (hk : 0 < k) (hm : 0 < m) : WellFormed (n, g, k, m) := by
  refine ⟨⟨hg.nodup, fun e he => ?_⟩, no_cycle hg, hk, hm⟩
  obtain ⟨h₁, h₂⟩ := hg.inc _ he
  exact ⟨h₁.trans h₂, h₂, h₁.ne, fun h => h₁.not_gt (hg.inc _ h).1⟩

private theorem doubled (n : ℕ) (b : Word) :
    Increasing n (edgesOfBits n b ++ edgesOfBits n b) := by
  intro e he
  exact edge_increasing (by simpa using he)

private theorem expand_wf {n k : ℕ} (b : Word) (hk : 2 ≤ k) :
    WellFormed (expand n k (edgesOfBits n b)) := by
  apply wf_of_ordered (graph_ordered _ (doubled n b))
  · exact Nat.add_pos_left (by omega) _
  · exact Nat.add_pos_left (Nat.choose_pos hk) _

/-! ### Induced edge counts -/

private def kept (S : Finset ℕ) (e : Edge) : Bool := decide (e.1 ∈ S ∧ e.2 ∈ S)

private def score (S : Finset ℕ) (g : Edges) := (g.filter (kept S)).length

private def hits (S : Finset ℕ) (a t : ℕ) := (S ∩ Finset.Ico a (a + t)).card

private theorem hits_le (S : Finset ℕ) (a t : ℕ) : hits S a t ≤ t := by
  simpa [hits, Nat.card_Ico] using Finset.card_le_card
    (Finset.inter_subset_right (s₁ := S) (s₂ := Finset.Ico a (a + t)))

private theorem hits_succ (S : Finset ℕ) (a t : ℕ) :
    hits S a (t + 1) = hits S a t + if a + t ∈ S then 1 else 0 := by
  unfold hits
  rw [← Nat.add_assoc, Nat.Ico_succ_right_eq_insert_Ico (Nat.le_add_right ..)]
  by_cases h : a + t ∈ S
  · rw [Finset.inter_insert_of_mem h, Finset.card_insert_of_notMem (by simp), ite_eq_left h]
  · rw [Finset.inter_insert_of_notMem h, ite_eq_right h, Nat.add_zero]

private theorem hits_add (S : Finset ℕ) (a t u : ℕ) :
    hits S a (t + u) = hits S a t + hits S (a + t) u := by
  unfold hits
  rw [← Nat.add_assoc, ← Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right a t)
    (Nat.le_add_right (a + t) u), Finset.inter_union_distrib_left,
    Finset.card_union_of_disjoint]
  exact (Finset.Ico_disjoint_Ico_consecutive ..).mono Finset.inter_subset_right
    Finset.inter_subset_right

private theorem hits_core (S : Finset ℕ) (n : ℕ) :
    hits S 0 n = (S ∩ Finset.range n).card := by simp [hits]

private theorem score_add (S : Finset ℕ) (g h : Edges) :
    score S (g ++ h) = score S g + score S h := by simp [score]

private theorem score_one (S : Finset ℕ) (e : Edge) :
    score S [e] = if e.1 ∈ S ∧ e.2 ∈ S then 1 else 0 := by
  simp [score, kept, List.filter_cons, apply_ite List.length]

private theorem score_star (S : Finset ℕ) (u a t : ℕ) :
    score S (star u a t) = if u ∈ S then hits S a t else 0 := by
  induction t with
  | zero => simp [star, score, hits]
  | succ t ih =>
    rw [show star u a (t + 1) = star u a t ++ [(u, a + t)] by simp [star, List.range_succ],
      score_add, ih, score_one, hits_succ]
    by_cases hu : u ∈ S <;> simp [hu]

private theorem score_full (S : Finset ℕ) (a t : ℕ) :
    score S (full a t) = (hits S a t).choose 2 := by
  induction t with
  | zero => simp [score, full, hits]
  | succ t ih =>
    rw [full_succ, score_add, ih, hits_succ]
    have hr : score S ((List.range t).map fun i => (a + i, a + t)) =
        score S (star (a + t) a t) := by
      simp only [score, star, List.filter_map, List.length_map, kept, Function.comp_def, and_comm]
    rw [hr, score_star]
    by_cases h : a + t ∈ S
    · rw [ite_eq_left h, ite_eq_left h, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    · simp [h]

private theorem score_block (S : Finset ℕ) (e : Edge) (a t : ℕ) :
    score S (block e a t) = (hits S a t).choose 2 +
      ((if e.1 ∈ S then hits S a t else 0) + (if e.2 ∈ S then hits S a t else 0)) := by
  rw [block, score_add, score_full, score_add, score_star, score_star]

private theorem score_congr {n : ℕ} {g : Edges} (hg : Increasing n g) {S T : Finset ℕ}
    (h : ∀ i < n, i ∈ S ↔ i ∈ T) : score S g = score T g := by
  unfold score
  congr 1
  apply List.filter_congr
  intro e he
  obtain ⟨hu, hv⟩ := hg _ he
  simp only [kept, h _ (hu.trans hv), h _ hv]

private theorem score_le (S : Finset ℕ) (n : ℕ) (b : Word) :
    score S (edgesOfBits n b) ≤ (hits S 0 n).choose 2 := by
  have he := (wellFormed_edges n 0 b).1
  have hs : edgesOfBits n b ⊆ full 0 n := by
    rintro ⟨i, j⟩ hij
    obtain ⟨hl, hr⟩ := edge_increasing hij
    exact mem_full.mpr ⟨Nat.zero_le _, hl, by simpa using hr⟩
  rw [← score_full]
  exact ((he.subperm hs).filter (kept S)).length_le

private theorem feasible_iff (n k m : ℕ) (g : Edges) :
    DensestKSubgraphFeasible (n, g, k, m) ↔
      ∃ S : Finset ℕ, S ⊆ Finset.range n ∧ S.card = k ∧ m ≤ score S g := by
  constructor
  · rintro ⟨S, hn, hk, es, hs, hm, h⟩
    refine ⟨S, fun i hi => Finset.mem_range.mpr (hn i hi), hk, hm.trans ?_⟩
    have he : es.filter (kept S) = es :=
      List.filter_eq_self.mpr fun e he => decide_eq_true (h e he)
    simpa only [he, score] using (hs.filter (kept S)).length_le
  · rintro ⟨S, hn, hk, hm⟩
    refine ⟨S, fun i hi => Finset.mem_range.mp (hn hi), hk, g.filter (kept S),
      List.filter_sublist, hm, fun e he => ?_⟩
    exact of_decide_eq_true (List.mem_filter.mp he).2

/-! ### Feasible sets from cliques -/

private theorem extend_selection {n : ℕ} (t : ℕ) {es : Edges} (he : Increasing n es)
    {S : Finset ℕ} (hS : S ⊆ Finset.range n) :
    ∃ T : Finset ℕ, S ⊆ T ∧ T ⊆ Finset.range (n + es.length * t) ∧
      T.card = S.card + score S es * t ∧
      S.card.choose 2 + score S es * (t.choose 2 + 2 * t) ≤ score T (graph n t es) := by
  induction es using List.reverseRecOn with
  | nil =>
    refine ⟨S, le_rfl, by simpa using hS, by simp [score], ?_⟩
    rw [show graph n t [] = full 0 n by simp [graph], score_full, hits_core,
      Finset.inter_eq_left.mpr hS]
    simp [score]
  | append_singleton es e ih =>
    have hi : Increasing n es := fun f hf => he f (List.mem_append_left _ hf)
    obtain ⟨T, hST, hT, hTc, hG⟩ := ih hi
    let a := n + es.length * t
    rw [graph_snoc, List.length_append, List.length_singleton, Nat.succ_mul, ← Nat.add_assoc,
      score_add S es [e], score_one]
    by_cases h : e.1 ∈ S ∧ e.2 ∈ S
    · rw [ite_eq_left h, Nat.succ_mul, Nat.succ_mul]
      let J := Finset.Ico a (a + t)
      have hd : Disjoint T J := by
        rw [Finset.disjoint_left]
        exact fun i hi hj => (Finset.mem_range.mp (hT hi)).not_ge (Finset.mem_Ico.mp hj).1
      have hc : J.card = t := by simp [J, Nat.card_Ico]
      refine ⟨T ∪ J, hST.trans Finset.subset_union_left, ?_, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_union.mp hi with h | h
        · exact Finset.mem_range.mpr ((Finset.mem_range.mp (hT h)).trans_le (Nat.le_add_right ..))
        · exact Finset.mem_range.mpr (Finset.mem_Ico.mp h).2
      · rw [Finset.card_union_of_disjoint hd, hc, hTc, Nat.add_assoc]
      · have hold : score (T ∪ J) (graph n t es) = score T (graph n t es) := by
          apply score_congr (graph_ordered t hi).inc
          intro i hi
          have hj : i ∉ J := fun h => hi.not_ge (Finset.mem_Ico.mp h).1
          simp [hj]
        have hall : hits (T ∪ J) a t = t := by
          change ((T ∪ J) ∩ J).card = t
          rw [Finset.inter_eq_right.mpr Finset.subset_union_right, hc]
        rw [score_add, hold, score_block, hall, ite_eq_left (Finset.mem_union_left _ (hST h.1)),
          ite_eq_left (Finset.mem_union_left _ (hST h.2))]
        omega
    · rw [ite_eq_right h, Nat.add_zero]
      refine ⟨T, hST, hT.trans (Finset.range_mono (Nat.le_add_right ..)), hTc, ?_⟩
      rw [score_add]
      exact hG.trans (Nat.le_add_right ..)

private theorem forward {n k : ℕ} {b : Word} (hb : b.length = (pairs n).length)
    (h : ∃ s, (toGraph n b).IsNClique k s) :
    DensestKSubgraphFeasible (expand n k (edgesOfBits n b)) := by
  obtain ⟨S, hn, hc, hs⟩ := (feasible_iff ..).mp ((feasible_edges_iff hb).mpr h)
  have he := score_le S n b
  rw [hits_core, Finset.inter_eq_left.mpr hn, hc] at he
  obtain ⟨T, _, hT, hTc, hg⟩ := extend_selection (width n) (doubled n b) hn
  rw [score_add, hs.antisymm he |>.symm, hc, ← two_mul] at hTc hg
  exact (feasible_iff ..).mpr ⟨T, hT, hTc, hg⟩

/-! ### Bounds on feasible sets -/

private theorem twice_choose (m : ℕ) : 2 * m.choose 2 + m = m * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

private theorem block_bounds (S : Finset ℕ) (e : Edge) (a t : ℕ) :
    2 * score S (block e a t) ≤ (t + 3) * hits S a t ∧
    2 * score S (block e a t) ≤ (t + 1) * hits S a t + 2 * t * score S [e] := by
  have hh := hits_le S a t
  have hc := twice_choose (hits S a t)
  have hu := Nat.mul_le_mul_right (hits S a t) hh
  rw [score_block, score_one]
  by_cases h₁ : e.1 ∈ S <;> by_cases h₂ : e.2 ∈ S <;>
    simp only [h₁, h₂, and_true, and_false, ↓reduceIte, Nat.mul_zero, Nat.mul_one,
      Nat.add_mul, Nat.one_mul] <;> omega

private theorem graph_bounds (S : Finset ℕ) (n t : ℕ) (es : Edges) :
    2 * score S (graph n t es) ≤
      2 * (hits S 0 n).choose 2 + (t + 3) * hits S n (es.length * t) ∧
    2 * score S (graph n t es) ≤
      2 * (hits S 0 n).choose 2 + (t + 1) * hits S n (es.length * t) + 2 * t * score S es := by
  induction es using List.reverseRecOn with
  | nil =>
    rw [show graph n t [] = full 0 n by simp [graph], score_full]
    exact ⟨Nat.le_add_right .., (Nat.le_add_right ..).trans (Nat.le_add_right ..)⟩
  | append_singleton es e ih =>
    have hb := block_bounds S e (n + es.length * t) t
    rw [graph_snoc, score_add, List.length_append, List.length_singleton, Nat.succ_mul es.length,
      hits_add S n, score_add S es [e]]
    simp only [Nat.mul_add]
    omega

private theorem force_core {n k c d b : ℕ} (hk : 2 ≤ k) (hc : c ≤ n)
    (he : b ≤ c.choose 2) (hs : c + d = order k (width n))
    (h₁ : 2 * threshold k (width n) ≤ 2 * c.choose 2 + (width n + 3) * d)
    (h₂ : 2 * threshold k (width n) ≤ 2 * c.choose 2 + (width n + 1) * d +
      2 * width n * (b + b)) : c = k ∧ k.choose 2 ≤ b := by
  set t := width n
  have ht : t = 2 * n + 2 := rfl
  have hj : 2 * threshold k t = 2 * k.choose 2 + (t + 3) * (copies k * t) := by
    unfold threshold
    nlinarith only [congrArg (copies k * ·) (twice_choose t)]
  rw [hj] at h₁ h₂
  unfold order at hs
  have h₃ : 2 * k.choose 2 + (t + 1) * c + 4 * t * k.choose 2 ≤
      2 * c.choose 2 + (t + 1) * k + 4 * t * b := by
    unfold copies at h₂ hs
    nlinarith only [h₂, congrArg ((t + 1) * ·) hs]
  have hck : c = k := by
    rcases lt_trichotomy c k with h | h | h
    · have hdiff : 2 * c.choose 2 + k ≤ 2 * k.choose 2 + c := by
        nlinarith only [twice_choose k, twice_choose c, Nat.mul_le_mul hk h.le,
          Nat.mul_le_mul_left c h.le, Nat.mul_le_mul_left k hk, Nat.mul_le_mul_left k h.le,
          Nat.mul_le_mul (show 2 ≤ k + c by omega) h.le]
      have hp : t * c < t * k := Nat.mul_lt_mul_of_pos_left h (by omega)
      nlinarith only [h₃, Nat.mul_le_mul_left (4 * t) he, hdiff, Nat.mul_le_mul_left t hdiff, hp]
    · exact h
    · have hp := Nat.mul_lt_mul_of_pos_left h (show 0 < t + 4 - (c + k) by omega)
      have hc' : t + 4 - (c + k) + (c + k) = t + 4 := Nat.sub_add_cancel (by omega)
      nlinarith only [h₁, congrArg ((t + 3) * ·) hs, hp, twice_choose c, twice_choose k,
        congrArg (c * ·) hc', congrArg (k * ·) hc']
  subst c
  exact ⟨rfl, Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left h₃)
    (Nat.mul_pos (by decide) (by omega))⟩

private theorem backward {n k : ℕ} {b : Word} (hk : 2 ≤ k) (hb : b.length = (pairs n).length)
    (h : DensestKSubgraphFeasible (expand n k (edgesOfBits n b))) :
    ∃ s, (toGraph n b).IsNClique k s := by
  let es := edgesOfBits n b
  let t := width n
  obtain ⟨S, hS, hc, hm⟩ := (feasible_iff ..).mp h
  obtain ⟨h₁, h₂⟩ := graph_bounds S n t (es ++ es)
  rw [score_add S es es] at h₂
  have hs := hits_add S 0 n ((es ++ es).length * t)
  rw [hits_core, Finset.inter_eq_left.mpr hS, hc, Nat.zero_add] at hs
  obtain ⟨heq, hle⟩ := force_core hk (hits_le S 0 n) (score_le S n b) hs.symm
    ((Nat.mul_le_mul_left 2 hm).trans h₁) ((Nat.mul_le_mul_left 2 hm).trans h₂)
  rw [hits_core] at heq
  apply (feasible_edges_iff hb).mp
  apply (feasible_iff ..).mpr
  refine ⟨S ∩ Finset.range n, Finset.inter_subset_right, heq, ?_⟩
  apply hle.trans
  exact (score_congr (n := n) (g := es) (fun _ he => edge_increasing he)
    (fun i hi => by simp [hi])).le

/-! ### Correctness on the output of the SAT reduction -/

private theorem small_correct {n k : ℕ} (b : Word) (hk : ¬ 2 ≤ k) :
    (∃ s, (toGraph n b).IsNClique k s) ↔
      densestKSubgraphChordalDec (if k ≤ n then bitEncode small else []) = true := by
  have hsmall : densestKSubgraphChordalDec (bitEncode small) = true := by
    simp only [densestKSubgraphChordalDec, bitDecode_bitEncode, decide_eq_true_eq]
    refine ⟨wf_of_ordered (full_ordered 2) (by decide) (by decide),
      (feasible_iff ..).mpr ⟨Finset.range 2, le_rfl, Finset.card_range _, ?_⟩⟩
    rw [score_full, hits_core, Finset.inter_self, Finset.card_range]
    decide
  by_cases h : k ≤ n
  · rw [ite_eq_left h, hsmall, eq_self_iff_true, iff_true, exists_natClique_iff]
    refine ⟨Finset.range k, fun i hi => (Finset.mem_range.mp hi).trans_le h,
      Finset.card_range _, ?_⟩
    intro i hi j hj hij
    have := Finset.mem_range.mp hj
    omega
  · rw [ite_eq_right h, show densestKSubgraphChordalDec [] = false by rfl]
    simp only [Bool.false_eq_true, iff_false]
    rintro ⟨s, hs⟩
    exact h (by simpa [hs.card_eq] using s.card_le_univ)

private theorem transform_correct (k n : ℕ) (b : Word) (hb : b.length = (pairs n).length) :
    cliqueDec (encodeKG k n b) = densestKSubgraphChordalDec (transform (encodeKG k n b)) := by
  rw [Bool.eq_iff_iff, cliqueDec, kgDec_encodeKG_eq_true, and_iff_right hb, transform_eq hb]
  by_cases hk : 2 ≤ k
  · rw [ite_eq_left hk]
    simp only [densestKSubgraphChordalDec, bitDecode_bitEncode, decide_eq_true_eq]
    exact ⟨fun h => ⟨expand_wf b hk, forward hb h⟩, fun h => backward hk hb h.2⟩
  · rw [ite_eq_right hk]
    exact small_correct b hk

/-- **SAT reduces to K-CLUSTER (DENSEST k-SUBGRAPH) on chordal graphs.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Corneil and Perl (1984). -/
public theorem satDec_polyManyOneRed_densestKSubgraphChordal :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec densestKSubgraphChordalDec := by
  refine ⟨transform ∘ reduceClique, isPolyTime_reduceClique.comp polyTransform, fun x => ?_⟩
  rw [satDec_eq_cliqueDec_reduceClique, Function.comp_apply, reduceClique]
  cases decodeCNF x with
  | none => exact transform_correct 1 0 [] rfl
  | some φ => exact transform_correct φ.length (occs φ).length (cliqueBits φ) (List.length_map _)

end MetaMathlibExt.Complexity.NPComplete.DensestKSubgraphChordal
