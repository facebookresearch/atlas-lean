/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SteinerTreeDefs
public import MathlibExt.Combinatorics.SimpleGraph.ClawFreeIndependencePoly
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Set.Card

/-!
# SAT reduces to unit-weight Steiner tree on claw-free graphs

The reduction factors through vertex cover. The output graph joins distinct indexed links
when they share an endpoint. Two terminal links mark the root and one marks each source edge.
A cover connects the terminals via one root link per selected vertex and one incidence link
per source edge. In the reverse direction, the edge count of a connected graph bounds the
number of source vertices used by a Steiner witness.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SteinerTreeClawFree

open SteinerTree (SteinerTreeInstance SteinerTreeFeasible)

/-- Well-formedness of an instance: a well-formed STEINER TREE IN GRAPHS instance in which every
edge has weight `1`, whose graph is claw-free, and `0 < K`. -/
def WellFormed (i : SteinerTreeInstance) : Prop :=
  SteinerTree.WellFormed i ∧ (∀ e ∈ i.2.1, e.2.2 = 1) ∧
    (SteinerTree.Graph i i.2.1).IsClawFree ∧ 0 < i.2.2.2

open Classical in
/-- STEINER TREE IN GRAPHS (unit weights) for claw-free graphs as a decision problem
over bitstrings. -/
noncomputable def steinerTreeClawFreeDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := SteinerTreeInstance) x with
  | some i => decide (WellFormed i ∧ SteinerTreeFeasible i)
  | none => false

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.DensestKSubgraph.Internal
open CliqueCorrect (cliqueToDensest edgesOfBits)

private abbrev Node := ℕ × ℕ
private abbrev Link := Node × Node
private abbrev Triple := ℕ × ℕ × ℕ

private def root : Node := (0, 0)
private def choice (u : ℕ) : Node := (1, u)
private def obligation (j : ℕ) : Node := (2, j)
private def terminal (a : Node) : Link := (a, a)
private def spoke (u : ℕ) : Link := (root, choice u)
private def port (j u : ℕ) : Link := (obligation j, choice u)

private def terminalLinks (es : List (ℕ × ℕ)) : List Link :=
  terminal root :: terminal root :: es.zipIdx.map (fun p => terminal (obligation p.2))

private def otherLinks (es : List (ℕ × ℕ)) : List Link :=
  es.zipIdx.flatMap fun ⟨(u, v), j⟩ => [port j u, port j v, spoke u, spoke v]

private def links (es : List (ℕ × ℕ)) : List Link := terminalLinks es ++ otherLinks es

private def touches (a b : Link) : Prop :=
  a.1 = b.1 ∨ a.1 = b.2 ∨ a.2 = b.1 ∨ a.2 = b.2

private instance instDecidableTouches (a b : Link) : Decidable (touches a b) := by
  unfold touches
  infer_instance

private def unitEdge (i j : ℕ) : Triple := (min i j, max i j, 1)

private def emitted (ds : List Link) : List Triple :=
  ds.zipIdx.flatMap fun a => ds.zipIdx.flatMap fun b =>
    if a.2 < b.2 ∧ touches a.1 b.1 then [(a.2, b.2, 1)] else []

private def budget (es : List (ℕ × ℕ)) (k : ℕ) := es.length + es.length + k + 1

private abbrev output (es : List (ℕ × ℕ)) (k : ℕ) : SteinerTreeInstance :=
  ((links es).length, emitted (links es), List.range (terminalLinks es).length, budget es k)

private abbrev label (ds : List Link) (i : Fin ds.length) : Link := ds[i.val]

private theorem zipIdx_spec {α : Type} {ds : List α} {a : α} {i : ℕ} :
    (a, i) ∈ ds.zipIdx ↔ ∃ h : i < ds.length, ds[i] = a := by
  constructor
  · intro h
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp h
    simp only [List.length_zipIdx] at hj
    have hpair : ds[j] = a ∧ j = i := by simpa [List.getElem_zipIdx] using he
    obtain ⟨heq, rfl⟩ := hpair
    exact ⟨hj, heq⟩
  · rintro ⟨h, rfl⟩
    exact List.mem_iff_getElem.mpr ⟨i, by simpa, by simp [List.getElem_zipIdx]⟩

private theorem emitted_spec {ds : List Link} {a b w : ℕ} :
    (a, b, w) ∈ emitted ds ↔
      ∃ (ha : a < ds.length) (hb : b < ds.length), a < b ∧ w = 1 ∧ touches ds[a] ds[b] := by
  simp only [emitted, List.mem_flatMap]
  constructor
  · rintro ⟨⟨x, i⟩, hi, ⟨y, j⟩, hj, h⟩
    split at h
    · rename_i hxy
      obtain ⟨rfl, rfl, rfl⟩ := by simpa using h
      obtain ⟨ha, rfl⟩ := zipIdx_spec.mp hi
      obtain ⟨hb, rfl⟩ := zipIdx_spec.mp hj
      exact ⟨ha, hb, hxy.1, rfl, hxy.2⟩
    · simp at h
  · rintro ⟨ha, hb, hab, rfl, ht⟩
    exact ⟨(ds[a], a), zipIdx_spec.mpr ⟨ha, rfl⟩, (ds[b], b),
      zipIdx_spec.mpr ⟨hb, rfl⟩, by simp [hab, ht]⟩

private theorem emitted_nodup (ds : List Link) : (emitted ds).Nodup := by
  have hidx : (ds.zipIdx.map Prod.snd).Nodup := by
    rw [List.zipIdx_map_snd, ← List.range_eq_range']
    exact List.nodup_range
  have disjoint_of_rows (a b : Link × ℕ) (h : a.2 ≠ b.2) :
      List.Disjoint
        (ds.zipIdx.flatMap (fun x =>
          if a.2 < x.2 ∧ touches a.1 x.1 then [(a.2, x.2, 1)] else []))
        (ds.zipIdx.flatMap (fun x =>
          if b.2 < x.2 ∧ touches b.1 x.1 then [(b.2, x.2, 1)] else [])) := by
    apply List.disjoint_left.mpr
    intro e hx hy
    obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨y, _, hy⟩ := List.mem_flatMap.mp hy
    split at hx <;> split at hy <;> simp_all
  have hn : ds.zipIdx.Pairwise (fun a b => a.2 ≠ b.2) := by
    exact List.pairwise_map.mp hidx
  unfold emitted
  refine List.nodup_flatMap.mpr ⟨fun a _ => ?_, hn.imp (fun h => disjoint_of_rows _ _ h)⟩
  refine List.nodup_flatMap.mpr ⟨fun b _ => by split <;> simp, hn.imp ?_⟩
  intro x y h
  apply List.disjoint_left.mpr
  intro e hx hy
  change e ∈ (if a.2 < x.2 ∧ touches a.1 x.1 then [(a.2, x.2, 1)] else []) at hx
  change e ∈ (if a.2 < y.2 ∧ touches a.1 y.1 then [(a.2, y.2, 1)] else []) at hy
  split at hx <;> split at hy <;> simp_all

private theorem touches_symm {a b : Link} (h : touches a b) : touches b a := by
  unfold touches at *
  grind

private theorem graph_adj {i : SteinerTreeInstance} {T : List Triple} {a b : Fin i.1} :
    (SteinerTree.Graph i T).Adj a b ↔
      a ≠ b ∧ ∃ w, (a.val, b.val, w) ∈ T ∨ (b.val, a.val, w) ∈ T := by
  simp only [SteinerTree.Graph, edgeGraph, SimpleGraph.fromRel_adj, List.mem_map]
  constructor
  · rintro ⟨hne, (⟨⟨x, y, w⟩, hm, he⟩ | ⟨⟨x, y, w⟩, hm, he⟩)⟩ <;>
      simp only [Prod.mk.injEq] at he
    · exact ⟨hne, w, Or.inl (by simpa [← he.1, ← he.2] using hm)⟩
    · exact ⟨hne, w, Or.inr (by simpa [← he.1, ← he.2] using hm)⟩
  · rintro ⟨hne, w, h | h⟩
    · exact ⟨hne, Or.inl ⟨_, h, rfl⟩⟩
    · exact ⟨hne, Or.inr ⟨_, h, rfl⟩⟩

private theorem emitted_adj {es : List (ℕ × ℕ)} {k : ℕ} {a b : Fin (links es).length} :
    (SteinerTree.Graph (output es k) (output es k).2.1).Adj a b ↔
      a ≠ b ∧ touches (label (links es) a) (label (links es) b) := by
  change (SteinerTree.Graph (output es k) (emitted (links es))).Adj a b ↔ _
  rw [graph_adj (i := output es k) (T := emitted (links es)) (a := a) (b := b)]
  constructor
  · rintro ⟨hne, w, h | h⟩
    · obtain ⟨_, _, _, _, ht⟩ := emitted_spec.mp h
      exact ⟨hne, ht⟩
    · obtain ⟨_, _, _, _, ht⟩ := emitted_spec.mp h
      exact ⟨hne, touches_symm ht⟩
  · rintro ⟨hne, ht⟩
    refine ⟨hne, 1, ?_⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact Or.inl (emitted_spec.mpr ⟨a.isLt, b.isLt, h, rfl, ht⟩)
    · exact Or.inr (emitted_spec.mpr ⟨b.isLt, a.isLt, h, rfl, touches_symm ht⟩)

private theorem output_wellFormed (es : List (ℕ × ℕ)) (k : ℕ) :
    WellFormed (output es k) := by
  have edge {a b w : ℕ} (h : (a, b, w) ∈ emitted (links es)) :
      a < (links es).length ∧ b < (links es).length ∧ a < b ∧ w = 1 := by
    obtain ⟨ha, hb, hab, hw, _⟩ := emitted_spec.mp h
    exact ⟨ha, hb, hab, hw⟩
  refine ⟨⟨emitted_nodup _, ?_, ?_, List.nodup_range, ?_⟩, ?_, ?_, by simp [budget]⟩
  · rintro ⟨a, b, w⟩ hm
    obtain ⟨ha, hb, hab, rfl⟩ := edge hm
    exact ⟨ha, hb, hab.ne, Nat.zero_lt_one⟩
  · rintro ⟨a, b, w⟩ h₁ ⟨c, d, z⟩ h₂ h
    obtain ⟨_, _, hab, rfl⟩ := edge h₁
    obtain ⟨_, _, hcd, rfl⟩ := edge h₂
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
    · change a = c at h
      change b = d at h'
      simp [h, h']
    · change a = d at h
      change b = c at h'
      omega
  · intro t ht
    change t ∈ List.range (terminalLinks es).length at ht
    apply (List.mem_range.mp ht).trans_le
    simp only [links, List.length_append]
    omega
  · rintro ⟨a, b, w⟩ hm
    exact (edge hm).2.2.2
  · rintro ⟨c, a, b, d, _, _, _, hab, had, hbd, hca, hcb, hcd, hnab, hnad, hnbd⟩
    rw [emitted_adj (es := es) (k := k)] at hca hcb hcd hnab hnad hnbd
    unfold touches at *
    grind

private theorem terminal_length (es : List (ℕ × ℕ)) :
    (terminalLinks es).length = es.length + 2 := by simp [terminalLinks]

private def terminalIndex (es : List (ℕ × ℕ)) (j : Fin (es.length + 2)) :
    Fin (links es).length :=
  ⟨j.val, j.isLt.trans_le (by simp [links, terminal_length])⟩

private def obligationIndex (es : List (ℕ × ℕ)) (j : Fin es.length) : Fin (links es).length :=
  terminalIndex es ⟨j.val + 2, by omega⟩

private theorem label_terminal (es : List (ℕ × ℕ)) (j : Fin (es.length + 2)) :
    label (links es) (terminalIndex es j) =
      terminal (if j.val < 2 then root else obligation (j.val - 2)) := by
  have hj : j.val < (terminalLinks es).length := by rw [terminal_length]; exact j.isLt
  have hlt : j.val < ((terminalLinks es) ++ (otherLinks es)).length :=
    hj.trans_le (by simp)
  change ((terminalLinks es) ++ (otherLinks es))[j.val]'hlt = _
  rw [List.getElem_append_left hj]
  obtain ⟨j, hj'⟩ := j
  cases j with
  | zero => rfl
  | succ j =>
    cases j with
    | zero => rfl
    | succ j => simp [terminalLinks, List.getElem_zipIdx]

private theorem label_obligation (es : List (ℕ × ℕ)) (j : Fin es.length) :
    label (links es) (obligationIndex es j) = terminal (obligation j.val) := by
  rw [obligationIndex, label_terminal]
  simp

private theorem link_of_mem_other {es : List (ℕ × ℕ)} {l : Link} (h : l ∈ otherLinks es) :
    ∃ (j : Fin es.length) (u : ℕ), (u = es[j.val].1 ∨ u = es[j.val].2) ∧
      (l = port j.val u ∨ l = spoke u) := by
  obtain ⟨⟨⟨a, b⟩, j⟩, hj, hl⟩ := List.mem_flatMap.mp h
  obtain ⟨hj', he⟩ := zipIdx_spec.mp hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with hl | hl | hl | hl
  · exact ⟨⟨j, hj'⟩, a, Or.inl (congrArg Prod.fst he).symm, Or.inl hl⟩
  · exact ⟨⟨j, hj'⟩, b, Or.inr (congrArg Prod.snd he).symm, Or.inl hl⟩
  · exact ⟨⟨j, hj'⟩, a, Or.inl (congrArg Prod.fst he).symm, Or.inr hl⟩
  · exact ⟨⟨j, hj'⟩, b, Or.inr (congrArg Prod.snd he).symm, Or.inr hl⟩

private theorem link_cases {es : List (ℕ × ℕ)} (v : Fin (links es).length) :
    (∃ j : Fin (es.length + 2), v = terminalIndex es j) ∨
      ∃ (j : Fin es.length) (u : ℕ), (u = es[j.val].1 ∨ u = es[j.val].2) ∧
        (label (links es) v = port j.val u ∨ label (links es) v = spoke u) := by
  by_cases hv : v.val < (terminalLinks es).length
  · exact Or.inl ⟨⟨v.val, by rwa [terminal_length] at hv⟩, Fin.ext rfl⟩
  · right
    have hv' : (terminalLinks es).length ≤ v.val := Nat.le_of_not_gt hv
    apply link_of_mem_other
    have hlt : v.val < ((terminalLinks es) ++ (otherLinks es)).length := v.isLt
    change ((terminalLinks es) ++ (otherLinks es))[v.val]'hlt ∈ otherLinks es
    rw [List.getElem_append_right hv']
    exact List.getElem_mem _

private theorem exists_port {es : List (ℕ × ℕ)} (j : Fin es.length) {u : ℕ}
    (hu : u = es[j.val].1 ∨ u = es[j.val].2) :
    ∃ i : Fin (links es).length, label (links es) i = port j.val u := by
  have hm : port j.val u ∈ links es := by
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨(es[j.val], j.val), zipIdx_spec.mpr ⟨j.isLt, rfl⟩, ?_⟩
    rcases hu with rfl | rfl <;> simp
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hm
  exact ⟨⟨i, hi⟩, he⟩

private theorem exists_spoke {es : List (ℕ × ℕ)} (j : Fin es.length) {u : ℕ}
    (hu : u = es[j.val].1 ∨ u = es[j.val].2) :
    ∃ i : Fin (links es).length, label (links es) i = spoke u := by
  have hm : spoke u ∈ links es := by
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨(es[j.val], j.val), zipIdx_spec.mpr ⟨j.isLt, rfl⟩, ?_⟩
    rcases hu with rfl | rfl <;> simp
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hm
  exact ⟨⟨i, hi⟩, he⟩

private theorem unitEdge_mem {es : List (ℕ × ℕ)} {a b : Fin (links es).length}
    (hne : a ≠ b) (ht : touches (label (links es) a) (label (links es) b)) :
    unitEdge a.val b.val ∈ emitted (links es) := by
  have hab : a.val ≠ b.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hab with h | h
  · simpa [unitEdge, min_eq_left h.le, max_eq_right h.le] using
      (emitted_spec.mpr ⟨a.isLt, b.isLt, h, rfl, ht⟩ : (a.val, b.val, 1) ∈ emitted (links es))
  · simpa [unitEdge, min_eq_right h.le, max_eq_left h.le] using
      (emitted_spec.mpr ⟨b.isLt, a.isLt, h, rfl, touches_symm ht⟩ :
        (b.val, a.val, 1) ∈ emitted (links es))

private theorem reachable_of_unitEdge {es : List (ℕ × ℕ)} {k : ℕ} {T : List Triple}
    {a b : Fin (links es).length} (h : unitEdge a.val b.val ∈ T) :
    (SteinerTree.Graph (output es k) T).Reachable a b := by
  by_cases hne : a = b
  · subst b
    exact SimpleGraph.Reachable.refl _
  · apply SimpleGraph.Adj.reachable
    refine graph_adj.mpr ⟨hne, 1, ?_⟩
    rcases lt_or_gt_of_ne (fun e : a.val = b.val => hne (Fin.ext e)) with hl | hl
    · exact Or.inl (by simpa [unitEdge, min_eq_left hl.le, max_eq_right hl.le] using h)
    · exact Or.inr (by simpa [unitEdge, min_eq_right hl.le, max_eq_left hl.le] using h)

private def Covers (es : List (ℕ × ℕ)) (k : ℕ) : Prop :=
  ∃ s : Finset ℕ, s.card ≤ k ∧ ∀ e ∈ es, e.1 ∈ s ∨ e.2 ∈ s

private theorem feasible_of_cover {es : List (ℕ × ℕ)} {k : ℕ} (hc : Covers es k) :
    SteinerTreeFeasible (output es k) := by
  classical
  obtain ⟨s, hs, hcover⟩ := hc
  let r := terminalIndex es 0
  let r' := terminalIndex es 1
  have hr : label (links es) r = terminal root := label_terminal es 0
  have hr' : label (links es) r' = terminal root := label_terminal es 1
  have hchoice (j : Fin es.length) :
      ∃ u, (u = es[j.val].1 ∨ u = es[j.val].2) ∧ u ∈ s := by
    rcases hcover es[j.val] (List.getElem_mem j.isLt) with h | h
    · exact ⟨_, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr rfl, h⟩
  choose u hu hsu using hchoice
  let S := Finset.univ.image u
  have hSs : S ⊆ s := by
    intro v hv
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    exact hsu j
  have hS : S.card ≤ k := (Finset.card_le_card hSs).trans hs
  have hsp (v : S) : ∃ i : Fin (links es).length, label (links es) i = spoke v.val := by
    obtain ⟨j, _, hv⟩ := Finset.mem_image.mp v.property
    exact exists_spoke j (hv ▸ hu j)
  choose sp hsp using hsp
  choose pt hpt using fun j => exists_port j (hu j)
  let sv (j : Fin es.length) : S := ⟨u j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
  let A := S.attach.image (fun v => unitEdge r.val (sp v).val)
  let B := Finset.univ.image (fun j : Fin es.length => unitEdge (sp (sv j)).val (pt j).val)
  let C := Finset.univ.image (fun j : Fin es.length =>
    unitEdge (pt j).val (obligationIndex es j).val)
  let F := insert (unitEdge r.val r'.val) (A ∪ B ∪ C)
  have hF : F.card ≤ budget es k := by
    have hA : A.card ≤ k := (Finset.card_image_le.trans (by simpa using hS))
    have hB : B.card ≤ es.length :=
      Finset.card_image_le.trans_eq (by simp : (Finset.univ : Finset (Fin es.length)).card = _)
    have hC : C.card ≤ es.length :=
      Finset.card_image_le.trans_eq (by simp : (Finset.univ : Finset (Fin es.length)).card = _)
    have h₁ := Finset.card_insert_le (unitEdge r.val r'.val) (A ∪ B ∪ C)
    have h₂ := Finset.card_union_le (A ∪ B) C
    have h₃ := Finset.card_union_le A B
    dsimp [F, budget]
    omega
  let T := (emitted (links es)).filter (· ∈ F)
  have hT : T.Sublist (emitted (links es)) := List.filter_sublist
  have hw (e : Triple) (he : e ∈ T) : e.2.2 = 1 :=
    (output_wellFormed es k).2.1 e (hT.subset he)
  have hl : T.length ≤ budget es k := by
    calc
      T.length = T.toFinset.card :=
        (List.toFinset_card_of_nodup ((emitted_nodup _).sublist hT)).symm
      _ ≤ F.card := Finset.card_le_card (by
        intro e he
        simpa [T] using (List.mem_filter.mp (List.mem_toFinset.mp he)).2)
      _ ≤ _ := hF
  have add {a b : Fin (links es).length} (hn : a ≠ b)
      (ht : touches (label (links es) a) (label (links es) b))
      (hm : unitEdge a.val b.val ∈ F) : (SteinerTree.Graph (output es k) T).Reachable a b :=
    reachable_of_unitEdge (List.mem_filter.mpr ⟨unitEdge_mem hn ht, by simpa⟩)
  have first : (SteinerTree.Graph (output es k) T).Reachable r r' := by
    apply add
    · intro h
      have := congrArg Fin.val h
      simp [r, r', terminalIndex] at this
    · simp [hr, hr', touches]
    · simp [F]
  have branch (j : Fin es.length) :
      (SteinerTree.Graph (output es k) T).Reachable r (obligationIndex es j) := by
    have a : (SteinerTree.Graph (output es k) T).Reachable r (sp (sv j)) := by
      apply add
      · intro h
        have h' := congrArg (label (links es)) h
        simp [hr, hsp, terminal, spoke, root, choice] at h'
      · simp [touches, hr, hsp, terminal, spoke]
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_attach _ _))))
    have b : (SteinerTree.Graph (output es k) T).Reachable (sp (sv j)) (pt j) := by
      apply add
      · intro h
        have h' := congrArg (label (links es)) h
        simp [hsp, hpt, spoke, port, root, obligation] at h'
      · simp [touches, hsp, hpt, sv, spoke, port]
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
    have c : (SteinerTree.Graph (output es k) T).Reachable (pt j) (obligationIndex es j) := by
      apply add
      · intro h
        have h' := congrArg (label (links es)) h
        simp [hpt, label_obligation, port, terminal, choice, obligation] at h'
      · simp [touches, hpt, label_obligation, terminal, port]
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    exact a.trans (b.trans c)
  have reach (j : Fin (es.length + 2)) :
      (SteinerTree.Graph (output es k) T).Reachable r (terminalIndex es j) := by
    by_cases h : j.val < 2
    · have h' : j = 0 ∨ j = 1 := by
        have h0 : (0 : Fin (es.length + 2)).val = 0 := rfl
        have h1 : (1 : Fin (es.length + 2)).val = 1 := rfl
        exact (show j.val = 0 ∨ j.val = 1 by omega).imp
          (fun hj => Fin.ext (hj.trans h0.symm)) (fun hj => Fin.ext (hj.trans h1.symm))
      rcases h' with rfl | rfl
      · exact SimpleGraph.Reachable.refl _
      · exact first
    · let q : Fin es.length := ⟨j.val - 2, by omega⟩
      have he : obligationIndex es q = terminalIndex es j := Fin.ext (by
        change j.val - 2 + 2 = j.val
        omega)
      exact he ▸ branch q
  refine ⟨T, hT, ?_, (output_wellFormed es k).1.2.2.2.2, ?_⟩
  · have hmap : T.map (fun e => e.2.2) = T.map (fun _ => 1) := List.map_congr_left hw
    simpa [hmap] using hl
  · intro a ha ha' b hb hb'
    have ha₁ : a < es.length + 2 := by simpa [output, terminal_length] using ha
    have hb₁ : b < es.length + 2 := by simpa [output, terminal_length] using hb
    exact (reach ⟨a, ha₁⟩).symm.trans (reach ⟨b, hb₁⟩)

open SimpleGraph

private theorem connected_card_le {V : Type} [Finite V] {G : SimpleGraph V}
    (h : G.Connected) : Nat.card V ≤ G.edgeSet.ncard + 1 := by
  simpa only [Nat.card_coe_set_eq] using h.card_vert_le_card_edgeSet_add_one

private theorem adj_of_reachable_ne {V : Type} {G : SimpleGraph V} {x y : V}
    (hne : x ≠ y) (h : G.Reachable x y) : ∃ z, G.Adj x z ∧ G.Reachable y z := by
  obtain ⟨w⟩ := h
  cases w with
  | nil => exact (hne rfl).elim
  | cons ha w => exact ⟨_, ha, ⟨w.reverse⟩⟩

private theorem cover_of_feasible {es : List (ℕ × ℕ)} {k : ℕ}
    (hf : SteinerTreeFeasible (output es k)) : Covers es k := by
  classical
  obtain ⟨T, hT, hcost, _, hreach⟩ := hf
  let r := terminalIndex es 0
  let G := SteinerTree.Graph (output es k) T
  let U := Finset.univ.filter (G.Reachable r)
  let D := Finset.univ.image (terminalIndex es)
  have hU (v : Fin (links es).length) : v ∈ U ↔ G.Reachable r v := by simp [U]
  have hrU : r ∈ U := (hU _).mpr (Reachable.refl _)
  have termMem (j : Fin (es.length + 2)) : (terminalIndex es j).val ∈ (output es k).2.2.1 := by
    simp [terminalIndex, terminal_length]
  have hDU : D ⊆ U := by
    intro v hv
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    exact (hU _).mpr (hreach r.val (termMem 0) r.isLt _ (termMem j) (terminalIndex es j).isLt)
  have hD : D.card = es.length + 2 := by
    have h : Function.Injective (terminalIndex es) := by
      intro a b h
      exact Fin.ext (congrArg (Fin.val : Fin (links es).length → ℕ) h)
    dsimp [D]
    rw [Finset.card_image_of_injective _ h]
    simp
  have hlen : T.length ≤ budget es k := by
    have hmap : T.map (fun e => e.2.2) = T.map (fun _ => 1) :=
      List.map_congr_left fun e he => (output_wellFormed es k).2.1 e (hT.subset he)
    simpa [hmap] using hcost
  -- Count the indexed links in the component of the root terminal.
  have hUcard : U.card ≤ T.length + 1 := by
    let H := G.induce (U : Set (Fin (links es).length))
    have lift {a b : Fin (links es).length} (w : G.Walk a b)
        (ha : a ∈ U) (hb : b ∈ U) : H.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      induction w with
      | nil => exact Reachable.refl _
      | @cons a c b hac w ih =>
        have hc := (hU _).mpr (((hU _).mp ha).trans hac.reachable)
        exact (show H.Adj ⟨a, ha⟩ ⟨c, hc⟩ from hac).reachable.trans (ih hc hb)
    have hH : H.Connected := (H.connected_iff_exists_forall_reachable).mpr
      ⟨⟨r, hrU⟩, fun v => lift ((hU _).mp v.property).some hrU v.property⟩
    let f : Sym2 U → Sym2 ℕ := Sym2.map (fun v => v.val.val)
    let E := T.toFinset.image (fun e => s(e.1, e.2.1))
    have hmaps : Set.MapsTo f H.edgeSet (E : Set (Sym2 ℕ)) := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a.val b.val := H.mem_edgeSet.mp he
        obtain ⟨_, w, hw | hw⟩ := graph_adj.mp hab
        · exact Finset.mem_image.mpr ⟨_, List.mem_toFinset.mpr hw, rfl⟩
        · exact Finset.mem_image.mpr ⟨_, List.mem_toFinset.mpr hw, Sym2.eq_swap⟩
    have hinj : Function.Injective f := by
      intro e e' h
      induction e using Sym2.ind with
      | _ a b =>
        induction e' using Sym2.ind with
        | _ c d =>
          simp only [f, Sym2.map_mk, Sym2.eq_iff] at h ⊢
          exact h.imp
            (fun he => ⟨Subtype.ext (Fin.ext he.1), Subtype.ext (Fin.ext he.2)⟩)
            (fun he => ⟨Subtype.ext (Fin.ext he.1), Subtype.ext (Fin.ext he.2)⟩)
    have hE := Set.ncard_le_ncard_of_injOn f hmaps hinj.injOn (Set.toFinite _)
    have hEc : E.card ≤ T.length := Finset.card_image_le.trans (List.toFinset_card_le T)
    have hV := connected_card_le hH
    rw [Set.ncard_coe_finset] at hE
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset] at hV
    omega
  -- Count the endpoints of those links. Terminal markers contribute no edge to this graph.
  let N := U.biUnion (fun v => { (label (links es) v).1, (label (links es) v).2 })
  have hN₁ {v : Fin (links es).length} (hv : v ∈ U) : (label (links es) v).1 ∈ N :=
    Finset.mem_biUnion.mpr ⟨v, hv, by simp⟩
  have hN₂ {v : Fin (links es).length} (hv : v ∈ U) : (label (links es) v).2 ∈ N :=
    Finset.mem_biUnion.mpr ⟨v, hv, by simp⟩
  let a (v : U) : N := ⟨(label (links es) v.val).1, hN₁ v.property⟩
  let b (v : U) : N := ⟨(label (links es) v.val).2, hN₂ v.property⟩
  let toU (v : ↥(U \ D)) : U := ⟨v.val, (Finset.mem_sdiff.mp v.property).1⟩
  let E := (U \ D).attach.image (fun v => s(a (toU v), b (toU v)))
  let B := SimpleGraph.fromEdgeSet (E : Set (Sym2 N))
  have across (v : U) : B.Reachable (a v) (b v) := by
    by_cases h : a v = b v
    · rw [h]
    have hnD : v.val ∉ D := by
      intro hv
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hv
      apply h
      apply Subtype.ext
      change (label (links es) v.val).1 = (label (links es) v.val).2
      rw [← hj, label_terminal]
      rfl
    have hv : v.val ∈ U \ D := Finset.mem_sdiff.mpr ⟨v.property, hnD⟩
    apply Adj.reachable
    exact (SimpleGraph.fromEdgeSet_adj _).mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨v.val, hv⟩), h⟩
  have line_adj {x y : Fin (links es).length} (h : G.Adj x y) :
      x ≠ y ∧ touches (label (links es) x) (label (links es) y) := by
    apply (emitted_adj (es := es) (k := k)).mp
    obtain ⟨hne, w, hw | hw⟩ := graph_adj.mp h
    · exact graph_adj.mpr ⟨hne, w, Or.inl (hT.subset hw)⟩
    · exact graph_adj.mpr ⟨hne, w, Or.inr (hT.subset hw)⟩
  have between {x y : U} (h : G.Adj x.val y.val) : B.Reachable (a x) (a y) := by
    rcases (line_adj h).2 with h | h | h | h
    · exact (Subtype.ext h : a x = a y) ▸ Reachable.refl _
    · rw [(Subtype.ext h : a x = b y)]
      exact (across y).symm
    · rw [← (Subtype.ext h : b x = a y)]
      exact across x
    · have he : b x = b y := Subtype.ext h
      exact (across x).trans (he.symm ▸ (across y).symm)
  have lift {x y : Fin (links es).length} (w : G.Walk x y) (hx : x ∈ U) (hy : y ∈ U) :
      B.Reachable (a ⟨x, hx⟩) (a ⟨y, hy⟩) := by
    induction w with
    | nil => exact Reachable.refl _
    | @cons x z y hxz w ih =>
      have hz := (hU _).mpr (((hU _).mp hx).trans hxz.reachable)
      exact (between (x := ⟨x, hx⟩) (y := ⟨z, hz⟩) hxz).trans (ih hz hy)
  have allReach (z : N) : B.Reachable (a ⟨r, hrU⟩) z := by
    obtain ⟨v, hv, hz⟩ := Finset.mem_biUnion.mp z.property
    have h := lift ((hU v).mp hv).some hrU hv
    rcases (show z.val = (a ⟨v, hv⟩).val ∨ z.val = (b ⟨v, hv⟩).val by simpa [a, b] using hz)
      with he | he
    · rwa [Subtype.ext he]
    · rw [Subtype.ext he]
      exact h.trans (across _)
  have hB : B.Connected :=
    (B.connected_iff_exists_forall_reachable).mpr ⟨a ⟨r, hrU⟩, allReach⟩
  have hNcard : N.card ≤ (U \ D).card + 1 := by
    have h := connected_card_le hB
    rw [Nat.card_eq_fintype_card, Fintype.card_coe] at h
    have hs : B.edgeSet ⊆ (E : Set (Sym2 N)) := by
      intro e he
      induction e using Sym2.ind with
      | _ x y => exact ((SimpleGraph.fromEdgeSet_adj _).mp (B.mem_edgeSet.mp he)).1
    have hle := Set.ncard_le_ncard hs (Set.toFinite _)
    rw [Set.ncard_coe_finset] at hle
    have hE : E.card ≤ (U \ D).card := Finset.card_image_le.trans_eq Finset.card_attach
    omega
  let S := (N.filter (fun x => x.1 = 1)).image Prod.snd
  let O := Finset.univ.image (fun j : Fin es.length => obligation j.val)
  have hO : O ⊆ N := by
    intro v hv
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    have hj : obligationIndex es j ∈ U := hDU (Finset.mem_image_of_mem _
      (Finset.mem_univ (⟨j.val + 2, by omega⟩ : Fin (es.length + 2))))
    simpa only [label_obligation, terminal] using hN₁ hj
  have hroot : root ∈ N := by
    simpa [r, label_terminal, terminal] using hN₁ hrU
  have hSc : S.card ≤ (N.filter (fun x => x.1 = 1)).card := Finset.card_image_le
  have hOc : O.card = es.length := by
    have h : Function.Injective (fun j : Fin es.length => obligation j.val) :=
      fun i j h => Fin.ext (congrArg Prod.snd h)
    dsimp [O]
    rw [Finset.card_image_of_injective _ h]
    simp
  have hdis : Disjoint (insert root O) (N.filter (fun x => x.1 = 1)) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain hv | hv := Finset.mem_insert.mp hv
    · simp [hv, root] at hv'
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      simp [obligation] at hv'
  have hrc : (insert root O).card = O.card + 1 := by
    apply Finset.card_insert_of_notMem
    intro h
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
    simp [root, obligation] at hj
  have hlower : 1 + es.length + S.card ≤ N.card := by
    have hsub : insert root O ∪ N.filter (fun x => x.1 = 1) ⊆ N := by
      exact Finset.union_subset (Finset.insert_subset_iff.mpr ⟨hroot, hO⟩)
        (Finset.filter_subset _ _)
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdis] at this
    omega
  have hsd := Finset.card_sdiff_add_card_eq_card hDU
  refine ⟨S, by unfold budget at hlen; omega, ?_⟩
  intro e he
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
  let q := obligationIndex es ⟨j, hj⟩
  have hqU : q ∈ U := hDU (Finset.mem_image_of_mem _
    (Finset.mem_univ (⟨j + 2, by omega⟩ : Fin (es.length + 2))))
  have hqr : q ≠ r := by
    intro h
    have hv := congrArg Fin.val h
    change j + 2 = 0 at hv
    omega
  obtain ⟨v, hv, hrv⟩ := adj_of_reachable_ne hqr ((hU q).mp hqU).symm
  have ht := (line_adj hv).2
  have hne := (line_adj hv).1
  rw [label_obligation es ⟨j, hj⟩] at ht
  rcases link_cases v with ⟨t, rfl⟩ | ⟨i, u, hu, hp | hp⟩
  · rw [label_terminal] at ht
    by_cases hh : t.val < 2
    · simp [touches, terminal, root, obligation, hh] at ht
    · have ht' : j = t.val - 2 := by simpa [touches, terminal, obligation, hh] using ht
      exact (hne (Fin.ext (by change j + 2 = t.val; omega))).elim
  · rw [hp] at ht
    have hij : j = i.val := by simpa [touches, terminal, port, choice, obligation] using ht
    have hmem : u ∈ S := by
      have hchoice := hN₂ ((hU _).mpr hrv)
      rw [hp] at hchoice
      exact Finset.mem_image.mpr ⟨choice u, Finset.mem_filter.mpr ⟨hchoice, rfl⟩, rfl⟩
    have hi : i = (⟨j, hj⟩ : Fin es.length) := Fin.ext hij.symm
    subst i
    rcases hu with h | h
    · exact Or.inl (h ▸ hmem)
    · exact Or.inr (h ▸ hmem)
  · simp [hp, touches, terminal, spoke, root, choice, obligation] at ht

private theorem polyTerminalLinks : PolyRaw terminalLinks := by
  unfold terminalLinks
  apply PolyRaw.cons (PolyRaw.const _)
  apply PolyRaw.cons (PolyRaw.const _)
  apply PolyRaw.listMapIdx PolyRaw.id
  exact PolyRaw.pair (PolyRaw.pair (PolyRaw.const 2) (PolyRaw.snd.comp PolyRaw.snd))
    (PolyRaw.pair (PolyRaw.const 2) (PolyRaw.snd.comp PolyRaw.snd))

private theorem polyOtherLinks : PolyRaw otherLinks := by
  unfold otherLinks
  apply PolyRaw.listFlatMapIdx PolyRaw.id
  let α := List (ℕ × ℕ) × ((ℕ × ℕ) × ℕ)
  have hidx : PolyRaw (fun p : α => p.2.2) := PolyRaw.snd.comp PolyRaw.snd
  have ha : PolyRaw (fun p : α => p.2.1.1) := PolyRaw.snd.comp (PolyRaw.fst.comp PolyRaw.fst)
  have hb : PolyRaw (fun p : α => p.2.1.2) := PolyRaw.snd.comp (PolyRaw.fst.comp PolyRaw.snd)
  have hport {f : α → ℕ} (hf : PolyRaw f) : PolyRaw (fun p => port p.2.2 (f p)) :=
    (PolyRaw.pair (PolyRaw.pair (PolyRaw.const 2) hidx) (PolyRaw.pair (PolyRaw.const 1) hf))
  have hspoke {f : α → ℕ} (hf : PolyRaw f) : PolyRaw (fun p => spoke (f p)) :=
    PolyRaw.pair (PolyRaw.const root) (PolyRaw.pair (PolyRaw.const 1) hf)
  exact (hport ha).cons ((hport hb).cons ((hspoke ha).cons ((hspoke hb).singleton)))

private theorem polyNodeEq {α : Type} [BitstringEncoding α] {f g : α → Node}
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw (fun p => decide (f p = g p)) := by
  have h₁ := ((hf.comp PolyRaw.fst).pair (hg.comp PolyRaw.fst)).comp PolyRaw.natEq
  have h₂ := ((hf.comp PolyRaw.snd).pair (hg.comp PolyRaw.snd)).comp PolyRaw.natEq
  exact (PolyRaw.boolOp (· && ·) h₁ h₂).congr fun p => by simp [Prod.ext_iff]

private theorem polyEmitted : PolyRaw emitted := by
  unfold emitted
  apply PolyRaw.listFlatMap (PolyRaw.zipIdx (δ := Link))
  apply PolyRaw.listFlatMap (PolyRaw.fst.comp (PolyRaw.zipIdx (δ := Link)))
  let α := (List Link × (Link × ℕ)) × (Link × ℕ)
  have ha : PolyRaw (fun p : α => p.1.2) := PolyRaw.fst.comp PolyRaw.snd
  have hb : PolyRaw (fun p : α => p.2) := PolyRaw.snd
  have ha₁ := ha.comp (PolyRaw.fst.comp (PolyRaw.fst (α := Node) (β := Node)))
  have ha₂ := ha.comp (PolyRaw.fst.comp (PolyRaw.snd (α := Node) (β := Node)))
  have hb₁ := hb.comp (PolyRaw.fst.comp (PolyRaw.fst (α := Node) (β := Node)))
  have hb₂ := hb.comp (PolyRaw.fst.comp (PolyRaw.snd (α := Node) (β := Node)))
  have ht := PolyRaw.boolOp (· || ·) (polyNodeEq ha₁ hb₁)
    (PolyRaw.boolOp (· || ·) (polyNodeEq ha₁ hb₂)
      (PolyRaw.boolOp (· || ·) (polyNodeEq ha₂ hb₁) (polyNodeEq ha₂ hb₂)))
  have hi := ha.comp (PolyRaw.snd (α := Link) (β := ℕ))
  have hj := hb.comp (PolyRaw.snd (α := Link) (β := ℕ))
  have hl := (hi.pair hj).comp PolyRaw.natLt
  refine (PolyRaw.ite (PolyRaw.boolOp (· && ·) hl ht)
    ((hi.pair (hj.pair (PolyRaw.const (1 : ℕ)))).singleton) PolyRaw.nil).congr fun p => ?_
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, touches]
  let P := p.1.2.2 < p.2.2 ∧
    (p.1.2.1.1 = p.2.1.1 ∨ p.1.2.1.1 = p.2.1.2 ∨
      p.1.2.1.2 = p.2.1.1 ∨ p.1.2.1.2 = p.2.1.2)
  exact congrArg (fun d : Decidable P => @ite (List Triple) P d [(p.1.2.2, p.2.2, 1)] [])
    (Subsingleton.elim _ _)

private abbrev CoverInput := ℕ × List (ℕ × ℕ) × ℕ × ℕ

private def rejected : SteinerTreeInstance := (0, [], [], 0)

private def convert (p : CoverInput) : SteinerTreeInstance :=
  if p.2.2.1 ≤ p.1 then output p.2.1 p.2.2.1 else rejected

private theorem polyConvert : PolyRaw convert := by
  have hes : PolyRaw (fun p : CoverInput => p.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have hk : PolyRaw (fun p : CoverInput => p.2.2.1) :=
    PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst)
  have hn : PolyRaw (fun p : CoverInput => p.1) := PolyRaw.fst
  have hds := hes.comp (polyTerminalLinks.append polyOtherLinks)
  have hcount := hds.comp PolyRaw.length
  have hE := hds.comp polyEmitted
  have hterms := hes.comp (polyTerminalLinks.comp PolyRaw.rangeLength)
  have hsize := hes.comp PolyRaw.length
  have hadd : PolyRaw (fun p : ℕ × ℕ => p.1 + p.2) := BinaryNatArith.natAdd_raw
  have hbudget := ((((hsize.pair hsize).comp hadd).pair hk).comp hadd).comp PolyRaw.succ
  have h := PolyRaw.ite ((hk.pair hn).comp BinaryNatArith.natLe_raw)
    (hcount.pair (hE.pair (hterms.pair hbudget))) (PolyRaw.const rejected)
  exact h.congr fun p => by simp [convert, output, links, budget]

private def reduction (x : List Bool) : SteinerTreeInstance :=
  (bitDecode (α := CoverInput) (cliqueToDensest x)).elim rejected convert

private theorem polyReduction : IsPolyTime reduction := by
  have hp := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hc := polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list hp) hp)
  have hd := FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
    (FrameLoop.polyDecodable_prod
      (FrameLoop.polyDecodable_list
        (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat))
      (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat))
  exact CliqueReduction.isPolyTime_cliqueToDensest.comp (PolyRaw.decodeElim hc hd polyConvert _)

private theorem cover_iff {n k : ℕ} {bits : List Bool}
    (hbits : bits.length = (pairs n).length) (hk : k ≤ n) :
    (∃ s : Finset (Fin n), s.card = k ∧ (toGraph n bits).IsVertexCover (s : Set (Fin n))) ↔
      Covers (edgesOfBits n bits) k := by
  classical
  constructor
  · rintro ⟨s, hs, h⟩
    refine ⟨s.image Fin.val, Finset.card_image_le.trans hs.le, ?_⟩
    rintro ⟨u, v⟩ he
    obtain ⟨huv, hv⟩ := CliqueCorrect.edge_increasing he
    let a : Fin n := ⟨u, huv.trans hv⟩
    let b : Fin n := ⟨v, hv⟩
    have hab : (toGraph n bits).Adj a b :=
      ⟨fun e => huv.ne (congrArg Fin.val e), (CliqueCorrect.mem_edges hbits huv hv).mp he⟩
    exact (h hab).imp (Finset.mem_image_of_mem _) (Finset.mem_image_of_mem _)
  · rintro ⟨s, hs, h⟩
    let t := Finset.univ.filter (fun v : Fin n => v.val ∈ s)
    have hsub : t.image Fin.val ⊆ s := by simp [t, Finset.subset_iff]
    have ht := (Finset.card_le_card hsub).trans hs
    rw [Finset.card_image_of_injective _ Fin.val_injective] at ht
    obtain ⟨q, htq, -, hq⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ t) ht (by simpa using hk)
    refine ⟨q, hq, ?_⟩
    intro a b hab
    have hit {i j : Fin n} (hij : i.val < j.val) (hg : (toGraph n bits).Adj i j) :
        i ∈ q ∨ j ∈ q := by
      have he := (CliqueCorrect.mem_edges hbits hij j.isLt).mpr hg.2
      exact (h _ he).imp (fun hi => htq (by simp [t, hi])) (fun hj => htq (by simp [t, hj]))
    rcases lt_or_gt_of_ne (fun he : a.val = b.val => hab.ne (Fin.ext he)) with he | he
    · exact hit he hab
    · exact (hit he hab.symm).symm

private theorem rejected_dec : steinerTreeClawFreeDec (bitEncode rejected) = false := by
  simp [steinerTreeClawFreeDec, bitDecode_bitEncode, WellFormed, rejected]

private theorem reduction_correct (x : List Bool) :
    vertexCoverDec x = steinerTreeClawFreeDec (bitEncode (reduction x)) := by
  cases hx : decodeKG x with
  | none =>
    rw [reduction, cliqueToDensest, hx]
    exact (kgDec_of_decodeKG_eq_none hx).trans rejected_dec.symm
  | some t =>
    obtain ⟨k, n, bits⟩ := t
    rw [reduction, cliqueToDensest, hx, decodeKG_eq_some_iff.mp hx]
    apply Bool.eq_iff_iff.mpr
    rw [vertexCoverDec, kgDec_encodeKG_eq_true]
    by_cases hb : bits.length = (pairs n).length
    · simp only [hb, true_and, ite_true, bitDecode_bitEncode, Option.elim_some, convert]
      by_cases hk : k ≤ n
      · simp only [hk, ite_true, steinerTreeClawFreeDec, bitDecode_bitEncode, decide_eq_true_eq,
          output_wellFormed, true_and]
        exact (cover_iff hb hk).trans ⟨feasible_of_cover, cover_of_feasible⟩
      · simp only [hk, ite_false, rejected_dec, Bool.false_eq_true, iff_false]
        rintro ⟨s, hs, -⟩
        exact hk (hs ▸ (by simpa using Finset.card_le_univ s))
    · have hnone : bitDecode (α := CoverInput) [] = none := rfl
      simp [hb, hnone, rejected_dec]

/-- **SAT reduces to STEINER TREE IN GRAPHS (unit weights) for claw-free graphs.** The reduction
is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Bodlaender, Brettell, Johnson, Paesani, Paulusma and van
Leeuwen (2021), Lemma 8. -/
public theorem satDec_polyManyOneRed_steinerTreeClawFree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec steinerTreeClawFreeDec
    := by
  apply ((satDec_polyManyOneRed_cliqueDec.trans cliqueDec_polyManyOneRed_indSetDec).trans
    indSetDec_polyManyOneRed_vertexCoverDec).trans
  exact ⟨fun x => bitEncode (reduction x),
    polyReduction.comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode,
    reduction_correct⟩

end MetaMathlibExt.Complexity.NPComplete.SteinerTreeClawFree
