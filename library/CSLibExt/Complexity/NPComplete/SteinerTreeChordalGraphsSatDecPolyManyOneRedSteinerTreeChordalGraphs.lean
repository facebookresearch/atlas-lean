/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.SteinerTreeDefs
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.List.Enum

/-!
# SAT reduces to unit-weight Steiner tree on chordal graphs

The reduction from SAT proceeds through vertex cover. Its split graph has a clique containing
a root and one vertex for each possible input position. Each input edge contributes a terminal
adjacent to its endpoints, and an extra leaf at the root keeps the budget positive. A cover
connects the terminals through the root. Conversely, the component containing the root has at
most one more vertex than the number of selected edges. Removing its terminals leaves a cover
within budget.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SteinerTreeChordalGraphs

open MetaMathlibExt.Complexity.NPComplete.SteinerTree (SteinerTreeInstance SteinerTreeFeasible)

/-- Well-formedness of an instance: it is a well-formed STEINER TREE IN GRAPHS instance, every
edge has weight `1`, its graph is chordal (no induced cycle of length at least `4`), it has at
least one vertex, and `K` is positive. -/
def WellFormed (i : SteinerTreeInstance) : Prop :=
  SteinerTree.WellFormed i ∧ (∀ e ∈ i.2.1, e.2.2 = 1) ∧
    (∀ k, 4 ≤ k → ¬ (SimpleGraph.cycleGraph k).IsIndContained (SteinerTree.Graph i i.2.1)) ∧
      0 < i.1 ∧ 0 < i.2.2.2

open Classical in
/-- STEINER TREE IN GRAPHS with unit weights on chordal graphs as a decision problem over
bitstrings. -/
noncomputable def steinerTreeChordalGraphsDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := SteinerTreeInstance) x with
  | some i => decide (WellFormed i ∧ SteinerTreeFeasible i)
  | none => false

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.DensestKSubgraph.Internal
open SimpleGraph

private abbrev Link := ℕ × ℕ × ℕ

private def cliqueLinks (vs : List ℕ) : List Link :=
  (((vs ×ˢ vs) : List (ℕ × ℕ)).filter fun p => decide (p.1 < p.2)).map fun p => (p.1, p.2, 1)

private def branches (n : ℕ) (es : List (ℕ × ℕ)) : List Link :=
  (0, n + 1, 1) :: es.zipIdx.flatMap fun (e, j) =>
    [(e.1 + 1, n + 2 + j, 1), (e.2 + 1, n + 2 + j, 1)]

private def terminals (n m : ℕ) : List ℕ :=
  0 :: (List.range (m + 1)).map (fun j => n + 1 + j)

private def gadget (n k : ℕ) (es : List (ℕ × ℕ)) : SteinerTreeInstance :=
  (n + 2 + es.length, cliqueLinks (List.range (n + 1)) ++ branches n es,
    terminals n es.length, es.length + 1 + k)

private def Ordered (n : ℕ) (es : List (ℕ × ℕ)) : Prop :=
  ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n

private theorem mem_cliqueLinks {vs : List ℕ} {a b w : ℕ} :
    (a, b, w) ∈ cliqueLinks vs ↔ a ∈ vs ∧ b ∈ vs ∧ a < b ∧ w = 1 := by
  simp only [cliqueLinks, List.mem_map, Prod.exists, List.mem_filter, List.mem_product,
    decide_eq_true_eq, Prod.mk.injEq]
  grind

private theorem mem_branches {n : ℕ} {es : List (ℕ × ℕ)} {a b w : ℕ} :
    (a, b, w) ∈ branches n es ↔
      (a = 0 ∧ b = n + 1 ∧ w = 1) ∨
        ∃ j, ∃ hj : j < es.length,
          (a = es[j].1 + 1 ∨ a = es[j].2 + 1) ∧ b = n + 2 + j ∧ w = 1 := by
  simp only [branches, List.mem_cons, List.mem_flatMap, List.exists_mem_zipIdx',
    List.not_mem_nil, or_false, Prod.mk.injEq]
  apply or_congr_right
  constructor
  · rintro ⟨j, hj, hp | hp⟩
    · exact ⟨j, hj, .inl hp.1, hp.2⟩
    · exact ⟨j, hj, .inr hp.1, hp.2⟩
  · rintro ⟨j, hj, ha | ha, hb, hw⟩
    · exact ⟨j, hj, .inl ⟨ha, hb, hw⟩⟩
    · exact ⟨j, hj, .inr ⟨ha, hb, hw⟩⟩

private theorem link_ordered {n k : ℕ} {es : List (ℕ × ℕ)} (h : Ordered n es)
    {e : Link} (he : e ∈ (gadget n k es).2.1) :
    e.1 < e.2.1 ∧ e.2.1 < (gadget n k es).1 ∧ e.2.2 = 1 := by
  rcases e with ⟨a, b, w⟩
  rcases List.mem_append.mp he with hc | hb
  · rcases mem_cliqueLinks.mp hc with ⟨_, hb, hab, rfl⟩
    have := List.mem_range.mp hb
    change a < b ∧ b < n + 2 + es.length ∧ 1 = 1
    exact ⟨hab, by omega, rfl⟩
  · rcases mem_branches.mp hb with ⟨rfl, rfl, rfl⟩ | ⟨j, hj, ha, rfl, rfl⟩
    · change 0 < n + 1 ∧ n + 1 < n + 2 + es.length ∧ 1 = 1
      omega
    · have ho := h es[j] (List.getElem_mem hj)
      change a < n + 2 + j ∧ n + 2 + j < n + 2 + es.length ∧ 1 = 1
      rcases ha with ha | ha <;> omega

private theorem adj_iff_link {i : SteinerTreeInstance} {T : List Link}
    {a b : Fin i.1} :
    (SteinerTree.Graph i T).Adj a b ↔
      a ≠ b ∧ ∃ w, (a.val, b.val, w) ∈ T ∨ (b.val, a.val, w) ∈ T := by
  simp only [SteinerTree.Graph, edgeGraph, SimpleGraph.fromRel_adj, List.mem_map]
  constructor
  · rintro ⟨hne, ⟨⟨u, v, w⟩, h, he⟩ | ⟨⟨u, v, w⟩, h, he⟩⟩ <;>
      simp only [Prod.mk.injEq] at he <;> aesop
  · rintro ⟨hne, w, h | h⟩
    · exact ⟨hne, Or.inl ⟨_, h, rfl⟩⟩
    · exact ⟨hne, Or.inr ⟨_, h, rfl⟩⟩

private theorem adjacent_of_link {i : SteinerTreeInstance} {T : List Link}
    {a b : Fin i.1} (hab : a.val < b.val) (h : (a.val, b.val, 1) ∈ T) :
    (SteinerTree.Graph i T).Adj a b :=
  adj_iff_link.mpr ⟨fun he => hab.ne (congrArg Fin.val he), 1, Or.inl h⟩

private theorem mem_terminals {a n m : ℕ} :
    a ∈ terminals n m ↔ a = 0 ∨ n + 1 ≤ a ∧ a < n + 2 + m := by
  simp only [terminals, List.mem_cons, List.mem_map, List.mem_range]
  constructor
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨by omega, by omega⟩
  · rintro (rfl | ⟨ha, hb⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨a - (n + 1), by omega, by omega⟩

private theorem nodup_cliqueLinks {vs : List ℕ} (h : vs.Nodup) :
    (cliqueLinks vs).Nodup := by
  refine List.Nodup.map ?_ ((h.product h).filter _)
  intro a b hab
  exact Prod.ext (congrArg (fun e : Link => e.1) hab) (congrArg (fun e : Link => e.2.1) hab)

private theorem nodup_branches {n : ℕ} {es : List (ℕ × ℕ)} (h : Ordered n es) :
    (branches n es).Nodup := by
  let row (p : (ℕ × ℕ) × ℕ) : List Link :=
    [(p.1.1 + 1, n + 2 + p.2, 1), (p.1.2 + 1, n + 2 + p.2, 1)]
  have tag {p e} (he : e ∈ row p) : e.2.1 = n + 2 + p.2 := by
    rcases List.mem_cons.mp he with rfl | ht
    · rfl
    · obtain rfl := List.mem_singleton.mp ht
      rfl
  change ((0, n + 1, 1) :: es.zipIdx.flatMap row).Nodup
  rw [List.nodup_cons, List.nodup_flatMap]
  refine ⟨?_, ?_, ?_⟩
  · intro hh
    obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hh
    have he : n + 1 = n + 2 + p.2 := tag hp
    omega
  · rw [List.forall_mem_zipIdx']
    intro j hj
    have he := (h _ (List.getElem_mem hj)).1
    simp [row, he.ne]
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij v hv hw
    have a := tag hv
    have b := tag hw
    simp only [List.getElem_zipIdx, Nat.zero_add] at a b
    omega

private theorem no_cycle_of_split {N n : ℕ} (G : SimpleGraph (Fin N))
    (hc : ∀ a b : Fin N, a.val ≤ n → b.val ≤ n → a ≠ b → G.Adj a b)
    (hi : ∀ a b : Fin N, G.Adj a b → a.val ≤ n ∨ b.val ≤ n) :
    ∀ t, 4 ≤ t → ¬ (cycleGraph t).IsIndContained G := by
  intro t ht ⟨f⟩
  obtain ⟨r, rfl⟩ : ∃ r, t = r + 4 := ⟨t - 4, by omega⟩
  have step (i : Fin (r + 4)) : G.Adj (f i) (f (i + 1)) :=
    f.map_rel_iff.mpr (cycleGraph_adj.mpr (.inr (add_sub_cancel_left i 1)))
  have skip (i : Fin (r + 4)) : ¬ ((f i).val ≤ n ∧ (f (i + 2)).val ≤ n) := by
    intro ⟨ha, hb⟩
    have h₂ : (2 : Fin (r + 4)) ≠ 0 := ne_of_beq_false rfl
    have ne : i ≠ i + 2 := by simpa using h₂
    have edge := cycleGraph_adj.mp (f.map_rel_iff.mp (hc _ _ ha hb (f.injective.ne ne)))
    rcases edge with h | h
    · have eq : i = i + (1 + 2) := (sub_eq_iff_eq_add.mp h).trans (by ac_rfl)
      have nz : (1 + 2 : Fin (r + 4)) ≠ 0 := ne_of_beq_false rfl
      exact nz (by simpa using eq)
    · have h₂₁ : (2 : Fin (r + 4)) ≠ 1 := ne_of_beq_false rfl
      exact h₂₁ (by simpa using h)
  have middle (i : Fin (r + 4)) : (f (i + 1)).val ≤ n := by
    by_contra h
    have a := (hi _ _ (step i)).resolve_right h
    have b := (hi _ _ (step (i + 1))).resolve_left h
    have two : (1 + 1 : Fin (r + 4)) = 2 := rfl
    exact skip i ⟨a, by simpa only [add_assoc, two] using b⟩
  have allLow (i : Fin (r + 4)) : (f i).val ≤ n := by simpa using middle (i - 1)
  exact skip 0 ⟨allLow _, allLow _⟩

private theorem first_le {n k : ℕ} {es : List (ℕ × ℕ)} (h : Ordered n es)
    {a b w : ℕ} (hm : (a, b, w) ∈ (gadget n k es).2.1) : a ≤ n := by
  rcases List.mem_append.mp hm with hc | hb
  · exact Nat.le_of_lt_succ (List.mem_range.mp (mem_cliqueLinks.mp hc).1)
  · rcases mem_branches.mp hb with ⟨rfl, _, _⟩ | ⟨j, hj, ha, _, _⟩
    · omega
    · have ho := h es[j] (List.getElem_mem hj)
      rcases ha with ha | ha <;> omega

private theorem wellFormed_gadget {n k : ℕ} {es : List (ℕ × ℕ)} (h : Ordered n es) :
    WellFormed (gadget n k es) := by
  have hn : (gadget n k es).2.1.Nodup := by
    apply List.nodup_append'.mpr
    refine ⟨nodup_cliqueLinks List.nodup_range, nodup_branches h, ?_⟩
    rintro ⟨a, b, w⟩ hc hb
    have hb' := List.mem_range.mp (mem_cliqueLinks.mp hc).2.1
    rcases mem_branches.mp hb with ⟨_, rfl, _⟩ | ⟨j, _, _, rfl, _⟩ <;> omega
  refine ⟨⟨hn, ?_, ?_, ?_, ?_⟩, fun e he => (link_ordered (k := k) h he).2.2,
    ?_, by simp [gadget], by simp [gadget]⟩
  · intro e he
    obtain ⟨h₁, h₂, h₃⟩ := link_ordered (k := k) h he
    exact ⟨h₁.trans h₂, h₂, h₁.ne, by omega⟩
  · rintro ⟨a, b, w⟩ he ⟨c, d, z⟩ hf (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · have he' : w = 1 := (link_ordered (k := k) h he).2.2
      have hf' : z = 1 := (link_ordered (k := k) h hf).2.2
      simp [he', hf']
    · exact ((link_ordered (k := k) h he).1.asymm (link_ordered (k := k) h hf).1).elim
  · rw [gadget, terminals, List.nodup_cons]
    exact ⟨by simp, List.nodup_range.map (fun a b h => Nat.add_left_cancel h)⟩
  · intro t ht
    change t < n + 2 + es.length
    rcases mem_terminals.mp ht with rfl | ht <;> omega
  · apply no_cycle_of_split _ (n := n)
    · intro a b ha hb hn
      have hv : a.val ≠ b.val := fun e => hn (Fin.ext e)
      rcases lt_or_gt_of_ne hv with hlt | hlt
      · apply adjacent_of_link hlt
        exact List.mem_append_left _ (mem_cliqueLinks.mpr
          ⟨List.mem_range.mpr (by omega), List.mem_range.mpr (by omega), hlt, rfl⟩)
      · apply SimpleGraph.Adj.symm
        apply adjacent_of_link hlt
        exact List.mem_append_left _ (mem_cliqueLinks.mpr
          ⟨List.mem_range.mpr (by omega), List.mem_range.mpr (by omega), hlt, rfl⟩)
    · intro a b ha
      obtain ⟨_, w, he | he⟩ := adj_iff_link.mp ha
      · exact Or.inl (first_le (k := k) h he)
      · exact Or.inr (first_le (k := k) h he)

private theorem weight_sublist {i : SteinerTreeInstance} (hw : WellFormed i)
    {T : List Link} (ht : T.Sublist i.2.1) : (T.map fun e => e.2.2).sum = T.length := by
  have eq := List.map_congr_left (l := T) (g := fun _ => (1 : ℕ))
    (fun e he => hw.2.1 e (ht.subset he))
  rw [eq]
  simp [List.map_const']

private def Covers (S : Finset ℕ) (es : List (ℕ × ℕ)) : Prop :=
  ∀ e ∈ es, e.1 ∈ S ∨ e.2 ∈ S

private theorem connect_cover {n k : ℕ} {es : List (ℕ × ℕ)} (ho : Ordered n es)
    {S : Finset ℕ} (hs : S.card ≤ k) (cover : Covers S es) :
    SteinerTreeFeasible (gadget n k es) := by
  classical
  let i := gadget n k es
  have hw := wellFormed_gadget (k := k) ho
  let pick (e : ℕ × ℕ) := if e.1 ∈ S then e.1 else e.2
  have hp (e) (he : e ∈ es) : pick e ∈ S ∧ pick e < n := by
    obtain ⟨hlt, hn⟩ := ho e he
    dsimp [pick]
    split <;> grind [Covers]
  let rootEdge (v : ℕ) : Link := (0, v + 1, 1)
  let spoke (ej : (ℕ × ℕ) × ℕ) : Link := (pick ej.1 + 1, n + 2 + ej.2, 1)
  let wanted := S.toList.map rootEdge ++ (0, n + 1, 1) :: es.zipIdx.map spoke
  let T := i.2.1.filter fun e => decide (e ∈ wanted)
  have ht : T.Sublist i.2.1 := List.filter_sublist
  have inT {e : Link} (ha : e ∈ i.2.1) (hb : e ∈ wanted) : e ∈ T :=
    List.mem_filter.mpr ⟨ha, decide_eq_true hb⟩
  have hlen : T.length ≤ wanted.length := by
    rw [← List.toFinset_card_of_nodup (hw.1.1.sublist ht)]
    apply le_trans (Finset.card_le_card (t := wanted.toFinset) ?_) (List.toFinset_card_le _)
    intro e he
    exact List.mem_toFinset.mpr (of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp he)).2)
  let root : Fin i.1 := ⟨0, hw.2.2.2.1⟩
  have rootPath (v : ℕ) (hv : v ∈ S) (hvn : v < n) :
      (SteinerTree.Graph i T).Reachable root ⟨v + 1, by dsimp [i, gadget]; omega⟩ := by
    apply SimpleGraph.Adj.reachable
    apply adjacent_of_link (by change 0 < v + 1; omega)
    apply inT
    · apply List.mem_append_left
      change (0, v + 1, 1) ∈ cliqueLinks (List.range (n + 1))
      exact mem_cliqueLinks.mpr ⟨by simp, List.mem_range.mpr (by omega), by omega, rfl⟩
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨v, Finset.mem_toList.mpr hv, rfl⟩)
  have reach (v : ℕ) (hv : v ∈ i.2.2.1) (hv' : v < i.1) :
      (SteinerTree.Graph i T).Reachable root ⟨v, hv'⟩ := by
    rcases mem_terminals.mp hv with rfl | ⟨hlo, hup⟩
    · exact Reachable.refl _
    by_cases hleaf : v = n + 1
    · subst v
      apply Adj.reachable
      apply adjacent_of_link (by change 0 < n + 1; omega)
      exact inT (List.mem_append_right _ (.head _)) (List.mem_append_right _ (.head _))
    let j := v - (n + 2)
    have hj : j < es.length := by dsimp [j]; omega
    have hvj : v = n + 2 + j := by dsimp [j]; omega
    have pe := hp es[j] (List.getElem_mem hj)
    apply (rootPath _ pe.1 pe.2).trans
    apply Adj.reachable
    apply adjacent_of_link (by change pick es[j] + 1 < v; omega)
    apply inT
    · apply List.mem_append_right
      apply mem_branches.mpr
      exact .inr ⟨j, hj, by dsimp [pick]; split <;> simp, hvj, rfl⟩
    · apply List.mem_append_right
      apply List.mem_cons_of_mem
      exact List.mem_map.mpr ⟨(es[j], j), List.mem_iff_getElem.mpr
        ⟨j, by simpa using hj, by simp⟩, by simp [spoke, hvj]⟩
  refine ⟨T, ht, ?_, hw.1.2.2.2.2, fun a ha ha' b hb hb' =>
    (reach a ha ha').symm.trans (reach b hb hb')⟩
  rw [weight_sublist hw ht]
  change T.length ≤ es.length + 1 + k
  simp [wanted] at hlen
  omega

open Classical in
private theorem component_bound {i : SteinerTreeInstance} {T : List Link}
    (C : (SteinerTree.Graph i T).ConnectedComponent) (hpos : 0 < i.1) :
    C.supp.toFinset.card ≤ T.length + 1 := by
  classical
  let G := SteinerTree.Graph i T
  let vertex (a : ℕ) : Fin i.1 := ⟨a % i.1, Nat.mod_lt _ hpos⟩
  let edge (e : Link) := s(vertex e.1, vertex e.2.1)
  have sub : G.edgeFinset ⊆ T.toFinset.image edge := by
    intro e
    induction e using Sym2.inductionOn with
    | _ a b =>
      intro hab
      have h : G.Adj a b := mem_edgeFinset.mp hab
      obtain ⟨_, w, h | h⟩ := adj_iff_link.mp h
      · refine Finset.mem_image.mpr ⟨_, List.mem_toFinset.mpr h, ?_⟩
        simp [edge, vertex, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt]
      · refine Finset.mem_image.mpr ⟨_, List.mem_toFinset.mpr h, ?_⟩
        simp [edge, vertex, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt, Sym2.eq_swap]
  have he := (Finset.card_le_card sub).trans (Finset.card_image_le.trans (List.toFinset_card_le T))
  have h₁ : Nat.card C.toSimpleGraph.edgeSet ≤ Nat.card G.edgeSet :=
    Nat.card_le_card_of_injective _ (Embedding.induce (G := G) C.supp).mapEdgeSet.injective
  have h₂ := C.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
  have hv : C.supp.toFinset.card = Nat.card C :=
    (Set.toFinset_card C.supp).trans Nat.card_eq_fintype_card.symm
  rw [hv]
  rw [edgeFinset_card, ← Nat.card_eq_fintype_card] at he
  omega

private theorem extract_cover {n k : ℕ} {es : List (ℕ × ℕ)} (ho : Ordered n es)
    (hf : SteinerTreeFeasible (gadget n k es)) :
    ∃ S : Finset ℕ, S.card ≤ k ∧ Covers S es := by
  classical
  let i := gadget n k es
  let G := SteinerTree.Graph i
  have hw := wellFormed_gadget (k := k) ho
  obtain ⟨T, hT, cost, bounds, conn⟩ := hf
  let root : Fin i.1 := ⟨0, hw.2.2.2.1⟩
  let C := (G T).connectedComponentMk root
  let B := C.supp.toFinset.image Fin.val
  let R := (terminals n es.length).toFinset
  have rootMem : 0 ∈ i.2.2.1 := List.Mem.head _
  have term (v : ℕ) (hv : v ∈ terminals n es.length) : (⟨v, bounds v hv⟩ : Fin i.1) ∈ C.supp :=
    ConnectedComponent.sound (conn v hv _ 0 rootMem _)
  have sub : R ⊆ B := by
    intro v hv
    exact Finset.mem_image.mpr ⟨_, Set.mem_toFinset.mpr (term v (List.mem_toFinset.mp hv)), rfl⟩
  let S := (B \ R).image (fun a => a - 1)
  refine ⟨S, ?_, ?_⟩
  · have hR : R.card = es.length + 2 := by
      change (terminals n es.length).toFinset.card = _
      have nd : (terminals n es.length).Nodup := hw.1.2.2.2.1
      rw [List.toFinset_card_of_nodup nd]
      simp [terminals]
    have hB := (Finset.card_image_le (s := C.supp.toFinset) (f := Fin.val)).trans
      (component_bound C hw.2.2.2.1)
    have hS : S.card ≤ (B \ R).card := Finset.card_image_le
    have count := Finset.card_sdiff_add_card_eq_card sub
    rw [weight_sublist hw hT] at cost
    change T.length ≤ es.length + 1 + k at cost
    change B.card ≤ T.length + 1 at hB
    omega
  · intro e he
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
    let v := n + 2 + j
    have hv : v ∈ terminals n es.length := mem_terminals.mpr (.inr ⟨by dsimp [v]; omega,
      by dsimp [v]; omega⟩)
    let t : Fin i.1 := ⟨v, bounds _ hv⟩
    have ne : t ≠ root := by
      intro eq
      have h := congrArg Fin.val eq
      dsimp [t, root, v] at h
      omega
    have rt : (G T).Reachable t root := conn _ hv _ 0 rootMem _
    obtain ⟨u, hau⟩ := (G T).mem_support.mp (mem_support_of_reachable ne rt)
    have huB : u.val ∈ B := Finset.mem_image.mpr ⟨u, Set.mem_toFinset.mpr
      (C.mem_supp_of_adj_mem_supp (term _ hv) hau), rfl⟩
    have endpoint {a b w : ℕ} (hh : (a, b, w) ∈ i.2.1) (hb : b = v) :
        a = es[j].1 + 1 ∨ a = es[j].2 + 1 := by
      rcases List.mem_append.mp hh with hc | hh
      · have := List.mem_range.mp (mem_cliqueLinks.mp hc).2.1
        dsimp [v] at hb; omega
      · rcases mem_branches.mp hh with hh | ⟨l, hl, ha, hb', _⟩
        · obtain ⟨_, hb', _⟩ := hh
          dsimp [v] at hb; omega
        · obtain rfl : l = j := by dsimp [v] at hb; omega
          exact ha
    obtain ⟨_, w, ha | ha⟩ := adj_iff_link.mp hau
    · have hle : v ≤ n := first_le (k := k) ho (hT.subset ha)
      dsimp [v] at hle
      omega
    · have ha' := endpoint (hT.subset ha) rfl
      have hh := ho es[j] (List.getElem_mem hj)
      have huR : u.val ∉ R := by
        intro h
        have h' := mem_terminals.mp (List.mem_toFinset.mp h)
        rcases ha' with h | h <;> omega
      have hm : u.val - 1 ∈ S := Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨huB, huR⟩)
      rcases ha' with h | h
      · exact .inl (by simpa [h] using hm)
      · exact .inr (by simpa [h] using hm)

private theorem poly_cliqueLinks : PolyRaw cliqueLinks := by
  let ps (l : List ℕ) := l.product l
  have prod : PolyRaw ps := PolyRaw.listFlatMap (f := fun l a => l.map (a, ·)) PolyRaw.id
    (PolyRaw.listMap (f := fun p b => (p.2, b)) PolyRaw.fst
      ((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd))
  let emit (p : ℕ × ℕ) : List Link := if p.1 < p.2 then [(p.1, p.2, 1)] else []
  have hp : PolyRaw emit := by
    simpa [emit] using PolyRaw.ite PolyRaw.natLt
      (PolyRaw.singleton (PolyRaw.fst.pair (PolyRaw.snd.pair (PolyRaw.const 1)))) PolyRaw.nil
  have eq (l : List (ℕ × ℕ)) : l.flatMap emit =
      (l.filter fun p => decide (p.1 < p.2)).map fun p => (p.1, p.2, 1) := by
    induction l with
    | nil => rfl
    | cons a l ih => by_cases h : a.1 < a.2 <;> simp [emit, h, ih]
  exact (PolyRaw.listFlatMap (f := fun _ p => emit p) prod (PolyRaw.snd.comp hp)).congr
    (fun l => eq (ps l))

private abbrev Input := List Bool × ℕ × List (ℕ × ℕ) × ℕ × ℕ

private def output (p : Input) : SteinerTreeInstance :=
  if p.2.1 < p.2.2.2.1 then (0, [], [], 0) else
    gadget p.1.length p.2.2.2.1 p.2.2.1

private theorem poly_output : PolyRaw output := by
  let n (p : Input) := p.1.length
  let es (p : Input) := p.2.2.1
  let k (p : Input) := p.2.2.2.1
  have hn : PolyRaw n := PolyRaw.fst.comp PolyRaw.length
  have he : PolyRaw es := PolyRaw.snd.comp PolyRaw.snd_fst
  have hk : PolyRaw k := PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.snd_fst)
  have hm := he.comp PolyRaw.length
  have rangeSucc {α : Type} [BitstringEncoding α] {f : Input → List α} (h : PolyRaw f) :
      PolyRaw (fun p => List.range ((f p).length + 1)) := by
    simpa [List.range_succ] using (h.comp PolyRaw.rangeLength).append
      (PolyRaw.singleton (h.comp PolyRaw.length))
  have hc := (rangeSucc (PolyRaw.fst : PolyRaw (fun p : Input => p.1))).comp poly_cliqueLinks
  let D := Input × ((ℕ × ℕ) × ℕ)
  have end₁ : PolyRaw (fun p : D => p.2.1.1 + 1) :=
    ((PolyRaw.snd.comp PolyRaw.fst).comp PolyRaw.fst).comp PolyRaw.succ
  have end₂ : PolyRaw (fun p : D => p.2.1.2 + 1) :=
    ((PolyRaw.snd.comp PolyRaw.fst).comp PolyRaw.snd).comp PolyRaw.succ
  have dest : PolyRaw (fun p : D => n p.1 + 2 + p.2.2) :=
    ((PolyRaw.fst.comp hn).natAdd (PolyRaw.const 2)).natAdd PolyRaw.snd_snd
  have tailEdges := PolyRaw.listFlatMapIdx (f := fun p ej =>
    [(ej.1.1 + 1, n p + 2 + ej.2, 1), (ej.1.2 + 1, n p + 2 + ej.2, 1)]) he
    (PolyRaw.cons (end₁.pair (dest.pair (PolyRaw.const 1)))
      (PolyRaw.singleton (end₂.pair (dest.pair (PolyRaw.const 1)))))
  have hb : PolyRaw (fun p => branches (n p) (es p)) :=
    PolyRaw.cons ((PolyRaw.const 0).pair ((hn.comp PolyRaw.succ).pair (PolyRaw.const 1))) tailEdges
  have tr : PolyRaw (fun p => terminals (n p) (es p).length) :=
    PolyRaw.cons (PolyRaw.const 0) (PolyRaw.listMap (f := fun p j => n p + 1 + j)
      (rangeSucc he) ((PolyRaw.fst.comp (hn.comp PolyRaw.succ)).natAdd PolyRaw.snd))
  have hg : PolyRaw (fun p => gadget (n p) (k p) (es p)) :=
    (((hn.natAdd (PolyRaw.const 2)).natAdd hm).pair
      ((hc.append hb).pair (tr.pair ((hm.comp PolyRaw.succ).natAdd hk))))
  have test : PolyRaw (fun p : Input => decide (p.2.1 < k p)) :=
    (PolyRaw.snd_fst.pair hk).comp PolyRaw.natLt
  unfold output
  simpa only [decide_eq_true_eq, n, k, es] using
    PolyRaw.ite test (PolyRaw.const ((0, [], [], 0) : SteinerTreeInstance)) hg

private theorem accepts_gadget {m n k : ℕ} {bits : List Bool}
    (hlen : bits.length = (pairs n).length) (hn : n ≤ m) (hk : k ≤ n) :
    vertexCoverDec (encodeKG k n bits) =
      steinerTreeChordalGraphsDec (bitEncode (gadget m k (CliqueCorrect.edgesOfBits n bits))) := by
  classical
  let es := CliqueCorrect.edgesOfBits n bits
  have ho : Ordered m es := fun e he => ⟨(CliqueCorrect.edge_increasing he).1,
    (CliqueCorrect.edge_increasing he).2.trans_le hn⟩
  rw [Bool.eq_iff_iff, vertexCoverDec, kgDec_encodeKG_eq_true, and_iff_right hlen,
    steinerTreeChordalGraphsDec, bitDecode_bitEncode, decide_eq_true_eq,
    and_iff_right (wellFormed_gadget ho)]
  constructor
  · rintro ⟨s, hsk, hcov⟩
    apply connect_cover ho (S := s.image Fin.val) (Finset.card_image_le.trans hsk.le)
    intro e he
    obtain ⟨hab, hb⟩ := CliqueCorrect.edge_increasing he
    let a : Fin n := ⟨e.1, hab.trans hb⟩
    let b : Fin n := ⟨e.2, hb⟩
    have adj : (toGraph n bits).Adj a b :=
      ⟨fun h => hab.ne (congrArg Fin.val h), (CliqueCorrect.mem_edges hlen hab hb).mp he⟩
    exact (hcov adj).imp (Finset.mem_image_of_mem Fin.val) (Finset.mem_image_of_mem Fin.val)
  · intro hf
    obtain ⟨S, hs, cover⟩ := extract_cover ho hf
    let F := Finset.univ.filter (fun v : Fin n => v.val ∈ S)
    have small : F.card ≤ k := by
      rw [← Finset.card_image_of_injective F Fin.val_injective]
      refine (Finset.card_le_card (t := S) ?_).trans hs
      intro z hz
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
      exact (Finset.mem_filter.mp hv).2
    obtain ⟨D, hFD, hd⟩ := Finset.exists_superset_card_eq small (by simpa using hk)
    refine ⟨D, hd, ?_⟩
    have hit (a b : Fin n) (hab : a.val < b.val) (h : (toGraph n bits).Adj a b) :
        a ∈ D ∨ b ∈ D := by
      have hm := (CliqueCorrect.mem_edges hlen hab b.isLt).mpr h.2
      exact (cover _ hm).imp (fun ha => hFD (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩))
        (fun hb => hFD (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩))
    intro a b hab
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab.ne) with h | h
    · exact hit a b h hab
    · exact (hit b a h hab.symm).symm

open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode)

private theorem from_vertexCover : Cslib.Complexity.PolyManyOneRed vertexCoverDec
    steinerTreeChordalGraphsDec := by
  obtain ⟨F, hF, correct⟩ := poly_output
  let convert := CliqueCorrect.cliqueToDensest
  let reduce (x : List Bool) :=
    if (convert x).isEmpty then [] else F (delimit (bitEncode x) ++ convert x)
  have hc : IsPolyTime convert := CliqueReduction.isPolyTime_cliqueToDensest
  refine ⟨reduce, polyIte (hc.comp polyIsEmpty) (polyConst []) ((polyPack polyEncode hc).comp hF),
    fun x => ?_⟩
  have bad : steinerTreeChordalGraphsDec [] = false := rfl
  cases hx : decodeKG x with
  | none =>
    unfold vertexCoverDec
    simpa only [reduce, convert, CliqueCorrect.cliqueToDensest, hx, List.isEmpty_nil,
      ↓reduceIte, bad] using
      (kgDec_of_decodeKG_eq_none (P := fun n k G => ∃ s : Finset (Fin n),
        s.card = k ∧ G.IsVertexCover (s : Set (Fin n))) hx)
  | some p =>
    obtain ⟨k, n, bs⟩ := p
    obtain rfl := decodeKG_eq_some_iff.mp hx
    let x := encodeKG k n bs
    by_cases hl : bs.length = (pairs n).length
    · let e := CliqueCorrect.edgesOfBits n bs
      let d := (n, e, k, k.choose 2)
      have conv : convert x = bitEncode d := by
        simp [convert, x, CliqueCorrect.cliqueToDensest, hl, e, d]
      have nz : (bitEncode d).isEmpty = false := by
        change (delimit (bitEncode n) ++ _).isEmpty = false
        cases bitEncode n <;> rfl
      change vertexCoverDec x = steinerTreeChordalGraphsDec (reduce x)
      simp only [reduce, conv, nz, Bool.false_eq_true, ↓reduceIte]
      rw [← PolyRaw.encode_pair, correct]
      by_cases hk : k ≤ n
      · have hm : n ≤ x.length := by simp [x, encodeKG]; omega
        simpa [output, d, e, not_lt.mpr hk] using accepts_gadget hl hm hk
      · have reject : vertexCoverDec x = false := by
          rw [Bool.eq_false_iff, ne_eq, vertexCoverDec, kgDec_encodeKG_eq_true]
          rintro ⟨-, s, rfl, -⟩
          exact hk (by simpa using Finset.card_le_univ s)
        rw [reject]
        simp [output, d, lt_of_not_ge hk, steinerTreeChordalGraphsDec, WellFormed]
    · have conv : convert x = [] := by simp [convert, CliqueCorrect.cliqueToDensest, x, hl]
      change vertexCoverDec x = steinerTreeChordalGraphsDec (reduce x)
      simp only [reduce, conv, List.isEmpty_nil, ↓reduceIte, bad]
      rw [Bool.eq_false_iff, ne_eq, vertexCoverDec, kgDec_encodeKG_eq_true]
      exact fun h => hl h.1

/-- **SAT reduces to STEINER TREE IN GRAPHS with unit weights on chordal graphs.** The reduction
is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: White, Farber and Pulleyblank (1985); de Figueiredo et al.
(2022), Table 1. -/
public theorem satDec_polyManyOneRed_steinerTreeChordalGraphs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec steinerTreeChordalGraphsDec := by
  exact Cslib.Complexity.PolyManyOneRed.trans
    (Cslib.Complexity.PolyManyOneRed.trans
      (Cslib.Complexity.PolyManyOneRed.trans satDec_polyManyOneRed_cliqueDec
        cliqueDec_polyManyOneRed_indSetDec) indSetDec_polyManyOneRed_vertexCoverDec)
    from_vertexCover

end MetaMathlibExt.Complexity.NPComplete.SteinerTreeChordalGraphs
