/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MaximumInducedMatchingBipartiteDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to induced matching on bipartite graphs

Reduce SAT to independent set, then give each vertex a pendant edge and each source edge
a pair of choices that share a left endpoint. If both endpoints of a source edge are selected,
neither choice is available. Deleting one endpoint for each lost choice recovers an independent
set. A separate isolated edge keeps the matching threshold positive. A bounded scan builds the
canonical edge-list encoding in polynomial time.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumInducedMatchingBipartite

open Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal (markedEdges)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect (cliqueToDensest edgesOfBits)
open MaximumInducedMatching (MaximumInducedMatchingInstance MaximumInducedMatchingFeasible)
open BitstringEncoding

private def pendant (u : ℕ) : ℕ × ℕ := (8 * u, 8 * u + 1)

private def choice (t : ℕ) (b : Bool) : ℕ × ℕ := (8 * t + 2, 8 * t + 3 + 2 * b.toNat)

private def endpoint (e : ℕ × ℕ) (b : Bool) : ℕ := if b then e.2 else e.1

private def link (t : ℕ) (e : ℕ × ℕ) (b : Bool) : ℕ × ℕ :=
  (8 * endpoint e b, (choice t b).2)

private def fixed : ℕ × ℕ := (6, 7)

private def gadgetEdges (t : ℕ) (e : ℕ × ℕ) : List (ℕ × ℕ) :=
  [choice t false, choice t true, link t e false, link t e true]

private def gadget (es : List (ℕ × ℕ)) (t : ℕ) : List (ℕ × ℕ) := gadgetEdges t es.reverse[t]!

private def graph (n : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  fixed :: ((List.range n).map pendant ++ (List.range es.length).flatMap (gadget es))

private def target (k n : ℕ) (es : List (ℕ × ℕ)) : MaximumInducedMatchingInstance :=
  (8 * (n + es.length + 1), graph n es, k + es.length + 1)

private theorem mem_graph {n : ℕ} {es : List (ℕ × ℕ)} {a : ℕ × ℕ} :
    a ∈ graph n es ↔ a = fixed ∨ (∃ u < n, a = pendant u) ∨
      ∃ t < es.length, (∃ b, a = choice t b) ∨ (∃ b, a = link t es.reverse[t]! b) := by
  simp only [graph, List.mem_cons, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap]
  simp only [gadget, gadgetEdges, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (h | ⟨u, hu, rfl⟩ | ⟨t, ht, h | h | h | h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨u, hu, rfl⟩)
    · exact Or.inr (Or.inr ⟨t, ht, Or.inl ⟨false, h⟩⟩)
    · exact Or.inr (Or.inr ⟨t, ht, Or.inl ⟨true, h⟩⟩)
    · exact Or.inr (Or.inr ⟨t, ht, Or.inr ⟨false, h⟩⟩)
    · exact Or.inr (Or.inr ⟨t, ht, Or.inr ⟨true, h⟩⟩)
  · rintro (h | ⟨u, hu, rfl⟩ | ⟨t, ht, ⟨b, rfl⟩ | ⟨b, rfl⟩⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨u, hu, rfl⟩)
    · cases b <;> exact Or.inr (Or.inr ⟨t, ht, by simp⟩)
    · cases b <;> exact Or.inr (Or.inr ⟨t, ht, by simp⟩)

private theorem graph_parity {n : ℕ} {es : List (ℕ × ℕ)} {a : ℕ × ℕ} (h : a ∈ graph n es) :
    a.1 % 2 = 0 ∧ a.2 % 2 = 1 := by
  rcases mem_graph.mp h with rfl | ⟨u, _, rfl⟩ | ⟨t, _, ⟨b, rfl⟩ | ⟨b, rfl⟩⟩
  · decide
  · change (8 * u) % 2 = 0 ∧ (8 * u + 1) % 2 = 1
    omega
  · change (8 * t + 2) % 2 = 0 ∧ (8 * t + 3 + 2 * b.toNat) % 2 = 1
    omega
  · change (8 * endpoint es.reverse[t]! b) % 2 = 0 ∧ (8 * t + 3 + 2 * b.toNat) % 2 = 1
    omega

private theorem graph_nodup (n : ℕ) (es : List (ℕ × ℕ)) : (graph n es).Nodup := by
  have hp : Function.Injective pendant := by
    intro u v h
    have := congrArg Prod.fst h
    simp only [pendant] at this
    omega
  have hdis {i j : ℕ} (h : i ≠ j) : List.Disjoint (gadget es i) (gadget es j) := by
    intro a hi hj
    simp only [gadget, gadgetEdges, List.mem_cons, List.not_mem_nil, or_false] at hi hj
    rcases hi with hi | hi | hi | hi <;> rcases hj with hj | hj | hj | hj <;>
      have hv := congrArg Prod.snd (hi.symm.trans hj) <;>
      simp [choice, link, Bool.toNat] at hv <;> omega
  unfold graph
  rw [List.nodup_cons, List.nodup_append, List.nodup_flatMap]
  refine ⟨?_, List.nodup_range.map hp, ⟨?_, ?_⟩, ?_⟩
  · simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range]
    rintro (⟨u, _, h⟩ | ⟨t, _, h⟩)
    · have hv := congrArg Prod.snd h
      simp only [pendant, fixed] at hv
      omega
    · simp only [gadget, gadgetEdges, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h <;>
        have hv := congrArg Prod.snd h <;>
        simp [fixed, link, choice, Bool.toNat] at hv <;> omega
  · intro t _
    simp [gadget, gadgetEdges, choice, link, endpoint, Bool.toNat, Prod.mk.injEq]
    omega
  · exact List.nodup_range.pairwise_of_forall_ne fun i _ j _ hij => hdis hij
  · intro a ha b hb hab
    subst b
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨t, _, h⟩ := List.mem_flatMap.mp hb
    simp only [gadget, gadgetEdges, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h <;>
      have hv := congrArg Prod.snd h <;>
      simp [pendant, link, choice, Bool.toNat] at hv <;> omega

private theorem slot_mem {es : List (ℕ × ℕ)} {t : ℕ} (ht : t < es.length) :
    es.reverse[t]! ∈ es := by
  rw [getElem!_pos es.reverse t (by simpa using ht)]
  exact List.mem_reverse.mp (List.getElem_mem _)

private theorem target_wf {k n : ℕ} {es : List (ℕ × ℕ)}
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n) : WellFormed (target k n es) := by
  refine ⟨⟨graph_nodup _ _, ?_⟩, ?_, by simp [target]⟩
  · intro a ha
    change a ∈ graph n es at ha
    change a.1 < 8 * (n + es.length + 1) ∧ a.2 < 8 * (n + es.length + 1) ∧
      a.1 ≠ a.2 ∧ (a.2, a.1) ∉ graph n es
    have hp := graph_parity ha
    refine ⟨?_, ?_, by omega, fun h => by have := (graph_parity h).1; simp at this; omega⟩
    all_goals
      rcases mem_graph.mp ha with rfl | ⟨u, hu, rfl⟩ | ⟨t, ht, ⟨b, rfl⟩ | ⟨b, rfl⟩⟩
      · simp only [fixed]; omega
      · simp only [pendant]; omega
      · cases b <;> simp [choice, Bool.toNat] <;> omega
      · have hs := he es.reverse[t]! (slot_mem ht)
        cases b <;> simp only [link, choice, endpoint, Bool.toNat_false, Bool.toNat_true,
          Bool.false_eq_true, ite_false, ite_true] <;> omega
  · change (edgeGraph _ (graph n es)).IsBipartite
    refine ⟨SimpleGraph.Coloring.mk (fun u => ⟨u.val % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩
    intro u v huv h
    have heq := congrArg Fin.val h
    change u.val % 2 = v.val % 2 at heq
    change u ≠ v ∧ ((u.val, v.val) ∈ graph n es ∨ (v.val, u.val) ∈ graph n es) at huv
    rcases huv.2 with h | h <;> have hp := graph_parity h <;> simp at hp <;> omega

-- With all edges oriented from even to odd vertices, one ordered cross-edge test suffices.
private theorem matching_iff {k n : ℕ} {es : List (ℕ × ℕ)} :
    MaximumInducedMatchingFeasible (target k n es) ↔
      ∃ M : Finset (ℕ × ℕ), (∀ a ∈ M, a ∈ graph n es) ∧ k + es.length + 1 ≤ M.card ∧
        ∀ a ∈ M, ∀ b ∈ M, a ≠ b → (a.1, b.2) ∉ graph n es := by
  constructor
  · rintro ⟨M, hm, hk, -, hc⟩
    refine ⟨M.toFinset, fun a ha => hm.subset (List.mem_toFinset.mp ha), ?_, ?_⟩
    · rwa [List.toFinset_card_of_nodup ((graph_nodup n es).sublist hm)]
    · intro a ha b hb hab he
      exact hc _ he a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) hab
        (Or.inl ⟨Or.inl rfl, Or.inr rfl⟩)
  · rintro ⟨M, hm, hk, hc⟩
    let L := (graph n es).filter (· ∈ M)
    have hl (a : ℕ × ℕ) : a ∈ L ↔ a ∈ M := by
      simp only [L, List.mem_filter, decide_eq_true_eq]
      exact ⟨And.right, fun ha => ⟨hm a ha, ha⟩⟩
    have hn : L.Nodup := (graph_nodup n es).sublist List.filter_sublist
    have hM : L.toFinset = M := Finset.ext fun a => by simpa using hl a
    refine ⟨L, List.filter_sublist, ?_, ?_, ?_⟩
    · rwa [← List.toFinset_card_of_nodup hn, hM]
    · intro a ha b hb hab
      have ha' := (hl a).mp ha
      have hb' := (hl b).mp hb
      have hap := graph_parity (hm a ha')
      have hbp := graph_parity (hm b hb')
      refine ⟨fun h => ?_, by omega, by omega, fun h => ?_⟩
      · exact hc a ha' b hb' hab (by simpa [h] using hm b hb')
      · apply hc a ha' b hb' hab
        rw [← h, Prod.mk.eta]
        exact hm a ha'
    · intro e he a ha b hb hab h
      have hp := graph_parity he
      have ha' := (hl a).mp ha
      have hb' := (hl b).mp hb
      have hap := graph_parity (hm a ha')
      have hbp := graph_parity (hm b hb')
      rcases h with ⟨h₁ | h₁, h₂ | h₂⟩ | ⟨h₁ | h₁, h₂ | h₂⟩
      all_goals try omega
      · exact hc a ha' b hb' hab (by rwa [← h₁, ← h₂, Prod.mk.eta])
      · exact hc b hb' a ha' hab.symm (by rwa [← h₂, ← h₁, Prod.mk.eta])

private def Independent (n : ℕ) (es : List (ℕ × ℕ)) (S : Finset ℕ) : Prop :=
  (∀ u ∈ S, u < n) ∧ ∀ e ∈ es, ¬ (e.1 ∈ S ∧ e.2 ∈ S)

private theorem from_independent {k n : ℕ} {es : List (ℕ × ℕ)} {S : Finset ℕ}
    (hs : Independent n es S) (hk : k ≤ S.card) :
    MaximumInducedMatchingFeasible (target k n es) := by
  classical
  let selected (t : ℕ) := choice t (decide (es.reverse[t]!.1 ∈ S))
  have havail {t : ℕ} (ht : t < es.length) :
      endpoint es.reverse[t]! (decide (es.reverse[t]!.1 ∈ S)) ∉ S := by
    by_cases h : es.reverse[t]!.1 ∈ S
    · simp only [endpoint, h, decide_true, ite_true]
      exact fun hv => hs.2 _ (slot_mem ht) ⟨h, hv⟩
    · simpa only [endpoint, h, decide_false, Bool.false_eq_true, ite_false] using h
  let P := S.image pendant
  let Q := (Finset.range es.length).image selected
  let M := insert fixed (P ∪ Q)
  have hP {a : ℕ × ℕ} : a ∈ P ↔ ∃ u ∈ S, a = pendant u := by
    simp [P, eq_comm]
  have hQ {a : ℕ × ℕ} : a ∈ Q ↔ ∃ t < es.length, a = selected t := by
    simp [Q, eq_comm]
  have hM {a : ℕ × ℕ} : a ∈ M ↔ a = fixed ∨ (∃ u ∈ S, a = pendant u) ∨
      ∃ t < es.length, a = selected t := by
    simp only [M, Finset.mem_insert, Finset.mem_union, hP, hQ]
  have hps : Function.Injective pendant := by
    intro a b h
    have hv := congrArg Prod.fst h
    simp only [pendant] at hv
    omega
  have hqs : Function.Injective selected := by
    intro a b h
    have hv := congrArg Prod.fst h
    simp only [selected, choice] at hv
    omega
  have hd : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨u, _, rfl⟩ := hP.mp ha
    obtain ⟨t, _, h⟩ := hQ.mp hb
    have hv := congrArg Prod.fst h
    simp [pendant, selected, choice] at hv
    omega
  have hf : fixed ∉ P ∪ Q := by
    simp only [Finset.mem_union, hP, hQ]
    rintro (⟨u, _, h⟩ | ⟨t, _, h⟩) <;>
      have hv := congrArg Prod.fst h <;> simp [fixed, pendant, selected, choice] at hv <;> omega
  refine matching_iff.mpr ⟨M, ?_, ?_, ?_⟩
  · intro a ha
    apply mem_graph.mpr
    rcases hM.mp ha with h | ⟨u, hu, h⟩ | ⟨t, ht, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨u, hs.1 u hu, h⟩)
    · exact Or.inr (Or.inr ⟨t, ht, Or.inl ⟨_, h⟩⟩)
  · simpa [M, Finset.card_insert_of_notMem hf, Finset.card_union_of_disjoint hd, P, Q,
      Finset.card_image_of_injective _ hps, Finset.card_image_of_injective _ hqs] using
        Nat.add_le_add_right (Nat.add_le_add_right hk es.length) 1
  · intro a ha b hb hab he
    rcases hM.mp ha with rfl | ⟨u, hu, rfl⟩ | ⟨t, ht, rfl⟩ <;>
      rcases hM.mp hb with rfl | ⟨v, hv, rfl⟩ | ⟨s, hs', rfl⟩
    all_goals try exact hab rfl
    all_goals
      rcases mem_graph.mp he with h | ⟨w, _, h⟩ | ⟨j, hj, ⟨d, h⟩ | ⟨d, h⟩⟩
      all_goals
        have hx := congrArg Prod.fst h
        have hy := congrArg Prod.snd h
        simp only [selected, fixed, pendant, choice, link] at hx hy
        try (have hdBound := Bool.toNat_le d)
        try (have hsBound := Bool.toNat_le (decide (es.reverse[s]!.1 ∈ S)))
        try omega
    · exact hab (congrArg pendant (by omega))
    · have hjs : j = s := by
        have := Bool.toNat_le d
        have := Bool.toNat_le (decide (es.reverse[s]!.1 ∈ S))
        omega
      subst j
      have hbits : d.toNat = (decide (es.reverse[s]!.1 ∈ S)).toNat := by omega
      have boolOfNat (a b : Bool) (h : a.toNat = b.toNat) : a = b := by
        cases a <;> cases b <;> first | rfl | cases h
      have hd' := boolOfNat _ _ hbits
      have hu' : u = endpoint es.reverse[s]! d := by omega
      exact havail hs' (by rwa [← hd', ← hu'])
    · have hts : t = s := by
        have := Bool.toNat_le d
        have := Bool.toNat_le (decide (es.reverse[s]!.1 ∈ S))
        omega
      exact hab (congrArg selected hts)

private theorem to_independent {k n : ℕ} {es : List (ℕ × ℕ)}
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (h : MaximumInducedMatchingFeasible (target k n es)) :
    ∃ S, Independent n es S ∧ k ≤ S.card := by
  classical
  obtain ⟨M, hm, hk, hc⟩ := matching_iff.mp h
  let A := M.image Prod.fst
  have hA : A.card = M.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb heq
    by_contra hne
    exact hc a ha b hb hne (by simpa [heq] using hm b hb)
  let S := (Finset.range n).filter fun u => 8 * u ∈ A
  let T := (Finset.range es.length).filter fun t => es.reverse[t]!.1 ∈ S ∧ es.reverse[t]!.2 ∈ S
  let R := T.image fun t => es.reverse[t]!.1
  have hS {u : ℕ} : u ∈ S ↔ u < n ∧ 8 * u ∈ A := by simp [S]
  have hT {t : ℕ} : t ∈ T ↔ t < es.length ∧ es.reverse[t]!.1 ∈ S ∧ es.reverse[t]!.2 ∈ S := by
    simp [T]
  have hn {t : ℕ} (ht : t ∈ T) : 8 * t + 2 ∉ A := by
    intro ha
    obtain ⟨a, ham, hax⟩ := Finset.mem_image.mp ha
    obtain ⟨b, hb⟩ : ∃ b, a = choice t b := by
      rcases mem_graph.mp (hm a ham) with rfl | ⟨u, _, rfl⟩ | ⟨j, _, ⟨b, rfl⟩ | ⟨b, rfl⟩⟩
      all_goals simp only [fixed, pendant, choice, link] at hax
      all_goals try omega
      exact ⟨b, by rw [show j = t by omega]⟩
    have ht' := hT.mp ht
    have hs : endpoint es.reverse[t]! b ∈ S := by
      cases b
      · exact ht'.2.1
      · exact ht'.2.2
    obtain ⟨c, hcm, hcx⟩ := Finset.mem_image.mp (hS.mp hs).2
    apply hc c hcm a ham (by intro hca; rw [hca, hax] at hcx; omega)
    apply mem_graph.mpr
    exact Or.inr (Or.inr ⟨t, ht'.1, Or.inr ⟨b, by rw [hb, hcx]; rfl⟩⟩)
  let U := S.image (8 * ·)
  let V := ((Finset.range es.length) \ T).image (fun t => 8 * t + 2)
  have hsub : A ⊆ insert 6 (U ∪ V) := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    have addU {u : ℕ} (hu : u < n) (hu' : a.1 = 8 * u) :
        a.1 ∈ insert 6 (U ∪ V) := by
      apply Finset.mem_insert_of_mem
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, hS.mpr ⟨hu, hu' ▸ hx⟩, hu'.symm⟩)
    rcases mem_graph.mp (hm a ha) with rfl | ⟨u, hu, rfl⟩ | ⟨t, ht, ⟨b, rfl⟩ | ⟨b, rfl⟩⟩
    · exact Finset.mem_insert_self _ _
    · exact addU hu rfl
    · apply Finset.mem_insert_of_mem
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t,
        Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr ht, fun h => hn h hx⟩, rfl⟩)
    · apply addU _ rfl
      have hh := he es.reverse[t]! (slot_mem ht)
      cases b
      · exact hh.1
      · exact hh.2
  have htS : T ⊆ Finset.range es.length := Finset.filter_subset _ _
  have hv : V.card ≤ es.length - T.card := by
    calc
      V.card ≤ ((Finset.range es.length) \ T).card := Finset.card_image_le
      _ = _ := by rw [Finset.card_sdiff_of_subset htS, Finset.card_range]
  have htcard : T.card ≤ es.length := by simpa using Finset.card_le_card htS
  have hcount : M.card ≤ S.card + (es.length - T.card) + 1 := by
    rw [← hA]
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
          (Nat.add_le_add Finset.card_image_le hv)) 1))
  have hRS : R ⊆ S := by
    intro u hu
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
    exact (hT.mp ht).2.1
  refine ⟨S \ R, ⟨fun u hu => (hS.mp (Finset.mem_sdiff.mp hu).1).1, ?_⟩, ?_⟩
  · intro e he' hboth
    obtain ⟨t, ht, hte⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr he')
    rw [← hte, ← getElem!_pos es.reverse t (by simpa using ht)] at hboth
    obtain ⟨⟨hu, hur⟩, ⟨hv', -⟩⟩ := And.imp Finset.mem_sdiff.mp Finset.mem_sdiff.mp hboth
    exact hur (Finset.mem_image.mpr ⟨t, hT.mpr ⟨by simpa using ht, hu, hv'⟩, rfl⟩)
  · rw [Finset.card_sdiff_of_subset hRS]
    have hRT : R.card ≤ T.card := Finset.card_image_le
    omega

private theorem edgesOfBits_iff {n u v : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) (hu : u < v) (hv : v < n) :
    (u, v) ∈ edgesOfBits n bits ↔
      adjBits n bits u v = true := by
  rw [adjBits_eq_getElem hb hu hv]
  let j := (pairs n).idxOf (u, v)
  have hm : (u, v) ∈ pairs n := mem_pairs.mpr ⟨hu, hv⟩
  have hj : j < (pairs n).length := List.idxOf_lt_length_of_mem hm
  have he : (pairs n)[j] = (u, v) := List.getElem_idxOf hj
  simp only [edgesOfBits, markedEdges, List.mem_filterMap]
  constructor
  · rintro ⟨⟨e, b⟩, h, h'⟩
    have hb' : b = true := by
      cases b
      · cases h'
      · rfl
    subst b
    have hval : e = (u, v) := Option.some.inj h'
    subst e
    obtain ⟨i, hi, hh⟩ := List.mem_iff_getElem.mp h
    have hi' : i < (pairs n).length := by simpa [hb] using hi
    have hbi : i < bits.length := hb.symm ▸ hi'
    rw [List.getElem_zip] at hh
    have hij : i = j :=
      (List.nodup_iff_injective_get.mp (pairs_nodup n)) (a₁ := ⟨i, hi'⟩) (a₂ := ⟨j, hj⟩)
        (by simpa [he] using congrArg Prod.fst hh) |> congrArg Fin.val
    subst i
    exact congrArg Prod.snd hh
  · intro h
    refine ⟨((u, v), true), ?_, rfl⟩
    apply List.mem_iff_getElem.mpr
    refine ⟨j, by simpa [hb] using hj, ?_⟩
    rw [List.getElem_zip, he, h]

private theorem edgesOfBits_lt {n : ℕ} {bits : List Bool} {e : ℕ × ℕ}
    (he : e ∈ edgesOfBits n bits) :
    e.1 < e.2 ∧ e.2 < n := by
  simp only [edgesOfBits, markedEdges, List.mem_filterMap] at he
  obtain ⟨⟨a, b⟩, ha, h⟩ := he
  have hb : b = true := by
    cases b
    · cases h
    · rfl
  subst b
  have hval : a = e := Option.some.inj h
  subst a
  have hm' : e ∈ pairs n := by
    obtain ⟨i, hi, hh⟩ := List.mem_iff_getElem.mp ha
    rw [List.getElem_zip] at hh
    have hi' : i < (pairs n).length := lt_of_lt_of_le hi (by simp)
    have hval : (pairs n)[i] = e := congrArg Prod.fst hh
    rw [← hval]
    exact List.getElem_mem _
  exact mem_pairs.mp hm'

private theorem independent_iff {n k : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) :
    (∃ s, (toGraph n bits).IsNIndepSet k s) ↔
      ∃ S, Independent n (edgesOfBits n bits) S ∧
        k ≤ S.card := by
  constructor
  · rintro ⟨s, hs⟩
    let S := s.image Fin.val
    have hi {u : ℕ} (h : u ∈ S) : ∃ v ∈ s, (v : ℕ) = u := Finset.mem_image.mp h
    refine ⟨S, ⟨fun u hu => ?_, ?_⟩, ?_⟩
    · obtain ⟨v, _, rfl⟩ := hi hu
      exact v.isLt
    · intro e he h
      obtain ⟨u, hu, hxu⟩ := hi h.1
      obtain ⟨v, hv, hxv⟩ := hi h.2
      have hl := edgesOfBits_lt he
      have hh : (toGraph n bits).Adj u v := ⟨fun h' => by
        have := congrArg Fin.val h'
        omega, by rw [hxu, hxv]; exact (edgesOfBits_iff hb hl.1 hl.2).mp he⟩
      exact hs.1 hu hv hh.ne hh
    · rw [Finset.card_image_of_injective _ Fin.val_injective, hs.2]
  · rintro ⟨S, hs, hk⟩
    obtain ⟨T, ht, hcard⟩ := Finset.exists_subset_card_eq hk
    have ht' (u : ℕ) (hu : u ∈ T) := hs.1 u (ht hu)
    refine ⟨T.attachFin ht', ?_, by rw [Finset.card_attachFin, hcard]⟩
    intro u hu v hv huv ha
    have hu' := ht ((Finset.mem_attachFin ht').mp hu)
    have hv' := ht ((Finset.mem_attachFin ht').mp hv)
    rcases lt_or_gt_of_ne (fun h => huv (Fin.ext h)) with h | h
    · exact hs.2 _ ((edgesOfBits_iff hb h v.isLt).mpr ha.2) ⟨hu', hv'⟩
    · exact hs.2 _ ((edgesOfBits_iff hb h u.isLt).mpr (by
        rw [adjBits_comm]; exact ha.2)) ⟨hv', hu'⟩

open Cslib.Complexity.PolynomialEncoding
open FrameLoop FrameMap StreamScan
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)
open Computability (encodeNat decodeNat)
open MetaMathlibExt.ComplexityTheory
open DenseSAT.Converter (bitEncode_eq_flatMap bitEncode_cons)
open Polynomial
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits)

private theorem productCode {α β : Type*} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl

-- Convert the length of an arbitrary word by using it as a unary field on the empty graph.
private theorem poly_count : IsPolyTime (fun s : Bits => encodeNat s.length) := by
  open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse in
  have hprep : IsPolyTime (fun s : Bits => encodeKG s.length 0 []) := by
    have h := polyAppend (polyScan (fun (_ : Unit) (_ : Bool) => ((), [true]))
      (fun _ => []) ()) (polyConst [false, false])
    convert h using 2 with s
    suffices scan (fun (_ : Unit) (_ : Bool) => ((), [true])) (fun _ => []) () s =
        List.replicate s.length true by simp [encodeKG, this]
    induction s with
    | nil => rfl
    | cons b s ih => simp [scan, ih, List.replicate_succ]
  have hread := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  convert (hprep.comp isPolyTime_cliqueToDensest).comp hread using 2 with s
  simp [Function.comp_def, cliqueToDensest, pairs, productCode, BinaryNatEncoding.bitEncode_nat]

private theorem poly_sum {a b : Bits → ℕ} (ha : IsPolyTime (fun x => encodeNat (a x)))
    (hb : IsPolyTime (fun x => encodeNat (b x))) :
    IsPolyTime (fun x => encodeNat (a x + b x)) := by
  simpa only [Computability.decode_encodeNat] using polyEncodeAdd ha hb

private theorem poly_scale (c : ℕ) {a : Bits → ℕ}
    (ha : IsPolyTime (fun x => encodeNat (a x))) :
    IsPolyTime (fun x => encodeNat (c * a x)) := by
  open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse in
  simpa only [Computability.decode_encodeNat] using
    polyEncodeMul (polyConst (encodeNat c)) ha

private theorem poly_edge {a b : Bits → ℕ} (ha : IsPolyTime (fun s => encodeNat (a s)))
    (hb : IsPolyTime (fun s => encodeNat (b s))) :
    IsPolyTime (fun s => bitEncode ([(a s, b s)] : List (ℕ × ℕ))) := by
  simpa [Function.comp_def, bitEncode_eq_flatMap, productCode, BinaryNatEncoding.bitEncode_nat]
    using (polyPack ha hb).comp polyDelimit

-- The first field is the unread input, the second is a length reserve, and the suffix is
-- the accumulated output. Each consumed frame releases enough reserve to prepend its output.
private noncomputable def buffer (q : Polynomial ℕ) (s out : Bits) : Bits :=
  delimit s ++ (delimit (List.replicate ((X * (q + 1)).eval s.length) false) ++ out)

private noncomputable def advance (q : Polynomial ℕ) (emit : Bits → Bits) (state : Bits) : Bits :=
  let unread := firstFrame state
  if unread.isEmpty then state
  else
    let next := buffer q (afterFrame unread) (emit unread ++ afterFrame (afterFrame state))
    if decide (next.length ≤ state.length) then next else state

private def outputOn (emit : Bits → Bits) : List Bits → Bits
  | [] => []
  | p :: ps => outputOn emit ps ++ emit ((p :: ps).map delimit).flatten

private theorem foldFrames {emit : Bits → Bits} (h : IsPolyTime emit) :
    ∃ f : Bits → Bits, IsPolyTime f ∧ ∀ ps : List Bits,
      f (ps.map delimit).flatten = outputOn emit ps := by
  open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse in
  obtain ⟨q, hq⟩ := h.length_bound
  have hbuffer {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
      IsPolyTime (fun s => buffer q (a s) (b s)) :=
    polyPack ha (polyPack (ha.comp (polySize (X * (q + 1)))) hb)
  have hid : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hi := hbuffer hid (polyConst [])
  have hnext := hbuffer (polyFirstFrame.comp polyAfterFrame)
    (polyAppend (polyFirstFrame.comp h) (polyAfterFrame.comp polyAfterFrame))
  have hc : IsPolyTime (advance q emit) :=
    polyIte (polyFirstFrame.comp polyIsEmpty) hid
      (polyIte ((polyPair hid hnext).comp polyLengthLe) hnext hid)
  have hit := hc.iterate 0 fun s => by
    simp only [length_bitEncode_bits, advance, Nat.add_zero, decide_eq_true_eq]
    split
    · rfl
    · split <;> omega
  let f := fun s : Bits =>
    let z := buffer q s []
    afterFrame (afterFrame ((advance q emit)^[(bitEncode z).length + 1] z))
  refine ⟨f, (hi.comp hit).comp (polyAfterFrame.comp polyAfterFrame), ?_⟩
  have hstep (p : Bits) (r out : Bits) :
      advance q emit (buffer q (delimit p ++ r) out) =
        buffer q r (emit (delimit p ++ r) ++ out) := by
    simp only [advance, buffer, firstFrame_delimit, afterFrame_delimit]
    have hne : (delimit p ++ r).isEmpty = false := by cases p <;> rfl
    simp only [hne, Bool.false_eq_true, ite_false]
    have hm : r.length + 1 ≤ (delimit p ++ r).length := by
      simp only [List.length_append, length_delimit]
      omega
    have hd : (q + 1).eval r.length ≤ (q + 1).eval (delimit p ++ r).length :=
      TM2Composition.eval_mono (q + 1) (by omega)
    have hp := Nat.mul_le_mul_right ((q + 1).eval (delimit p ++ r).length) hm
    rw [Nat.add_mul, Nat.one_mul] at hp
    have he : (emit (delimit p ++ r)).length ≤ (q + 1).eval (delimit p ++ r).length := by
      rw [eval_add, eval_one]
      exact (hq (delimit p ++ r)).trans (Nat.le_succ _)
    have hreserve : (X * (q + 1)).eval r.length + (emit (delimit p ++ r)).length ≤
        (X * (q + 1)).eval (delimit p ++ r).length := by
      rw [eval_mul, eval_X, eval_mul, eval_X]
      exact (Nat.add_le_add (Nat.mul_le_mul_left r.length hd) he).trans hp
    have hlength : (delimit r ++
        (delimit (List.replicate ((X * (q + 1)).eval r.length) false) ++
          (emit (delimit p ++ r) ++ out))).length ≤
      (delimit (delimit p ++ r) ++
        (delimit (List.replicate ((X * (q + 1)).eval (delimit p ++ r).length) false) ++
          out)).length := by
      simp only [List.length_append, length_delimit, List.length_replicate] at hm hreserve ⊢
      omega
    simp only [hlength, decide_true, ite_true]
  have hdone (out : Bits) : advance q emit (buffer q [] out) = buffer q [] out := by
    simp [advance, buffer]
  have hrun : ∀ (ps : List Bits) (out : Bits) (j : ℕ), ps.length ≤ j →
      afterFrame (afterFrame ((advance q emit)^[j] (buffer q (ps.map delimit).flatten out))) =
        outputOn emit ps ++ out := by
    intro ps
    induction ps with
    | nil =>
      intro out j _
      rw [List.map_nil, List.flatten_nil, Function.iterate_fixed (hdone out)]
      simp [buffer, outputOn]
    | cons p ps ih =>
      intro out j hj
      cases j with
      | zero => simp at hj
      | succ j =>
        rw [List.map_cons, List.flatten_cons, Function.iterate_succ_apply, hstep,
          ih _ j (by simpa using hj)]
        simp [outputOn, List.append_assoc]
  intro ps
  have hlen := length_le_length_flatten_delimit ps
  have hl : ps.length ≤ (bitEncode (buffer q (ps.map delimit).flatten [])).length + 1 := by
    rw [length_bitEncode_bits]
    simp only [buffer, List.length_append, length_delimit]
    omega
  simpa only [f, List.append_nil] using hrun ps [] _ hl

private def readHeader : Option Bool → Bool → Option Bool × Bits
  | some false, false => (some true, [])
  | some false, true => (some false, [])
  | some true, false => (none, [])
  | some true, true => (some true, [false])
  | none, _ => (none, [])

private def vertexFrames : Bits → Bits := scan readHeader (fun _ => []) (some false)

private theorem vertexFrames_spec (k n : ℕ) (bits : Bits) :
    vertexFrames (encodeKG k n bits) = List.replicate n false := by
  have h : scan readHeader (fun _ => []) none bits = [] := by
    induction bits with
    | nil => rfl
    | cons b bits ih => simpa [scan, readHeader] using ih
  have hn : scan readHeader (fun _ => []) (some true)
      (List.replicate n true ++ false :: bits) = List.replicate n false := by
    induction n with
    | zero => simpa [scan, readHeader] using h
    | succ n ih => simpa [List.replicate_succ, scan, readHeader] using congrArg (false :: ·) ih
  induction k with
  | zero => simpa [vertexFrames, encodeKG, scan, readHeader] using hn
  | succ k ih => simpa [vertexFrames, encodeKG, List.replicate_succ, scan, readHeader] using ih

private theorem poly_marks : IsPolyTime frameMarks := polyScan _ _ _

private theorem marks_code (es : List (ℕ × ℕ)) :
    frameMarks (bitEncode es) = List.replicate es.length true := by
  rw [bitEncode_eq_flatMap]
  simpa [List.flatMap_def, List.map_map, Function.comp_def] using
    frameMarks_frames (es.map bitEncode)

private def pendantOutput (s : Bits) : Bits := bitEncode [pendant (afterFrame s).length]

private theorem poly_pendantOutput : IsPolyTime pendantOutput := by
  open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse in
  have h := poly_scale 8 (polyAfterFrame.comp poly_count)
  exact poly_edge h (poly_sum h (polyConst (encodeNat 1)))

private def gadgetOutput (s : Bits) : Bits :=
  let t := (frameMarks (afterFrame s)).length
  let word := firstFrame s
  bitEncode (gadgetEdges t (decodeNat (firstFrame word), decodeNat (afterFrame word)))

private theorem poly_gadgetOutput : IsPolyTime gadgetOutput := by
  open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse in
  have ht := poly_scale 8 ((polyAfterFrame.comp poly_marks).comp poly_count)
  have hu : IsPolyTime (fun s => encodeNat (decodeNat (firstFrame (firstFrame s)))) := by
    simpa only [Function.comp_def, FramedCNF.normalizeNat_eq_encode_decode] using
      (polyFirstFrame.comp polyFirstFrame).comp FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hv : IsPolyTime (fun s => encodeNat (decodeNat (afterFrame (firstFrame s)))) := by
    simpa only [Function.comp_def, FramedCNF.normalizeNat_eq_encode_decode] using
      (polyFirstFrame.comp polyAfterFrame).comp FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hl := poly_sum ht (polyConst (encodeNat 2))
  have hr := poly_sum ht (polyConst (encodeNat 3))
  have hr' := poly_sum ht (polyConst (encodeNat 5))
  unfold gadgetOutput
  simpa [gadgetEdges, choice, link, endpoint, bitEncode_eq_flatMap,
    List.append_assoc, Nat.add_assoc] using polyAppend (poly_edge hl hr)
      (polyAppend (poly_edge hl hr') (polyAppend (poly_edge (poly_scale 8 hu) hr)
        (poly_edge (poly_scale 8 hv) hr')))

private theorem pendantPass : ∃ f : Bits → Bits, IsPolyTime f ∧ ∀ n,
    f (List.replicate n false) = bitEncode ((List.range n).map pendant) := by
  obtain ⟨f, hf, h⟩ := foldFrames poly_pendantOutput
  refine ⟨f, hf, ?_⟩
  have hmark (n : ℕ) : ((List.replicate n ([] : Bits)).map delimit).flatten =
      List.replicate n false := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, delimit]
  have hrec (n : ℕ) :
      outputOn pendantOutput (List.replicate n ([] : Bits)) =
        bitEncode ((List.range n).map pendant) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, outputOn, ih]
      simp [pendantOutput, List.range_succ, bitEncode_eq_flatMap, List.flatMap_append]
  intro n
  rw [← hmark, h, hrec]

private theorem gadgetPass : ∃ f : Bits → Bits, IsPolyTime f ∧ ∀ es : List (ℕ × ℕ),
    f (bitEncode es) = bitEncode ((List.range es.length).flatMap (gadget es)) := by
  obtain ⟨f, hf, h⟩ := foldFrames poly_gadgetOutput
  refine ⟨f, hf, ?_⟩
  have he (es : List (ℕ × ℕ)) : ((es.map bitEncode).map delimit).flatten = bitEncode es := by
    simp [bitEncode_eq_flatMap, List.map_map, List.flatMap, Function.comp_def]
  have hrec (es : List (ℕ × ℕ)) : outputOn gadgetOutput (es.map bitEncode) =
      bitEncode ((List.range es.length).flatMap (gadget es)) := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [List.map_cons, outputOn, ih, ← List.map_cons, he, List.length_cons, List.range_succ,
        List.flatMap_append]
      have hg : (List.range es.length).flatMap (gadget (e :: es)) =
          (List.range es.length).flatMap (gadget es) := by
        apply List.flatMap_congr
        intro t ht
        have hlt : t < es.reverse.length := by simpa using List.mem_range.mp ht
        have hlt' : t < (e :: es).reverse.length := by simp at hlt ⊢; omega
        rw [gadget, gadget, getElem!_pos (e :: es).reverse t hlt',
          getElem!_pos es.reverse t hlt]
        simp only [List.reverse_cons, List.getElem_append_left hlt]
      have he' : (e :: es).reverse[es.length]! = e := by
        rw [List.reverse_cons]
        simp
      have hout : gadgetOutput (bitEncode (e :: es)) = bitEncode (gadgetEdges es.length e) := by
        rcases e with ⟨u, v⟩
        simp [gadgetOutput, bitEncode_cons, marks_code, productCode,
          BinaryNatEncoding.bitEncode_nat, Computability.decode_encodeNat]
      rw [hg, hout]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, gadget, he',
        bitEncode_eq_flatMap, List.flatMap_append]
  intro es
  rw [← he es, h, hrec]

private theorem poly_reduce : ∃ f : Bits → Bits, IsPolyTime f ∧
    (∀ x, cliqueToDensest x = [] → f x = []) ∧
    ∀ k n bits, f (encodeKG k n bits) =
      if bits.length = (pairs n).length then
        bitEncode (target k n (edgesOfBits n bits)) else [] := by
  open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse in
  obtain ⟨p, hp, hp'⟩ := pendantPass
  obtain ⟨g, hg, hg'⟩ := gadgetPass
  let payload := cliqueToDensest
  let fieldN := firstFrame ∘ payload
  let fieldE := firstFrame ∘ afterFrame ∘ payload
  let fieldK := firstFrame ∘ afterFrame ∘ afterFrame ∘ payload
  have hn : IsPolyTime fieldN := isPolyTime_cliqueToDensest.comp polyFirstFrame
  have he : IsPolyTime fieldE :=
    (isPolyTime_cliqueToDensest.comp polyAfterFrame).comp polyFirstFrame
  have hk : IsPolyTime fieldK :=
    ((isPolyTime_cliqueToDensest.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame
  have hm := (he.comp poly_marks).comp poly_count
  have h₁ := polyEncodeAdd hn (polyEncodeAdd hm (polyConst (encodeNat 1)))
  have hv := polyEncodeMul (polyConst (encodeNat 8)) h₁
  have ht := polyEncodeAdd hk (polyEncodeAdd hm (polyConst (encodeNat 1)))
  have he' := polyAppend (polyConst (bitEncode [fixed]))
    (polyAppend ((polyScan readHeader (fun _ => []) (some false)).comp hp) (he.comp hg))
  refine ⟨_, polyIte (isPolyTime_cliqueToDensest.comp polyIsEmpty) (polyConst [])
    (polyPack hv (polyPack he' ht)), ?_, ?_⟩
  · intro x hx
    simp [hx]
  intro k n bits
  by_cases hb : bits.length = (pairs n).length
  · have hpay : cliqueToDensest (encodeKG k n bits) =
        bitEncode (n, edgesOfBits n bits, k, k.choose 2) := by simp [cliqueToDensest, hb]
    have hnonempty : (cliqueToDensest (encodeKG k n bits)).isEmpty = false := by
      rw [hpay, productCode]
      cases bitEncode n <;> rfl
    simp only [hb, ite_true, Function.comp_apply, hnonempty, Bool.false_eq_true, ite_false]
    simp only [fieldN, fieldE, fieldK, Function.comp_apply, payload, hpay, productCode,
      firstFrame_delimit, afterFrame_delimit, BinaryNatEncoding.bitEncode_nat,
      Computability.decode_encodeNat]
    change delimit _ ++ (delimit (bitEncode [fixed] ++
      (p (vertexFrames (encodeKG k n bits)) ++ g (bitEncode (edgesOfBits n bits)))) ++ _) = _
    rw [vertexFrames_spec, hp', hg', marks_code]
    simp [target, graph, productCode, bitEncode_eq_flatMap, List.flatMap_append,
      BinaryNatEncoding.bitEncode_nat, Nat.add_assoc]
  · simp [cliqueToDensest, hb]

/-- **SAT reduces to INDUCED MATCHING on bipartite graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Cameron (1989); Stockmeyer and Vazirani (1982). -/
public theorem satDec_polyManyOneRed_maximumInducedMatchingBipartite :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec maximumInducedMatchingBipartiteDec := by
  obtain ⟨f, hf, hf₀, hf'⟩ := poly_reduce
  have he {n : ℕ} {bits : Bits} (e) (h : e ∈ edgesOfBits n bits) : e.1 < n ∧ e.2 < n :=
    ⟨(edgesOfBits_lt h).1.trans (edgesOfBits_lt h).2, (edgesOfBits_lt h).2⟩
  have bad : maximumInducedMatchingBipartiteDec [] = false := rfl
  have hred : PolyManyOneRed indSetDec maximumInducedMatchingBipartiteDec := by
    refine ⟨f, hf, fun x => ?_⟩
    cases hx : decodeKG x with
    | none =>
      rw [hf₀ x (by simp [cliqueToDensest, hx]), bad, indSetDec, kgDec_of_decodeKG_eq_none hx]
    | some v =>
      obtain ⟨k, n, bits⟩ := v
      rw [decodeKG_eq_some_iff.mp hx, hf', Bool.eq_iff_iff]
      by_cases hb : bits.length = (pairs n).length
      · simp only [hb, ite_true, indSetDec, kgDec_encodeKG_eq_true, true_and,
          maximumInducedMatchingBipartiteDec, bitDecode_bitEncode, decide_eq_true_eq]
        rw [and_iff_right (target_wf he), independent_iff hb]
        exact ⟨fun ⟨_, h, hk⟩ => from_independent h hk, to_independent he⟩
      · simp [hb, bad, indSetDec, kgDec_encodeKG_eq_true]
  exact (satDec_polyManyOneRed_cliqueDec.trans cliqueDec_polyManyOneRed_indSetDec).trans hred

end MetaMathlibExt.Complexity.NPComplete.MaximumInducedMatchingBipartite
