/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetDirectedDegreeTwoDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Correct
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.Karp.CliqueCorrect
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Combinatorics.SimpleGraph.VertexCover
import Mathlib.Data.Fintype.Card

/-!
# SAT reduces to FEEDBACK VERTEX SET on digraphs with in- and out-degree at most 2

This module proves `satDec_polyManyOneRed_feedbackVertexSetDirectedDegreeTwo`: SAT reduces to
FEEDBACK VERTEX SET on digraphs with no in- or out-degree exceeding 2.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetDirectedDegreeTwo

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect (edgesOfBits cliqueToDensest)

/-! ### Gadget nodes -/

-- Node `j` of side `t` in the gadget of the vertex `v`, for `n` vertices and `m` edges: side `0`
-- is the entry chain and side `1` the exit chain. The vertex `v` itself joins the two chains.
private def node (n m v j t : ℕ) : ℕ := n + 2 * (v * m + j) + t

-- The vertex whose gadget has the node `x`, the position of `x` in its chain, and its side.
private def owner (n m x : ℕ) : ℕ := if x < n then x else (x - n) / 2 / m

private def slot (n m x : ℕ) : ℕ := (x - n) / 2 % m

private def side (n x : ℕ) : ℕ := (x - n) % 2

private theorem le_node (n m v j t : ℕ) : n ≤ node n m v j t := by
  unfold node; omega

private theorem node_lt {n m v j t : ℕ} (hv : v < n) (hj : j < m) (ht : t < 2) :
    node n m v j t < n + 2 * (n * m) := by
  have h : v * m + j < n * m :=
    calc v * m + j < v * m + m := by omega
      _ = (v + 1) * m := (Nat.succ_mul v m).symm
      _ ≤ n * m := Nat.mul_le_mul_right m hv
  unfold node; omega

private theorem node_sub_div (n m v j t : ℕ) (ht : t < 2) :
    (node n m v j t - n) / 2 = j + v * m := by
  unfold node; omega

private theorem side_node {n m v j t : ℕ} (ht : t < 2) : side n (node n m v j t) = t := by
  unfold side node; omega

private theorem slot_node {n m v j t : ℕ} (hj : j < m) (ht : t < 2) :
    slot n m (node n m v j t) = j := by
  rw [slot, node_sub_div n m v j t ht, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

private theorem owner_node {n m v j t : ℕ} (hj : j < m) (ht : t < 2) :
    owner n m (node n m v j t) = v := by
  have hn := le_node n m v j t
  rw [owner, ite_eq_right (by omega), node_sub_div n m v j t ht,
    Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]

private theorem owner_lt {n m x : ℕ} (hx : x < n + 2 * (n * m)) : owner n m x < n := by
  unfold owner
  split
  · assumption
  · have hq : (x - n) / 2 < n * m := by omega
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp at hq
    · exact (Nat.div_lt_iff_lt_mul hm).2 hq

/-! ### The vertices that end an edge -/

-- The positions before `p.2` of the edges with the end `p.1`.
private def touching (E : List (ℕ × ℕ)) (p : ℕ × ℕ) : List ℕ :=
  E.zipIdx.flatMap fun q => if decide ((q.1.1 = p.1 ∨ q.1.2 = p.1) ∧ q.2 < p.2) then [q.2] else []

-- The ends of the edges, each listed at the first edge that has it.
private def ends (E : List (ℕ × ℕ)) : List ℕ :=
  E.zipIdx.flatMap fun q =>
    (if (touching E (q.1.1, q.2)).length = 0 then [q.1.1] else []) ++
      if (touching E (q.1.2, q.2)).length = 0 then [q.1.2] else []

private theorem touching_eq_zero {E : List (ℕ × ℕ)} {v j : ℕ} :
    (touching E (v, j)).length = 0 ↔ ∀ i < j, ∀ e, E[i]? = some e → e.1 ≠ v ∧ e.2 ≠ v := by
  rw [List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
  constructor
  · intro h i hi e he
    refine ⟨fun h1 => h i ?_, fun h2 => h i ?_⟩ <;>
      refine List.mem_flatMap.2 ⟨(e, i), List.mem_zipIdx_iff_getElem?.2 he, ?_⟩ <;> simp [*]
  · intro h x hx
    obtain ⟨q, hq, hm⟩ := List.mem_flatMap.1 hx
    by_cases hc : (q.1.1 = v ∨ q.1.2 = v) ∧ q.2 < j
    · have := h q.2 hc.2 q.1 (List.mem_zipIdx_iff_getElem?.1 hq)
      rcases hc.1 with h1 | h1
      · exact this.1 h1
      · exact this.2 h1
    · rw [ite_eq_right (by simpa using hc)] at hm
      exact List.not_mem_nil hm

private theorem mem_ends {E : List (ℕ × ℕ)} {v : ℕ} : v ∈ ends E ↔ ∃ e ∈ E, e.1 = v ∨ e.2 = v := by
  constructor
  · intro h
    obtain ⟨q, hq, h⟩ := List.mem_flatMap.1 h
    have he : q.1 ∈ E := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hq)
    simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton] at h
    rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨q.1, he, Or.inl rfl⟩
    · exact ⟨q.1, he, Or.inr rfl⟩
  · rintro ⟨e, he, hv⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    classical
    have hex : ∃ i, ∃ h : i < E.length, E[i].1 = v ∨ E[i].2 = v := ⟨i, hi, hv⟩
    obtain ⟨h₀, hv₀⟩ := Nat.find_spec hex
    have hfresh : (touching E (v, Nat.find hex)).length = 0 := by
      refine touching_eq_zero.2 fun i' hi' f hf => ?_
      obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hf
      have := Nat.find_min hex hi'
      push Not at this
      exact this hlt
    refine List.mem_flatMap.2 ⟨(E[Nat.find hex], Nat.find hex),
      List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem h₀), ?_⟩
    simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton]
    rcases hv₀ with h | h
    · exact Or.inl ⟨by rw [h]; exact hfresh, h.symm⟩
    · exact Or.inr ⟨by rw [h]; exact hfresh, h.symm⟩

private theorem zipIdx_lt (E : List (ℕ × ℕ)) : E.zipIdx.Pairwise fun a b => a.2 < b.2 := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_zipIdx]
  omega

private theorem nodup_ends {E : List (ℕ × ℕ)} (hne : ∀ e ∈ E, e.1 ≠ e.2) : (ends E).Nodup := by
  rw [ends, List.nodup_flatMap]
  refine ⟨fun q hq => ?_, (zipIdx_lt E).imp_of_mem fun {a b} ha _ hab => ?_⟩
  · have h := hne q.1 (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hq))
    split_ifs <;> simp [h]
  · rw [Function.onFun, List.disjoint_left]
    intro v hva hvb
    simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton] at hva hvb
    have ha' := List.mem_zipIdx_iff_getElem?.1 ha
    have hv : a.1.1 = v ∨ a.1.2 = v := by rcases hva with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp
    rcases hvb with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
    · have := touching_eq_zero.1 h a.2 hab a.1 ha'
      rcases hv with hv | hv
      · exact this.1 hv
      · exact this.2 hv

private theorem ends_lt {n : ℕ} {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < n) {v : ℕ}
    (hv : v ∈ ends E) : v < n := by
  obtain ⟨e, he, h⟩ := mem_ends.1 hv
  have := hE e he
  omega

private theorem ends_pos {E : List (ℕ × ℕ)} {v : ℕ} (hv : v ∈ ends E) : 0 < E.length := by
  obtain ⟨e, he, -⟩ := mem_ends.1 hv
  exact List.length_pos_of_mem he

/-! ### The digraph -/

-- The arcs of the gadget of `v` at position `j`: one step along each chain, or from the last
-- entry node to `v`.
private def steps (n m v j : ℕ) : List (ℕ × ℕ) :=
  if j + 1 < m then
    [(node n m v j 0, node n m v (j + 1) 0), (node n m v j 1, node n m v (j + 1) 1)]
  else [(node n m v j 0, v)]

-- The gadget of `v`: its entry chain leads to `v`, and `v` leads to its exit chain.
private def gadget (n m v : ℕ) : List (ℕ × ℕ) :=
  (v, node n m v 0 1) :: (List.range m).flatMap (steps n m v)

private def chains (n : ℕ) (E : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (ends E).flatMap (gadget n E.length)

-- For the edge at position `j`: an arc from exit node `j` of each end to entry node `j` of the
-- other end.
private def crossings (n : ℕ) (E : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  E.zipIdx.flatMap fun q =>
    [(node n E.length q.1.1 q.2 1, node n E.length q.1.2 q.2 0),
      (node n E.length q.1.2 q.2 1, node n E.length q.1.1 q.2 0)]

private def arcs (n : ℕ) (E : List (ℕ × ℕ)) : List (ℕ × ℕ) := chains n E ++ crossings n E

private theorem mem_chains {n : ℕ} {E : List (ℕ × ℕ)} {a : ℕ × ℕ} :
    a ∈ chains n E ↔ ∃ v ∈ ends E, a = (v, node n E.length v 0 1) ∨
      (∃ j, j + 1 < E.length ∧ (a = (node n E.length v j 0, node n E.length v (j + 1) 0) ∨
        a = (node n E.length v j 1, node n E.length v (j + 1) 1))) ∨
      ∃ j, j + 1 = E.length ∧ a = (node n E.length v j 0, v) := by
  simp only [chains, gadget, List.mem_flatMap, List.mem_cons, List.mem_range]
  constructor
  · rintro ⟨v, hv, h | ⟨j, hj, h⟩⟩
    · exact ⟨v, hv, Or.inl h⟩
    · unfold steps at h
      split_ifs at h with hj1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        exact ⟨v, hv, Or.inr (Or.inl ⟨j, hj1, h⟩)⟩
      · rw [List.mem_singleton] at h
        exact ⟨v, hv, Or.inr (Or.inr ⟨j, by omega, h⟩)⟩
  · rintro ⟨v, hv, h | ⟨j, hj, h⟩ | ⟨j, hj, h⟩⟩
    · exact ⟨v, hv, Or.inl h⟩
    · refine ⟨v, hv, Or.inr ⟨j, by omega, ?_⟩⟩
      rw [steps, ite_eq_left hj]
      simpa using h
    · refine ⟨v, hv, Or.inr ⟨j, by omega, ?_⟩⟩
      rw [steps, ite_eq_right (by omega)]
      simpa using h

private theorem mem_crossings {n : ℕ} {E : List (ℕ × ℕ)} {a : ℕ × ℕ} :
    a ∈ crossings n E ↔ ∃ j, ∃ h : j < E.length,
      a = (node n E.length E[j].1 j 1, node n E.length E[j].2 j 0) ∨
        a = (node n E.length E[j].2 j 1, node n E.length E[j].1 j 0) := by
  simp only [crossings, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨q, hq, h⟩
    obtain ⟨hlt, hq'⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hq)
    exact ⟨q.2, hlt, by rw [hq']; exact h⟩
  · rintro ⟨j, hj, h⟩
    exact ⟨(E[j], j), List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hj), h⟩

/-! ### The digraph is simple and has in- and out-degree at most 2 -/

private theorem arcs_bounds {n : ℕ} {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < n) :
    ∀ a ∈ arcs n E, a.1 < n + 2 * (n * E.length) ∧ a.2 < n + 2 * (n * E.length) ∧ a.1 ≠ a.2 := by
  intro a ha
  rcases List.mem_append.1 ha with ha | ha
  · obtain ⟨v, hv, h | ⟨j, hj, h | h⟩ | ⟨j, hj, h⟩⟩ := mem_chains.1 ha <;> subst h <;>
      have hvn := ends_lt hE hv <;> have hm := ends_pos hv
    · have h1 := node_lt (j := 0) (t := 1) hvn hm (by omega)
      have h2 := le_node n E.length v 0 1
      exact ⟨by dsimp only; omega, h1, by dsimp only; omega⟩
    · exact ⟨node_lt hvn (by omega) (by omega), node_lt hvn hj (by omega),
        by unfold node; omega⟩
    · exact ⟨node_lt hvn (by omega) (by omega), node_lt hvn hj (by omega),
        by unfold node; omega⟩
    · have := le_node n E.length v j 0
      exact ⟨node_lt hvn (by omega) (by omega), by dsimp only; omega, by dsimp only; omega⟩
  · obtain ⟨j, hj, h | h⟩ := mem_crossings.1 ha <;> subst h <;>
      have he := hE E[j] (List.getElem_mem hj) <;>
      exact ⟨node_lt (by omega) hj (by omega), node_lt (by omega) hj (by omega),
        by unfold node; omega⟩

private theorem steps_fst {n m v j : ℕ} {a : ℕ × ℕ} (ha : a ∈ steps n m v j) :
    a.1 = node n m v j 0 ∨ a.1 = node n m v j 1 := by
  unfold steps at ha
  split_ifs at ha
  · rcases List.mem_cons.1 ha with rfl | ha
    · exact Or.inl rfl
    · rw [List.mem_singleton] at ha; subst ha; exact Or.inr rfl
  · rw [List.mem_singleton] at ha; subst ha; exact Or.inl rfl

private theorem owner_gadget {n m v : ℕ} (hv : v < n) {a : ℕ × ℕ} (ha : a ∈ gadget n m v) :
    owner n m a.1 = v := by
  rcases List.mem_cons.1 ha with rfl | ha
  · exact ite_eq_left hv
  · obtain ⟨j, hj, ha⟩ := List.mem_flatMap.1 ha
    rw [List.mem_range] at hj
    rcases steps_fst ha with h | h <;> rw [h] <;> exact owner_node hj (by omega)

private theorem gadget_nodup {n m v : ℕ} (hv : v < n) : (gadget n m v).Nodup := by
  rw [gadget, List.nodup_cons, List.nodup_flatMap]
  refine ⟨fun h => ?_, ⟨fun j _ => ?_, (List.pairwise_lt_range (n := m)).imp_of_mem
    fun {j j'} hj hj' hjj' => List.disjoint_left.2 fun {a} h h' => ?_⟩⟩
  · obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 h
    have h0 := le_node n m v j 0
    have h1 := le_node n m v j 1
    rcases steps_fst hj with h | h <;> simp only at h <;> omega
  · unfold steps
    split_ifs
    · simp only [List.nodup_cons, List.mem_singleton, Prod.mk.injEq, List.not_mem_nil,
        not_false_eq_true, List.nodup_nil, and_true]
      unfold node; omega
    · exact List.nodup_singleton _
  · rw [List.mem_range] at hj hj'
    rcases steps_fst h with h1 | h1 <;> rcases steps_fst h' with h2 | h2 <;> rw [h1] at h2 <;>
      unfold node at h2 <;> omega

private theorem chains_nodup {n : ℕ} {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < n) :
    (chains n E).Nodup := by
  rw [chains, List.nodup_flatMap]
  refine ⟨fun v hv => gadget_nodup (ends_lt hE hv),
    (nodup_ends fun e he => (hE e he).1.ne).imp_of_mem
      fun {v v'} hv hv' hne => List.disjoint_left.2 fun {a} h h' => hne ?_⟩
  rw [← owner_gadget (ends_lt hE hv) h, owner_gadget (ends_lt hE hv') h']

private theorem crossings_nodup {n : ℕ} {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < n) :
    (crossings n E).Nodup := by
  rw [crossings, List.nodup_flatMap]
  refine ⟨fun q hq => ?_, (zipIdx_lt E).imp_of_mem fun {a b} ha hb hab => ?_⟩
  · obtain ⟨hlt, hq'⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hq)
    have h := hE q.1 (by rw [← hq']; exact List.getElem_mem hlt)
    simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_true, Prod.mk.injEq, not_and]
    intro h1
    have := congrArg (owner n E.length) h1
    rw [owner_node hlt (by omega), owner_node hlt (by omega)] at this
    omega
  · obtain ⟨ha', -⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 ha)
    obtain ⟨hb', -⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hb)
    rw [Function.onFun, List.disjoint_left]
    intro x hxa hxb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hxa hxb
    have key : ∀ u w : ℕ, node n E.length u a.2 1 = node n E.length w b.2 1 → False := by
      intro u w h
      have := congrArg (slot n E.length) h
      rw [slot_node ha' (by omega), slot_node hb' (by omega)] at this
      omega
    rcases hxa with rfl | rfl <;> rcases hxb with h | h <;>
      exact key _ _ (congrArg Prod.fst h)

private theorem chains_crossings_disjoint {n : ℕ} {E : List (ℕ × ℕ)}
    (hE : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < n) : List.Disjoint (chains n E) (crossings n E) := by
  rw [List.disjoint_left]
  intro a ha hb
  obtain ⟨j, hj, h | h⟩ := mem_crossings.1 hb <;> subst h <;>
    obtain ⟨v, hv, h | ⟨j', hj', h | h⟩ | ⟨j', hj', h⟩⟩ := mem_chains.1 ha <;>
    have hvn := ends_lt hE hv <;> simp only [Prod.mk.injEq] at h <;> unfold node at h <;> omega

-- The successor and the predecessor of a node along the chains.
private def chainNext (n m x : ℕ) : ℕ :=
  if x < n then node n m x 0 1
  else if side n x = 0 then
    (if slot n m x + 1 < m then node n m (owner n m x) (slot n m x + 1) 0 else owner n m x)
  else node n m (owner n m x) (slot n m x + 1) 1

private def chainPrev (n m x : ℕ) : ℕ :=
  if x < n then node n m x (m - 1) 0
  else if side n x = 0 then node n m (owner n m x) (slot n m x - 1) 0
  else if slot n m x = 0 then owner n m x else node n m (owner n m x) (slot n m x - 1) 1

private theorem chains_next_prev {n : ℕ} {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < n)
    {a : ℕ × ℕ} (ha : a ∈ chains n E) :
    a.2 = chainNext n E.length a.1 ∧ a.1 = chainPrev n E.length a.2 := by
  obtain ⟨v, hv, h | ⟨j, hj, h | h⟩ | ⟨j, hj, h⟩⟩ := mem_chains.1 ha <;> subst h <;>
    have hvn := ends_lt hE hv <;> have hm := ends_pos hv
  · have h1 : ¬ node n E.length v 0 1 < n := by have := le_node n E.length v 0 1; omega
    exact ⟨by simp [chainNext, hvn], by
      simp [chainPrev, h1, side_node, slot_node hm, owner_node hm]⟩
  · have h1 : ¬ node n E.length v j 0 < n := by have := le_node n E.length v j 0; omega
    have h2 : ¬ node n E.length v (j + 1) 0 < n := by
      have := le_node n E.length v (j + 1) 0; omega
    exact ⟨by simp [chainNext, h1, side_node, slot_node (show j < E.length by omega),
      owner_node (show j < E.length by omega), hj], by
      simp [chainPrev, h2, side_node, slot_node hj, owner_node hj]⟩
  · have h1 : ¬ node n E.length v j 1 < n := by have := le_node n E.length v j 1; omega
    have h2 : ¬ node n E.length v (j + 1) 1 < n := by
      have := le_node n E.length v (j + 1) 1; omega
    exact ⟨by simp [chainNext, h1, side_node, slot_node (show j < E.length by omega),
      owner_node (show j < E.length by omega)], by
      simp [chainPrev, h2, side_node, slot_node hj, owner_node hj]⟩
  · have h1 : ¬ node n E.length v j 0 < n := by have := le_node n E.length v j 0; omega
    have hj' : E.length - 1 = j := by omega
    exact ⟨by simp [chainNext, h1, side_node, slot_node (show j < E.length by omega),
      owner_node (show j < E.length by omega), hj], by simp [chainPrev, hvn, hj']⟩

-- The other end of the edge at position `j`, for one end `u` of it.
private def other (E : List (ℕ × ℕ)) (u j : ℕ) : ℕ :=
  if (E.getD j (0, 0)).1 = u then (E.getD j (0, 0)).2 else (E.getD j (0, 0)).1

-- The successor and the predecessor of a node along the arcs between gadgets.
private def crossNext (n : ℕ) (E : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
  node n E.length (other E (owner n E.length x) (slot n E.length x)) (slot n E.length x) 0

private def crossPrev (n : ℕ) (E : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
  node n E.length (other E (owner n E.length x) (slot n E.length x)) (slot n E.length x) 1

private theorem crossings_next_prev {n : ℕ} {E : List (ℕ × ℕ)}
    (hE : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < n) {a : ℕ × ℕ} (ha : a ∈ crossings n E) :
    a.2 = crossNext n E a.1 ∧ a.1 = crossPrev n E a.2 := by
  obtain ⟨j, hj, h | h⟩ := mem_crossings.1 ha <;> subst h <;>
    have hne := (hE E[j] (List.getElem_mem hj)).1.ne <;>
    have hg : E.getD j (0, 0) = E[j] := List.getD_eq_getElem _ _ hj <;>
    have ho1 : other E E[j].1 j = E[j].2 := (by rw [other, hg, ite_eq_left rfl]) <;>
    have ho2 : other E E[j].2 j = E[j].1 := (by rw [other, hg, ite_eq_right hne]) <;>
    simp [crossNext, crossPrev, owner_node hj, slot_node hj, ho1, ho2]

private theorem length_filter_le_one {l : List (ℕ × ℕ)} (hl : l.Nodup) {p : ℕ × ℕ → Bool}
    {c : ℕ × ℕ} (h : ∀ a ∈ l, p a = true → a = c) : (l.filter p).length ≤ 1 := by
  have hr : l.filter p = List.replicate (l.filter p).length c :=
    List.eq_replicate_iff.2 ⟨rfl, fun a ha => h a (List.mem_filter.1 ha).1 (List.mem_filter.1 ha).2⟩
  have hn := hl.filter p
  rw [hr, List.nodup_replicate] at hn
  exact hn

private theorem wellFormed_arcs {n k : ℕ} {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < n)
    (hk : 0 < k) (hkn : k ≤ n) : WellFormed (n + 2 * (n * E.length), arcs n E, k) := by
  have hc := chains_nodup hE
  have hx := crossings_nodup hE
  refine ⟨⟨List.nodup_append.2 ⟨hc, hx, ?_⟩, arcs_bounds hE⟩, fun x _ => ?_, hk,
    Nat.le_trans hkn (Nat.le_add_right _ _)⟩
  · intro a ha b hb hab
    subst hab
    exact chains_crossings_disjoint hE ha hb
  · simp only [arcs, List.filter_append, List.length_append]
    have h1 := length_filter_le_one hc (p := fun a => decide (a.2 = x))
      (c := (chainPrev n E.length x, x)) fun a ha hp => by
        have := chains_next_prev hE ha
        rw [decide_eq_true_eq] at hp
        exact Prod.ext (by rw [this.2, hp]) hp
    have h2 := length_filter_le_one hx (p := fun a => decide (a.2 = x))
      (c := (crossPrev n E x, x)) fun a ha hp => by
        have := crossings_next_prev hE ha
        rw [decide_eq_true_eq] at hp
        exact Prod.ext (by rw [this.2, hp]) hp
    have h3 := length_filter_le_one hc (p := fun a => decide (a.1 = x))
      (c := (x, chainNext n E.length x)) fun a ha hp => by
        have := chains_next_prev hE ha
        rw [decide_eq_true_eq] at hp
        exact Prod.ext hp (by rw [this.1, hp])
    have h4 := length_filter_le_one hx (p := fun a => decide (a.1 = x))
      (c := (x, crossNext n E x)) fun a ha hp => by
        have := crossings_next_prev hE ha
        rw [decide_eq_true_eq] at hp
        exact Prod.ext hp (by rw [this.1, hp])
    exact ⟨by omega, by omega⟩

/-! ### Feedback vertex sets and vertex covers -/

-- A potential that grows along every arc avoiding the vertices of the cover `T`.
private def potential (n m : ℕ) (T : Finset ℕ) (x : ℕ) : ℕ :=
  if x < n then 3 * m + 2
  else if side n x = 0 then (if owner n m x ∈ T then 4 * m + 4 else 2 * m + 2) + slot n m x
  else (if owner n m x ∈ T then 0 else 3 * m + 3) + slot n m x

private theorem potential_entry {n m v j : ℕ} (T : Finset ℕ) (hj : j < m) :
    potential n m T (node n m v j 0) = (if v ∈ T then 4 * m + 4 else 2 * m + 2) + j := by
  have := le_node n m v j 0
  simp [potential, show ¬ node n m v j 0 < n by omega, side_node, owner_node hj, slot_node hj]

private theorem potential_exit {n m v j : ℕ} (T : Finset ℕ) (hj : j < m) :
    potential n m T (node n m v j 1) = (if v ∈ T then 0 else 3 * m + 3) + j := by
  have := le_node n m v j 1
  simp [potential, show ¬ node n m v j 1 < n by omega, side_node, owner_node hj, slot_node hj]

private theorem potential_lt {n : ℕ} {E : List (ℕ × ℕ)} {T : Finset ℕ}
    (hE : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < n) (hT : ∀ e ∈ E, e.1 ∈ T ∨ e.2 ∈ T) {a : ℕ × ℕ}
    (ha : a ∈ arcs n E) (h1 : a.1 ∉ T) (h2 : a.2 ∉ T) :
    potential n E.length T a.1 < potential n E.length T a.2 := by
  rcases List.mem_append.1 ha with ha | ha
  · obtain ⟨v, hv, h | ⟨j, hj, h | h⟩ | ⟨j, hj, h⟩⟩ := mem_chains.1 ha <;> subst h <;>
      have hvn := ends_lt hE hv
    · simp only at h1
      rw [potential_exit T (ends_pos hv), potential, ite_eq_left hvn, ite_eq_right h1]
      omega
    · rw [potential_entry T (by omega), potential_entry T hj]
      split_ifs <;> omega
    · rw [potential_exit T (by omega), potential_exit T hj]
      split_ifs <;> omega
    · simp only at h2
      rw [potential_entry T (by omega), ite_eq_right h2, potential, ite_eq_left hvn]
      omega
  · obtain ⟨j, hj, h | h⟩ := mem_crossings.1 ha <;> subst h <;>
      have hc := hT E[j] (List.getElem_mem hj) <;>
      rw [potential_exit T hj, potential_entry T hj] <;> split_ifs <;> first | omega | tauto

private theorem rank_cycle {V : Type} {D : V → V → Prop} {r : V → ℕ} {k : ℕ}
    {f : Fin (k + 2) → V} (hf : SimpleGraph.IsDirectedCycle D k f)
    (hr : ∀ i : Fin (k + 1), r (f i.castSucc) < r (f i.succ)) : False := by
  have key : ∀ i (hi : i < k + 2), r (f 0) + i ≤ r (f ⟨i, hi⟩) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := hr ⟨i, by omega⟩
      have e1 : (⟨i, by omega⟩ : Fin (k + 1)).castSucc = ⟨i, by omega⟩ := rfl
      have e2 : (⟨i, by omega⟩ : Fin (k + 1)).succ = ⟨i + 1, hi⟩ := rfl
      rw [e1, e2] at h2
      omega
  have h := key (k + 1) (by omega)
  have hl : (⟨k + 1, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) := rfl
  rw [hl, ← hf.1] at h
  omega

-- The closed walk through the gadgets of the ends `u` and `w` of the edge at position `j`: along
-- the entry chain of `w` from node `j` to `w`, along its exit chain up to node `j`, over to entry
-- node `j` of `u`, and in the same way through the gadget of `u` back to the start.
private def half (n m c j i : ℕ) : ℕ :=
  if i < m - j then node n m c (j + i) 0
  else if i = m - j then c else node n m c (i - (m - j) - 1) 1

private def tour (n m u w j i : ℕ) : ℕ :=
  if i < m + 2 then half n m w j i
  else if i < 2 * m + 4 then half n m u j (i - (m + 2)) else node n m w j 0

private theorem half_step {n : ℕ} {E : List (ℕ × ℕ)} {c j i : ℕ} (hc : c ∈ ends E)
    (hj : j < E.length) (hi : i ≤ E.length) :
    (half n E.length c j i, half n E.length c j (i + 1)) ∈ chains n E := by
  rcases lt_trichotomy (i + 1) (E.length - j) with h | h | h
  · have e1 : half n E.length c j i = node n E.length c (j + i) 0 := by
      rw [half, ite_eq_left (show i < E.length - j by omega)]
    have e2 : half n E.length c j (i + 1) = node n E.length c (j + i + 1) 0 := by
      rw [half, ite_eq_left h]; rfl
    rw [e1, e2]
    exact mem_chains.2 ⟨c, hc, Or.inr (Or.inl ⟨j + i, by omega, Or.inl rfl⟩)⟩
  · have e1 : half n E.length c j i = node n E.length c (j + i) 0 := by
      rw [half, ite_eq_left (show i < E.length - j by omega)]
    have e2 : half n E.length c j (i + 1) = c := by
      rw [half, ite_eq_right (show ¬ (i + 1 < E.length - j) by omega), ite_eq_left h]
    rw [e1, e2]
    exact mem_chains.2 ⟨c, hc, Or.inr (Or.inr ⟨j + i, by omega, rfl⟩)⟩
  · have e2 : half n E.length c j (i + 1) = node n E.length c (i - (E.length - j)) 1 := by
      rw [half, ite_eq_right (show ¬ (i + 1 < E.length - j) by omega),
        ite_eq_right (show ¬ (i + 1 = E.length - j) by omega),
        show i + 1 - (E.length - j) - 1 = i - (E.length - j) by omega]
    by_cases h' : i = E.length - j
    · have e1 : half n E.length c j i = c := by
        rw [half, ite_eq_right (show ¬ (i < E.length - j) by omega), ite_eq_left h']
      rw [e1, e2, show i - (E.length - j) = 0 by omega]
      exact mem_chains.2 ⟨c, hc, Or.inl rfl⟩
    · have e1 : half n E.length c j i = node n E.length c (i - (E.length - j) - 1) 1 := by
        rw [half, ite_eq_right (show ¬ (i < E.length - j) by omega), ite_eq_right h']
      rw [e1, e2, show i - (E.length - j) = i - (E.length - j) - 1 + 1 by omega]
      exact mem_chains.2 ⟨c, hc, Or.inr (Or.inl ⟨i - (E.length - j) - 1, by omega, Or.inr rfl⟩)⟩

private theorem tour_step {n : ℕ} {E : List (ℕ × ℕ)} {j : ℕ} (hj : j < E.length) {i : ℕ}
    (hi : i < 2 * E.length + 4) :
    (tour n E.length E[j].1 E[j].2 j i, tour n E.length E[j].1 E[j].2 j (i + 1)) ∈ arcs n E := by
  have hu : E[j].1 ∈ ends E := mem_ends.2 ⟨E[j], List.getElem_mem hj, Or.inl rfl⟩
  have hw : E[j].2 ∈ ends E := mem_ends.2 ⟨E[j], List.getElem_mem hj, Or.inr rfl⟩
  have hl0 : ∀ c, half n E.length c j 0 = node n E.length c j 0 := fun c => by
    rw [half, ite_eq_left (show 0 < E.length - j by omega), Nat.add_zero]
  have hl1 : ∀ c, half n E.length c j (E.length + 1) = node n E.length c j 1 := fun c => by
    rw [half, ite_eq_right (show ¬ (E.length + 1 < E.length - j) by omega),
      ite_eq_right (show ¬ (E.length + 1 = E.length - j) by omega),
      show E.length + 1 - (E.length - j) - 1 = j by omega]
  rcases Nat.lt_or_ge i (E.length + 1) with h1 | h1
  · have e1 : tour n E.length E[j].1 E[j].2 j i = half n E.length E[j].2 j i := by
      rw [tour, ite_eq_left (show i < E.length + 2 by omega)]
    have e2 : tour n E.length E[j].1 E[j].2 j (i + 1) = half n E.length E[j].2 j (i + 1) := by
      rw [tour, ite_eq_left (show i + 1 < E.length + 2 by omega)]
    rw [e1, e2]
    exact List.mem_append_left _ (half_step hw hj (by omega))
  rcases Nat.lt_or_ge i (E.length + 2) with h2 | h2
  · obtain rfl : i = E.length + 1 := by omega
    have e1 : tour n E.length E[j].1 E[j].2 j (E.length + 1) = node n E.length E[j].2 j 1 := by
      rw [tour, ite_eq_left (show E.length + 1 < E.length + 2 by omega), hl1]
    have e2 : tour n E.length E[j].1 E[j].2 j (E.length + 1 + 1) = node n E.length E[j].1 j 0 := by
      rw [tour, ite_eq_right (show ¬ (E.length + 1 + 1 < E.length + 2) by omega),
        ite_eq_left (show E.length + 1 + 1 < 2 * E.length + 4 by omega),
        show E.length + 1 + 1 - (E.length + 2) = 0 by omega, hl0]
    rw [e1, e2]
    exact List.mem_append_right _ (mem_crossings.2 ⟨j, hj, Or.inr rfl⟩)
  rcases Nat.lt_or_ge i (2 * E.length + 3) with h3 | h3
  · have e1 : tour n E.length E[j].1 E[j].2 j i =
        half n E.length E[j].1 j (i - (E.length + 2)) := by
      rw [tour, ite_eq_right (show ¬ (i < E.length + 2) by omega),
        ite_eq_left (show i < 2 * E.length + 4 by omega)]
    have e2 : tour n E.length E[j].1 E[j].2 j (i + 1) =
        half n E.length E[j].1 j (i - (E.length + 2) + 1) := by
      rw [tour, ite_eq_right (show ¬ (i + 1 < E.length + 2) by omega),
        ite_eq_left (show i + 1 < 2 * E.length + 4 by omega),
        show i + 1 - (E.length + 2) = i - (E.length + 2) + 1 by omega]
    rw [e1, e2]
    exact List.mem_append_left _ (half_step hu hj (by omega))
  · obtain rfl : i = 2 * E.length + 3 := by omega
    have e1 : tour n E.length E[j].1 E[j].2 j (2 * E.length + 3) = node n E.length E[j].1 j 1 := by
      rw [tour, ite_eq_right (show ¬ (2 * E.length + 3 < E.length + 2) by omega),
        ite_eq_left (show 2 * E.length + 3 < 2 * E.length + 4 by omega),
        show 2 * E.length + 3 - (E.length + 2) = E.length + 1 by omega, hl1]
    have e2 : tour n E.length E[j].1 E[j].2 j (2 * E.length + 3 + 1) =
        node n E.length E[j].2 j 0 := by
      rw [tour, ite_eq_right (show ¬ (2 * E.length + 3 + 1 < E.length + 2) by omega),
        ite_eq_right (show ¬ (2 * E.length + 3 + 1 < 2 * E.length + 4) by omega)]
    rw [e1, e2]
    exact List.mem_append_right _ (mem_crossings.2 ⟨j, hj, Or.inl rfl⟩)

private theorem tour_lt {n : ℕ} {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < n) {j : ℕ}
    (hj : j < E.length) (i : ℕ) :
    tour n E.length E[j].1 E[j].2 j i < n + 2 * (n * E.length) := by
  have he := hE E[j] (List.getElem_mem hj)
  have hh : ∀ c i, c < n → i ≤ E.length + 1 → half n E.length c j i < n + 2 * (n * E.length) := by
    intro c i hc hi
    unfold half
    split_ifs
    · exact node_lt hc (by omega) (by omega)
    · omega
    · exact node_lt hc (by omega) (by omega)
  unfold tour
  split_ifs
  · exact hh _ _ (by omega) (by omega)
  · exact hh _ _ (by omega) (by omega)
  · exact node_lt (by omega) hj (by omega)

private theorem owner_tour {n : ℕ} {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < n) {j : ℕ}
    (hj : j < E.length) (i : ℕ) :
    owner n E.length (tour n E.length E[j].1 E[j].2 j i) = E[j].1 ∨
      owner n E.length (tour n E.length E[j].1 E[j].2 j i) = E[j].2 := by
  have he := hE E[j] (List.getElem_mem hj)
  have hh : ∀ c i, c < n → i ≤ E.length + 1 → owner n E.length (half n E.length c j i) = c := by
    intro c i hc hi
    unfold half
    split_ifs
    · exact owner_node (by omega) (by omega)
    · rw [owner, ite_eq_left hc]
    · exact owner_node (by omega) (by omega)
  unfold tour
  split_ifs
  · exact Or.inr (hh _ _ (by omega) (by omega))
  · exact Or.inl (hh _ _ (by omega) (by omega))
  · exact Or.inr (owner_node hj (by omega))

-- The digraph has a feedback vertex set of at most `k` vertices exactly when the graph has a
-- vertex cover of at most `k` vertices.
private theorem feasible_iff {n k : ℕ} {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < n) :
    FeedbackVertexSetDirectedFeasible (n + 2 * (n * E.length), arcs n E, k) ↔
      ∃ T : Finset ℕ, T.card ≤ k ∧ (∀ v ∈ T, v < n) ∧ ∀ e ∈ E, e.1 ∈ T ∨ e.2 ∈ T := by
  constructor
  · rintro ⟨S, hS, hhit⟩
    refine ⟨S.image fun x => owner n E.length x.val, Finset.card_image_le.trans hS,
      fun v hv => ?_, fun e he => ?_⟩
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hv
      exact owner_lt x.2
    · by_contra hcon
      rw [not_or] at hcon
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
      obtain ⟨i, hi⟩ := hhit (2 * E.length + 3)
        (fun i => ⟨tour n E.length E[j].1 E[j].2 j i, tour_lt hE hj i⟩)
        ⟨Fin.ext (by
          change tour n E.length E[j].1 E[j].2 j 0 =
            tour n E.length E[j].1 E[j].2 j (2 * E.length + 4)
          rw [tour, ite_eq_left (show 0 < E.length + 2 by omega), half,
            ite_eq_left (show 0 < E.length - j by omega), tour,
            ite_eq_right (show ¬ (2 * E.length + 4 < E.length + 2) by omega),
            ite_eq_right (show ¬ (2 * E.length + 4 < 2 * E.length + 4) by omega), Nat.add_zero]),
          fun i => tour_step hj i.2⟩
      rcases owner_tour hE hj i with h | h
      · exact hcon.1 (Finset.mem_image.2 ⟨_, hi, h⟩)
      · exact hcon.2 (Finset.mem_image.2 ⟨_, hi, h⟩)
  · rintro ⟨T, hT, -, hcov⟩
    refine ⟨Finset.univ.filter fun x : Fin (n + 2 * (n * E.length)) => (x : ℕ) ∈ T, ?_,
      fun k' f hf => ?_⟩
    · have hsub : (Finset.univ.filter fun x : Fin (n + 2 * (n * E.length)) =>
          (x : ℕ) ∈ T).map Fin.valEmbedding ⊆ T := by
        intro v hv
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hv
        simpa using hx
      have := Finset.card_le_card hsub
      rw [Finset.card_map] at this
      exact this.trans hT
    · by_contra hno
      push Not at hno
      refine rank_cycle hf
        (r := fun x : Fin (n + 2 * (n * E.length)) => potential n E.length T x) fun i => ?_
      have h1 : (f i.castSucc : ℕ) ∉ T := by simpa using hno i.castSucc
      have h2 : (f i.succ : ℕ) ∉ T := by simpa using hno i.succ
      exact potential_lt hE hcov (a := ((f i.castSucc : ℕ), (f i.succ : ℕ))) (hf.2 i) h1 h2

/-! ### The reduction -/

private theorem cover_iff {n k : ℕ} {bits : List Bool}
    (hb : bits.length = (Cslib.Complexity.Karp.pairs n).length) (hk : k ≤ n) :
    (∃ s : Finset (Fin n), s.card = k ∧
      (Cslib.Complexity.Karp.toGraph n bits).IsVertexCover (s : Set (Fin n))) ↔
      ∃ T : Finset ℕ, T.card ≤ k ∧ (∀ v ∈ T, v < n) ∧
        ∀ e ∈ edgesOfBits n bits, e.1 ∈ T ∨ e.2 ∈ T := by
  open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect in
  constructor
  · rintro ⟨s, hs, hcov⟩
    refine ⟨s.map Fin.valEmbedding, by simp [hs], fun v hv => ?_, fun e he => ?_⟩
    · obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 hv
      exact x.2
    · obtain ⟨h1, h2⟩ := edge_increasing he
      have hadj : (Cslib.Complexity.Karp.toGraph n bits).Adj ⟨e.1, h1.trans h2⟩ ⟨e.2, h2⟩ :=
        ⟨fun h => h1.ne (congrArg Fin.val h), (mem_edges hb h1 h2).1 he⟩
      rcases hcov hadj with h | h
      · exact Or.inl (Finset.mem_map.2 ⟨_, h, rfl⟩)
      · exact Or.inr (Finset.mem_map.2 ⟨_, h, rfl⟩)
  · rintro ⟨T, hT, -, hcov⟩
    have hsub : (Finset.univ.filter fun x : Fin n => (x : ℕ) ∈ T).map Fin.valEmbedding ⊆ T := by
      intro v hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hv
      simpa using hx
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_map] at hcard
    obtain ⟨s, hsub', hs⟩ := Finset.exists_superset_card_eq
      (s := Finset.univ.filter fun x : Fin n => (x : ℕ) ∈ T) (n := k) (by omega)
      (by simpa using hk)
    refine ⟨s, hs, fun x y hxy => ?_⟩
    have key : ∀ a b : Fin n, (a : ℕ) < b →
        Cslib.Complexity.Karp.adjBits n bits a b = true → a ∈ s ∨ b ∈ s := by
      intro a b hab h
      rcases hcov _ ((mem_edges hb hab b.2).2 h) with h' | h'
      · exact Or.inl (hsub' (by simpa using h'))
      · exact Or.inr (hsub' (by simpa using h'))
    obtain ⟨hne, hadj⟩ := hxy
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact key x y h hadj
    · have hadj' : Cslib.Complexity.Karp.adjBits n bits y x = true := by
        rwa [Cslib.Complexity.Karp.adjBits, min_comm, max_comm]
      exact (key y x h hadj').symm

private theorem dec_bitEncode (i : FeedbackVertexSetDirectedInstance) :
    feedbackVertexSetDirectedDegreeTwoDec (bitEncode i) = true ↔
      WellFormed i ∧ FeedbackVertexSetDirectedFeasible i := by
  simp only [feedbackVertexSetDirectedDegreeTwoDec, bitDecode_bitEncode, decide_eq_true_eq]

private theorem no_instance :
    feedbackVertexSetDirectedDegreeTwoDec
      (bitEncode ((0, [], 0) : FeedbackVertexSetDirectedInstance)) = false := by
  simp [feedbackVertexSetDirectedDegreeTwoDec, bitDecode_bitEncode, WellFormed]

private theorem yes_instance :
    feedbackVertexSetDirectedDegreeTwoDec
      (bitEncode ((1, [], 1) : FeedbackVertexSetDirectedInstance)) = true := by
  rw [dec_bitEncode]
  refine ⟨⟨⟨List.nodup_nil, by simp⟩, fun v _ => by simp, by norm_num, le_rfl⟩,
    ⟨∅, by simp, fun m f hf => absurd (hf.2 0) (by simp [Arc])⟩⟩

-- The instance for the canonical vertex cover tuple `(n, E, k, _)`: the digraph of the gadgets
-- with the bound `k`; a fixed yes-instance when `k = 0` and there is no edge; and a fixed
-- no-instance when `k = 0` and there is an edge, and when `k > n`.
private def toFVS (s : ℕ × List (ℕ × ℕ) × ℕ × ℕ) : FeedbackVertexSetDirectedInstance :=
  if s.2.2.1 ≤ s.1 then
    if s.2.2.1 = 0 then (if s.2.1.length = 0 then (1, [], 1) else (0, [], 0))
    else (s.1 + 2 * (s.1 * s.2.1.length), arcs s.1 s.2.1, s.2.2.1)
  else (0, [], 0)

private def toBits (w : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) w).elim
    ((0, [], 0) : FeedbackVertexSetDirectedInstance) toFVS)

private theorem vertexCoverDec_eq (x : List Bool) :
    Cslib.Complexity.Karp.vertexCoverDec x =
      feedbackVertexSetDirectedDegreeTwoDec (toBits (cliqueToDensest x)) := by
  have hnil : toBits [] = bitEncode ((0, [], 0) : FeedbackVertexSetDirectedInstance) := rfl
  cases hx : Cslib.Complexity.Karp.decodeKG x with
  | none =>
    rw [cliqueToDensest, hx, hnil, no_instance]
    exact Cslib.Complexity.Karp.kgDec_of_decodeKG_eq_none hx
  | some q =>
    obtain ⟨k, n, bits⟩ := q
    rw [cliqueToDensest, hx]
    rw [Cslib.Complexity.Karp.decodeKG_eq_some_iff] at hx
    subst hx
    dsimp only
    apply Bool.eq_iff_iff.2
    rw [show Cslib.Complexity.Karp.vertexCoverDec _ = Cslib.Complexity.Karp.kgDec _ _ from rfl,
      Cslib.Complexity.Karp.kgDec_encodeKG_eq_true]
    by_cases hb : bits.length = (Cslib.Complexity.Karp.pairs n).length
    · rw [ite_eq_left hb, toBits, bitDecode_bitEncode, Option.elim]
      have hE : ∀ e ∈ edgesOfBits n bits, e.1 < e.2 ∧ e.2 < n := fun e he =>
        Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect.edge_increasing he
      simp only [toFVS, hb, true_and]
      by_cases hkn : k ≤ n
      · rw [ite_eq_left hkn, cover_iff hb hkn]
        by_cases hk : k = 0
        · subst hk
          by_cases hE0 : (edgesOfBits n bits).length = 0
          · rw [ite_eq_left rfl, ite_eq_left hE0, yes_instance]
            rw [List.length_eq_zero_iff] at hE0
            exact iff_of_true ⟨∅, by simp, by simp, by simp [hE0]⟩ rfl
          · rw [ite_eq_left rfl, ite_eq_right hE0, no_instance]
            refine iff_of_false ?_ (by simp)
            rintro ⟨T, hT, -, hcov⟩
            obtain ⟨e, he⟩ := List.exists_mem_of_length_pos (Nat.pos_of_ne_zero hE0)
            rw [Nat.le_zero, Finset.card_eq_zero] at hT
            subst hT
            simpa using hcov e he
        · rw [ite_eq_right hk, dec_bitEncode, feasible_iff hE]
          exact (and_iff_right (wellFormed_arcs hE (Nat.pos_of_ne_zero hk) hkn)).symm
      · rw [ite_eq_right hkn, no_instance]
        refine iff_of_false ?_ (by simp)
        rintro ⟨s, rfl, -⟩
        exact hkn (by simpa using s.card_le_univ)
    · rw [ite_eq_right hb, hnil, no_instance]
      simp [hb]

private theorem polyToFVS : PolyRaw toFVS := by
  have hEq : ∀ {β : Type} [BitstringEncoding β] {f g : β → ℕ}, PolyRaw f → PolyRaw g →
      PolyRaw fun b => decide (f b = g b) := fun hf hg =>
    PolyRaw.comp (g := fun p : ℕ × ℕ => decide (p.1 = p.2)) (PolyRaw.pair hf hg) PolyRaw.natEq
  have hLt : ∀ {β : Type} [BitstringEncoding β] {f g : β → ℕ}, PolyRaw f → PolyRaw g →
      PolyRaw fun b => decide (f b < g b) := fun hf hg =>
    PolyRaw.comp (g := fun p : ℕ × ℕ => decide (p.1 < p.2)) (PolyRaw.pair hf hg) PolyRaw.natLt
  have hNode : ∀ {β : Type} [BitstringEncoding β] {fn fm fv fj : β → ℕ} (t : ℕ), PolyRaw fn →
      PolyRaw fm → PolyRaw fv → PolyRaw fj → PolyRaw fun b => node (fn b) (fm b) (fv b) (fj b) t :=
    fun t hn hm hv hj => PolyRaw.natAdd (PolyRaw.natAdd hn (PolyRaw.natMul (PolyRaw.const 2)
      (PolyRaw.natAdd (PolyRaw.natMul hv hm) hj))) (PolyRaw.const t)
  -- The earlier positions of the edges with a given end, under the input `(r, q)` for an indexed
  -- edge `q`.
  have hTouch : PolyRaw fun r : List (ℕ × ℕ) × (ℕ × ℕ) => touching r.1 r.2 := by
    have hq : PolyRaw fun s : (List (ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) => s.2.2 :=
      PolyRaw.comp PolyRaw.snd PolyRaw.snd
    have hj : PolyRaw fun s : (List (ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) => s.1.2.2 :=
      PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.snd) PolyRaw.snd
    have hv : PolyRaw fun s : (List (ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) => s.1.2.1 :=
      PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.snd) PolyRaw.fst
    have hu : PolyRaw fun s : (List (ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) => s.2.1.1 :=
      PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.fst) PolyRaw.fst
    have hw : PolyRaw fun s : (List (ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) => s.2.1.2 :=
      PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.fst) PolyRaw.snd
    exact PolyRaw.listFlatMap (h := fun r : List (ℕ × ℕ) × (ℕ × ℕ) => r.1.zipIdx)
      (f := fun r q => if decide ((q.1.1 = r.2.1 ∨ q.1.2 = r.2.1) ∧ q.2 < r.2.2) then [q.2] else [])
      (PolyRaw.comp (g := fun l : List (ℕ × ℕ) => l.zipIdx) PolyRaw.fst PolyRaw.zipIdx)
      ((PolyRaw.ite (PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· || ·) (hEq hu hv) (hEq hw hv))
          (hLt hq hj)) (PolyRaw.singleton hq) PolyRaw.nil).congr
        fun s => by simp only [Bool.decide_and, Bool.decide_or])
  -- The ends of the edges, under the input `(E, q)` for an indexed edge `q`.
  have hEnds : PolyRaw ends := by
    have hq : PolyRaw fun s : List (ℕ × ℕ) × ((ℕ × ℕ) × ℕ) => s.2.2 :=
      PolyRaw.comp PolyRaw.snd PolyRaw.snd
    have hfresh : ∀ {g : List (ℕ × ℕ) × ((ℕ × ℕ) × ℕ) → ℕ}, PolyRaw g →
        PolyRaw fun s : List (ℕ × ℕ) × ((ℕ × ℕ) × ℕ) =>
          if (touching s.1 (g s, s.2.2)).length = 0 then [g s] else [] := fun hg =>
      (PolyRaw.ite (hEq (PolyRaw.comp (g := fun l : List ℕ => l.length)
          (PolyRaw.comp (PolyRaw.pair PolyRaw.fst (PolyRaw.pair hg hq)) hTouch) PolyRaw.length)
          (PolyRaw.const 0)) (PolyRaw.singleton hg) PolyRaw.nil).congr
        fun s => by simp only [decide_eq_true_eq]
    exact PolyRaw.listFlatMap (h := fun E : List (ℕ × ℕ) => E.zipIdx)
      (f := fun E q => (if (touching E (q.1.1, q.2)).length = 0 then [q.1.1] else []) ++
        if (touching E (q.1.2, q.2)).length = 0 then [q.1.2] else [])
      PolyRaw.zipIdx
      (PolyRaw.append (hfresh (PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.fst) PolyRaw.fst))
        (hfresh (PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.fst) PolyRaw.snd)))
  -- The vertex count, the edges, their number and the bound of the canonical tuple.
  have hn : PolyRaw fun s : ℕ × List (ℕ × ℕ) × ℕ × ℕ => s.1 := PolyRaw.fst
  have hE : PolyRaw fun s : ℕ × List (ℕ × ℕ) × ℕ × ℕ => s.2.1 :=
    PolyRaw.comp PolyRaw.snd PolyRaw.fst
  have hm : PolyRaw fun s : ℕ × List (ℕ × ℕ) × ℕ × ℕ => s.2.1.length :=
    PolyRaw.comp (g := fun l : List (ℕ × ℕ) => l.length) hE PolyRaw.length
  have hk : PolyRaw fun s : ℕ × List (ℕ × ℕ) × ℕ × ℕ => s.2.2.1 :=
    PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.snd) PolyRaw.fst
  -- The chains, under the input `((s, v), j)` for a vertex `v` and a position `j`.
  have hSteps : PolyRaw fun d : ((ℕ × List (ℕ × ℕ) × ℕ × ℕ) × ℕ) × ℕ =>
      steps d.1.1.1 d.1.1.2.1.length d.1.2 d.2 := by
    have dn : PolyRaw fun d : ((ℕ × List (ℕ × ℕ) × ℕ × ℕ) × ℕ) × ℕ => d.1.1.1 :=
      PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.fst) hn
    have dm : PolyRaw fun d : ((ℕ × List (ℕ × ℕ) × ℕ × ℕ) × ℕ) × ℕ => d.1.1.2.1.length :=
      PolyRaw.comp (g := fun s : ℕ × List (ℕ × ℕ) × ℕ × ℕ => s.2.1.length)
        (PolyRaw.comp PolyRaw.fst PolyRaw.fst) hm
    have dv : PolyRaw fun d : ((ℕ × List (ℕ × ℕ) × ℕ × ℕ) × ℕ) × ℕ => d.1.2 :=
      PolyRaw.comp PolyRaw.fst PolyRaw.snd
    have dj : PolyRaw fun d : ((ℕ × List (ℕ × ℕ) × ℕ × ℕ) × ℕ) × ℕ => d.2 := PolyRaw.snd
    have dj1 := PolyRaw.comp dj PolyRaw.succ
    exact (PolyRaw.ite (hLt dj1 dm)
      (PolyRaw.cons (PolyRaw.pair (hNode 0 dn dm dv dj) (hNode 0 dn dm dv dj1))
        (PolyRaw.singleton (PolyRaw.pair (hNode 1 dn dm dv dj) (hNode 1 dn dm dv dj1))))
      (PolyRaw.singleton (PolyRaw.pair (hNode 0 dn dm dv dj) dv))).congr
      fun d => by simp only [steps, decide_eq_true_eq]
  have hGadget : PolyRaw fun c : (ℕ × List (ℕ × ℕ) × ℕ × ℕ) × ℕ =>
      gadget c.1.1 c.1.2.1.length c.2 := by
    have cn : PolyRaw fun c : (ℕ × List (ℕ × ℕ) × ℕ × ℕ) × ℕ => c.1.1 := PolyRaw.comp PolyRaw.fst hn
    have cm : PolyRaw fun c : (ℕ × List (ℕ × ℕ) × ℕ × ℕ) × ℕ => c.1.2.1.length :=
      PolyRaw.comp (g := fun s : ℕ × List (ℕ × ℕ) × ℕ × ℕ => s.2.1.length) PolyRaw.fst hm
    have cv : PolyRaw fun c : (ℕ × List (ℕ × ℕ) × ℕ × ℕ) × ℕ => c.2 := PolyRaw.snd
    exact PolyRaw.cons (PolyRaw.pair cv (hNode 1 cn cm cv (PolyRaw.const 0)))
      (PolyRaw.listFlatMap
        (h := fun c : (ℕ × List (ℕ × ℕ) × ℕ × ℕ) × ℕ => List.range c.1.2.1.length)
        (f := fun c j => steps c.1.1 c.1.2.1.length c.2 j)
        (PolyRaw.comp (f := fun c : (ℕ × List (ℕ × ℕ) × ℕ × ℕ) × ℕ => c.1.2.1)
          (PolyRaw.comp (g := fun s : ℕ × List (ℕ × ℕ) × ℕ × ℕ => s.2.1) PolyRaw.fst hE)
          PolyRaw.rangeLength) hSteps)
  have hChains : PolyRaw fun s : ℕ × List (ℕ × ℕ) × ℕ × ℕ => chains s.1 s.2.1 :=
    PolyRaw.listFlatMap (h := fun s : ℕ × List (ℕ × ℕ) × ℕ × ℕ => ends s.2.1)
      (f := fun s v => gadget s.1 s.2.1.length v) (PolyRaw.comp hE hEnds) hGadget
  have hCross : PolyRaw fun s : ℕ × List (ℕ × ℕ) × ℕ × ℕ => crossings s.1 s.2.1 := by
    have xn : PolyRaw fun c : (ℕ × List (ℕ × ℕ) × ℕ × ℕ) × ((ℕ × ℕ) × ℕ) => c.1.1 :=
      PolyRaw.comp PolyRaw.fst hn
    have xm : PolyRaw fun c : (ℕ × List (ℕ × ℕ) × ℕ × ℕ) × ((ℕ × ℕ) × ℕ) => c.1.2.1.length :=
      PolyRaw.comp (g := fun s : ℕ × List (ℕ × ℕ) × ℕ × ℕ => s.2.1.length) PolyRaw.fst hm
    have xu : PolyRaw fun c : (ℕ × List (ℕ × ℕ) × ℕ × ℕ) × ((ℕ × ℕ) × ℕ) => c.2.1.1 :=
      PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.fst) PolyRaw.fst
    have xw : PolyRaw fun c : (ℕ × List (ℕ × ℕ) × ℕ × ℕ) × ((ℕ × ℕ) × ℕ) => c.2.1.2 :=
      PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.fst) PolyRaw.snd
    have xj : PolyRaw fun c : (ℕ × List (ℕ × ℕ) × ℕ × ℕ) × ((ℕ × ℕ) × ℕ) => c.2.2 :=
      PolyRaw.comp PolyRaw.snd PolyRaw.snd
    exact PolyRaw.listFlatMap (h := fun s : ℕ × List (ℕ × ℕ) × ℕ × ℕ => s.2.1.zipIdx)
      (f := fun s q => [(node s.1 s.2.1.length q.1.1 q.2 1, node s.1 s.2.1.length q.1.2 q.2 0),
        (node s.1 s.2.1.length q.1.2 q.2 1, node s.1 s.2.1.length q.1.1 q.2 0)])
      (PolyRaw.comp (g := fun l : List (ℕ × ℕ) => l.zipIdx) hE PolyRaw.zipIdx)
      (PolyRaw.cons (PolyRaw.pair (hNode 1 xn xm xu xj) (hNode 0 xn xm xw xj))
        (PolyRaw.singleton (PolyRaw.pair (hNode 1 xn xm xw xj) (hNode 0 xn xm xu xj))))
  exact (PolyRaw.ite (hLt hk (PolyRaw.comp hn PolyRaw.succ))
    (PolyRaw.ite (hEq hk (PolyRaw.const 0))
      (PolyRaw.ite (hEq hm (PolyRaw.const 0))
        (PolyRaw.const ((1, [], 1) : FeedbackVertexSetDirectedInstance))
        (PolyRaw.const ((0, [], 0) : FeedbackVertexSetDirectedInstance)))
      (PolyRaw.pair (PolyRaw.natAdd hn (PolyRaw.natMul (PolyRaw.const 2) (PolyRaw.natMul hn hm)))
        (PolyRaw.pair (PolyRaw.append hChains hCross) hk)))
    (PolyRaw.const ((0, [], 0) : FeedbackVertexSetDirectedInstance))).congr fun s => by
      simp only [toFVS, arcs, decide_eq_true_eq, Nat.lt_succ_iff]

-- The canonical tuple `(n, E, k, c)`: a number, a list of pairs and a pair, all of numbers.
private theorem tuple_canonical : PolyCanonical (ℕ × List (ℕ × ℕ) × ℕ × ℕ) ∧
    FrameLoop.PolyDecodable (ℕ × List (ℕ × ℕ) × ℕ × ℕ) := by
  have h : PolyCanonical (ℕ × ℕ) ∧ FrameLoop.PolyDecodable (ℕ × ℕ) :=
    ⟨polyCanonical_prod polyCanonical_nat polyCanonical_nat,
      FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat⟩
  exact ⟨polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list h.1) h.1),
    FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
      (FrameLoop.polyDecodable_prod (FrameLoop.polyDecodable_list h.2) h.2)⟩

private theorem polyToBits : IsPolyTime toBits :=
  (PolyRaw.decodeElim tuple_canonical.1 tuple_canonical.2 polyToFVS _).comp
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

/-- **SAT reduces to FEEDBACK VERTEX SET on digraphs with in- and out-degree at most 2.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT7], comment; Bai, Cao and Xiao
(2026), Corollary 3. -/
public theorem satDec_polyManyOneRed_feedbackVertexSetDirectedDegreeTwo :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec feedbackVertexSetDirectedDegreeTwoDec :=
  (Cslib.Complexity.Karp.vertexCoverDec_npHard _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
    ⟨fun x => toBits (cliqueToDensest x),
      Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction.isPolyTime_cliqueToDensest.comp
        polyToBits, vertexCoverDec_eq⟩

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetDirectedDegreeTwo
