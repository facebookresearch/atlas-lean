/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinMaxDisjointConnectingPathsDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.Karp.PartitionReductions
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to MINIMUM MAXIMUM DISJOINT CONNECTING PATHS

* `satDec_polyManyOneRed_minMaxDisjointConnectingPaths`: SAT has a polynomial-time many-one
  reduction to MINIMUM MAXIMUM DISJOINT CONNECTING PATHS.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.MinMaxDisjointConnectingPaths

open MetaMathlibExt BitstringEncoding ComplexityTheory Cslib.Complexity.PolynomialEncoding
open MathlibExt.Combinatorics.SimpleGraph.MengerVertexWanted
open Partition (PartitionFeasible partitionDec)
open Cslib.Complexity.Karp.SSVerify (pick pick_sublist exists_pick sum_pick_cons)

-- The reduction follows the library's reduction from SAT to PARTITION. A list `a` of `m` numbers
-- with total `S` becomes a ladder: junction pairs `{4i, 4i + 1}` (`i ≤ m`) alternate with item
-- pairs `{4i + 2, 4i + 3}` (`i < m`), between `s = 4m + 2` and `t = 4m + 3`, and consecutive
-- pairs are joined by all four edges. The four edges at `4i + 2` have length `a_i`, the others
-- length `0`, and the bound is `S` (`1` when `S = 0`). Each edge is as long as the weights of its
-- ends together, where `4i + 2` weighs `a_i` and every other vertex `0`, so a path from `s` to
-- `t` is twice as long as the weight of its vertices. Every item pair separates `s` from `t`, so
-- two internally disjoint paths take one vertex of it each, and their weights add up to `S`;
-- both lengths are at most `S` exactly when the items on the first path total `S / 2`. Inputs
-- that do not decode go to a fixed no-instance.

/-! ### Lengths that split as vertex weights -/

-- Edge lengths that split as vertex weights add up, along a walk, to twice the weight of the
-- support minus the weights of the two ends.
private theorem walk_length_add {V : Type*} {G : SimpleGraph V} (w : V → ℕ) (len : Sym2 V → ℕ)
    (hlen : ∀ u v, G.Adj u v → len s(u, v) = w u + w v) {x y : V} (p : G.Walk x y) :
    (p.edges.map len).sum + w x + w y = 2 * (p.support.map w).sum := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.edges_nil, SimpleGraph.Walk.support_nil, List.map_nil,
      List.sum_nil, List.map_cons, List.sum_cons]
    omega
  | @cons u v z h q ih =>
    rw [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.support_cons, List.map_cons, List.sum_cons,
      List.map_cons, List.sum_cons, hlen _ _ h]
    omega

/-! ### The ladder -/

-- The eight edges of item `i` with value `x`: from the junction pair `4i, 4i + 1` to the item
-- pair `4i + 2, 4i + 3`, and from there to the next junction pair. The four at `4i + 2` have
-- length `x`, the others length `0`.
private def block (x i : ℕ) : List (ℕ × ℕ × ℕ) :=
  [(4 * i, 4 * i + 2, x), (4 * i, 4 * i + 3, 0), (4 * i + 1, 4 * i + 2, x),
    (4 * i + 1, 4 * i + 3, 0), (4 * i + 2, 4 * i + 4, x), (4 * i + 2, 4 * i + 5, x),
    (4 * i + 3, 4 * i + 4, 0), (4 * i + 3, 4 * i + 5, 0)]

private def ladder (a : List ℕ) : List (ℕ × ℕ × ℕ) :=
  [(0, 4 * a.length + 2, 0), (1, 4 * a.length + 2, 0)] ++
    a.zipIdx.flatMap (fun p => block p.1 p.2) ++
    [(4 * a.length, 4 * a.length + 3, 0), (4 * a.length + 1, 4 * a.length + 3, 0)]

-- The bound is the total length, or `1` when the total is `0`.
private def reduce (a : List ℕ) : MinMaxDisjointConnectingPathsInstance :=
  (4 * a.length + 4, ladder a, 4 * a.length + 2, 4 * a.length + 3,
    if a.sum = 0 then 1 else a.sum)

-- The weight of a vertex: item `i` on `4i + 2`, `0` elsewhere (also on `s = 4m + 2`).
private def weight (a : List ℕ) (v : ℕ) : ℕ := if v % 4 = 2 then a.getD (v / 4) 0 else 0

-- The layer of a vertex: `s` in layer `0`, the pairs in layers `1, …, 2m + 1`, `t` last.
private def layer (m v : ℕ) : ℕ :=
  if v = 4 * m + 2 then 0 else if v = 4 * m + 3 then 2 * m + 2 else v / 2 + 1

private theorem weight_item (a : List ℕ) (i : ℕ) : weight a (4 * i + 2) = a.getD i 0 := by
  simp only [weight, show (4 * i + 2) % 4 = 2 by omega, show (4 * i + 2) / 4 = i by omega,
    ite_true]

private theorem weight_of_mod {a : List ℕ} {v : ℕ} (h : v % 4 ≠ 2) : weight a v = 0 := by
  simp [weight, h]

private theorem weight_end (a : List ℕ) : weight a (4 * a.length + 2) = 0 := by
  rw [weight_item, List.getD_eq_default _ _ le_rfl]

private theorem mem_ladder {a : List ℕ} {e : ℕ × ℕ × ℕ} (he : e ∈ ladder a) :
    (e = (0, 4 * a.length + 2, 0) ∨ e = (1, 4 * a.length + 2, 0) ∨
      e = (4 * a.length, 4 * a.length + 3, 0) ∨ e = (4 * a.length + 1, 4 * a.length + 3, 0)) ∨
    ∃ i, ∃ hi : i < a.length, e ∈ block a[i] i := by
  simp only [ladder, List.mem_append, List.mem_cons, List.mem_flatMap, List.not_mem_nil,
    or_false] at he
  rcases he with ((h | h) | ⟨⟨x, i⟩, hp, hb⟩) | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl h))
  · obtain ⟨hi, hx⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hp)
    exact Or.inr ⟨i, hi, by simpa [hx] using hb⟩
  · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr h)))

private theorem block_sub_ladder {a : List ℕ} {i : ℕ} (hi : i < a.length) {e : ℕ × ℕ × ℕ}
    (he : e ∈ block a[i] i) : e ∈ ladder a := by
  simp only [ladder, List.mem_append, List.mem_flatMap]
  exact Or.inl (Or.inr ⟨(a[i], i), List.mem_zipIdx_iff_getElem?.2 (by simp), he⟩)

-- Every entry joins a smaller vertex to a larger one below `4m + 4`, has the length its weights
-- give, and joins adjacent layers.
private theorem ladder_entry {a : List ℕ} {e : ℕ × ℕ × ℕ} (he : e ∈ ladder a) :
    e.1 < e.2.1 ∧ e.2.1 < 4 * a.length + 4 ∧ e.2.2 = weight a e.1 + weight a e.2.1 ∧
      layer a.length e.2.1 ≤ layer a.length e.1 + 1 ∧
        layer a.length e.1 ≤ layer a.length e.2.1 + 1 := by
  rcases mem_ladder he with (rfl | rfl | rfl | rfl) | ⟨i, hi, hb⟩
  · dsimp only
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [weight_end, weight_of_mod (by omega)]
    · simp only [layer]
      split_ifs <;> omega
  · dsimp only
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [weight_end, weight_of_mod (by omega)]
    · simp only [layer]
      split_ifs <;> omega
  · dsimp only
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [weight_of_mod (by omega), weight_of_mod (by omega)]
    · simp only [layer]
      split_ifs <;> omega
  · dsimp only
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [weight_of_mod (by omega), weight_of_mod (by omega)]
    · simp only [layer]
      split_ifs <;> omega
  · have hx : a.getD i 0 = a[i] := List.getD_eq_getElem _ _ hi
    simp only [block, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · dsimp only
      refine ⟨by omega, by omega, ?_, ?_⟩
      · first
          | rw [weight_of_mod (by omega), weight_item, hx]; simp
          | rw [weight_item, weight_of_mod (by omega), hx]; simp
          | rw [weight_of_mod (by omega), weight_of_mod (by omega)]
      · simp only [layer]
        split_ifs <;> omega

/-! ### The graph of the ladder -/

private theorem adj_iff {a : List ℕ} {u v : Fin (reduce a).1} :
    (Graph (reduce a)).Adj u v ↔ u ≠ v ∧ ∃ e ∈ ladder a,
      (e.1 = u ∧ e.2.1 = v) ∨ (e.1 = v ∧ e.2.1 = u) := by
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, reduce, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨hne, ⟨e, he, h1, h2⟩ | ⟨e, he, h1, h2⟩⟩
    · exact ⟨hne, e, he, Or.inl ⟨h1, h2⟩⟩
    · exact ⟨hne, e, he, Or.inr ⟨h1, h2⟩⟩
  · rintro ⟨hne, e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨hne, Or.inl ⟨e, he, h1, h2⟩⟩
    · exact ⟨hne, Or.inr ⟨e, he, h1, h2⟩⟩

private theorem adj_of_mem {a : List ℕ} {e : ℕ × ℕ × ℕ} (he : e ∈ ladder a)
    {u v : Fin (reduce a).1} (hu : e.1 = u) (hv : e.2.1 = v) :
    (Graph (reduce a)).Adj u v ∧ (Graph (reduce a)).Adj v u := by
  have hlt := (ladder_entry he).1
  refine ⟨adj_iff.2 ⟨fun h => ?_, e, he, Or.inl ⟨hu, hv⟩⟩,
    adj_iff.2 ⟨fun h => ?_, e, he, Or.inr ⟨hu, hv⟩⟩⟩ <;>
  · subst h
    omega

private theorem layer_adj {a : List ℕ} {u v : Fin (reduce a).1}
    (h : (Graph (reduce a)).Adj u v) : layer a.length v ≤ layer a.length u + 1 := by
  obtain ⟨-, e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := adj_iff.1 h
  · have := (ladder_entry he).2.2.2.1
    rwa [h1, h2] at this
  · have := (ladder_entry he).2.2.2.2
    rwa [h1, h2] at this

private theorem edgeLength_eq {a : List ℕ} {u v : Fin (reduce a).1}
    (h : (Graph (reduce a)).Adj u v) :
    edgeLength (reduce a) s(u, v) = weight a u + weight a v := by
  obtain ⟨-, e, he, hev⟩ := adj_iff.1 h
  have hfind : ((ladder a).find? fun d => s(u, v).map Fin.val = s(d.1, d.2.1)).isSome :=
    List.find?_isSome.2 ⟨e, he, by
      rcases hev with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, Sym2.eq_swap]⟩
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hfind
  have hp : s(u, v).map Fin.val = s(d.1, d.2.1) := by
    simpa using List.find?_some hd
  have hm := (ladder_entry (List.mem_of_find?_eq_some hd)).2.2.1
  change ((((ladder a).find? fun d => s(u, v).map Fin.val = s(d.1, d.2.1)).map
    fun d => d.2.2).getD 0) = _
  rw [hd, Option.map_some, Option.getD_some]
  rw [Sym2.map_mk, Sym2.eq_iff] at hp
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hm, ← h1, ← h2]
  · rw [hm, ← h1, ← h2, Nat.add_comm]

/-! ### Weights of vertex sets -/

-- On a list without repetitions, the weights add up to the items whose vertex `4i + 2` it
-- contains.
private theorem sum_weight (a : List ℕ) {L : List ℕ} (hL : L.Nodup) :
    (L.map (weight a)).sum =
      ∑ i ∈ Finset.range a.length, if 4 * i + 2 ∈ L then a.getD i 0 else 0 := by
  induction L with
  | nil => simp
  | cons v L ih =>
    obtain ⟨hv, hL'⟩ := List.nodup_cons.1 hL
    rw [List.map_cons, List.sum_cons, ih hL']
    have hsplit : ∀ i, (if 4 * i + 2 ∈ v :: L then a.getD i 0 else 0) =
        (if 4 * i + 2 = v then a.getD i 0 else 0) +
          (if 4 * i + 2 ∈ L then a.getD i 0 else 0) := by
      intro i
      by_cases h1 : 4 * i + 2 = v
      · subst h1
        simp [hv]
      · simp [h1]
    rw [Finset.sum_congr rfl (fun i _ => hsplit i), Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single (v / 4)]
    · simp only [weight]
      split_ifs <;> first | rfl | omega
    · intro b _ hb
      split_ifs <;> first | rfl | omega
    · intro hb
      rw [Finset.mem_range, not_lt] at hb
      split_ifs
      · exact List.getD_eq_default _ _ hb
      · rfl

private theorem sum_getD (a : List ℕ) : ∑ i ∈ Finset.range a.length, a.getD i 0 = a.sum := by
  induction a with
  | nil => simp
  | cons x a ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih]
    omega

-- The entries that a mask selects add up to the masked sum over the positions.
private theorem sum_pick (a : List ℕ) (w : List Bool) :
    (pick a w).sum = ∑ i ∈ Finset.range a.length, if w.getD i false then a.getD i 0 else 0 := by
  induction a generalizing w with
  | nil => simp [pick]
  | cons x a ih =>
    rw [sum_pick_cons, ih, List.length_cons, Finset.sum_range_succ']
    cases w with
    | nil => simp
    | cons b w => simp [Nat.add_comm]

/-! ### Two disjoint short paths split the items evenly -/

private theorem partition_of_feasible {a : List ℕ}
    (h : MinMaxDisjointConnectingPathsFeasible (reduce a)) : PartitionFeasible a := by
  obtain ⟨hs, ht, paths, -, hdisj, hlen⟩ := h
  -- the vertex sets of the two paths, as lists of numbers without repetitions
  let L : Fin 2 → List ℕ := fun j => (paths j).val.support.map Fin.val
  have hnd : ∀ j, (L j).Nodup := fun j =>
    (paths j).property.support_nodup.map Fin.val_injective
  -- a path is twice as long as its weight
  have hW : ∀ j, ((paths j).val.edges.map (edgeLength (reduce a))).sum =
      2 * ((L j).map (weight a)).sum := by
    intro j
    have := walk_length_add (fun v : Fin (reduce a).1 => weight a v) (edgeLength (reduce a))
      (fun u v huv => edgeLength_eq huv) (paths j).val
    have hs0 : weight a (reduce a).2.2.1 = 0 := weight_end a
    have ht0 : weight a (reduce a).2.2.2.1 = 0 := weight_of_mod (by simp [reduce])
    simp only [hs0, ht0, add_zero] at this
    rw [this, List.map_map]
    rfl
  -- every path meets the pair `4i + 2, 4i + 3`, and only one of them meets `4i + 2`
  have hone : ∀ i < a.length, (4 * i + 2 ∈ L 0 ↔ 4 * i + 2 ∉ L 1) := by
    intro i hi
    have hvisit : ∀ j, ∃ v ∈ (paths j).val.support,
        (v : ℕ) = 4 * i + 2 ∨ (v : ℕ) = 4 * i + 3 := by
      intro j
      obtain ⟨d, hd, hd₁, hd₂⟩ := (paths j).val.exists_boundary_dart
        {v | layer a.length v < 2 * i + 2}
        (by
          change layer a.length (4 * a.length + 2) < 2 * i + 2
          simp only [layer]
          split_ifs <;> omega)
        (by
          change ¬ layer a.length (4 * a.length + 3) < 2 * i + 2
          simp only [layer]
          split_ifs <;> omega)
      refine ⟨d.snd, SimpleGraph.Walk.dart_snd_mem_support_of_mem_darts _ hd, ?_⟩
      have hl := layer_adj d.adj
      have hv' := d.snd.isLt
      change layer a.length d.fst < 2 * i + 2 at hd₁
      change ¬ layer a.length d.snd < 2 * i + 2 at hd₂
      simp only [layer] at hl hd₁ hd₂
      simp only [reduce] at hv'
      split_ifs at hl hd₁ hd₂ <;> omega
    have hboth : ∀ v : Fin (reduce a).1, ((v : ℕ) = 4 * i + 2 ∨ (v : ℕ) = 4 * i + 3) →
        v ∈ (paths 0).val.support → v ∉ (paths 1).val.support := by
      intro v hv h0 h1
      rcases hdisj 0 1 (by decide) v h0 h1 with h | h <;>
      · have := congrArg Fin.val h
        simp only [reduce] at this
        omega
    obtain ⟨v₀, h₀, hv₀⟩ := hvisit 0
    obtain ⟨v₁, h₁, hv₁⟩ := hvisit 1
    simp only [L, List.mem_map]
    constructor
    · rintro ⟨w, hw, hw2⟩ ⟨w', hw', hw2'⟩
      exact hboth w (Or.inl hw2) hw (by rwa [Fin.ext (hw2.trans hw2'.symm)])
    · intro hn
      refine ⟨v₀, h₀, ?_⟩
      have h₁' : (v₁ : ℕ) = 4 * i + 3 := by
        rcases hv₁ with h | h
        · exact absurd ⟨v₁, h₁, h⟩ hn
        · exact h
      rcases hv₀ with h | h
      · exact h
      · exact absurd (by rwa [Fin.ext (h.trans h₁'.symm)]) (hboth v₀ (Or.inr h) h₀)
  -- the two weights add up to the total
  have hsum : ((L 0).map (weight a)).sum + ((L 1).map (weight a)).sum = a.sum := by
    rw [sum_weight a (hnd 0), sum_weight a (hnd 1), ← Finset.sum_add_distrib, ← sum_getD]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := hone i (Finset.mem_range.1 hi)
    by_cases h0 : 4 * i + 2 ∈ L 0
    · simp [h0, this.1 h0]
    · have h1 : 4 * i + 2 ∈ L 1 := by
        by_contra h1
        exact h0 (this.2 h1)
      simp [h0, h1]
  have hb0 := hlen 0
  have hb1 := hlen 1
  rw [hW] at hb0 hb1
  simp only [reduce] at hb0 hb1
  by_cases hz : a.sum = 0
  · exact ⟨[], List.nil_sublist a, by simp [hz]⟩
  · simp only [hz, ↓reduceIte] at hb0 hb1
    -- the items on the first path form the half
    refine ⟨pick a ((List.range a.length).map fun i => decide (4 * i + 2 ∈ L 0)),
      pick_sublist _ _, ?_⟩
    have hw0 := sum_weight a (hnd 0)
    have hpick : (pick a ((List.range a.length).map fun i => decide (4 * i + 2 ∈ L 0))).sum =
        ∑ i ∈ Finset.range a.length, if 4 * i + 2 ∈ L 0 then a.getD i 0 else 0 := by
      rw [sum_pick]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hmask : ((List.range a.length).map fun i => decide (4 * i + 2 ∈ L 0)).getD i false =
          decide (4 * i + 2 ∈ L 0) := by
        rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
      simp only [hmask, decide_eq_true_eq]
    omega

/-! ### The instance is well formed -/

private theorem zipIdx_pairwise_lt (l : List ℕ) (n : ℕ) :
    (l.zipIdx n).Pairwise (fun x y => x.2 < y.2) := by
  induction l generalizing n with
  | nil => simp
  | cons x l ih =>
    rw [List.zipIdx_cons, List.pairwise_cons]
    refine ⟨fun y hy => ?_, ih (n + 1)⟩
    have := (List.mem_zipIdx (x := y.1) (i := y.2) hy).1
    omega

private theorem wellFormed_reduce (a : List ℕ) : WellFormed (reduce a) := by
  have hpairs : ∀ e ∈ ladder a, ∀ e' ∈ ladder a, (e'.1, e'.2.1) = (e.2.1, e.1) → False := by
    intro e he e' he' h
    have h1 := (ladder_entry he).1
    have h2 := (ladder_entry he').1
    simp only [Prod.mk.injEq] at h
    omega
  refine ⟨⟨?_, fun e he => ⟨(ladder_entry he).1.trans (ladder_entry he).2.1,
    (ladder_entry he).2.1, (ladder_entry he).1.ne, fun hm => ?_⟩⟩, by simp [reduce],
    by simp [reduce], by simp [reduce], by simp [reduce]; split_ifs <;> omega⟩
  · -- the pairs of the start, the blocks and the end are all different
    simp only [reduce, ladder, List.map_append, List.map_flatMap, List.map_cons, List.map_nil]
    have hblock : ∀ x i, ((block x i).map fun e => (e.1, e.2.1)).Nodup := by
      intro x i
      simp [block]
    have hmid : ∀ y ∈ a.zipIdx.flatMap (fun p => (block p.1 p.2).map fun e => (e.1, e.2.1)),
        y.2 < 4 * a.length + 2 := by
      intro y hy
      simp only [List.mem_flatMap] at hy
      obtain ⟨⟨x, i⟩, hp, hb⟩ := hy
      have hi := (List.mem_zipIdx (x := x) (i := i) hp).2.1
      simp only [block, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hi ⊢ <;> omega
    refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨by simp, List.nodup_flatMap.2
      ⟨fun p _ => hblock p.1 p.2, ?_⟩, fun x hx y hy hxy => ?_⟩, by simp, fun x hx y hy hxy => ?_⟩
    · refine (zipIdx_pairwise_lt a 0).imp_of_mem fun {p p'} _ _ hlt => ?_
      intro y hy hy'
      simp only [block, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hy hy'
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hy' with h | h | h | h | h | h | h | h <;> simp only [Prod.mk.injEq] at h <;> omega
    · have := hmid y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;>
      · rw [← hxy] at this
        simp at this
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hy with rfl | rfl <;> rcases hx with (rfl | rfl) | hx
      all_goals first
        | (simp only [Prod.mk.injEq] at hxy; omega)
        | (have := hmid _ hx
           rw [hxy] at this
           simp at this)
  · simp only [reduce, List.mem_map] at hm
    obtain ⟨e', he', h⟩ := hm
    exact hpairs e he e' he' h

/-! ### Two disjoint short paths from an even split -/

-- `0` for `true`, `1` for `false`: the offset inside a pair of vertices.
private def off (b : Bool) : ℕ := if b then 0 else 1

private theorem off_le (b : Bool) : off b ≤ 1 := by cases b <;> simp [off]

-- Path `c` visits `s`, then alternately a junction vertex (`4i` or `4i + 1`) and an item vertex
-- (`4i + 2` when the mask at `i` equals `c`, `4i + 3` otherwise), then `t`.
private def pathVertex (q : ℕ → Bool) (m : ℕ) (c : Bool) (k : ℕ) : ℕ :=
  if k = 0 then 4 * m + 2
  else if k = 2 * m + 2 then 4 * m + 3
  else if k % 2 = 1 then 2 * k - 2 + off c
  else 2 * k - 2 + off (q (k / 2 - 1) == c)

private theorem pathVertex_lt (q : ℕ → Bool) (m : ℕ) (c : Bool) {k : ℕ} (hk : k < 2 * m + 3) :
    pathVertex q m c k < 4 * m + 4 := by
  have := off_le c
  have := off_le (q (k / 2 - 1) == c)
  simp only [pathVertex]
  split_ifs <;> omega

private theorem pathVertex_injective (q : ℕ → Bool) (m : ℕ) (c : Bool) {k k' : ℕ}
    (hk : k < 2 * m + 3) (hk' : k' < 2 * m + 3)
    (h : pathVertex q m c k = pathVertex q m c k') : k = k' := by
  have := off_le c
  have := off_le (q (k / 2 - 1) == c)
  have := off_le (q (k' / 2 - 1) == c)
  simp only [pathVertex] at h
  split_ifs at h <;> omega

-- The two paths meet only in `s` and `t`.
private theorem pathVertex_disjoint (q : ℕ → Bool) (m : ℕ) {k k' : ℕ}
    (hk : k < 2 * m + 3) (hk' : k' < 2 * m + 3)
    (h : pathVertex q m true k = pathVertex q m false k') :
    pathVertex q m true k = 4 * m + 2 ∨ pathVertex q m true k = 4 * m + 3 := by
  have h1 := off_le (q (k / 2 - 1) == true)
  have h2 := off_le (q (k' / 2 - 1) == false)
  have ht : off true = 0 := rfl
  have hf : off false = 1 := rfl
  simp only [pathVertex] at h ⊢
  split_ifs at h ⊢ <;>
    first
      | omega
      | (obtain rfl : k = k' := by omega
         have : off (q (k / 2 - 1) == true) + off (q (k / 2 - 1) == false) = 1 := by
           cases q (k / 2 - 1) <;> rfl
         omega)

-- Path `c` passes through `4i + 2` exactly when the mask at `i` equals `c`.
private theorem pathVertex_item (q : ℕ → Bool) (m : ℕ) (c : Bool) {i : ℕ} (hi : i < m) :
    (∃ k < 2 * m + 3, pathVertex q m c k = 4 * i + 2) ↔ q i = c := by
  constructor
  · rintro ⟨k, hk, h⟩
    have := off_le c
    have := off_le (q (k / 2 - 1) == c)
    simp only [pathVertex] at h
    split_ifs at h <;> try omega
    obtain rfl : k = 2 * i + 2 := by omega
    have h0 : off (q ((2 * i + 2) / 2 - 1) == c) = 0 := by omega
    rw [show (2 * i + 2) / 2 - 1 = i by omega] at h0
    simpa [off] using h0
  · intro hq
    refine ⟨2 * i + 2, by omega, ?_⟩
    simp only [pathVertex, show 2 * i + 2 ≠ 0 by omega, show 2 * i + 2 ≠ 2 * m + 2 by omega,
      show (2 * i + 2) % 2 ≠ 1 by omega, show (2 * i + 2) / 2 - 1 = i by omega, hq, ↓reduceIte,
      beq_self_eq_true, off]
    omega

-- An entry of the ladder for each step of a path.
private theorem step_entry (a : List ℕ) (q : ℕ → Bool) (c : Bool) {k : ℕ}
    (hk : k + 1 < 2 * a.length + 3) :
    ∃ e ∈ ladder a, (e.1 = pathVertex q a.length c k ∧ e.2.1 = pathVertex q a.length c (k + 1)) ∨
      (e.1 = pathVertex q a.length c (k + 1) ∧ e.2.1 = pathVertex q a.length c k) := by
  have hoc := off_le c
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · -- from `s` to the first junction vertex
      refine ⟨(off c, 4 * a.length + 2, 0), ?_, Or.inr ⟨?_, ?_⟩⟩
      · cases c <;> simp [ladder, off]
      · simp only [pathVertex, show ¬ (2 * 0 + 1 = 0) by omega,
          show ¬ (2 * 0 + 1 = 2 * a.length + 2) by omega, show (2 * 0 + 1) % 2 = 1 by omega,
          ↓reduceIte]
        omega
      · simp [pathVertex]
    · -- from the item vertex of pair `j - 1` to the next junction vertex
      have hj' : j - 1 < a.length := by omega
      have hx := off_le (q (j - 1) == c)
      refine ⟨(4 * (j - 1) + 2 + off (q (j - 1) == c), 4 * (j - 1) + 4 + off c,
        if q (j - 1) == c then a[j - 1] else 0), block_sub_ladder hj' ?_, Or.inl ⟨?_, ?_⟩⟩
      · cases c <;> cases q (j - 1) <;> simp [block, off]
      · simp only [pathVertex, show ¬ (2 * j = 0) by omega,
          show ¬ (2 * j = 2 * a.length + 2) by omega, show ¬ ((2 * j) % 2 = 1) by omega,
          show 2 * j / 2 - 1 = j - 1 by omega, ↓reduceIte]
        omega
      · simp only [pathVertex, show ¬ (2 * j + 1 = 0) by omega,
          show ¬ (2 * j + 1 = 2 * a.length + 2) by omega, show (2 * j + 1) % 2 = 1 by omega,
          ↓reduceIte]
        omega
  · rcases Nat.lt_or_ge j a.length with hj | hj
    · -- from a junction vertex to the item vertex of pair `j`
      have hx := off_le (q j == c)
      refine ⟨(4 * j + off c, 4 * j + 2 + off (q j == c), if q j == c then a[j] else 0),
        block_sub_ladder hj ?_, Or.inl ⟨?_, ?_⟩⟩
      · cases c <;> cases q j <;> simp [block, off]
      · simp only [pathVertex, show ¬ (2 * j + 1 = 0) by omega,
          show ¬ (2 * j + 1 = 2 * a.length + 2) by omega, show (2 * j + 1) % 2 = 1 by omega,
          ↓reduceIte]
        omega
      · simp only [pathVertex, show ¬ (2 * j + 1 + 1 = 0) by omega,
          show ¬ (2 * j + 1 + 1 = 2 * a.length + 2) by omega,
          show ¬ ((2 * j + 1 + 1) % 2 = 1) by omega, show (2 * j + 1 + 1) / 2 - 1 = j by omega,
          ↓reduceIte]
        omega
    · -- from the last junction vertex to `t`
      have hjm : j = a.length := by omega
      refine ⟨(4 * a.length + off c, 4 * a.length + 3, 0), ?_, Or.inl ⟨?_, ?_⟩⟩
      · cases c <;> simp [ladder, off]
      · simp only [pathVertex, show ¬ (2 * j + 1 = 0) by omega,
          show ¬ (2 * j + 1 = 2 * a.length + 2) by omega, show (2 * j + 1) % 2 = 1 by omega,
          ↓reduceIte]
        omega
      · simp [pathVertex, hjm]

/-! ### The two paths -/

private def pathFin (a : List ℕ) (q : ℕ → Bool) (c : Bool) (k : Fin (2 * a.length + 3)) :
    Fin (reduce a).1 :=
  ⟨pathVertex q a.length c k, pathVertex_lt q a.length c k.isLt⟩

private theorem pathFin_chain (a : List ℕ) (q : ℕ → Bool) (c : Bool) :
    (List.ofFn (pathFin a q c)).IsChain (Graph (reduce a)).Adj := by
  refine List.isChain_iff_getElem.2 fun k hk => ?_
  rw [List.length_ofFn] at hk
  rw [List.getElem_ofFn, List.getElem_ofFn]
  obtain ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := step_entry a q c hk
  · exact (adj_of_mem he h1 h2).1
  · exact (adj_of_mem he h1 h2).2

private theorem pathFin_ne_nil (a : List ℕ) (q : ℕ → Bool) (c : Bool) :
    List.ofFn (pathFin a q c) ≠ [] :=
  List.ne_nil_of_length_pos (by simp)

private def pathWalk (a : List ℕ) (q : ℕ → Bool) (c : Bool) :
    (Graph (reduce a)).Walk ⟨(reduce a).2.2.1, by simp [reduce]⟩
      ⟨(reduce a).2.2.2.1, by simp [reduce]⟩ :=
  (SimpleGraph.Walk.ofSupport _ (pathFin_ne_nil a q c) (pathFin_chain a q c)).copy
    (by rw [List.head_ofFn]; exact Fin.ext (by simp [pathFin, pathVertex, reduce]))
    (by rw [List.getLast_ofFn]; exact Fin.ext (by simp [pathFin, pathVertex, reduce]))

private theorem support_pathWalk (a : List ℕ) (q : ℕ → Bool) (c : Bool) :
    (pathWalk a q c).support = List.ofFn (pathFin a q c) := by
  simp [pathWalk, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_ofSupport]

private def pathOf (a : List ℕ) (q : ℕ → Bool) (c : Bool) :
    (Graph (reduce a)).Path ⟨(reduce a).2.2.1, by simp [reduce]⟩
      ⟨(reduce a).2.2.2.1, by simp [reduce]⟩ :=
  ⟨pathWalk a q c, (SimpleGraph.Walk.isPath_def _).2 (by
    rw [support_pathWalk]
    exact List.nodup_ofFn.2 fun k k' h =>
      Fin.ext (pathVertex_injective q a.length c k.isLt k'.isLt (congrArg Fin.val h)))⟩

private theorem mem_pathOf {a : List ℕ} {q : ℕ → Bool} {c : Bool} {v : Fin (reduce a).1} :
    v ∈ (pathOf a q c).val.support ↔ ∃ k < 2 * a.length + 3, pathVertex q a.length c k = v := by
  change v ∈ (pathWalk a q c).support ↔ _
  rw [support_pathWalk, List.mem_ofFn]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, k.isLt, rfl⟩
  · rintro ⟨k, hk, h⟩
    exact ⟨⟨k, hk⟩, Fin.ext h⟩

private theorem common_vertex {a : List ℕ} {q : ℕ → Bool} {v : Fin (reduce a).1}
    (h₁ : v ∈ (pathOf a q true).val.support) (h₂ : v ∈ (pathOf a q false).val.support) :
    (v : ℕ) = 4 * a.length + 2 ∨ (v : ℕ) = 4 * a.length + 3 := by
  obtain ⟨k, hk, hkv⟩ := mem_pathOf.1 h₁
  obtain ⟨k', hk', hkv'⟩ := mem_pathOf.1 h₂
  rw [← hkv]
  exact pathVertex_disjoint q a.length hk hk' (hkv.trans hkv'.symm)

-- Path `c` is twice as long as the total of the items whose mask value is `c`.
private theorem length_pathOf (a : List ℕ) (q : ℕ → Bool) (c : Bool) :
    ((pathOf a q c).val.edges.map (edgeLength (reduce a))).sum =
      2 * ∑ i ∈ Finset.range a.length, if q i = c then a.getD i 0 else 0 := by
  have hW := walk_length_add (fun v : Fin (reduce a).1 => weight a v) (edgeLength (reduce a))
    (fun u v huv => edgeLength_eq huv) (pathOf a q c).val
  have hs0 : weight a (reduce a).2.2.1 = 0 := weight_end a
  have ht0 : weight a (reduce a).2.2.2.1 = 0 := weight_of_mod (by simp [reduce])
  simp only [hs0, ht0, add_zero] at hW
  rw [hW]
  congr 1
  have hnd : ((pathOf a q c).val.support.map Fin.val).Nodup :=
    (pathOf a q c).property.support_nodup.map Fin.val_injective
  calc (List.map (fun v : Fin (reduce a).1 => weight a v) (pathOf a q c).val.support).sum
      = (((pathOf a q c).val.support.map Fin.val).map (weight a)).sum := by
        rw [List.map_map]
        rfl
    _ = ∑ i ∈ Finset.range a.length,
          if 4 * i + 2 ∈ (pathOf a q c).val.support.map Fin.val then a.getD i 0 else 0 :=
        sum_weight a hnd
    _ = ∑ i ∈ Finset.range a.length, if q i = c then a.getD i 0 else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      have hiff : 4 * i + 2 ∈ (pathOf a q c).val.support.map Fin.val ↔ q i = c := by
        rw [← pathVertex_item q a.length c hi', List.mem_map]
        constructor
        · rintro ⟨v, hv, hv2⟩
          obtain ⟨k, hk, hkv⟩ := mem_pathOf.1 hv
          exact ⟨k, hk, hkv.trans hv2⟩
        · rintro ⟨k, hk, hkv⟩
          exact ⟨(⟨_, pathVertex_lt q a.length c hk⟩ : Fin (reduce a).1),
            mem_pathOf.2 ⟨k, hk, rfl⟩, hkv⟩
      by_cases h : q i = c
      · simp [h, hiff.2 h]
      · simp [h, mt hiff.1 h]

-- An even split of the items gives the two paths.
private theorem feasible_of_mask {a : List ℕ} {q : ℕ → Bool}
    (hq : (∑ i ∈ Finset.range a.length, if q i then a.getD i 0 else 0) * 2 = a.sum) :
    MinMaxDisjointConnectingPathsFeasible (reduce a) := by
  have hsplit : (∑ i ∈ Finset.range a.length, if q i = true then a.getD i 0 else 0) +
      (∑ i ∈ Finset.range a.length, if q i = false then a.getD i 0 else 0) = a.sum := by
    rw [← Finset.sum_add_distrib, ← sum_getD]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases q i <;> simp
  -- the vertex `0` lies on the first path only
  have hne : pathOf a q true ≠ pathOf a q false := by
    intro h
    have h₁ : (⟨0, by simp [reduce]⟩ : Fin (reduce a).1) ∈ (pathOf a q true).val.support :=
      mem_pathOf.2 ⟨1, by omega, by
        simp only [pathVertex, show ¬ (1 = 0) by omega, show ¬ (1 = 2 * a.length + 2) by omega,
          show 1 % 2 = 1 by rfl, ↓reduceIte, off]⟩
    have h₂ : (⟨0, by simp [reduce]⟩ : Fin (reduce a).1) ∈ (pathOf a q false).val.support :=
      h ▸ h₁
    have := common_vertex h₁ h₂
    change 0 = 4 * a.length + 2 ∨ 0 = 4 * a.length + 3 at this
    omega
  have hcommon : ∀ v : Fin (reduce a).1, v ∈ (pathOf a q true).val.support →
      v ∈ (pathOf a q false).val.support →
        v = ⟨(reduce a).2.2.1, by simp [reduce]⟩ ∨ v = ⟨(reduce a).2.2.2.1, by simp [reduce]⟩ :=
    fun v h₁ h₂ => (common_vertex h₁ h₂).imp Fin.ext Fin.ext
  have hlen : ∀ c, ((pathOf a q c).val.edges.map (edgeLength (reduce a))).sum = a.sum := by
    intro c
    rw [length_pathOf]
    cases c <;> omega
  refine ⟨by simp [reduce], by simp [reduce], fun j => pathOf a q (decide (j = 0)), ?_, ?_, ?_⟩
  · intro j j' h
    fin_cases j <;> fin_cases j'
    · rfl
    · exact absurd h hne
    · exact absurd h.symm hne
    · rfl
  · intro j j' hjj' v hv hv'
    fin_cases j <;> fin_cases j'
    · exact absurd rfl hjj'
    · exact hcommon v hv hv'
    · exact hcommon v hv' hv
    · exact absurd rfl hjj'
  · intro j
    change ((pathOf a q (decide (j = 0))).val.edges.map (edgeLength (reduce a))).sum ≤
      if a.sum = 0 then 1 else a.sum
    rw [hlen]
    split_ifs <;> omega

private theorem reduce_correct (a : List ℕ) :
    PartitionFeasible a ↔
      WellFormed (reduce a) ∧ MinMaxDisjointConnectingPathsFeasible (reduce a) := by
  constructor
  · rintro ⟨l, hl, hs⟩
    obtain ⟨w, -, rfl⟩ := exists_pick hl
    exact ⟨wellFormed_reduce a, feasible_of_mask (q := fun i => w.getD i false)
      (by rw [← sum_pick]; exact hs)⟩
  · exact fun h => partition_of_feasible h.2

/-! ### The map on bit strings -/

-- Inputs that do not decode go to an instance without vertices, which is not well formed.
private def badInstance : MinMaxDisjointConnectingPathsInstance := (0, [], 0, 0, 0)

private def reduceBits (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := List ℕ) x).elim badInstance reduce)

private theorem reduceBits_correct (x : List Bool) :
    partitionDec x = minMaxDisjointConnectingPathsDec (reduceBits x) := by
  unfold reduceBits
  cases hx : bitDecode (α := List ℕ) x with
  | none =>
    simp [partitionDec, hx, minMaxDisjointConnectingPathsDec, bitDecode_bitEncode, badInstance,
      WellFormed]
  | some a =>
    simp only [partitionDec, hx, Option.elim, minMaxDisjointConnectingPathsDec,
      bitDecode_bitEncode, decide_eq_decide]
    exact reduce_correct a

-- The total of a list, read off the SUBSET-SUM instance that the PARTITION membership machine
-- writes for it.
private theorem polySum : PolyRaw (fun a : List ℕ => a.sum) :=
  ⟨fun x => FrameLoop.firstFrame (Partition.reduceToSubsetSum x),
    Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp FrameLoop.polyFirstFrame,
    fun a => by
      simp [Partition.reduceToSubsetSum, bitDecode_bitEncode, Cslib.Complexity.Karp.encodeSS]⟩

private theorem polyBlock : PolyRaw (fun p : List ℕ × (ℕ × ℕ) => block p.2.1 p.2.2) := by
  have hi : PolyRaw (fun p : List ℕ × (ℕ × ℕ) => p.2.2) := PolyRaw.comp PolyRaw.snd PolyRaw.snd
  have hx : PolyRaw (fun p : List ℕ × (ℕ × ℕ) => p.2.1) := PolyRaw.comp PolyRaw.snd PolyRaw.fst
  have h0 : PolyRaw (fun _ : List ℕ × (ℕ × ℕ) => 0) := PolyRaw.const 0
  have v : ∀ c, PolyRaw (fun p : List ℕ × (ℕ × ℕ) => 4 * p.2.2 + c) := fun c =>
    PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 4) hi) (PolyRaw.const c)
  have e : ∀ (c d : ℕ) {g : List ℕ × (ℕ × ℕ) → ℕ}, PolyRaw g →
      PolyRaw (fun p : List ℕ × (ℕ × ℕ) => (4 * p.2.2 + c, 4 * p.2.2 + d, g p)) :=
    fun c d _ hg => PolyRaw.pair (v c) (PolyRaw.pair (v d) hg)
  refine (PolyRaw.cons (e 0 2 hx) <| PolyRaw.cons (e 0 3 h0) <| PolyRaw.cons (e 1 2 hx) <|
    PolyRaw.cons (e 1 3 h0) <| PolyRaw.cons (e 2 4 hx) <| PolyRaw.cons (e 2 5 hx) <|
    PolyRaw.cons (e 3 4 h0) <| PolyRaw.singleton (e 3 5 h0)).congr fun p => ?_
  simp [block]

private theorem polyReduce : PolyRaw reduce := by
  have hv : ∀ c, PolyRaw (fun a : List ℕ => 4 * a.length + c) := fun c =>
    PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 4) PolyRaw.length) (PolyRaw.const c)
  have e : ∀ {f g h : List ℕ → ℕ}, PolyRaw f → PolyRaw g → PolyRaw h →
      PolyRaw (fun a => (f a, g a, h a)) :=
    fun hf hg hh => PolyRaw.pair hf (PolyRaw.pair hg hh)
  have hstart : PolyRaw (fun a : List ℕ =>
      [(0, 4 * a.length + 2, 0), (1, 4 * a.length + 2, 0)]) :=
    PolyRaw.cons (e (PolyRaw.const 0) (hv 2) (PolyRaw.const 0))
      (PolyRaw.singleton (e (PolyRaw.const 1) (hv 2) (PolyRaw.const 0)))
  have hend : PolyRaw (fun a : List ℕ =>
      [(4 * a.length, 4 * a.length + 3, 0), (4 * a.length + 1, 4 * a.length + 3, 0)]) :=
    (PolyRaw.cons (e (hv 0) (hv 3) (PolyRaw.const 0))
      (PolyRaw.singleton (e (hv 1) (hv 3) (PolyRaw.const 0)))).congr fun a => by simp
  have hmid : PolyRaw (fun a : List ℕ => a.zipIdx.flatMap (fun p => block p.1 p.2)) :=
    PolyRaw.listFlatMapIdx (h := fun a => a) (f := fun _ p => block p.1 p.2) PolyRaw.id polyBlock
  have hladder : PolyRaw ladder :=
    (PolyRaw.append (PolyRaw.append hstart hmid) hend).congr fun a => rfl
  have hK : PolyRaw (fun a : List ℕ => if a.sum = 0 then 1 else a.sum) :=
    (PolyRaw.ite (PolyRaw.comp (PolyRaw.pair polySum (PolyRaw.const 0)) PolyRaw.natEq)
      (PolyRaw.const 1) polySum).congr fun a => by simp
  exact PolyRaw.pair (hv 4) (PolyRaw.pair hladder (PolyRaw.pair (hv 2) (PolyRaw.pair (hv 3) hK)))

private theorem polyReduceBits : IsPolyTime reduceBits :=
  IsPolyTime.comp (PolyRaw.decodeElim (polyCanonical_list polyCanonical_nat)
    (FrameLoop.polyDecodable_list FrameLoop.polyDecodable_nat) polyReduce badInstance)
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

/-- **SAT reduces to MINIMUM MAXIMUM DISJOINT CONNECTING PATHS.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Crescenzi and Kann, MINIMUM MAXIMUM DISJOINT CONNECTING
PATHS; Li, McCormick and Simchi-Levi (1990). -/
public theorem satDec_polyManyOneRed_minMaxDisjointConnectingPaths :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minMaxDisjointConnectingPathsDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    (Partition.partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    ⟨reduceBits, polyReduceBits, reduceBits_correct⟩

end MetaMathlibExt.Complexity.NPComplete.MinMaxDisjointConnectingPaths
