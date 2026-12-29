/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumWienerConnectorDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.Karp.BinaryCspEmit
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Hardness of MINIMUM WIENER CONNECTOR

Use one query vertex per vertex of a graph to be three-coloured, plus two extra groups without
constraints so even an empty input graph has two queries. The three neighbours of each query
stand for its possible colours. Two choices in different groups are adjacent unless they violate
the colouring constraint. A connector must include at least one choice per group. Between two
groups the four distances on the queries and their chosen neighbours are at least 3, 2, 2 and 1.
Attaining their sum forces all the chosen neighbours to form a clique, hence a proper colouring.

The SAT-to-three-colouring map produces a graph even on malformed input. We reuse the binary
constraint encoder to read this graph, then enumerate all pairs of output vertices. With $m$
groups the output has $4m$ vertices and the budget is $m + 8\binom{m}{2}$.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumWienerConnector

open Finset

/-! ### Counting a pair of representatives per group -/

private theorem twice_index {N : ℕ} (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) :
    2 * wienerIndex G S = ∑ x : S, ∑ y : S, (G.induce (S : Set (Fin N))).dist x y := by
  let H := G.induce (S : Set (Fin N))
  rw [two_mul, wienerIndex, attach_eq_univ]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  change (if x.val < y.val then H.dist x y else 0) +
    (if y.val < x.val then H.dist y x else 0) = H.dist x y
  rcases lt_trichotomy x.val y.val with h | h | h
  · simp [h, not_lt.mpr h.le]
  · rw [show x = y from Subtype.ext h]; simp
  · simp [h, not_lt.mpr h.le, H.dist_comm (u := y) (v := x)]

private def budget (m : ℕ) := m * (4 * (m - 1) + 1)

private def cost {m : ℕ} (i j : Fin m) : ℕ := if i = j then 2 else 8

private theorem total_cost (m : ℕ) : (∑ i : Fin m, ∑ j : Fin m, cost i j) = 2 * budget m := by
  have row (i : Fin m) : (∑ j : Fin m, cost i j) = (m - 1) * 8 + 2 := by
    rw [← sum_erase_add _ _ (mem_univ i)]
    have h : ∑ j ∈ univ.erase i, cost i j = ∑ _j ∈ univ.erase i, 8 :=
      sum_congr rfl fun j hj => ite_eq_right (ne_of_mem_erase hj).symm
    rw [h, sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    simp [cost]
  simp only [row, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, budget]
  ring

section

variable {V : Type} {m : ℕ} (H : SimpleGraph V) (q c : Fin m → V)

private noncomputable def block (i j : Fin m) : ℕ :=
  H.dist (q i) (q j) + H.dist (q i) (c j) + (H.dist (c i) (q j) + H.dist (c i) (c j))

private theorem block_sum [DecidableEq V] (hq : Function.Injective q) (hc : Function.Injective c)
    (hne : ∀ i j, q i ≠ c j) :
    (∑ i, ∑ j, block H q c i j) =
      ∑ x ∈ univ.image q ∪ univ.image c, ∑ y ∈ univ.image q ∪ univ.image c, H.dist x y := by
  have hd : Disjoint (univ.image q) (univ.image c) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, he⟩ := mem_image.mp hy
    exact hne i j he.symm
  have split (f : V → ℕ) : (∑ x ∈ univ.image q ∪ univ.image c, f x) =
      (∑ i, f (q i)) + ∑ i, f (c i) := by
    rw [sum_union hd, sum_image hq.injOn, sum_image hc.injOn]
  simp only [split, block, sum_add_distrib]

private theorem block_le (spoke : ∀ i, H.Adj (q i) (c i))
    (clique : ∀ i j, i ≠ j → H.Adj (c i) (c j)) (i j : Fin m) :
    block H q c i j ≤ cost i j := by
  by_cases h : i = j
  · subst j
    simp [block, cost, SimpleGraph.dist_eq_one_iff_adj.mpr (spoke i),
      SimpleGraph.dist_eq_one_iff_adj.mpr (spoke i).symm]
  have a := clique i j h
  have d₁ : H.dist (q i) (q j) ≤ 3 :=
    SimpleGraph.dist_le (.cons (spoke i) (.cons a (.cons (spoke j).symm .nil)))
  have d₂ : H.dist (q i) (c j) ≤ 2 := SimpleGraph.dist_le (.cons (spoke i) a.toWalk)
  have d₃ : H.dist (c i) (q j) ≤ 2 := SimpleGraph.dist_le (.cons a (spoke j).symm.toWalk)
  rw [block, cost, ite_eq_right h, SimpleGraph.dist_eq_one_iff_adj.mpr a]
  omega

private theorem clique_of_budget [Fintype V] (conn : H.Connected)
    (hq : Function.Injective q) (hc : Function.Injective c) (hne : ∀ i j, q i ≠ c j)
    (indep : ∀ i j, ¬H.Adj (q i) (q j)) (spoke : ∀ i, H.Adj (q i) (c i))
    (unique : ∀ i j x, H.Adj (q i) x → H.Adj (q j) x → i = j)
    (small : (∑ x, ∑ y, H.dist x y) ≤ 2 * budget m) :
    ∀ i j, i ≠ j → H.Adj (c i) (c j) := by
  classical
  have cross (i j : Fin m) (h : i ≠ j) : 1 < H.dist (q i) (c j) :=
    conn.one_lt_dist_of_ne_of_not_adj (hne i j) fun a => h (unique i j _ a (spoke j))
  have far (i j : Fin m) (h : i ≠ j) : 2 < H.dist (q i) (q j) := by
    have hd := conn.one_lt_dist_of_ne_of_not_adj (hq.ne h) (indep i j)
    by_contra! hl
    have he : H.edist (q i) (q j) = 2 := by
      rw [← (conn (q i) (q j)).coe_dist_eq_edist, show H.dist (q i) (q j) = 2 by omega]
      simp
    obtain ⟨x, hx⟩ := (SimpleGraph.edist_eq_two_iff.mp he).2.2
    exact h (unique i j x hx.1 hx.2)
  have lower (i j : Fin m) : cost i j ≤ block H q c i j := by
    by_cases h : i = j
    · subst j
      simp [cost, block, SimpleGraph.dist_eq_one_iff_adj.mpr (spoke i),
        SimpleGraph.dist_eq_one_iff_adj.mpr (spoke i).symm]
    rw [cost, ite_eq_right h, block, H.dist_comm (u := c i) (v := q j)]
    have := far i j h
    have := cross i j h
    have := cross j i (Ne.symm h)
    have := conn.pos_dist_of_ne (hc.ne h)
    omega
  have row (i : Fin m) (_ : i ∈ univ) := sum_le_sum (s := univ) fun j _ => lower i j
  have eq : (∑ i : Fin m, ∑ j, cost i j) = ∑ i, ∑ j, block H q c i j := by
    refine le_antisymm (sum_le_sum row) ?_
    rw [total_cost, block_sum H q c hq hc hne]
    refine le_trans ?_ small
    exact (sum_le_sum fun _ _ => sum_le_sum_of_subset (subset_univ _)).trans
      (sum_le_sum_of_subset (subset_univ _))
  intro i j h
  have ei := (sum_eq_sum_iff_of_le row).mp eq i (mem_univ i)
  have e := (sum_eq_sum_iff_of_le fun j _ => lower i j).mp ei j (mem_univ j)
  rw [cost, ite_eq_right h, block, H.dist_comm (u := c i) (v := q j)] at e
  have := far i j h
  have := cross i j h
  have := cross j i (Ne.symm h)
  have := conn.pos_dist_of_ne (hc.ne h)
  exact SimpleGraph.dist_eq_one_iff_adj.mp (by omega)

end

/-! ### The colour choices -/

private abbrev Rows := ℕ → ℕ → Bool

-- In group i, vertex 4i is the query and the next three vertices are its possible colours.
private def compatible (R : Rows) (u v : ℕ) : Bool :=
  if decide (u % 4 = 0) || decide (v % 4 = 0) then
    decide (u / 4 = v / 4) && !decide (u % 4 = v % 4)
  else !decide (u % 4 = v % 4) || !(R (u / 4) (v / 4) || R (v / 4) (u / 4))

private def edges (m : ℕ) (R : Rows) :=
  ((List.range (4 * m)) ×ˢ (List.range (4 * m))).filter fun e =>
    decide (e.1 < e.2) && compatible R e.1 e.2

private def target (m : ℕ) (R : Rows) : MinimumWienerConnectorInstance :=
  (4 * m, edges m R, (List.range m).map (4 * ·), budget m)

private abbrev Vertex (m : ℕ) := Fin (4 * m)
private abbrev net (m : ℕ) (R : Rows) : SimpleGraph (Vertex m) := Graph (target m R)

variable {m : ℕ} {R : Rows}

private def query (i : Fin m) : Vertex m := ⟨4 * i.val, by omega⟩
private def choice (i : Fin m) (a : Fin 3) : Vertex m := ⟨4 * i.val + a.val + 1, by omega⟩

private theorem query_inj : Function.Injective (query (m := m)) := by
  intro i j h
  have : 4 * i.val = 4 * j.val := congrArg Fin.val h
  omega

private theorem choice_inj (f : Fin m → Fin 3) : Function.Injective fun i => choice i (f i) := by
  intro i j h
  have : 4 * i.val + (f i).val + 1 = 4 * j.val + (f j).val + 1 := congrArg Fin.val h
  omega

private theorem query_ne (i j : Fin m) (a : Fin 3) : query i ≠ choice j a := by
  simp only [query, choice, ne_eq, Fin.mk.injEq]
  omega

private theorem adj {u v : Vertex m} : (net m R).Adj u v ↔ u ≠ v ∧ compatible R u v := by
  have sym : compatible R v u = compatible R u v := by
    simp only [compatible, Bool.or_comm, eq_comm]
  change (Cslib.Complexity.Karp.edgeGraph _ (edges m R)).Adj u v ↔ _
  rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  simp only [edges, List.mem_filter, List.mem_product, List.mem_range, Fin.isLt,
    Bool.and_eq_true, decide_eq_true_eq, sym, true_and, ← or_and_right]
  exact and_congr_right fun h => and_iff_right (lt_or_gt_of_ne (Fin.val_ne_of_ne h))

private theorem query_adj (i : Fin m) (v : Vertex m) :
    (net m R).Adj (query i) v ↔ v.val / 4 = i.val ∧ v.val % 4 ≠ 0 := by
  rw [adj]
  simp [query, compatible, ne_eq, Fin.ext_iff]
  omega

private theorem spoke (i : Fin m) (a : Fin 3) : (net m R).Adj (query i) (choice i a) := by
  rw [query_adj, choice]
  dsimp
  omega

private theorem choice_adj {i j : Fin m} (h : i ≠ j) (a b : Fin 3) :
    (net m R).Adj (choice i a) (choice j b) ↔ a ≠ b ∨ (R i j = false ∧ R j i = false) := by
  have div (x : Fin m) (y : Fin 3) : (choice x y).val / 4 = x.val := by
    simp only [choice]; omega
  have rem (x : Fin m) (y : Fin 3) : (choice x y).val % 4 = y.val + 1 := by
    simp only [choice]; omega
  have ne : choice i a ≠ choice j b := fun e => h (Fin.ext (by rw [← div i a, e, div]))
  simp [adj, ne, compatible, div, rem, Fin.val_inj]

private theorem wellFormed (hm : 2 ≤ m) (R : Rows) : WellFormed (target m R) := by
  have bound {u v : ℕ} (h : (u, v) ∈ edges m R) : u < v ∧ u < 4 * m ∧ v < 4 * m := by
    simp only [edges, List.mem_filter, List.mem_product, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq] at h
    exact ⟨h.2.1, h.1⟩
  refine ⟨⟨(List.nodup_range.product List.nodup_range).filter _, ?_⟩, ?_,
    List.nodup_range.map (fun a b h => by omega), ?_, ?_⟩
  · rintro ⟨u, v⟩ h
    obtain ⟨huv, hu, hv⟩ := bound h
    exact ⟨hu, hv, huv.ne, fun h' => huv.not_gt (bound h').1⟩
  · let z : Fin m := ⟨0, by omega⟩
    have reach (i : Fin m) : (net m R).Reachable (query i) (query z) := by
      by_cases hi : i = z
      · rw [hi]
      have a : (net m R).Adj (choice i 0) (choice z 1) :=
        (choice_adj hi _ _).mpr (.inl (by decide))
      exact (spoke i 0).reachable.trans (a.reachable.trans (spoke z 1).symm.reachable)
    have all (v : Vertex m) : (net m R).Reachable v (query z) := by
      let i : Fin m := ⟨v.val / 4, by omega⟩
      by_cases h : v.val % 4 = 0
      · have e : v = query i := Fin.ext (by simp only [query, i]; omega)
        exact e ▸ reach i
      exact ((query_adj i v).mpr ⟨rfl, h⟩).symm.reachable.trans (reach i)
    exact { preconnected := fun u v => (all u).trans (all v).symm, nonempty := ⟨query z⟩ }
  · intro q h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact Nat.mul_lt_mul_of_pos_left (List.mem_range.mp hi) (by decide)
  · exact Nat.mul_pos (by omega : 0 < m) (Nat.succ_pos _)

private theorem feasible_of_clique (hm : 2 ≤ m) (f : Fin m → Fin 3)
    (hf : ∀ i j, i ≠ j → (net m R).Adj (choice i (f i)) (choice j (f j))) :
    MinimumWienerConnectorFeasible (target m R) := by
  let S := univ.image query ∪ univ.image fun i => choice i (f i)
  let H := (net m R).induce (S : Set (Vertex m))
  let q : Fin m → S := fun i => ⟨query i, mem_union_left _ (mem_image_of_mem _ (mem_univ i))⟩
  let c : Fin m → S := fun i =>
    ⟨choice i (f i), mem_union_right _ (mem_image_of_mem _ (mem_univ i))⟩
  have ha (i : Fin m) : H.Adj (q i) (c i) := spoke i (f i)
  have hb (i j : Fin m) (h : i ≠ j) : H.Adj (c i) (c j) := hf i j h
  have cover : univ.image q ∪ univ.image c = univ := by
    apply eq_univ_of_forall
    rintro ⟨v, hv⟩
    rcases mem_union.mp hv with h | h
    · obtain ⟨i, _, rfl⟩ := mem_image.mp h
      exact mem_union_left _ (mem_image_of_mem q (mem_univ i))
    · obtain ⟨i, _, rfl⟩ := mem_image.mp h
      exact mem_union_right _ (mem_image_of_mem c (mem_univ i))
  refine ⟨S, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hu
    exact ⟨_, (q ⟨i, List.mem_range.mp hi⟩).property, rfl⟩
  · let z : Fin m := ⟨0, by omega⟩
    have reach (i : Fin m) : H.Reachable (c i) (c z) := by
      by_cases hi : i = z
      · rw [hi]
      exact (hb i z hi).reachable
    have all (x : S) : H.Reachable x (c z) := by
      have hx : x ∈ univ.image q ∪ univ.image c := cover.symm ▸ mem_univ x
      rcases mem_union.mp hx with h | h
      · obtain ⟨i, _, rfl⟩ := mem_image.mp h
        exact (ha i).reachable.trans (reach i)
      · obtain ⟨i, _, rfl⟩ := mem_image.mp h
        exact reach i
    exact { preconnected := fun u v => (all u).trans (all v).symm, nonempty := ⟨c z⟩ }
  · have hq : Function.Injective q := fun _ _ h => query_inj (congrArg Subtype.val h)
    have hc : Function.Injective c := fun _ _ h => choice_inj f (congrArg Subtype.val h)
    have hne : ∀ i j, q i ≠ c j := fun i j h => query_ne i j _ (congrArg Subtype.val h)
    have hs := block_sum H q c hq hc hne
    rw [cover] at hs
    change wienerIndex (net m R) S ≤ budget m
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    rw [twice_index, ← total_cost]
    exact hs.ge.trans (sum_le_sum fun i _ => sum_le_sum fun j _ => block_le H q c ha hb i j)

private theorem clique_of_feasible (hm : 2 ≤ m) (h : MinimumWienerConnectorFeasible (target m R)) :
    ∃ f : Fin m → Fin 3, ∀ i j, i ≠ j → (net m R).Adj (choice i (f i)) (choice j (f j)) := by
  obtain ⟨S, hs, conn, small⟩ := h
  change Finset (Vertex m) at S
  let H := (net m R).induce (S : Set (Vertex m))
  change H.Connected at conn
  have mem (i : Fin m) : query i ∈ S := by
    obtain ⟨v, hv, he⟩ := hs _ (List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩)
    rwa [← show v = query i from Fin.ext he]
  let q : Fin m → S := fun i => ⟨query i, mem i⟩
  have hq : Function.Injective q := fun _ _ he => query_inj (congrArg Subtype.val he)
  have present (i : Fin m) : ∃ a : Fin 3, choice i a ∈ S := by
    let j : Fin m := ⟨if i.val = 0 then 1 else 0, by split <;> omega⟩
    have hij : i ≠ j := by simp only [j, ne_eq, Fin.ext_iff]; split <;> omega
    obtain ⟨v, hv⟩ := (conn (q i) (q j)).nonempty_neighborSet_left (hq.ne hij)
    obtain ⟨hd, hr⟩ := (query_adj i v.val).mp (show (net m R).Adj (query i) v.val from hv)
    let a : Fin 3 := ⟨v.val.val % 4 - 1, by omega⟩
    have he : choice i a = v.val := Fin.ext (by simp only [choice, a]; omega)
    exact ⟨a, he.symm ▸ v.property⟩
  choose f hf using present
  let c : Fin m → S := fun i => ⟨choice i (f i), hf i⟩
  have hc : Function.Injective c := fun _ _ he => choice_inj f (congrArg Subtype.val he)
  have hne : ∀ i j, q i ≠ c j := fun i j he => query_ne i j _ (congrArg Subtype.val he)
  change wienerIndex (net m R) S ≤ budget m at small
  refine ⟨f, clique_of_budget H q c conn hq hc hne ?_ (fun i => spoke i (f i)) ?_ ?_⟩
  · intro i j a
    have := ((query_adj (R := R) i (query j)).mp a).2
    simp [query] at this
  · intro i j x hi hj
    exact Fin.ext (((query_adj (R := R) i x.val).mp hi).1.symm.trans
      ((query_adj (R := R) j x.val).mp hj).1)
  · exact (twice_index (net m R) S).symm.le.trans (Nat.mul_le_mul_left 2 small)

open Cslib.Complexity.Karp BitstringEncoding

/-- **Colour choices as a connector instance.** For a natural number $n$ and a list $E$ of
pairs of natural numbers, put $m=n+2$. Group $i$ for $0\le i<m$ consists of the query $4i$
and its three neighbours $4i+1,4i+2,4i+3$. Two distinct non-query vertices are adjacent unless
they have the same residue modulo four and their group indices occur together in $E$ in either
order. List each edge once, smaller endpoint first, in lexicographic order. List the queries
in increasing order and set the bound to $m(4(m-1)+1)$. -/
public def colorInstance (n : ℕ) (es : List (ℕ × ℕ)) : MinimumWienerConnectorInstance :=
  target (n + 2) (fun i j => decide ((i, j) ∈ es))

/-- **Three-colourability via the Wiener bound.** For $n$ vertices numbered from zero and an
edge list with both endpoints of each edge below $n$, the colour-choice instance is well formed.
A connected induced subgraph containing all queries and meeting the Wiener bound exists if and
only if the input graph is three-colourable. Edges are undirected; loops and repetitions in the
input list do not affect the graph. -/
public theorem colorInstance_spec {n : ℕ} {es : List (ℕ × ℕ)}
    (bounds : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    WellFormed (colorInstance n es) ∧
    (MinimumWienerConnectorFeasible (colorInstance n es) ↔ (edgeGraph n es).Colorable 3) := by
  let R := fun i j => decide ((i, j) ∈ es)
  have hm : 2 ≤ n + 2 := by omega
  refine ⟨wellFormed hm R, ?_, ?_⟩
  · intro h
    obtain ⟨f, hf⟩ := clique_of_feasible (R := R) hm h
    let lift : Fin n → Fin (n + 2) := fun i => ⟨i.val, by omega⟩
    refine ⟨SimpleGraph.Coloring.mk (fun i => f (lift i)) fun {i j} a => ?_⟩
    have ne : lift i ≠ lift j := fun e => a.ne (Fin.ext (congrArg (@Fin.val (n + 2)) e))
    refine ((choice_adj ne _ _).mp (hf _ _ ne)).resolve_right ?_
    simp only [R, lift, decide_eq_false_iff_not]
    exact fun h' => a.2.elim h'.1 h'.2
  · rintro ⟨C⟩
    let f : Fin (n + 2) → Fin 3 := fun i => if h : i.val < n then C ⟨i.val, h⟩ else 0
    refine feasible_of_clique (R := R) hm f fun i j h => (choice_adj h _ _).mpr ?_
    have diff (a b : Fin (n + 2)) (hne : a ≠ b) (he : (a.val, b.val) ∈ es) : f a ≠ f b := by
      obtain ⟨ha, hb⟩ := bounds _ he
      simp only at ha hb
      simp only [f, ha, hb, dite_true]
      exact C.valid ⟨fun e => hne (Fin.ext (congrArg (@Fin.val n) e)), .inl he⟩
    by_cases e : f i = f j
    · exact .inr ⟨decide_eq_false (fun he => diff i j h he e),
        decide_eq_false (fun he => diff j i h.symm he e.symm)⟩
    · exact .inl e

/-! ### From the framed three-colour constraints to an encoded connector -/

open ComplexityTheory
open Computability (encodeNat decodeNat decode_encodeNat)
open Cslib.Complexity.PolynomialEncoding FrameLoop FrameMap StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polySize polyConst)

private abbrev Bits := List Bool

-- The CSP encoder already writes one domain per vertex and one constraint per edge. Only
-- the first two fields of a constraint matter: the original endpoint numbers.
private def countVertices (x : Bits) := (frameMarks (firstFrame x)).length

private def matchesPair (p e : Bits) : Bool :=
  decide (decodeNat (firstFrame p) = decodeNat (firstFrame e)) &&
    decide (decodeNat (afterFrame p) = decodeNat (firstFrame (afterFrame e)))

private def listed (x : Bits) (i j : ℕ) : Bool :=
  anyF matchesPair (delimit (encodeNat i) ++ encodeNat j) (afterFrame x)

private def emit (x : Bits) := bitEncode (target (countVertices x + 2) (listed x))

private theorem emit_eq (n : ℕ) (es : List (ℕ × ℕ)) :
    emit (bitEncode (cspOfGraph n es)) = bitEncode (colorInstance n es) := by
  let cs := es.map fun e => (e.1, e.2, cspEdgeRel e.1 e.2)
  have enc : bitEncode (cspOfGraph n es) =
      delimit (bitEncode (List.replicate n cspColors)) ++ bitEncode cs := rfl
  have size : countVertices (bitEncode (cspOfGraph n es)) = n := by
    rw [countVertices, enc, firstFrame_delimit]
    change (frameMarks (((List.replicate n cspColors).map bitEncode).map
      delimit).flatten).length = n
    rw [frameMarks_frames, List.length_replicate, List.length_map, List.length_replicate]
  have rel : listed (bitEncode (cspOfGraph n es)) = fun i j => decide ((i, j) ∈ es) := by
    funext i j
    rw [listed, enc, afterFrame_delimit]
    change anyF _ _ ((cs.map bitEncode).map delimit).flatten = _
    have entry (e : ℕ × ℕ) : bitEncode (e.1, e.2, cspEdgeRel e.1 e.2) =
        delimit (encodeNat e.1) ++
          (delimit (encodeNat e.2) ++ bitEncode (cspEdgeRel e.1 e.2)) := rfl
    rw [Bool.eq_iff_iff]
    simp only [anyF, undelimitBlocks_flatten_delimit, List.any_map, cs, List.any_eq_true,
      Function.comp_apply, entry, matchesPair, firstFrame_delimit, afterFrame_delimit,
      decode_encodeNat, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨e, he, h₁, h₂⟩ => by rw [h₁, h₂]; exact he,
      fun h => ⟨(i, j), h, rfl, rfl⟩⟩
  rw [emit, size, rel]
  rfl

private theorem polyListed {x : Bits → Bits} {i j : Bits → ℕ} (hx : IsPolyTime x)
    (hi : IsPolyTime fun s => encodeNat (i s)) (hj : IsPolyTime fun s => encodeNat (j s)) :
    IsPolyTime fun s => listed (x s) (i s) (j s) := by
  apply polyAnyF (P := matchesPair) _ (polyPack hi hj) (hx.comp polyAfterFrame)
  exact IsPolyTime.combine Bool.and
    (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
    (polyNatEq (polyFirstFrame.comp polyAfterFrame)
      ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame))

-- Split the unary counter into a group number and a colour slot. Each full group contributes
-- a single framed payload bit; after the delimiter the final state supplies the residue.
private def step (q : Fin 4) (_ : Bool) : Fin 4 × Bits :=
  if h : q.val + 1 < 4 then (⟨q.val + 1, h⟩, []) else (0, [true, true])

private def finish (q : Fin 4) := false :: encodeNat q.val

private theorem split_counter (s : Bits) (q : Fin 4) :
    scan step finish q s = delimit (List.replicate ((s.length + q.val) / 4) true) ++
      encodeNat ((s.length + q.val) % 4) := by
  induction s generalizing q with
  | nil => simp [scan, finish, Nat.div_eq_of_lt q.isLt, Nat.mod_eq_of_lt q.isLt, delimit]
  | cons b s ih =>
    rw [scan, List.length_cons, step]
    split
    · rename_i h
      rw [show s.length + 1 + q.val = s.length + (q.val + 1) by omega]
      exact ih ⟨q.val + 1, h⟩
    · rw [show (s.length + 1 + q.val) / 4 = s.length / 4 + 1 by omega,
        show (s.length + 1 + q.val) % 4 = s.length % 4 by omega, List.replicate_succ]
      simp [ih, delimit]

private theorem polyCounter {u : Bits → Bits} (hu : IsPolyTime u) :
    IsPolyTime (fun s => encodeNat (u s).length) ∧
    IsPolyTime (fun s => encodeNat ((u s).length / 4)) ∧
    IsPolyTime (fun s => encodeNat ((u s).length % 4)) := by
  have len : IsPolyTime (fun w : Bits => encodeNat w.length) := by
    convert CardinalitySubsetSum.polyFramedLength.comp polyFirstFrame using 2 with w
    exact (firstFrame_delimit (encodeNat w.length) []).symm.trans (by simp)
  have h := hu.comp (polyScan step finish 0)
  refine ⟨hu.comp len, ?_, ?_⟩
  · simpa [Function.comp_def, split_counter] using (h.comp polyFirstFrame).comp len
  · simpa [Function.comp_def, split_counter] using h.comp polyAfterFrame

private theorem polyEdge {x u v : Bits → Bits} (hx : IsPolyTime x) (hu : IsPolyTime u)
    (hv : IsPolyTime v) : IsPolyTime fun s =>
      if decide ((u s).length < (v s).length) &&
          compatible (listed (x s)) (u s).length (v s).length then
        delimit (delimit (encodeNat (u s).length) ++ encodeNat (v s).length) else [] := by
  obtain ⟨a, i, p⟩ := polyCounter hu
  obtain ⟨b, j, q⟩ := polyCounter hv
  have hz := polyConst (encodeNat 0)
  have same := polyNatEq p q
  have conflict := IsPolyTime.combine Bool.or (polyListed hx i j) (polyListed hx j i)
  have ok := polyIteB (IsPolyTime.combine Bool.or (polyNatEq p hz) (polyNatEq q hz))
    (IsPolyTime.combine Bool.and (polyNatEq i j) (polyNotB same))
    (IsPolyTime.combine Bool.or (polyNotB same) (polyNotB conflict))
  convert polyIte (IsPolyTime.combine Bool.and (polyNatLt a b) ok)
    ((polyPack a b).comp polyDelimit) (polyConst []) using 2 with s
  simp [compatible, decode_encodeNat]

private theorem encode_edges (m : ℕ) (R : Rows) : bitEncode (edges m R) =
    (List.range (4 * m)).flatMap fun u => (List.range (4 * m)).flatMap fun v =>
      if decide (u < v) && compatible R u v then
        delimit (delimit (encodeNat u) ++ encodeNat v) else [] := by
  let p (e : ℕ × ℕ) := decide (e.1 < e.2) && compatible R e.1 e.2
  have filter (l : List (ℕ × ℕ)) : l.filter p = l.flatMap fun e => if p e then [e] else [] := by
    induction l with
    | nil => rfl
    | cons e l ih => simp [List.filter_cons, ih]; split <;> simp
  change ((List.map bitEncode ((List.product _ _).filter p)).map delimit).flatten = _
  rw [filter, List.map_map]
  change List.flatMap (fun e : ℕ × ℕ => delimit (bitEncode e)) _ = _
  simp only [List.product, List.flatMap_assoc, List.flatMap_map]
  refine List.flatMap_congr fun u _ => List.flatMap_congr fun v _ => ?_
  change (if p (u, v) then [(u, v)] else []).flatMap _ = if p (u, v) then _ else _
  split
  · rw [List.flatMap_singleton]; rfl
  · rfl

open Polynomial in
private theorem polyEmit : IsPolyTime emit := by
  have count : IsPolyTime fun x => frameMarks (firstFrame x) :=
    polyFirstFrame.comp (polyScan marksStep _ false)
  have groups : IsPolyTime fun x => List.replicate (countVertices x + 2) false := by
    convert count.comp (polySize (X + C 2)) using 2 with x
    simp [countVertices]
  have size : IsPolyTime fun x => List.replicate (4 * (countVertices x + 2)) false := by
    convert groups.comp (polySize (C 4 * X)) using 2 with x
    simp
  have threshold : IsPolyTime fun x => encodeNat (budget (countVertices x + 2)) := by
    have k := count.comp (polySize ((X + C 2) * (C 4 * (X + C 1) + C 1)))
    simpa [Function.comp_def, budget, countVertices, eval_mul, eval_add, eval_X, eval_C] using
      (polyCounter k).1
  have queries : IsPolyTime fun x =>
      bitEncode ((List.range (countVertices x + 2)).map (4 * ·)) := by
    change IsPolyTime fun x => (((List.range _).map (4 * ·) |>.map bitEncode).map delimit).flatten
    simp only [List.map_map]
    apply polyFlatMapRange groups
    convert (polyFirstFrame.comp (polySize (C 4 * X))).comp
      CardinalitySubsetSum.polyFramedLength using 2 with s
    simp
  have links : IsPolyTime fun x => bitEncode (edges (countVertices x + 2) (listed x)) := by
    simp only [encode_edges]
    apply polyFlatMapRange size
    apply polyFlatMapRange (polyAfterFrame.comp size)
    exact polyEdge (polyAfterFrame.comp polyAfterFrame) (polyAfterFrame.comp polyFirstFrame)
      polyFirstFrame
  have vertices := (polyCounter size).1
  simp only [List.length_replicate] at vertices
  exact polyPack vertices (polyPack links (polyPack queries threshold))

/-- **SAT reduces to MINIMUM WIENER CONNECTOR.** The reduction is polynomial-time and preserves
the decision on every bit string.

Source: For the underlying NP-hardness result, see [N. Ruchansky, F. Bonchi, D. García-Soriano,
F. Gullo and N. Kourtellis, *The minimum Wiener connector problem* (2015, Problem 1 and
Theorem 2)][ruchansky2015wiener] (not read; unverified). -/
public theorem satDec_polyManyOneRed_minimumWienerConnector :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumWienerConnectorDec := by
  refine ⟨fun x => emit (reduceCsp (reduceCol x)),
    (isPolyTime_reduceCol.comp isPolyTime_reduceCsp).comp polyEmit, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  have bounds : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  obtain ⟨hw, hf⟩ := colorInstance_spec bounds
  change Cslib.CookLevin.satDec x = minimumWienerConnectorDec (emit (reduceCsp (reduceCol x)))
  rw [satDec_eq_col3Dec_reduceCol, hx]
  unfold reduceCsp
  rw [decodeE_encodeE]
  change col3Dec (encodeE n es) = minimumWienerConnectorDec (emit (bitEncode (cspOfGraph n es)))
  rw [emit_eq, Bool.eq_iff_iff, col3Dec_encodeE_eq_true, minimumWienerConnectorDec,
    bitDecode_bitEncode]
  simp only [decide_eq_true_eq, and_iff_right bounds, and_iff_right hw, hf]

end MetaMathlibExt.Complexity.NPComplete.MinimumWienerConnector
