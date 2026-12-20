/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumMaxFlowSpanningTreeDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# SAT reduces to MINIMUM MAX-FLOW SPANNING TREE

We reduce from the unary 3-COLOR graphs produced by `reduceCol`. Make three ports for each
vertex, one per color, adjacent to the root. A vertex must attach a star to one of its ports,
filling that branch and thereby choosing its color. For each input edge and color, a new
vertex needs one of the two corresponding ports. Thus adjacent vertices cannot choose the
same color. Distinct occurrences of an input edge get distinct new vertices.

Deleting a tree edge separates `s * (N - s)` pairs if the side away from the root has size `s`.
We use bound `k * (N - k)` and enough pendant vertices at the root that no branch can have
more than `k` vertices. Conversely, a coloring gives a connected subgraph whose branches
all fit; any spanning tree of that subgraph works. This reduction is derived here.

The cut argument follows `cut_spec` in `MinimumMaxFlowSpanningTreeMemNP`. The unary
edge scan and binary emission use the same conventions as `EfficientDominationHardness`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumMaxFlowSpanningTree

open SimpleGraph Finset
open ShortestTotalPathLengthSpanningTree (WellFormed ShortestTotalPathLengthSpanningTreeInstance)

/-! ### Cuts at a distinguished root -/

section Cuts

variable {N : ℕ} {T : SimpleGraph (Fin N)}

open Classical in
private noncomputable def away (T : SimpleGraph (Fin N)) (r u v : Fin N) :=
  univ.filter fun x => ¬ (T.deleteEdges {s(u, v)}).Reachable r x

@[simp] private theorem mem_away {r u v x : Fin N} :
    x ∈ away T r u v ↔ ¬ (T.deleteEdges {s(u, v)}).Reachable r x := by
  classical
  simp [away]

-- After a single deletion every vertex still reaches at least one endpoint.
private theorem two_sides (h : T.Connected) (u v x : Fin N) :
    (T.deleteEdges {s(u, v)}).Reachable u x ∨ (T.deleteEdges {s(u, v)}).Reachable v x := by
  have p := (reachable_iff_reflTransGen u x).mp (h u x)
  induction p with
  | refl => exact .inl .rfl
  | @tail y z _ a ih =>
    by_cases he : s(y, z) = s(u, v)
    · rcases Sym2.eq_iff.mp he with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact .inr .rfl
      · exact .inl .rfl
    have b : (T.deleteEdges {s(u, v)}).Adj y z := deleteEdges_adj.mpr ⟨a, he⟩
    exact ih.imp (·.trans b.reachable) (·.trans b.reachable)

private theorem away_connected (h : T.Connected) {r u v x y : Fin N}
    (hx : x ∈ away T r u v) (hy : y ∈ away T r u v) :
    (T.deleteEdges {s(u, v)}).Reachable x y := by
  rw [mem_away] at hx hy
  have a := two_sides h u v x
  have b := two_sides h u v y
  rcases two_sides h u v r with hr | hr
  · exact (a.resolve_left fun p => hx (hr.symm.trans p)).symm.trans
      (b.resolve_left fun p => hy (hr.symm.trans p))
  · exact (a.resolve_right fun p => hx (hr.symm.trans p)).symm.trans
      (b.resolve_right fun p => hy (hr.symm.trans p))

private theorem flow_eq (h : T.Connected) (r u v : Fin N) :
    edgeFlow T u v = (away T r u v).card * (N - (away T r u v).card) := by
  classical
  let S := away T r u v
  let D := T.deleteEdges {s(u, v)}
  have diff (x y : Fin N) : ¬ D.Reachable x y ↔ (x ∈ S ∧ y ∉ S) ∨ (y ∈ S ∧ x ∉ S) := by
    have same (p : D.Reachable x y) : x ∈ S ↔ y ∈ S := by
      simp only [S, mem_away]
      exact not_congr ⟨(·.trans p), (·.trans p.symm)⟩
    have both (a : x ∉ S) (b : y ∉ S) : D.Reachable x y := by
      simp only [S, mem_away, not_not] at a b
      exact a.symm.trans b
    have inside : x ∈ S → y ∈ S → D.Reachable x y := away_connected h
    tauto
  have card : S.card * (N - S.card) = (S ×ˢ Sᶜ).card := by simp [card_compl]
  rw [show (away T r u v).card * _ = _ from card, edgeFlow]
  refine card_bij (fun p _ => if p.1 ∈ S then p else p.swap) ?_ ?_ ?_
  · rintro ⟨x, y⟩ hp
    obtain ⟨a, b⟩ := (mem_filter.mp hp).2
    rcases (diff x y).mp b with ⟨hx, hy⟩ | ⟨hy, hx⟩ <;> simp [hx, hy]
  · rintro ⟨x, y⟩ hp ⟨a, b⟩ hq he
    have hxy : x < y := (mem_filter.mp hp).2.1
    have hab : a < b := (mem_filter.mp hq).2.1
    split_ifs at he <;> simp only [Prod.swap_prod_mk, Prod.mk.injEq] at he ⊢ <;> omega
  · rintro ⟨x, y⟩ hp
    obtain ⟨hx, hy⟩ : x ∈ S ∧ y ∉ S := by simpa using hp
    rcases lt_or_gt_of_ne (show x ≠ y from fun e => hy (e ▸ hx)) with hxy | hyx
    · exact ⟨(x, y), mem_filter.mpr ⟨mem_univ _, hxy, (diff x y).mpr (.inl ⟨hx, hy⟩)⟩,
        ite_eq_left hx⟩
    · exact ⟨(y, x), mem_filter.mpr ⟨mem_univ _, hyx, (diff y x).mpr (.inr ⟨hx, hy⟩)⟩,
        ite_eq_right hy⟩

private theorem flow_le {k s : ℕ} (hk : k + k ≤ N) (hs : s ≤ k) :
    s * (N - s) ≤ k * (N - k) := by
  have ha : N - s = (N - k) + (k - s) := by omega
  have hb : k = s + (k - s) := by omega
  have hc := Nat.mul_le_mul_right (k - s) (show s ≤ N - k by omega)
  rw [ha, Nat.mul_add]
  conv_rhs => lhs; rw [hb]
  rw [Nat.add_mul, Nat.mul_comm (k - s)]
  omega

private theorem small_side {k s : ℕ} (h : s * (N - s) ≤ k * (N - k)) (hl : k < N - s) :
    s ≤ k := by
  by_contra! hks
  have ha : N - k = (N - s) + (s - k) := by omega
  have hb : s = k + (s - k) := by omega
  have hc := Nat.mul_lt_mul_of_pos_right hl (show 0 < s - k by omega)
  rw [ha, Nat.mul_add] at h
  conv_lhs at h => lhs; rw [hb]
  rw [Nat.add_mul, Nat.mul_comm (s - k)] at h
  omega

-- Follow a walk from the root. Every departure from it begins a new branch, and
-- any subsequent edge avoiding the root stays in that branch.
private theorem branch {k : ℕ} (hk : 2 ≤ k) (ht : T.IsTree)
    (hb : ∀ u v, T.Adj u v → edgeFlow T u v ≤ k * (N - k))
    (r : Fin N) (pads : Finset (Fin N)) (hc : k + k ≤ pads.card)
    (hp : ∀ a ∈ pads, T.Adj r a) (x : Fin N) (hx : x ≠ r) :
    ∃ S : Finset (Fin N), x ∈ S ∧ S.card ≤ k ∧
      ∀ a ∈ S, ∀ b, T.Adj a b → b ≠ r → b ∈ S := by
  classical
  have closed (w a : Fin N) (ha : a ∈ away T r r w) (b : Fin N) (hab : T.Adj a b)
      (hn : b ≠ r) : b ∈ away T r r w := by
    have hne : a ≠ r := by rintro rfl; exact (mem_away.mp ha) .rfl
    have hd : (T.deleteEdges {s(r, w)}).Adj a b :=
      deleteEdges_adj.mpr ⟨hab, by simp [Set.mem_singleton_iff, hne, hn]⟩
    exact mem_away.mpr fun p => mem_away.mp ha (p.trans hd.symm.reachable)
  have find : ∃ w, T.Adj r w ∧ x ∈ away T r r w := by
    have p := (reachable_iff_reflTransGen r x).mp (ht.connected r x)
    induction p with
    | refl => exact (hx rfl).elim
    | @tail a b _ hab ih =>
      by_cases ha : a = r
      · subst a
        exact ⟨b, hab, mem_away.mpr (isBridge_iff.mp
          (isAcyclic_iff_forall_adj_isBridge.mp ht.isAcyclic hab))⟩
      obtain ⟨w, hw, hm⟩ := ih ha
      exact ⟨w, hw, closed w a hm b hab hx⟩
  obtain ⟨w, hw, hm⟩ := find
  refine ⟨_, hm, ?_, closed w⟩
  have hh := hb r w hw
  rw [flow_eq ht.connected r] at hh
  apply small_side hh
  have sub : pads ⊆ insert w (away T r r w)ᶜ := by
    intro a ha
    by_cases he : a = w
    · exact mem_insert.mpr (.inl he)
    have hd : (T.deleteEdges {s(r, w)}).Adj r a :=
      deleteEdges_adj.mpr ⟨hp a ha, by simp [he, (hp a ha).ne']⟩
    exact mem_insert.mpr (.inr (mem_compl.mpr fun h => mem_away.mp h hd.reachable))
  have h := hc.trans ((card_le_card sub).trans (card_insert_le _ _))
  rw [card_compl, Fintype.card_fin] at h
  omega

-- In the other direction, a branch label constant along all non-root edges
-- bounds each cut, including cuts strictly below a branch's first edge.
private theorem bounded_flow {k : ℕ} (hk : k + k ≤ N) (ht : T.Connected)
    (r : Fin N) (label : Fin N → Fin N)
    (same : ∀ x y, T.Adj x y → x ≠ r → y ≠ r → label x = label y)
    (small : ∀ x, x ≠ r → ∃ S : Finset (Fin N), S.card ≤ k ∧
      ∀ y, y ≠ r → label y = label x → y ∈ S) (u v : Fin N) :
    edgeFlow T u v ≤ k * (N - k) := by
  rw [flow_eq ht r]
  apply flow_le hk
  rcases (away T r u v).eq_empty_or_nonempty with he | ⟨x, hx⟩
  · simp [he]
  have nx : x ≠ r := by rintro rfl; exact mem_away.mp hx .rfl
  obtain ⟨S, hS, hs⟩ := small x nx
  refine (card_le_card ?_).trans hS
  intro y hy
  apply hs y (by rintro rfl; exact mem_away.mp hy .rfl)
  have p := (reachable_iff_reflTransGen x y).mp (away_connected ht hx hy)
  clear hy
  induction p with
  | refl => rfl
  | @tail a b p hab ih =>
    have pa := (reachable_iff_reflTransGen _ _).mpr p
    have na : a ≠ r := by rintro rfl; exact mem_away.mp hx pa.symm
    have nb : b ≠ r := by rintro rfl; exact mem_away.mp hx (pa.trans hab.reachable).symm
    exact (same b a (deleteEdges_adj.mp hab).1.symm nb na).trans ih

end Cuts

/-! ### The network and its numbering -/

private def capacity (m : ℕ) := m * 3 + 2

private def count (n m : ℕ) :=
  1 + (capacity m + capacity m + (n * 3 + (n + (n * (m * 3) + m * 3))))

private theorem room (n m : ℕ) : capacity m + capacity m ≤ count n m := by
  unfold count; omega

private structure Input (n m : ℕ) where
  a : Fin m → Fin n
  b : Fin m → Fin n
  ne : ∀ j, a j ≠ b j

private inductive Node (n m : ℕ) where
  | root
  | pad (i : Fin (capacity m + capacity m))
  | port (v : Fin n) (c : Fin 3)
  | boss (v : Fin n)
  | leaf (v : Fin n) (i : Fin (m * 3))
  | ask (j : Fin m) (c : Fin 3)

open Node

variable {n m : ℕ}

private def joinIndex {α β : Type} {a b : ℕ} (i : α ≃ Fin a) (j : β ≃ Fin b) :
    α ⊕ β ≃ Fin (a + b) := (i.sumCongr j).trans finSumFinEquiv

private def index : Node n m ≃ Fin (count n m) :=
  let blocks : Node n m ≃ Fin 1 ⊕ Fin (capacity m + capacity m) ⊕ Fin n × Fin 3 ⊕
      Fin n ⊕ Fin n × Fin (m * 3) ⊕ Fin m × Fin 3 := {
    toFun
      | root => .inl 0
      | pad i => .inr (.inl i)
      | port v c => .inr (.inr (.inl (v, c)))
      | boss v => .inr (.inr (.inr (.inl v)))
      | leaf v i => .inr (.inr (.inr (.inr (.inl (v, i)))))
      | ask j c => .inr (.inr (.inr (.inr (.inr (j, c)))))
    invFun
      | .inl _ => root
      | .inr (.inl i) => pad i
      | .inr (.inr (.inl (v, c))) => port v c
      | .inr (.inr (.inr (.inl v))) => boss v
      | .inr (.inr (.inr (.inr (.inl (v, i))))) => leaf v i
      | .inr (.inr (.inr (.inr (.inr (j, c))))) => ask j c
    left_inv x := by cases x <;> rfl
    right_inv x := by
      rcases x with z | i | ⟨v, c⟩ | v | ⟨v, i⟩ | ⟨j, c⟩
      · rw [Subsingleton.elim z 0]
      all_goals rfl }
  blocks.trans (joinIndex (.refl _) (joinIndex (.refl _) (joinIndex finProdFinEquiv
    (joinIndex (.refl _) (joinIndex finProdFinEquiv finProdFinEquiv)))))

private def nodes (n m : ℕ) : List (Node n m) :=
  [root] ++ (List.finRange _).map pad ++
  (List.finRange n).flatMap (fun v => (List.finRange 3).map (port v)) ++
  (List.finRange n).map boss ++
  (List.finRange n).flatMap (fun v => (List.finRange (m * 3)).map (leaf v)) ++
  (List.finRange m).flatMap (fun j => (List.finRange 3).map (ask j))

@[simp] private theorem mem_nodes (x : Node n m) : x ∈ nodes n m := by
  cases x <;> simp [nodes]

private theorem nodes_nodup (n m : ℕ) : (nodes n m).Nodup := by
  classical
  have len {a b : ℕ} (f : Fin a → Fin b → Node n m) :
      ((List.finRange a).flatMap fun i => (List.finRange b).map (f i)).length = a * b := by
    simp [List.length_flatMap, List.map_const', List.sum_replicate]
  have hlen : (nodes n m).length = count n m := by
    simp only [nodes, List.length_append, List.length_map, List.length_finRange, len,
      List.length_cons, List.length_nil, count]
    omega
  have hall : (nodes n m).toFinset.image index = univ := by
    ext i
    exact iff_of_true (mem_image.mpr ⟨index.symm i, by simp, index.apply_symm_apply i⟩) (mem_univ _)
  apply List.dedup_eq_self.mp
  apply List.Sublist.eq_of_length_le (List.dedup_sublist _)
  rw [hlen, ← List.toFinset_card_of_nodup (List.nodup_dedup _), List.toFinset_dedup,
    ← card_image_of_injective _ index.injective, hall]
  simp

private def parents (g : Input n m) : Node n m → List (Node n m)
  | root => []
  | pad _ | port _ _ => [root]
  | boss v => (List.finRange 3).map (port v)
  | leaf v _ => [boss v]
  | ask j c => [port (g.a j) c, port (g.b j) c]

private def rank : Node n m → ℕ
  | root => 0
  | pad _ | port _ _ => 1
  | boss _ | ask _ _ => 2
  | leaf _ _ => 3

private theorem parent_lt {g : Input n m} {x y : Node n m} (h : y ∈ parents g x) :
    rank y < rank x := by
  cases x with
  | ask j c =>
    simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp [rank]
  | boss v =>
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp h
    simp [rank]
  | root => simp [parents] at h
  | pad _ | port _ _ | leaf _ _ =>
    simp [parents] at h
    subst y; simp [rank]

private def row (g : Input n m) (x : Node n m) : List (ℕ × ℕ) :=
  (parents g x).map fun y => ((index x).val, (index y).val)

private def network (g : Input n m) : ShortestTotalPathLengthSpanningTreeInstance :=
  (count n m, (nodes n m).flatMap (row g), capacity m * (count n m - capacity m))

private theorem edge_mem (g : Input n m) (e : ℕ × ℕ) :
    e ∈ (network g).2.1 ↔ ∃ x y, y ∈ parents g x ∧ ((index x).val, (index y).val) = e := by
  simp [network, row, List.mem_flatMap]

private theorem simple (g : Input n m) : WellFormed (network g) := by
  have inj : Function.Injective (fun x : Node n m => (index x).val) :=
    Fin.val_injective.comp index.injective
  refine ⟨⟨List.nodup_flatMap.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro x _
    apply List.Nodup.map (fun a b h => inj (Prod.mk.inj h).2)
    cases x with
    | boss v => exact (List.nodup_finRange _).map (fun _ _ h => (port.inj h).2)
    | ask j c => simp [parents, g.ne j]
    | _ => simp [parents]
  · apply (nodes_nodup n m).imp
    intro x y hxy e hx hy
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, _, he⟩ := List.mem_map.mp hy
    exact hxy (inj (Prod.mk.inj he).1.symm)
  · intro e he
    obtain ⟨x, y, h, rfl⟩ := (edge_mem g _).mp he
    have lt := parent_lt h
    refine ⟨(index x).isLt, (index y).isLt, fun eq => lt.ne (congrArg rank (inj eq).symm), ?_⟩
    intro rev
    obtain ⟨a, b, hr, eq⟩ := (edge_mem g _).mp rev
    have : a = y := inj (Prod.mk.inj eq).1
    have : b = x := inj (Prod.mk.inj eq).2
    subst a b
    exact lt.not_gt (parent_lt hr)
  · have := room n m
    change 0 < capacity m * (count n m - capacity m)
    have hk : 0 < capacity m := by unfold capacity; omega
    exact Nat.mul_pos hk (by omega)

private abbrev graphOf (g : Input n m) : SimpleGraph (Fin (count n m)) :=
  Cslib.Complexity.Karp.edgeGraph (count n m) (network g).2.1

private theorem adj (g : Input n m) (x y : Node n m) :
    (graphOf g).Adj (index x) (index y) ↔ y ∈ parents g x ∨ x ∈ parents g y := by
  have edge (a b : Node n m) :
      ((index a).val, (index b).val) ∈ (network g).2.1 ↔ b ∈ parents g a := by
    simp [edge_mem, ← Fin.ext_iff]
  rw [graphOf, Cslib.Complexity.Karp.edgeGraph, fromRel_adj, edge, edge]
  refine and_iff_right_of_imp ?_
  rintro h he
  have := index.injective he
  subst y
  exact (lt_irrefl _ (parent_lt (h.elim id id)))

/-! ### A coloring gives a feasible tree -/

private def Proper (g : Input n m) (f : Fin n → Fin 3) := ∀ j, f (g.a j) ≠ f (g.b j)

private def pick (g : Input n m) (f : Fin n → Fin 3) (j : Fin m) (c : Fin 3) :=
  if f (g.a j) = c then g.b j else g.a j

private theorem pick_ne {g : Input n m} {f : Fin n → Fin 3} (hf : Proper g f)
    (j : Fin m) (c : Fin 3) : f (pick g f j c) ≠ c := by
  unfold pick
  split <;> grind [Proper]

private def owner (g : Input n m) (f : Fin n → Fin 3) : Node n m → Node n m
  | boss v | leaf v _ => port v (f v)
  | ask j c => port (pick g f j c) c
  | x => x

-- This is the whole branch of a selected port, both for construction and for extraction.
private def full (v : Fin n) (c : Fin 3) : Finset (Fin (count n m)) :=
  insert (index (port v c)) (insert (index (boss v))
    (univ.image fun i : Fin (m * 3) => index (leaf v i)))

private theorem card_full (v : Fin n) (c : Fin 3) : (full (m := m) v c).card = capacity m := by
  have inj : Function.Injective (fun i : Fin (m * 3) => index (leaf v i)) := by
    intro a b; simp
  simp [full, card_insert_of_notMem, card_image_of_injective _ inj, capacity, Nat.add_assoc]

private theorem small_fiber {g : Input n m} {f : Fin n → Fin 3} (hf : Proper g f)
    (z : Node n m) : ∃ S : Finset (Fin (count n m)), S.card ≤ capacity m ∧
      ∀ y : Node n m, owner g f y = z → index y ∈ S := by
  by_cases hz : ∃ v c, z = port v c
  · obtain ⟨v, c, rfl⟩ := hz
    by_cases he : f v = c
    · subst c
      refine ⟨full v (f v), (card_full _ _).le, ?_⟩
      intro y hy
      cases y with
      | ask j c =>
        obtain ⟨rfl, eq⟩ := port.inj hy
        exact (pick_ne hf j c eq.symm).elim
      | root | pad _ => simp [owner] at hy
      | _ => simp [owner] at hy; simp_all [full]
    · let A := univ.image fun p : Fin m × Fin 3 => index (ask (n := n) p.1 p.2)
      refine ⟨insert (index (port v c)) A, (card_insert_le _ _).trans ?_, ?_⟩
      · have ha : A.card ≤ m * 3 := by simpa using (card_image_le
          (s := univ) (f := fun p : Fin m × Fin 3 => index (ask (n := n) p.1 p.2)))
        unfold capacity; omega
      · intro y hy
        cases y with
        | ask j d => exact mem_insert_of_mem (mem_image.mpr ⟨(j, d), mem_univ _, rfl⟩)
        | root | pad _ => simp [owner] at hy
        | _ => simp [owner] at hy; grind
  · refine ⟨{index z}, by simp [capacity], ?_⟩
    rintro y rfl
    cases y <;> simp [owner] at hz ⊢

private theorem realize {g : Input n m} {f : Fin n → Fin 3} (hf : Proper g f) :
    MinimumMaxFlowSpanningTreeFeasible (network g) := by
  let r : Fin (count n m) := index root
  let label (x : Fin (count n m)) := index (owner g f (index.symm x))
  let H := graphOf g ⊓ SimpleGraph.fromRel fun x y => x = r ∨ y = r ∨ label x = label y
  have useParent (x y : Node n m) (h : y ∈ parents g x)
      (he : y = root ∨ owner g f x = owner g f y) : H.Adj (index x) (index y) := by
    have hxy := (adj g x y).mpr (.inl h)
    refine ⟨hxy, fromRel_adj _ _ _ |>.mpr ⟨hxy.ne, .inl (.inr ?_)⟩⟩
    simpa [label, r] using he
  have ports (v : Fin n) (c : Fin 3) : H.Reachable (index (port v c)) r :=
    (useParent _ root (by simp [parents]) (.inl rfl)).reachable
  have bosses (v : Fin n) : H.Reachable (index (boss v)) r :=
    (useParent (boss v) (port v (f v)) (by simp [parents]) (.inr rfl)).reachable.trans (ports v _)
  have reach (x : Fin (count n m)) : H.Reachable x r := by
    obtain ⟨x, rfl⟩ := index.surjective x
    cases x with
    | root => exact .rfl
    | pad i => exact (useParent _ root (by simp [parents]) (.inl rfl)).reachable
    | port v c => exact ports v c
    | boss v => exact bosses v
    | leaf v i =>
      exact (useParent (leaf v i) (boss v) (by simp [parents]) (.inr rfl)).reachable.trans
        (bosses v)
    | ask j c =>
      have hp : port (pick g f j c) c ∈ parents g (ask j c) := by
        unfold pick; split <;> simp [parents]
      exact (useParent _ _ hp (.inr rfl)).reachable.trans (ports _ _)
  have : Nonempty (Fin (count n m)) := ⟨r⟩
  have con : H.Connected := ⟨fun x y => (reach x).trans (reach y).symm⟩
  obtain ⟨T, hT, ht⟩ := con.exists_isTree_le
  refine ⟨T, hT.trans inf_le_left, ht, fun u v _ =>
    bounded_flow (room n m) ht.connected r label ?_ ?_ u v⟩
  · intro x y h nx ny
    have rel := ((fromRel_adj _ _ _).mp (hT h).2).2
    rcases rel with h | h | h <;> grind
  · intro x _
    obtain ⟨S, hS, hs⟩ := small_fiber hf (owner g f (index.symm x))
    refine ⟨S, hS, fun y _ h => ?_⟩
    simpa using hs (index.symm y) (index.injective h)

/-! ### Extracting a coloring -/

section Extract

variable {g : Input n m} {T : SimpleGraph (Fin (count n m))}

-- Every nonempty set avoiding the root must have an edge leaving it.
private theorem exit_edge (ht : T.Connected) (P : Node n m → Prop) {x : Node n m}
    (hx : P x) (hr : ¬ P root) :
    ∃ a b, P a ∧ ¬ P b ∧ T.Adj (index a) (index b) := by
  by_contra! bad
  have closed (y : Fin (count n m)) (h : T.Reachable (index x) y) : P (index.symm y) := by
    rw [reachable_iff_reflTransGen] at h
    induction h with
    | refl => simpa using hx
    | @tail a b _ hab ih =>
      by_contra hn
      exact bad _ _ ih hn (by simpa using hab)
  exact hr (by simpa using closed _ (ht (index x) (index root)))

private theorem terminal (sub : T ≤ graphOf g) (ht : T.Connected) (x : Node n m)
    (h : x ≠ root) (last : ∀ y, x ∉ parents g y) :
    ∃ y ∈ parents g x, T.Adj (index x) (index y) := by
  obtain ⟨a, y, rfl, _, ha⟩ := exit_edge ht (· = x) rfl (Ne.symm h)
  exact ⟨y, ((adj g _ _).mp (sub ha)).resolve_right (last y), ha⟩

private theorem choose_port (sub : T ≤ graphOf g) (ht : T.Connected) (v : Fin n) :
    ∃ c, T.Adj (index (boss v)) (index (port v c)) := by
  let P (x : Node n m) := x = boss v ∨ ∃ i, x = leaf v i
  obtain ⟨x, y, hx, hy, h⟩ := exit_edge ht P (x := boss v) (.inl rfl) (by simp [P])
  rcases (adj g _ _).mp (sub h) with a | a
  · rcases hx with rfl | ⟨i, rfl⟩
    · obtain ⟨c, _, rfl⟩ := List.mem_map.mp a
      exact ⟨c, h⟩
    · exact (hy (.inl (List.mem_singleton.mp a))).elim
  · exfalso
    apply hy
    rcases hx with rfl | ⟨i, rfl⟩ <;> cases y <;> simp [parents] at a
    simp [P, a]

-- The chosen port, the boss and all its leaves exhaust a branch. No request
-- can be adjacent in the tree to the chosen port.
private theorem blocked (sub : T ≤ graphOf g) (ht : T.IsTree)
    (hb : ∀ u v, T.Adj u v → edgeFlow T u v ≤ capacity m * (count n m - capacity m))
    (v : Fin n) (c : Fin 3) (hc : T.Adj (index (boss v)) (index (port v c)))
    (j : Fin m) (d : Fin 3) : ¬ T.Adj (index (ask j d)) (index (port v c)) := by
  let pads := univ.image fun i => index (pad (n := n) (m := m) i)
  have size : capacity m + capacity m ≤ pads.card := by
    have hi : Function.Injective (fun i => index (pad (n := n) (m := m) i)) := by
      intro a b; simp
    simp [pads, card_image_of_injective _ hi]
  have hp : ∀ a ∈ pads, T.Adj (index root) a := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    obtain ⟨y, h, edge⟩ := terminal sub ht.connected (pad i) (by simp)
      (by intro y; cases y <;> simp [parents])
    obtain rfl : y = root := List.mem_singleton.mp h
    exact edge.symm
  obtain ⟨S, hs, bound, closed⟩ := branch (by unfold capacity; omega) ht hb (index root)
    pads size hp (index (boss v)) (by simp)
  have port_mem := closed _ hs _ hc (by simp)
  have all : full v c ⊆ S := by
    refine insert_subset port_mem (insert_subset hs ?_)
    intro a ha
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    obtain ⟨y, h, edge⟩ := terminal sub ht.connected (leaf v i) (by simp)
      (by intro y; cases y <;> simp [parents])
    obtain rfl : y = boss v := List.mem_singleton.mp h
    exact closed _ hs _ edge.symm (by simp)
  have eq := eq_of_subset_of_card_le all (by rw [card_full]; exact bound)
  intro ha
  have := closed _ port_mem _ ha.symm (by simp)
  simp [← eq, full] at this

private theorem extract (h : MinimumMaxFlowSpanningTreeFeasible (network g)) :
    ∃ f, Proper g f := by
  change ∃ T : SimpleGraph (Fin (count n m)), T ≤ graphOf g ∧ T.IsTree ∧
    ∀ u v, T.Adj u v → edgeFlow T u v ≤ capacity m * (count n m - capacity m) at h
  obtain ⟨T, sub, ht, hb⟩ := h
  choose f hs using choose_port sub ht.connected
  refine ⟨f, fun j eq => ?_⟩
  obtain ⟨y, hy, edge⟩ := terminal sub ht.connected (ask j (f (g.a j))) (by simp)
    (by intro y; cases y <;> simp [parents])
  simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · exact blocked sub ht hb _ _ (hs _) _ _ edge
  · rw [eq] at edge
    exact blocked sub ht hb _ _ (hs _) _ _ edge

end Extract

/-! ### Serializing the network -/

open Cslib.Complexity.Karp MetaMathlibExt.BitstringEncoding

private abbrev Edges := List (ℕ × ℕ)

private def rows (k : ℕ) (f : ℕ → Edges) := (List.finRange k).flatMap fun i => f i.val

private def portId (m v c : ℕ) := 1 + (capacity m + capacity m + (c + 3 * v))

private def bossId (n m v : ℕ) := 1 + (capacity m + capacity m + (n * 3 + v))

private def leafId (n m v i : ℕ) := bossId n m (n + (i + m * 3 * v))

private def askId (n m j c : ℕ) := bossId n m (n + (n * (m * 3) + (c + 3 * j)))

-- The arguments here need not describe a graph. This is the total emitter used
-- on raw tapes; only its behavior on the range of `reduceCol` will be needed.
private def emit (n m : ℕ) (a b : ℕ → ℕ) : ShortestTotalPathLengthSpanningTreeInstance :=
  let es := rows (capacity m + capacity m) (fun i => [(1 + i, 0)]) ++
    rows n (fun v => rows 3 fun c => [(portId m v c, 0)]) ++
    rows n (fun v => rows 3 fun c => [(bossId n m v, portId m v c)]) ++
    rows n (fun v => rows (m * 3) fun i => [(leafId n m v i, bossId n m v)]) ++
    rows m (fun j => rows 3 fun c => [(askId n m j c, portId m (a j) c),
      (askId n m j c, portId m (b j) c)])
  (count n m, es, capacity m * (1 + (capacity m + (n * 3 + (n + (n * (m * 3) + m * 3))))))

private theorem emit_eq (g : Input n m) {a b : ℕ → ℕ}
    (ha : ∀ j : Fin m, a j = (g.a j).val) (hb : ∀ j : Fin m, b j = (g.b j).val) :
    emit n m a b = network g := by
  unfold emit network
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · simp only [nodes, List.flatMap_append, List.flatMap_singleton, List.flatMap_map,
      List.flatMap_assoc, row, parents, List.map_nil, List.nil_append, List.map_cons,
      List.map_map, Function.comp_def, rows, ha, hb]
    simp only [List.map_eq_flatMap]
    rfl
  · dsimp only [count]
    congr 1; omega

private def ofList (es : Edges) (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    Input n es.length where
  a j := ⟨(es.get j).1, (h _ (List.get_mem _ _)).1⟩
  b j := ⟨(es.get j).2, (h _ (List.get_mem _ _)).2.1⟩
  ne j he := (h _ (List.get_mem _ j)).2.2 (congrArg Fin.val he)

private theorem network_correct (es : Edges) (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = minimumMaxFlowSpanningTreeDec (bitEncode (network (ofList es h))) := by
  let g := ofList es h
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true, colorable_iff_exists_colProper h,
    and_iff_right (show ∀ e ∈ es, e.1 < n ∧ e.2 < n from fun e he =>
      ⟨(h e he).1, (h e he).2.1⟩)]
  simp only [minimumMaxFlowSpanningTreeDec, bitDecode_bitEncode, decide_eq_true_eq,
    and_iff_right (simple _)]
  constructor
  · rintro ⟨f, hf⟩
    exact realize (g := g) (f := fun v => f v) fun j => hf (es.get j) (List.get_mem _ j)
  · intro hf
    obtain ⟨f, hp⟩ := extract hf
    refine ⟨fun i => if hi : i < n then f ⟨i, hi⟩ else 0, fun e he => ?_⟩
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp he
    simp only [dite_eq_left (h _ he).1, dite_eq_left (h _ he).2.1]
    exact hp j

/-! ### Polynomial-time loops with unary indices -/

open MetaMathlibExt.ComplexityTheory Computability Cslib.Complexity
open Cslib.Complexity.PolynomialEncoding StreamScan FrameLoop FrameMap
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polySize polyLengthLe)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)

-- As in the private range loops of `ZeroForcingNumberHardness` and
-- `MaximumEdgeBicliqueHardness`, count down and prepend the output. For a body
-- with length bound p, padding of length L * p(L) on an argument of length L
-- pays for the next block, so the iteration can be guarded by a size test.
noncomputable section

private def tape (p : Polynomial ℕ) (arg acc : Bits) :=
  delimit arg ++ (delimit (List.replicate ((Polynomial.X * p).eval arg.length) false) ++ acc)

private def advance (p : Polynomial ℕ) (body : Bits → Bits) (s : Bits) :=
  let a := delimit (firstFrame (firstFrame s)) ++ (afterFrame (firstFrame s)).tail
  tape p a (body a ++ afterFrame (afterFrame s))

private def tick (p : Polynomial ℕ) (body : Bits → Bits) (s : Bits) :=
  if (afterFrame (firstFrame s)).isEmpty then s
  else if decide ((advance p body s).length ≤ s.length) then advance p body s else s

private theorem polyId : IsPolyTime fun x : Bits => x := ⟨Turing.idComputableInPolyTime bitEncode⟩

private theorem polyTape (p : Polynomial ℕ) {a b : Bits → Bits} (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => tape p (a s) (b s) :=
  polyPack ha (polyPack (ha.comp (polySize (Polynomial.X * p))) hb)

private theorem polyTick (p : Polynomial ℕ) {body : Bits → Bits} (hb : IsPolyTime body) :
    IsPolyTime (tick p body) := by
  have hc := polyFirstFrame.comp polyAfterFrame
  have ha := polyPack (polyFirstFrame.comp polyFirstFrame) (hc.comp polyTail)
  have h : IsPolyTime (advance p body) :=
    polyTape p ha (polyAppend (ha.comp hb) (polyAfterFrame.comp polyAfterFrame))
  exact polyIte (hc.comp polyIsEmpty) polyId
    (polyIte ((polyPair polyId h).comp polyLengthLe) h polyId)

private theorem run_tape {p : Polynomial ℕ} {body : Bits → Bits}
    (hp : ∀ a, (body a).length ≤ p.eval a.length) (x u acc : Bits) (k : ℕ) (hk : u.length ≤ k)
    (f : ℕ → Bits) (hf : ∀ t, body (delimit x ++ t) = f t.length) :
    afterFrame (afterFrame ((tick p body)^[k] (tape p (delimit x ++ u) acc))) =
      (List.range u.length).flatMap f ++ acc := by
  induction u generalizing k acc with
  | nil =>
    have fixed : tick p body (tape p (delimit x ++ []) acc) = tape p (delimit x ++ []) acc := by
      simp only [tick, tape, firstFrame_delimit, afterFrame_delimit, List.isEmpty_nil, ite_true]
    rw [Function.iterate_fixed fixed]
    simp [tape]
  | cons b u ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      let a := delimit x ++ u
      let a' := delimit x ++ b :: u
      have dec : a.length + 1 = a'.length := by simp [a, a', Nat.add_assoc]
      have shrink : (tape p a (body a ++ acc)).length ≤ (tape p a' acc).length := by
        have h := Nat.mul_le_mul dec.le (TM2Composition.eval_mono p
          (show a.length ≤ a'.length by omega))
        rw [Nat.succ_mul] at h
        have := hp a
        simp only [tape, List.length_append, length_delimit, List.length_replicate,
          Polynomial.eval_mul, Polynomial.eval_X]
        omega
      have next : tick p body (tape p a' acc) = tape p a (f u.length ++ acc) := by
        rw [← hf u]
        simp only [tick, advance, tape, a', a, firstFrame_delimit, afterFrame_delimit,
          List.isEmpty_cons, Bool.false_eq_true, ite_false, List.tail_cons, decide_eq_true_eq]
        exact ite_eq_left shrink
      rw [Function.iterate_succ_apply, next, ih _ k (by simpa using hk)]
      simp [List.range_succ, List.append_assoc]

private def Unary (n : Bits → ℕ) := IsPolyTime fun s => List.replicate (n s) false

private theorem polyRange {n : Bits → ℕ} (hn : Unary n) {f : Bits → ℕ → Bits}
    (hf : IsPolyTime fun y => f (firstFrame y) (afterFrame y).length) :
    IsPolyTime fun x => (List.range (n x)).flatMap (f x) := by
  obtain ⟨p, hp⟩ := hf.length_bound
  have hinit := polyTape p (polyPack polyId hn) (polyConst [])
  have hloop := (polyTick p hf).iterate 0 (by
    intro s
    simp only [length_bitEncode_bits, tick, decide_eq_true_eq]
    split_ifs <;> omega)
  convert (hinit.comp hloop).comp (polyAfterFrame.comp polyAfterFrame) using 2 with x
  have he := run_tape hp x (List.replicate (n x) false) []
    ((bitEncode (tape p (delimit x ++ List.replicate (n x) false) [])).length + 1)
    (by rw [length_bitEncode_bits]; simp [tape]; omega) (f x) (by intro t; simp)
  rw [List.length_replicate, List.append_nil] at he
  exact he.symm

end

private theorem Unary.len {f : Bits → Bits} (hf : IsPolyTime f) :
    Unary (fun s => (f s).length) := by
  have h : IsPolyTime fun x : Bits => List.replicate x.length false := by
    simpa using polySize Polynomial.X
  exact hf.comp h

private theorem Unary.const (k : ℕ) : Unary fun _ => k := polyConst _

private theorem Unary.lift {a : Bits → ℕ} (ha : Unary a) : Unary fun s => a (firstFrame s) :=
  polyFirstFrame.comp ha

private theorem Unary.add {a b : Bits → ℕ} (ha : Unary a) (hb : Unary b) :
    Unary fun s => a s + b s := by
  unfold Unary
  simp only [List.replicate_add]
  exact polyAppend ha hb

private theorem Unary.mul {a b : Bits → ℕ} (ha : Unary a) (hb : Unary b) :
    Unary fun s => a s * b s := by
  have h := polyRange (f := fun s _ => List.replicate (b s) false) ha hb.lift
  unfold Unary
  simpa only [List.flatMap_def, List.map_const', List.length_range,
    List.flatten_replicate_replicate] using h

-- Feed the unary counter to the binary encoder, as in `EfficientDominationHardness`.
private theorem binaryLength : IsPolyTime (fun x : Bits => encodeNat x.length) := by
  apply Host.isPolyTime_reduction (c := UnaryNat.component false) (cX := EmitSS.K.A)
    (cO := EmitSS.K.O) (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done)
    (Equiv.refl Bool) _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
  intro x
  let input := Function.update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A
    (x.map fun _ => EmitSS.U)
  obtain ⟨w, out, run, result, -⟩ := UnaryNat.run_raw x.length [] false input
    (by simp [input, TM2Program.cnt]) (by simp [input]) (by simp [input]) (by simp [input])
    (by simp [input])
  refine ⟨w, out, ?_, ?_⟩
  · simpa [UnaryNat.component, input] using run
  · simpa [UnaryNat.component] using result

private theorem Unary.bin {a : Bits → ℕ} (ha : Unary a) : IsPolyTime fun s => encodeNat (a s) := by
  unfold Unary at ha
  simpa [Function.comp_def] using ha.comp binaryLength

private def Emits (f : Bits → Edges) := IsPolyTime fun s => bitEncode (f s)

private theorem Emits.append {f g : Bits → Edges} (hf : Emits f) (hg : Emits g) :
    Emits fun s => f s ++ g s := by
  unfold Emits at *
  simp only [bitEncode_eq_flatMap, List.flatMap_append] at *
  exact polyAppend hf hg

private theorem emitEdge {a b : Bits → ℕ} (ha : Unary a) (hb : Unary b) :
    Emits fun s => [(a s, b s)] := polyPack (polyPack ha.bin hb.bin) (polyConst [])

private theorem emitRows {n : Bits → ℕ} (hn : Unary n) {f : Bits → ℕ → Edges}
    (hf : Emits fun s => f (firstFrame s) (afterFrame s).length) :
    Emits fun s => rows (n s) (f s) := by
  have hr (k : ℕ) : List.range k = (List.finRange k).map Fin.val := by
    apply List.ext_getElem <;> simp
  unfold Emits
  convert polyRange hn (f := fun s i => bitEncode (f s i)) hf using 2 with s
  simp only [rows, hr, List.flatMap_map, bitEncode_eq_flatMap, List.flatMap_assoc]

/-! ### Reading the unary graph and emitting the binary instance -/

-- Make one frame for the number of vertices and one per edge. Each edge
-- payload is a framed unary first endpoint followed by the unary second.
private def parse : Fin 3 → Bool → Fin 3 × Bits
  | 0, true => (0, [true, false])
  | 0, false => (1, [false])
  | 1, true => (1, [true, true, true, false])
  | 1, false => (2, [true, false])
  | 2, true => (2, [true, false])
  | 2, false => (1, [false])

private def record (e : ℕ × ℕ) := delimit (List.replicate e.1 false) ++ List.replicate e.2 false

private def frames (es : Edges) := ((es.map record).map delimit).flatten

private theorem parsed (n : ℕ) (es : Edges) :
    scan parse (fun _ => []) 0 (encodeE n es) = delimit (List.replicate n false) ++ frames es := by
  have second (v : ℕ) (s : Bits) : scan parse (fun _ => []) 2
      (List.replicate v true ++ false :: s) =
      delimit (List.replicate v false) ++ scan parse (fun _ => []) 1 s := by
    induction v with
    | zero => rfl
    | succ v ih => simpa [scan, parse, List.replicate_succ, delimit] using ih
  have first (u v : ℕ) (s : Bits) : scan parse (fun _ => []) 1
      (List.replicate u true ++ false :: (List.replicate v true ++ false :: s)) =
      delimit (record (u, v)) ++ scan parse (fun _ => []) 1 s := by
    induction u with
    | zero => simp [scan, parse, second, record, delimit]
    | succ u ih => simpa [scan, parse, record, List.replicate_succ, delimit] using ih
  induction n with
  | zero =>
    have h : scan parse (fun _ => []) 1 (edgeBits es) = frames es := by
      induction es with
      | nil => rfl
      | cons e es ih =>
        simp only [edgeBits, List.flatMap_cons, List.append_assoc, List.cons_append,
          List.nil_append, frames, List.map_cons, List.flatten_cons] at ih ⊢
        rw [first, ih]
    exact congrArg (false :: ·) h
  | succ n ih =>
    simp only [encodeE, List.replicate_succ, List.cons_append, scan, parse, delimit] at ih ⊢
    exact congrArg (true :: false :: ·) ih

private def readEdge (x : Bits) (j : ℕ) := frameAt (encodeNat j) (afterFrame x)

private def output (x : Bits) := bitEncode (emit (firstFrame x).length
  (frameMarks (afterFrame x)).length (fun j => (firstFrame (readEdge x j)).length)
  (fun j => (afterFrame (readEdge x j)).length))

private theorem output_eq (es : Edges) (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    output (delimit (List.replicate n false) ++ frames es) = bitEncode (network (ofList es h)) := by
  have read (j : Fin es.length) :
      readEdge (delimit (List.replicate n false) ++ frames es) j.val = record (es.get j) := by
    simp only [readEdge, afterFrame_delimit, frames, frameAt, undelimitBlocks_flatten_delimit,
      decode_encodeNat, List.getD_eq_getElem _ _ (show j.val < (es.map record).length by simp),
      List.getElem_map, List.get_eq_getElem]
  have length : (frameMarks (frames es)).length = es.length := by
    rw [frames, frameMarks_frames, List.length_replicate, List.length_map]
  simp only [output, firstFrame_delimit, afterFrame_delimit, length, List.length_replicate]
  apply congrArg bitEncode
  apply emit_eq
  · intro j
    rw [read, record, firstFrame_delimit, List.length_replicate]
    rfl
  · intro j
    rw [read, record, afterFrame_delimit, List.length_replicate]
    rfl

private theorem polyOutput : IsPolyTime output := by
  have hn := Unary.len polyFirstFrame
  have hm := Unary.len (polyAfterFrame.comp (show IsPolyTime frameMarks from polyScan _ _ _))
  have h3 := Unary.const 3
  have one := Unary.const 1
  have hd := hm.mul h3
  have hk := hd.add (Unary.const 2)
  have hp := hk.add hk
  have rest := (hn.mul h3).add (hn.add ((hn.mul hd).add hd))
  have size := one.add (hp.add rest)
  have bound := hk.mul (one.add (hk.add rest))
  have hi := Unary.len polyAfterFrame
  have he : IsPolyTime fun s => readEdge (firstFrame s) (afterFrame s).length :=
    polyFrameAt hi.bin (polyFirstFrame.comp polyAfterFrame)
  have front := Unary.len (he.comp polyFirstFrame)
  have back := Unary.len (he.comp polyAfterFrame)
  have hport {m v c : Bits → ℕ} (hm : Unary m) (hv : Unary v) (hc : Unary c) :
      Unary fun s => portId (m s) (v s) (c s) := by
    have k := (hm.mul h3).add (Unary.const 2)
    exact one.add ((k.add k).add (hc.add (h3.mul hv)))
  have hboss {n m v : Bits → ℕ} (hn : Unary n) (hm : Unary m) (hv : Unary v) :
      Unary fun s => bossId (n s) (m s) (v s) := by
    have k := (hm.mul h3).add (Unary.const 2)
    exact one.add ((k.add k).add ((hn.mul h3).add hv))
  refine polyPack size.bin (polyPack ?_ bound.bin)
  change Emits fun s => (emit (firstFrame s).length (frameMarks (afterFrame s)).length
    (fun j => (firstFrame (readEdge s j)).length) (fun j => (afterFrame (readEdge s j)).length)).2.1
  unfold emit
  refine Emits.append (Emits.append (Emits.append (Emits.append ?_ ?_) ?_) ?_) ?_
  · apply emitRows hp
    exact emitEdge (one.add hi) (Unary.const 0)
  · apply emitRows hn
    apply emitRows h3
    exact emitEdge (hport hm.lift.lift hi.lift hi) (Unary.const 0)
  · apply emitRows hn
    apply emitRows h3
    exact emitEdge (hboss hn.lift.lift hm.lift.lift hi.lift) (hport hm.lift.lift hi.lift hi)
  · apply emitRows hn
    apply emitRows hd.lift
    have tip := hn.lift.lift.add (hi.add (hd.lift.lift.mul hi.lift))
    exact emitEdge (hboss hn.lift.lift hm.lift.lift tip) (hboss hn.lift.lift hm.lift.lift hi.lift)
  · apply emitRows hm
    apply emitRows h3
    have req := hn.lift.lift.add ((hn.mul hd).lift.lift.add (hi.add (h3.mul hi.lift)))
    have idReq := hboss hn.lift.lift hm.lift.lift req
    exact (emitEdge idReq (hport hm.lift.lift front.lift hi)).append
      (emitEdge idReq (hport hm.lift.lift back.lift hi))

private def convertGraph := output ∘ scan parse (fun _ => []) 0

private theorem convert_correct (es : Edges) (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = minimumMaxFlowSpanningTreeDec (convertGraph (encodeE n es)) := by
  rw [convertGraph, Function.comp_apply, parsed, output_eq es h, network_correct es h]

/-- **SAT reduces to MINIMUM MAX-FLOW SPANNING TREE.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Johnson (1985), NP-completeness column 14,
problem [1] (not read; unverified); Camerini, Galbiati and Maffioli (1980),
pp. 346–352 (not read; unverified). -/
public theorem satDec_polyManyOneRed_minimumMaxFlowSpanningTree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumMaxFlowSpanningTreeDec := by
  refine ⟨convertGraph ∘ reduceCol,
    isPolyTime_reduceCol.comp ((polyScan _ _ _).comp polyOutput), fun x => ?_⟩
  obtain ⟨n, es, he, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, he, convert_correct es hb]

end MetaMathlibExt.Complexity.NPComplete.MinimumMaxFlowSpanningTree
