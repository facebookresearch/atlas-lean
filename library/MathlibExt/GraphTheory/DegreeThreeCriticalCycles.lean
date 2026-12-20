/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Cycles in degree `3`-critical graphs

We refute the conjecture by constructing arbitrarily large graphs with no cycle of length
`25`. Join two adjacent hubs to every leaf of a tree with degrees one and three. The tree
consists of a spine with perfect binary trees attached. The heights are periodic: looking
down the spine from position `i`, the lengths of descending paths to a hub, plus `i`, have
residues `0, 2, 6` modulo `12`. Without the edge between the hubs, the graph is bipartite.
A cycle of length `25` would therefore leave a path of length `24` between the hubs on
removing their edge. At its turning point, a path going into an attached tree would need
a complementary length forbidden by the residue condition on the rest of the spine.
-/

namespace MathlibExt.GraphTheory.DegreeThreeCriticalCyclesErdosProblem815Wanted

@[expose] public section

/-!
Source: T. F. Bloom, Erdős Problems, Problem #815, https://www.erdosproblems.com/815
(not read; unverified). Problem statement adapted from the UnsolvedMath dataset
(ulamai/UnsolvedMath v1.8.0, record UM-30007047, `EP-815`), CC BY 4.0.

The problem is attributed to Erdős and Hajnal (not read; unverified). The resolution
credited below concerns the conjecture of Erdős, Faudree, Gyárfás and Schelp and uses
length `23` (not read; unverified); here we derive a different witness, length `25`.

Such graphs are called degree `3`-critical. A proper induced subgraph is induced on a nonempty
vertex set `S ≠ V`; minimum degree at most `2` means some vertex of `S` has at most two neighbors in
`S`. A copy of `C_k` is a cycle of length `k` (`Walk.IsCycle`).
-/

open Classical in
/-- `G` is degree `3`-critical: it has `2n - 2` edges and every nonempty proper vertex subset
induces a subgraph with a vertex of degree at most `2`. -/
def IsDegreeThreeCritical {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  G.edgeSet.ncard = 2 * n - 2 ∧ ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
    ∃ v ∈ S, (S.filter (G.Adj v)).card ≤ 2

/-- Erdős Problem 815: for every `k ≥ 3` and all large `n`, every degree `3`-critical graph on `n`
vertices contains a cycle of length `k`. -/
def degreeThreeCriticalContainsCycles : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n), IsDegreeThreeCritical G →
    ∃ (v : Fin n) (c : G.Walk v v), c.IsCycle ∧ c.length = k

end

open SimpleGraph Finset Sum

-- Height below the off-spine child, indexed cyclically by the spine position.
private def heightAt (i : ℕ) : ℕ :=
  [0, 3, 8, 9, 6, 7, 6, 9, 8, 3, 0, 5][i % 12]'(Nat.mod_lt _ (by decide))

private def blue (i : ℕ) : Prop := i % 12 = 0 ∨ i % 12 = 2 ∨ i % 12 = 6

private lemma residues (i : ℕ) : heightAt i ≤ 9 ∧ blue (i + (heightAt i + 2)) ∧
    ¬ blue (i + (22 - heightAt i)) := by
  have h : ∀ j : Fin 12, heightAt j ≤ 9 ∧ blue (j.val + (heightAt j + 2)) ∧
      ¬ blue (j.val + (22 - heightAt j)) := by
    unfold blue
    decide
  simpa [heightAt, blue, Nat.mod_add_mod] using h ⟨i % 12, Nat.mod_lt _ (by decide)⟩

-- A word records the choices along the path from a distinguished leaf (`start`),
-- newest choice first. Once it reaches a hub it no longer names a tree vertex.
private inductive Stage where
  | start
  | spine (i : ℕ)
  | branch (height : ℕ)
  | hub
  deriving DecidableEq

open Stage

private def step (n : ℕ) : Stage → Bool → Stage
  | start, false => spine 0
  | start, true => hub
  | spine i, b => if b = false ∧ i < n then spine (i + 1) else branch (heightAt i)
  | branch 0, _ => hub
  | branch (h + 1), _ => branch h
  | hub, _ => hub

private def stage (n : ℕ) : List Bool → Stage
  | [] => start
  | b :: l => step n (stage n l) b

private def budget (n : ℕ) : Stage → ℕ
  | start => n + 12
  | spine i => n - i + 11
  | branch h => h + 1
  | hub => 0

variable {n : ℕ}

private lemma tail_valid {b : Bool} {l : List Bool} (h : stage n (b :: l) ≠ hub) :
    stage n l ≠ hub := by
  intro he
  simp [stage, he, step] at h

private lemma bounded {l : List Bool} (h : stage n l ≠ hub) :
    l.length + budget n (stage n l) ≤ n + 12 ∧
      ∀ j, stage n l = branch j → j ≤ 9 := by
  induction l with
  | nil => simp [stage, budget]
  | cons b l ih =>
    obtain ⟨hle, hj⟩ := ih (tail_valid h)
    rw [stage] at h ⊢
    cases e : stage n l with
    | start =>
      rw [e] at hle h
      cases b <;> simp [step, budget] at hle h ⊢
      simp [hle]; omega
    | spine i =>
      have := (residues i).1
      rw [e] at hle
      simp only [step, List.length_cons]
      split <;> simp [budget] at hle ⊢ <;> omega
    | branch j =>
      have := hj j e
      cases j <;> simp [e, step, budget] at *
      omega
    | hub => simp [e, step] at h

private abbrev Node (n : ℕ) := {l : List Bool // stage n l ≠ hub}
private abbrev Vertex (n : ℕ) := Bool ⊕ Node n

private noncomputable instance instFintypeNode (n : ℕ) : Fintype (Node n) :=
  (show {l : List Bool | stage n l ≠ hub}.Finite from
    (List.finite_length_le Bool (n + 12)).subset fun _ h ↦
      (Nat.le_add_right _ _).trans (bounded h).1).fintype

private def root (n : ℕ) : Node n := ⟨[], by simp [stage]⟩

private lemma many (n : ℕ) : n ≤ Fintype.card (Vertex n) := by
  have h (i : ℕ) (hi : i ≤ n) : stage n (List.replicate (i + 1) false) = spine i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [List.replicate_succ, stage, ih (by omega), step, ite_eq_left ⟨rfl, hi⟩]
  let f : Fin n → Node n := fun i ↦
    ⟨List.replicate (i.val + 1) false, by rw [h _ i.isLt.le]; simp⟩
  have hf : Function.Injective f := by
    intro i j he
    simpa [f, Fin.ext_iff] using congrArg (fun w : Node n ↦ w.val.length) he
  have := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin, Fintype.card_sum] at *
  omega

private def tag : Vertex n → Stage
  | inl _ => hub
  | inr x => stage n x.val

private def child (x : Node n) (b : Bool) : Vertex n :=
  if h : stage n (b :: x.val) = hub then inl b else inr ⟨b :: x.val, h⟩

private lemma tag_child (x : Node n) (b : Bool) :
    tag (child x b) = step n (stage n x.val) b := by
  unfold child
  split <;> simp_all [tag, stage]

private lemma child_ne (x : Node n) : child x false ≠ child x true := by
  unfold child
  split <;> split <;> simp [Subtype.ext_iff]

-- The two ports of a terminal branch go to the two hubs. The initial leaf also has
-- a third port: its first port leads to the spine, not to a hub.
private def Down : Vertex n → Vertex n → Prop
  | inl _, _ => False
  | inr x, y => y = child x false ∨ y = child x true ∨ (x = root n ∧ y = inl false)

private lemma down_node {x y : Node n} : Down (inr x) (inr y) ↔ ∃ b, y.val = b :: x.val := by
  have h (b : Bool) : inr y = child x b ↔ y.val = b :: x.val := by
    unfold child
    split
    · rename_i e
      have hy := y.property
      simp only [Sum.inr_ne_inl, false_iff]
      exact fun he ↦ hy (he ▸ e)
    · simp [Subtype.ext_iff]
  simp [Down, h, Bool.exists_bool]

private def Arc (x y : Vertex n) : Prop := Down x y ∨ (x = inl false ∧ y = inl true)

private lemma opposite {x y : Vertex n} (h : Arc x y) : ¬ Arc y x := by
  intro h'
  rcases h with h | ⟨rfl, rfl⟩
  · rcases h' with h' | ⟨rfl, rfl⟩
    · rcases x with _ | x
      · exact h.elim
      rcases y with _ | y
      · exact h'.elim
      obtain ⟨b, hb⟩ := down_node.mp h
      obtain ⟨c, hc⟩ := down_node.mp h'
      have h₁ := congrArg List.length hb
      have h₂ := congrArg List.length hc
      simp only [List.length_cons] at h₁ h₂
      omega
    · exact h.elim
  · simp [Arc, Down] at h'

private def graph (n : ℕ) : SimpleGraph (Vertex n) where
  Adj x y := Arc x y ∨ Arc y x
  symm := ⟨fun _ _ ↦ Or.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with h | h <;> exact opposite h h⟩

private lemma parent_unique {x y z : Vertex n} (hx : Down x z) (hy : Down y z)
    (h : tag z ≠ hub) : x = y := by
  cases z with
  | inl => exact (h rfl).elim
  | inr z =>
    cases x with
    | inl => exact hx.elim
    | inr x =>
      cases y with
      | inl => exact hy.elim
      | inr y =>
        obtain ⟨b, hb⟩ := down_node.mp hx
        obtain ⟨c, hc⟩ := down_node.mp hy
        exact congrArg inr (Subtype.ext (List.cons.inj (hb.symm.trans hc)).2)

open Classical in
private lemma out_count (x : Node n) :
    #{y | Arc (inr x) y} = 2 + if x = root n then 1 else 0 := by
  by_cases hx : x = root n
  · subst x
    rw [ite_eq_left rfl]
    apply card_eq_three.mpr
    refine ⟨child (root n) false, child (root n) true, inl false, child_ne _, ?_, ?_, ?_⟩
    · simp [child, root, stage, step]
    · simp [child, root, stage, step]
    · ext; simp [Arc, Down]
  · rw [ite_eq_right hx, Nat.add_zero]
    exact card_eq_two.mpr ⟨_, _, child_ne x, by ext; simp [Arc, Down, hx]⟩

open Classical in
private lemma in_count (x : Node n) :
    #{y | Arc y (inr x)} + (if x = root n then 1 else 0) = 1 := by
  rcases x with ⟨_ | ⟨b, l⟩, hx⟩
  · have h : (univ.filter fun y ↦ Arc y (inr (root n))) = (∅ : Finset (Vertex n)) := by
      ext (_ | y)
      · simp [Arc, Down]
      · simp [Arc, down_node, root]
    change #{y | Arc y (inr (root n))} + (if root n = root n then 1 else 0) = 1
    rw [h]; simp
  · let z : Node n := ⟨l, tail_valid hx⟩
    have h : (univ.filter fun y ↦ Arc y (inr (⟨b :: l, hx⟩ : Node n))) =
        ({inr z} : Finset (Vertex n)) := by
      ext (_ | y)
      · simp [Arc, Down]
      · simp [Arc, down_node, z, Subtype.ext_iff, eq_comm]
    rw [h]; simp [root, Subtype.ext_iff]

open Classical in
private lemma neighbor_count (x : Vertex n) :
    #{y | (graph n).Adj x y} = #{y | Arc x y} + #{y | Arc y x} := by
  have h : (univ.filter ((graph n).Adj x)) =
      univ.filter (Arc x) ∪ univ.filter (fun y ↦ Arc y x) := by
    ext; simp only [mem_union, mem_filter, mem_univ, true_and]; rfl
  rw [h, card_union_of_disjoint]
  exact disjoint_left.mpr fun _ hy hz ↦ opposite (mem_filter.mp hy).2 (mem_filter.mp hz).2

-- Count each edge once by its orientation: two arcs per tree vertex, one extra
-- from the root, and the arc joining the two hubs.
open Classical in
private lemma edge_count (n : ℕ) : #(graph n).edgeFinset = 2 * Fintype.card (Vertex n) - 2 := by
  have ho : (∑ x : Vertex n, #{y | Arc x y}) = 2 * Fintype.card (Node n) + 2 := by
    rw [Fintype.sum_sum_type]
    have hh : (∑ b : Bool, #{y | Arc (inl b : Vertex n) y}) = 1 := by
      have h₀ : #{y | Arc (inl false : Vertex n) y} = 1 :=
        card_eq_one.mpr ⟨inl true, by ext; simp [Arc, Down]⟩
      have h₁ : #{y | Arc (inl true : Vertex n) y} = 0 := by simp [Arc, Down]
      simp [h₀, h₁]
    rw [hh]
    simp_rw [out_count, sum_add_distrib]
    simp; omega
  have hi : (∑ x : Vertex n, #{y | Arc y x}) = 2 * Fintype.card (Node n) + 2 := by
    rw [← ho]
    simp_rw [card_filter]
    rw [sum_comm]
  have hs := (graph n).sum_degrees_eq_twice_card_edges
  simp_rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, neighbor_count,
    sum_add_distrib, ho, hi] at hs
  rw [Fintype.card_sum, Fintype.card_bool]
  omega

-- In an induced subgraph of minimum degree three, each tree vertex forces all
-- its neighbors. Its inclusion is therefore equivalent to the root's inclusion.
open Classical in
private lemma all_vertices (s : Finset (Vertex n)) (hs : s.Nonempty)
    (hd : ∀ x ∈ s, 2 < #(s.filter ((graph n).Adj x))) : s = univ := by
  have force (x : Node n) (hx : inr x ∈ s) (y : Vertex n) (he : (graph n).Adj (inr x) y) :
      y ∈ s := by
    have h : s.filter ((graph n).Adj (inr x)) = univ.filter ((graph n).Adj (inr x)) := by
      apply eq_of_subset_of_card_le (filter_subset_filter _ (subset_univ _))
      rw [neighbor_count, out_count]
      have := hd _ hx
      have := in_count x
      omega
    exact (mem_filter.mp (h.symm ▸ (mem_filter.mpr ⟨mem_univ y, he⟩) :
      y ∈ s.filter ((graph n).Adj (inr x)))).1
  have connected (x : Node n) : inr x ∈ s ↔ inr (root n) ∈ s := by
    rcases x with ⟨l, hl⟩
    induction l with
    | nil => exact Iff.rfl
    | cons b l ih =>
      let p : Node n := ⟨l, tail_valid hl⟩
      have he : (graph n).Adj (inr p) (inr ⟨b :: l, hl⟩) :=
        Or.inl (Or.inl (down_node.mpr ⟨b, rfl⟩))
      rw [← ih p.property]
      exact ⟨fun h ↦ force _ h _ he.symm, fun h ↦ force _ h _ he⟩
  have hr : inr (root n) ∈ s := by
    by_contra hn
    have sub : s ⊆ {inl false, inl true} := by
      rintro ((_ | _) | x) h
      · simp
      · simp
      · exact (hn ((connected x).mp h)).elim
    obtain ⟨x, hx⟩ := hs
    have h := (hd x hx).trans_le ((card_filter_le _ _).trans (card_le_card sub))
    simp at h
  apply eq_univ_of_forall
  rintro ((_ | _) | x)
  · exact force _ hr _ (Or.inl (Or.inl (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  · apply force _ hr
    simp [graph, Arc, Down, child, root, stage, step]
  · exact (connected x).mpr hr

-- A profile bounds the possible lengths of descending paths to either hub.
private def Profile : Stage → ℕ → Prop
  | start, _ => True
  | spine i, m => blue (i + m)
  | branch h, m => m = h + 1
  | hub, m => m = 0

private def color : Stage → ℕ
  | start => 1
  | spine i => i % 2
  | branch h => (h + 1) % 2
  | hub => 0

private lemma slot {x y : Vertex n} (h : Down x y) :
    ∃ b, tag y = step n (tag x) b ∧ (b = false → ∃ z : Node n, x = inr z ∧ y = child z b) := by
  cases x with
  | inl => exact h.elim
  | inr x =>
    rcases h with rfl | rfl | ⟨rfl, rfl⟩
    · exact ⟨false, tag_child _ _, fun _ ↦ ⟨_, rfl, rfl⟩⟩
    · exact ⟨true, tag_child _ _, by simp⟩
    · exact ⟨true, rfl, by simp⟩

private lemma forward {x y : Vertex n} (h : Down x y) :
    color (tag x) ≠ color (tag y) ∧ ∀ m, Profile (tag y) m → Profile (tag x) (m + 1) := by
  obtain ⟨b, hb, _⟩ := slot h
  have hx : tag x ≠ hub := by cases x with
    | inl => exact h.elim
    | inr x => exact x.property
  rw [hb]
  cases e : tag x with
  | start => cases b <;> simp [step, Profile, color]
  | hub => exact (hx e).elim
  | branch k => cases k <;> simp [step, Profile, color]; omega
  | spine i =>
    rw [step]
    split
    · simp only [color, Profile]
      exact ⟨by omega, fun m hm ↦ by rwa [show i + (m + 1) = i + 1 + m by omega]⟩
    · have hb := (residues i).2.1
      simp only [color, Profile]
      refine ⟨?_, fun m hm ↦ hm.symm ▸ hb⟩
      unfold blue at hb
      omega

-- Turning between two different children cannot give a path of length 24.
private lemma turn {x y z : Vertex n} (hy : Down x y) (hz : Down x z) (hne : y ≠ z)
    {a b : ℕ} (ha : Profile (tag y) a) (hb : Profile (tag z) b) : a + b ≠ 22 := by
  obtain ⟨u, hu, hu'⟩ := slot hy
  obtain ⟨v, hv, hv'⟩ := slot hz
  have diff : ¬(u = false ∧ v = false) := by
    rintro ⟨rfl, rfl⟩
    obtain ⟨p, rfl, rfl⟩ := hu' rfl
    obtain ⟨q, hq, rfl⟩ := hv' rfl
    exact hne (congrArg (fun w ↦ child w false) (Sum.inr.inj hq))
  rw [hu] at ha
  rw [hv] at hb
  cases e : tag x with
  | start =>
    cases u <;> cases v <;> simp [e, step, Profile, blue] at diff ha hb <;> omega
  | hub => simp [e, step, Profile] at ha hb; omega
  | branch k =>
    have hk : k ≤ 9 := by
      cases x with
      | inl => cases e
      | inr x => exact (bounded x.property).2 _ e
    cases k <;> simp [e, step, Profile] at ha hb <;> omega
  | spine i =>
    obtain ⟨hi, _, hred⟩ := residues i
    rw [e, step] at ha hb
    split at ha <;> split at hb
    · exact (diff ⟨by tauto, by tauto⟩).elim
    · simp only [Profile] at ha hb
      intro he
      apply hred
      rwa [show i + (22 - heightAt i) = i + 1 + a by omega]
    · simp only [Profile] at ha hb
      intro he
      apply hred
      rwa [show i + (22 - heightAt i) = i + 1 + b by omega]
    · simp only [Profile] at ha hb
      omega

-- Prepending an edge from a parent fixes the path in the descending direction.
-- Prepending one from a child either turns here or moves the turning point up.
private lemma path_profile {x w : Vertex n} (p : (graph n).Walk x w) (hw : w = inl true)
    (hp : p.IsPath) (avoid : inl false ∉ p.support) :
    ∀ y ∉ p.support, (Down y x → Profile (tag x) p.length) ∧
      (Down x y → ∀ m, Profile (tag y) m → m + 1 + p.length ≠ 24) := by
  induction p with
  | nil => subst hw; simp [tag, Profile, Down]
  | @cons x z w e p ih =>
    obtain ⟨hp', hx⟩ := (Walk.cons_isPath_iff ..).mp hp
    simp only [Walk.support_cons, List.mem_cons, not_or] at avoid
    obtain ⟨hdown, hup⟩ := ih hw hp' avoid.2 x hx
    intro y hy
    have hyz : y ≠ z := by
      rintro rfl
      exact hy (by simp)
    rw [Walk.length_cons]
    have he : Down x z ∨ Down z x := by
      rcases e with (h | ⟨rfl, _⟩) | (h | ⟨rfl, _⟩)
      · exact Or.inl h
      · exact (avoid.1 rfl).elim
      · exact Or.inr h
      · exact (avoid.2 p.start_mem_support).elim
    rcases he with h | h
    · have ht := hdown h
      refine ⟨fun _ ↦ (forward h).2 _ ht, fun hy m hm ↦ ?_⟩
      have := turn hy h hyz hm ht
      omega
    · have ht : tag x ≠ hub := by cases x with
        | inl b =>
          cases b
          · exact (avoid.1 rfl).elim
          · exact (hx (hw ▸ p.end_mem_support)).elim
        | inr x => exact x.property
      refine ⟨fun hy ↦ (hyz (parent_unique hy h ht)).elim, fun hy m hm ↦ ?_⟩
      have := hup h _ ((forward hy).2 m hm)
      omega

private lemma hub_path (p : (graph n).Walk (inl false) (inl true)) (hp : p.IsPath) :
    p.length ≠ 24 := by
  cases p with
  | @cons _ z _ e p =>
    obtain ⟨hp', hx⟩ := (Walk.cons_isPath_iff ..).mp hp
    rw [Walk.length_cons]
    rcases e with (h | ⟨_, rfl⟩) | (h | ⟨_, h⟩)
    · exact h.elim
    · have := Walk.length_eq_zero_iff.mpr (Walk.isPath_iff_nil.mp hp')
      omega
    · have := (path_profile p rfl hp' hx _ hx).2 h 0 rfl
      omega
    · cases h

-- The hub edge is the only same-color edge.
private lemma parity {x y : Vertex n} (p : (graph n).Walk x y)
    (h : s(inl true, inl false) ∉ p.edges) :
    (color (tag x) + p.length) % 2 = color (tag y) % 2 := by
  induction p with
  | nil => simp
  | @cons x z y e p ih =>
    simp only [Walk.edges_cons, List.mem_cons, not_or] at h
    have hcol : color (tag x) ≠ color (tag z) := by
      rcases e with (he | ⟨rfl, rfl⟩) | (he | ⟨rfl, rfl⟩)
      · exact (forward he).1
      · exact (h.1 (Sym2.eq_swap ..)).elim
      · exact (forward he).1.symm
      · exact (h.1 rfl).elim
    have small (t : Stage) : color t ≤ 1 := by cases t <;> simp [color] <;> omega
    have := small (tag x)
    have := small (tag z)
    rw [← ih h.2, Walk.length_cons]
    omega

private lemma no_cycle {x : Vertex n} (c : (graph n).Walk x x) (hc : c.IsCycle) :
    c.length ≠ 25 := by
  intro hl
  have he : s(inl true, inl false) ∈ c.edges := by
    by_contra h
    have := parity c h
    omega
  have h := c.fst_mem_support_of_mem_edges he
  let q := c.rotate (inl true) h
  have hq : q.IsCycle := hc.rotate h
  have hlen : q.length = 25 := by simpa [q] using hl
  have hmem : s(inl true, inl false) ∈ q.edges := (c.rotate_edges _ h).mem_iff.mpr he
  have bad (p : (graph n).Walk (inl true) (inl true)) (hp : p.IsCycle)
      (hlen : p.length = 25) (hs : inl false = p.snd) : False := by
    have ban {z : Vertex n} (r : (graph n).Walk z (inl true)) (hz : inl false = z)
        (hr : r.IsPath) : r.length ≠ 24 := by subst z; exact hub_path _ hr
    exact ban p.tail hs hp.isPath_tail (by simp [hlen])
  rcases hq.isPath_tail.eq_snd_or_eq_penultimate_of_end_mem_edges hmem with h' | h'
  · exact bad q hq hlen h'
  · exact bad q.reverse hq.reverse (by simpa using hlen) (by simpa using h')

private lemma critical (e : Fin (Fintype.card (Vertex n)) ≃ Vertex n) :
    IsDegreeThreeCritical ((graph n).comap e) := by
  classical
  constructor
  · rw [← Set.fintypeCard_eq_ncard, ← edgeFinset_card, (Iso.comap e (graph n)).card_edgeFinset_eq]
    exact edge_count n
  · intro s hs hne
    by_contra! h
    have he : s.map e.toEmbedding = univ := by
      apply all_vertices _ hs.map
      intro x hx
      obtain ⟨v, hv, rfl⟩ := mem_map.mp hx
      rw [filter_map, card_map]
      exact h v hv
    apply hne
    apply eq_univ_of_forall
    intro x
    have hx : e x ∈ s.map e.toEmbedding := he ▸ mem_univ _
    simpa using hx

/-- Erdős Problem 815 is false: for some fixed natural number `k ≥ 3` and arbitrarily large `n`,
there is a degree `3`-critical graph on `Fin n` with no cycle of length `k`.

Source: T. F. Bloom, Erdős Problems, Problem #815, https://www.erdosproblems.com/815
(not read; unverified). Resolution: L. Narins, A. Pokrovskiy and T. Szabó, Graphs without
proper subgraphs of minimum degree 3 and short cycles, Combinatorica (2017), 495–519,
arXiv:1408.5289, Theorem 1.2, https://arxiv.org/abs/1408.5289 (not read; unverified).
-/
public theorem degreeThreeCriticalContainsCycles_refuted :
    ¬ degreeThreeCriticalContainsCycles := by
  intro h
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp (h 25 (by decide))
  let e := (Fintype.equivFin (Vertex n)).symm
  obtain ⟨x, c, hc, hl⟩ := hn _ (many n) _ (critical e)
  exact no_cycle (c.map (Iso.comap e (graph n)).toHom) (hc.map e.injective)
    (by rwa [Walk.length_map])

end MathlibExt.GraphTheory.DegreeThreeCriticalCyclesErdosProblem815Wanted
