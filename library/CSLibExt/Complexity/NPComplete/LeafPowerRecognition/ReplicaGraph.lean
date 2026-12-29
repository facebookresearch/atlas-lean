/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.LeafPowerRecognition.Quartets
public import CSLibExt.Complexity.NPComplete.LeafPowerRecognitionDefs

/-!
# Replica graph

Each species has three anchors. Each quartet gives one test per choice of an anchor for each
entry. Its four occurrences are new vertices, even when the same test appears more than once.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.LeafPowerRecognition.Reduction

/-- Anchor index for copy `r` of species `i`. -/
def replica (i r : ℕ) := 3 * i + r

/-- Expand each quartet into all choices of its four replicas. -/
def tests (qs : List Quartet) : List Quartet :=
  qs.flatMap fun q => (List.range 3).flatMap fun a => (List.range 3).flatMap fun b =>
    (List.range 3).flatMap fun c => (List.range 3).map fun d =>
      (replica q.1 a, replica q.2.1 b, replica q.2.2.1 c, replica q.2.2.2 d)

/-- A test index and a slot in that test. -/
abbrev Occ := ℕ × ℕ

/-- All occurrences in test order. -/
def occurrences (ts : List Quartet) : List Occ := (List.range ts.length).product (List.range 4)

/-- The vertex number of an occurrence, following the `A` anchor vertices. -/
def number (A : ℕ) (x : Occ) := A + 4 * x.1 + x.2

/-- Read the test at index `x.1`, defaulting to four zeros outside the list. Slots 0, 1
and 2 select the first three entries, respectively, and every other slot selects the fourth. -/
def tag (ts : List Quartet) (x : Occ) :=
  let q := ts.getD x.1 (0, 0, 0, 0)
  if x.2 = 0 then q.1 else if x.2 = 1 then q.2.1 else if x.2 = 2 then q.2.2.1 else q.2.2.2

/-- Slots zero and two are the short arms. -/
def short (x : Occ) : Bool := decide (x.2 = 0) || decide (x.2 = 2)

/-- The link test succeeds if the tags agree, both slots are short, `y` is short and in a
later test, or `x` is short and `y` is the next slot of the same test. -/
def link (ts : List Quartet) (x y : Occ) : Bool :=
  decide (tag ts x = tag ts y) || (short x && short y) ||
  (decide (x.1 < y.1) && short y) ||
  (decide (x.1 = y.1) && short x && decide (y.2 = x.2 + 1))

/-- For each occurrence `x`, list `(tag ts x, number A x)` and then its links to
higher-numbered occurrences. If every test satisfies `Valid A`, the first pair joins `x`
to its anchor. -/
def replicaGraph (A : ℕ) (ts : List Quartet) : LeafPowerRecognitionInstance :=
  (A + 4 * ts.length, (occurrences ts).flatMap fun x =>
    (tag ts x, number A x) :: (occurrences ts).flatMap fun y =>
      if decide (number A x < number A y) && link ts x y then [(number A x, number A y)] else [])

/-- In a valid quartet system on `a` species, all expanded tests have indices below `3 * a`
and no anchor is shared across the two pairs of a test. -/
theorem tests_valid {a : ℕ} {qs : List Quartet} (hv : ∀ q ∈ qs, Valid a q) :
    ∀ t ∈ tests qs, Valid (3 * a) t := by
  intro t ht
  simp only [tests, List.mem_flatMap, List.mem_map, List.mem_range] at ht
  obtain ⟨q, hq, r, hr, u, hu, v, hv', w, hw, rfl⟩ := ht
  have hh := hv q hq
  simp only [Valid, replica] at hh ⊢
  omega

variable {A : ℕ} {ts : List Quartet} {x y : Occ}

/-- By `List.pair_mem_product` and `List.mem_range`, the occurrences are exactly the four slots
of each test. -/
theorem mem_occ : x ∈ occurrences ts ↔ x.1 < ts.length ∧ x.2 < 4 := by
  cases x
  simp [occurrences]

/-- For a fixed anchor count `A`, two enumerated occurrences with the same number are equal. -/
private theorem number_inj (hx : x ∈ occurrences ts) (hy : y ∈ occurrences ts)
    (he : number A x = number A y) : x = y := by
  have := (mem_occ.mp hx).2
  have := (mem_occ.mp hy).2
  unfold number at he
  exact Prod.ext (by omega) (by omega)

/-- In a valid test system every occurrence points to an anchor. -/
theorem tag_lt (hv : ∀ t ∈ ts, Valid A t) (hx : x ∈ occurrences ts) : tag ts x < A := by
  have hi := (mem_occ.mp hx).1
  obtain ⟨ha, hb, hc, hd, -⟩ := hv _ (List.getElem_mem hi)
  unfold tag
  rw [List.getD_eq_getElem _ _ hi]
  dsimp only
  split_ifs <;> assumption

private theorem row_mem {i j : ℕ} :
    (i, j) ∈ ((tag ts x, number A x) :: (occurrences ts).flatMap fun y =>
      if decide (number A x < number A y) && link ts x y then [(number A x, number A y)] else []) ↔
    (i = tag ts x ∧ j = number A x) ∨
    (∃ y ∈ occurrences ts, i = number A x ∧ j = number A y ∧ i < j ∧ link ts x y = true) := by
  simp only [List.mem_cons, Prod.mk.injEq, List.mem_flatMap]
  apply or_congr_right
  refine exists_congr fun y => and_congr_right fun _ => ?_
  split <;> simp_all [Bool.and_eq_true]

/-- A listed pair consists of the tag and number of an enumerated occurrence, or the
strictly increasing numbers of two enumerated occurrences that pass the link test. -/
private theorem mem_edges {i j : ℕ} :
    (i, j) ∈ (replicaGraph A ts).2 ↔
      (∃ x ∈ occurrences ts, i = tag ts x ∧ j = number A x) ∨
      (∃ x ∈ occurrences ts, ∃ y ∈ occurrences ts,
        i = number A x ∧ j = number A y ∧ i < j ∧ link ts x y = true) := by
  simp only [replicaGraph, List.mem_flatMap, List.mem_cons, Prod.mk.injEq]
  constructor
  · rintro ⟨x, hx, h | ⟨y, hy, he⟩⟩
    · exact Or.inl ⟨x, hx, h⟩
    · split at he
      · rename_i h
        obtain ⟨h₁, h₂⟩ := Prod.mk.inj (List.mem_singleton.mp he)
        subst i j
        exact Or.inr ⟨x, hx, y, hy, rfl, rfl, by simpa using h⟩
      · simp at he
  · rintro (⟨x, hx, h⟩ | ⟨x, hx, y, hy, rfl, rfl, hlt, hl⟩)
    · exact ⟨x, hx, .inl h⟩
    · exact ⟨x, hx, .inr ⟨y, hy, by simp [hlt, hl]⟩⟩

private theorem edge_bounds (hv : ∀ t ∈ ts, Valid A t) {i j : ℕ}
    (h : (i, j) ∈ (replicaGraph A ts).2) : i < j ∧ j < A + 4 * ts.length := by
  rcases mem_edges.mp h with ⟨x, hx, rfl, rfl⟩ | ⟨x, -, y, hy, -, rfl, hlt, -⟩
  · have := tag_lt hv hx
    have := mem_occ.mp hx
    unfold number
    omega
  · have := mem_occ.mp hy
    exact ⟨hlt, by unfold number; omega⟩

/-- Valid test entries are sufficient for the graph to be well formed. -/
theorem graph_wellFormed (hv : ∀ t ∈ ts, Valid A t) : WellFormed (replicaGraph A ts) := by
  have hn : (occurrences ts).Nodup := List.nodup_range.product List.nodup_range
  constructor
  · apply List.nodup_flatMap.mpr
    constructor
    · intro x hx
      apply List.nodup_cons.mpr
      constructor
      · intro h
        obtain ⟨y, _, he⟩ := List.mem_flatMap.mp h
        have ht := tag_lt hv hx
        split at he <;> simp [number] at he
        omega
      · apply List.nodup_flatMap.mpr
        constructor
        · intro y _; split <;> simp
        · refine hn.pairwise_of_forall_ne fun y hy z hz hne => List.disjoint_left.mpr ?_
          intro e he he'
          dsimp only at he he'
          split at he <;> simp only [List.mem_singleton, List.not_mem_nil] at he
          split at he' <;> simp only [List.mem_singleton, List.not_mem_nil] at he'
          exact hne (number_inj hy hz (Prod.mk.inj (he.symm.trans he')).2)
    · refine hn.pairwise_of_forall_ne fun x hx y hy hne => List.disjoint_left.mpr ?_
      rintro ⟨i, j⟩ hi hj
      have htx := tag_lt hv hx
      have hty := tag_lt hv hy
      rcases row_mem.mp hi with ⟨rfl, rfl⟩ | ⟨u, -, rfl, rfl, -, -⟩ <;>
        rcases row_mem.mp hj with ⟨he, he'⟩ | ⟨v, -, he, -, -, -⟩
      · exact hne (number_inj hx hy he')
      · unfold number at he; omega
      · unfold number at he; omega
      · exact hne (number_inj hx hy he)
  · rintro ⟨i, j⟩ he
    obtain ⟨hij, hj⟩ := edge_bounds hv he
    exact ⟨hij.trans hj, hj, hij.ne, fun h => hij.asymm (edge_bounds hv h).1⟩

/-- Anchor vertex of index `i`. -/
def anchor (ts : List Quartet) (i : Fin A) : Fin (replicaGraph A ts).1 :=
  ⟨i.val, i.isLt.trans_le (Nat.le_add_right _ _)⟩

/-- Occurrence vertex at a valid test and slot. -/
def vertex (A : ℕ) (x : Occ) (hx : x ∈ occurrences ts) : Fin (replicaGraph A ts).1 :=
  ⟨number A x, by
    have := mem_occ.mp hx
    change number A x < A + 4 * ts.length
    unfold number
    omega⟩

/-- A vertex in the replica graph is an anchor or one of the four slots of a test. -/
theorem vertex_cases (v : Fin (replicaGraph A ts).1) :
    (∃ i, v = anchor ts i) ∨ (∃ x, ∃ hx : x ∈ occurrences ts, v = vertex A x hx) := by
  by_cases h : v.val < A
  · exact Or.inl ⟨⟨_, h⟩, rfl⟩
  have hv : v.val < A + 4 * ts.length := v.isLt
  refine Or.inr ⟨((v.val - A) / 4, (v.val - A) % 4), mem_occ.mpr (by dsimp; omega), ?_⟩
  apply Fin.ext
  dsimp [vertex, number]
  omega

private theorem adj_lt (hv : ∀ t ∈ ts, Valid A t) {i j : Fin (replicaGraph A ts).1}
    (h : i.val < j.val) :
    (Graph (replicaGraph A ts)).Adj i j ↔ (i.val, j.val) ∈ (replicaGraph A ts).2 := by
  rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  exact ⟨fun ⟨_, he⟩ => he.resolve_right fun hh => h.asymm (edge_bounds hv hh).1,
    fun he => ⟨Fin.ne_of_val_ne h.ne, .inl he⟩⟩

/-- Anchors form an independent set. -/
theorem not_adj_anchor (i j : Fin A) :
    ¬ (Graph (replicaGraph A ts)).Adj (anchor ts i) (anchor ts j) := by
  have no (u v : Fin A) : (u.val, v.val) ∉ (replicaGraph A ts).2 := by
    intro he
    rcases mem_edges.mp he with ⟨x, -, -, h⟩ | ⟨x, -, y, -, -, h, -⟩ <;>
      unfold number at h <;> omega
  rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  exact fun ⟨_, h⟩ => h.elim (no i j) (no j i)

/-- An occurrence sees precisely its own anchor in a valid system. -/
theorem adj_anchor (hv : ∀ t ∈ ts, Valid A t) (i : Fin A) (hx : x ∈ occurrences ts) :
    (Graph (replicaGraph A ts)).Adj (anchor ts i) (vertex A x hx) ↔ i.val = tag ts x := by
  rw [adj_lt hv (by dsimp [anchor, vertex, number]; omega), mem_edges]
  dsimp only [anchor, vertex]
  constructor
  · rintro (⟨y, hy, he, he'⟩ | ⟨y, -, z, -, he, -⟩)
    · rwa [number_inj hx hy he']
    · unfold number at he; omega
  · exact fun h => Or.inl ⟨x, hx, h, rfl⟩

/-- For two occurrences in a valid test system with strictly increasing vertex numbers,
adjacency is exactly the link test. -/
theorem adj_vertex (hv : ∀ t ∈ ts, Valid A t) (hx : x ∈ occurrences ts)
    (hy : y ∈ occurrences ts) (h : number A x < number A y) :
    (Graph (replicaGraph A ts)).Adj (vertex A x hx) (vertex A y hy) ↔ link ts x y = true := by
  rw [adj_lt hv h, mem_edges]
  dsimp only [vertex]
  constructor
  · rintro (⟨z, hz, he, -⟩ | ⟨u, hu, v, hv', he, he', -, hl⟩)
    · have := tag_lt hv hz
      unfold number at he; omega
    · rwa [number_inj hx hu he, number_inj hy hv' he']
  · exact fun hl => Or.inr ⟨x, hx, y, hy, rfl, rfl, h, hl⟩

end MetaMathlibExt.Complexity.NPComplete.LeafPowerRecognition.Reduction
