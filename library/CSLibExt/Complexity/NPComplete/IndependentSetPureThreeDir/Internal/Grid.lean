/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BOneCPGRecognition.Construction
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Flatten
import Mathlib.Data.List.Count
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# The clause grid behind the PURE-3-DIR reduction

A node is a triple `(I, K, t)`: a row `I`, a column `K` and a slot `t`. Row `i + 1` belongs to
clause `i`, column `k + 1` to literal `k`; row `0` holds the caps of the variables, column `0`
and column `w + 1` the two ends of each clause row.

In the cell of clause `i` and literal `k`, slots `0`, `1` and `2` (or `3` when the literal
occurs in the clause) form a triangle on the clause row, and slots `4` and `5` form a pair on the
literal column. Two nodes are adjacent when their slots and their relative position appear in a
fixed table. The nodes are partitioned into the listed cliques, and some independent set meets
every listed clique exactly when the clause matrix has a satisfying choice of literals.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetPureThreeDir.Internal

open BOneCPGRecognition.Reduction (litTrue)

/-- Whether literal `k` occurs in clause `i` of the flattened clause matrix `b` of width `w`. -/
def hitAt (w : ℕ) (b : List Bool) (i k : ℕ) : Bool := b.getD (i * w + k) false

/-- A node of the grid: row, column and slot. -/
abbrev Node := ℕ × ℕ × ℕ

/-- The slot of the second rung of a cell: `3` when the literal occurs in the clause. -/
def rungSlot (w : ℕ) (b : List Bool) (i k : ℕ) : ℕ := if hitAt w b i k then 3 else 2

/-- The two cliques of the cell of clause `i` and literal `k`. -/
def cellCliques (w : ℕ) (b : List Bool) (i k : ℕ) : List (List Node) :=
  [[(i + 1, k + 1, 0), (i + 1, k + 1, 1), (i + 1, k + 1, rungSlot w b i k)],
    [(i + 1, k + 1, 4), (i + 1, k + 1, 5)]]

/-- The cliques of the row of clause `i`: its two ends, then its cells. -/
def rowCliques (w : ℕ) (b : List Bool) (i : ℕ) : List (List Node) :=
  [(i + 1, 0, 0)] :: [(i + 1, w + 1, 6)] :: (List.range w).flatMap (cellCliques w b i)

/-- The caps: one pair for each variable. -/
def capCliques (n : ℕ) : List (List Node) :=
  (List.range n).map fun j => [(0, 2 * j + 1, 7), (0, 2 * j + 2, 4)]

/-- The cliques in the chosen partition of the grid of `m` clauses over `n` variables. -/
def cliques (m n : ℕ) (b : List Bool) : List (List Node) :=
  capCliques n ++ (List.range m).flatMap (rowCliques (2 * n) b)

/-- All nodes of the grid, listed part by part. -/
def nodes (m n : ℕ) (b : List Bool) : List Node := (cliques m n b).flatten

/-- The adjacency table: slot of the first node, slot of the second, and the row and column of
the second relative to the first, each shifted by one. -/
def entries : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0, 1, 1, 1), (0, 2, 1, 1), (0, 3, 1, 1), (1, 2, 1, 1), (1, 3, 1, 1), (4, 5, 1, 1),
    (2, 4, 1, 1), (3, 4, 1, 1), (1, 5, 1, 1), (1, 0, 1, 0), (2, 0, 1, 0), (6, 0, 1, 0),
    (5, 4, 0, 1), (5, 7, 0, 1), (7, 4, 1, 2)]

/-- Two nodes whose rows and columns differ by at most one. -/
def near (a c : Node) : Bool :=
  decide (a.1 ≤ c.1 + 1) && decide (c.1 ≤ a.1 + 1) && decide (a.2.1 ≤ c.2.1 + 1) &&
    decide (c.2.1 ≤ a.2.1 + 1)

/-- The directed table relation between two nodes. -/
def link (a c : Node) : Bool :=
  near a c && entries.contains (a.2.2, c.2.2, c.1 + 1 - a.1, c.2.1 + 1 - a.2.1)

/-- Adjacency of two nodes. -/
def adj (a c : Node) : Bool := link a c || link c a

theorem adj_comm (a c : Node) : adj a c = adj c a := Bool.or_comm _ _

private theorem entries_diag (t : ℕ) : entries.contains (t, t, 1, 1) = false := by
  simp only [entries, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_false_iff,
    beq_eq_false_iff_ne, ne_eq, Prod.mk.injEq]
  omega

theorem adj_self (a : Node) : adj a a = false := by
  have h : link a a = false := by
    unfold link
    rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, entries_diag, Bool.and_false]
  simp [adj, h]

theorem litTrue_eq (x : ℕ → Bool) (k : ℕ) :
    litTrue x k = decide (x (k / 2) = decide (k % 2 = 0)) := by
  unfold litTrue
  split <;> rename_i h <;> cases x (k / 2) <;> simp [h]

/-- The clause matrix has a satisfying choice of literals. -/
def Accepts (m w : ℕ) (b : List Bool) : Prop :=
  ∃ x : ℕ → Bool, ∀ i < m, ∃ k < w, hitAt w b i k = true ∧ litTrue x k = true

/-- A selection of nodes with no two adjacent ones. -/
def Indep (m n : ℕ) (b : List Bool) (σ : Node → Bool) : Prop :=
  ∀ a ∈ nodes m n b, ∀ c ∈ nodes m n b, σ a = true → σ c = true → adj a c = false

/-- A selection meeting every clique in the chosen partition. -/
def Tight (m n : ℕ) (b : List Bool) (σ : Node → Bool) : Prop :=
  ∀ C ∈ cliques m n b, ∃ a ∈ C, σ a = true

/-! ### Membership -/

private theorem mem_cliques {m n : ℕ} {b : List Bool} {C : List Node} :
    C ∈ cliques m n b ↔ (∃ j < n, C = [(0, 2 * j + 1, 7), (0, 2 * j + 2, 4)]) ∨
      ∃ i < m, C = [(i + 1, 0, 0)] ∨ C = [(i + 1, 2 * n + 1, 6)] ∨
        ∃ k < 2 * n, C = [(i + 1, k + 1, 0), (i + 1, k + 1, 1),
          (i + 1, k + 1, rungSlot (2 * n) b i k)] ∨ C = [(i + 1, k + 1, 4), (i + 1, k + 1, 5)] := by
  simp only [cliques, capCliques, rowCliques, cellCliques, List.mem_append, List.mem_map,
    List.mem_range, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (⟨j, hj, rfl⟩ | ⟨i, hi, h⟩)
    · exact .inl ⟨j, hj, rfl⟩
    · refine .inr ⟨i, hi, ?_⟩
      rcases h with h | h | ⟨k, hk, h⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨k, hk, h⟩)
  · rintro (⟨j, hj, rfl⟩ | ⟨i, hi, h⟩)
    · exact .inl ⟨j, hj, rfl⟩
    · refine .inr ⟨i, hi, ?_⟩
      rcases h with h | h | ⟨k, hk, h⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨k, hk, h⟩)

theorem mem_nodes {m n : ℕ} {b : List Bool} {a : Node} :
    a ∈ nodes m n b ↔ ∃ C ∈ cliques m n b, a ∈ C := by
  simp [nodes, List.mem_flatten]

/-! ### Cliques -/

private theorem rungSlot_cases (w : ℕ) (b : List Bool) (i k : ℕ) :
    rungSlot w b i k = 2 ∨ rungSlot w b i k = 3 := by
  unfold rungSlot; split <;> simp

private theorem clique_adj {m n : ℕ} {b : List Bool} {C : List Node} (hC : C ∈ cliques m n b) :
    C.Nodup ∧ ∀ a ∈ C, ∀ c ∈ C, a ≠ c → adj a c = true := by
  rcases mem_cliques.mp hC with ⟨j, _, rfl⟩ | ⟨i, _, rfl | rfl | ⟨k, _, rfl | rfl⟩⟩
  · refine ⟨by simp, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl | rfl) c (rfl | rfl) h <;> first | exact absurd rfl h |
      simp [adj, link, near, entries]
  · exact ⟨by simp, by simp⟩
  · exact ⟨by simp, by simp⟩
  · rcases rungSlot_cases (2 * n) b i k with h | h <;> rw [h]
    all_goals
      refine ⟨by simp, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro a (rfl | rfl | rfl) c (rfl | rfl | rfl) h <;> first | exact absurd rfl h |
        simp [adj, link, near, entries]
  · refine ⟨by simp, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl | rfl) c (rfl | rfl) h <;> first | exact absurd rfl h |
      simp [adj, link, near, entries]

private theorem countP_le_one {C : List Node} (σ : Node → Bool) (hd : C.Nodup)
    (hc' : ∀ a ∈ C, ∀ c ∈ C, a ≠ c → adj a c = true)
    (hi : ∀ a ∈ C, ∀ c ∈ C, σ a = true → σ c = true → adj a c = false) :
    C.countP σ ≤ 1 := by
  rw [List.countP_eq_length_filter]
  by_contra! h
  have hnd := hd.filter σ
  rcases hl : C.filter σ with _ | ⟨a, _ | ⟨c, l⟩⟩
  · simp [hl] at h
  · simp [hl] at h
  · rw [hl] at hnd
    have hne : a ≠ c := fun e => (List.nodup_cons.mp hnd).1 (e ▸ List.mem_cons_self ..)
    have ha : a ∈ C.filter σ := by rw [hl]; simp
    have hc : c ∈ C.filter σ := by rw [hl]; simp
    rw [List.mem_filter] at ha hc
    have h1 := hc' a ha.1 c hc.1 hne
    rw [hi a ha.1 c hc.1 ha.2 hc.2] at h1
    exact Bool.false_ne_true h1

private theorem countP_nodes (m n : ℕ) (b : List Bool) (σ : Node → Bool) :
    (nodes m n b).countP σ = ((cliques m n b).map fun C => C.countP σ).sum := by
  rw [nodes, List.countP_flatten]

private theorem sum_le_length {L : List (List Node)} {f : List Node → ℕ}
    (h : ∀ C ∈ L, f C ≤ 1) : (L.map f).sum ≤ L.length := by
  induction L with
  | nil => simp
  | cons C L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := h C List.mem_cons_self
    have := ih fun D hD => h D (List.mem_cons_of_mem _ hD)
    omega

private theorem length_le_sum {L : List (List Node)} {f : List Node → ℕ}
    (h : ∀ C ∈ L, 1 ≤ f C) : L.length ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons C L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := h C List.mem_cons_self
    have := ih fun D hD => h D (List.mem_cons_of_mem _ hD)
    omega

/-- An independent selection with at least as many nodes as there are cliques in the chosen
partition meets every one of them. -/
theorem tight_of_count {m n : ℕ} {b : List Bool} {σ : Node → Bool} (hσ : Indep m n b σ)
    (hk : (cliques m n b).length ≤ (nodes m n b).countP σ) : Tight m n b σ := by
  rw [countP_nodes] at hk
  have hle : ∀ C ∈ cliques m n b, C.countP σ ≤ 1 := by
    intro C hC
    obtain ⟨hd, ha⟩ := clique_adj hC
    refine countP_le_one σ hd ha fun a ha' c hc' => hσ a ?_ c ?_
    · exact mem_nodes.mpr ⟨C, hC, ha'⟩
    · exact mem_nodes.mpr ⟨C, hC, hc'⟩
  suffices h : ∀ L : List (List Node), (∀ C ∈ L, C.countP σ ≤ 1) →
      L.length ≤ (L.map fun C => C.countP σ).sum → ∀ C ∈ L, 0 < C.countP σ by
    intro C hC
    exact List.countP_pos_iff.mp (h _ hle hk C hC)
  intro L
  induction L with
  | nil => simp
  | cons C L ih =>
    intro h1 h2
    simp only [List.length_cons, List.map_cons, List.sum_cons] at h2
    have hC := h1 C List.mem_cons_self
    have hL : (L.map fun C => C.countP σ).sum ≤ L.length :=
      sum_le_length fun D hD => h1 D (List.mem_cons_of_mem _ hD)
    intro D hD
    rcases List.mem_cons.mp hD with rfl | hD
    · omega
    · exact ih (fun E hE => h1 E (List.mem_cons_of_mem _ hE)) (by omega) D hD

/-- A selection meeting every clique in the chosen partition has at least as many nodes as the
partition has cliques. -/
theorem count_of_tight {m n : ℕ} {b : List Bool} {σ : Node → Bool} (hσ : Tight m n b σ) :
    (cliques m n b).length ≤ (nodes m n b).countP σ := by
  rw [countP_nodes]
  exact length_le_sum fun C hC => List.countP_pos_iff.mpr (hσ C hC)

/-! ### Soundness -/

private theorem node_of {m n : ℕ} {b : List Bool} {C : List Node} (hC : C ∈ cliques m n b)
    {a : Node} (ha : a ∈ C) : a ∈ nodes m n b := mem_nodes.mpr ⟨C, hC, ha⟩

private theorem cap_mem {m n : ℕ} {b : List Bool} {j : ℕ} (hj : j < n) :
    [(0, 2 * j + 1, 7), (0, 2 * j + 2, 4)] ∈ cliques m n b := mem_cliques.mpr (.inl ⟨j, hj, rfl⟩)

private theorem west_mem {m n : ℕ} {b : List Bool} {i : ℕ} (hi : i < m) :
    [(i + 1, 0, 0)] ∈ cliques m n b := mem_cliques.mpr (.inr ⟨i, hi, .inl rfl⟩)

private theorem east_mem {m n : ℕ} {b : List Bool} {i : ℕ} (hi : i < m) :
    [(i + 1, 2 * n + 1, 6)] ∈ cliques m n b := mem_cliques.mpr (.inr ⟨i, hi, .inr (.inl rfl)⟩)

private theorem tri_mem {m n : ℕ} {b : List Bool} {i k : ℕ} (hi : i < m) (hk : k < 2 * n) :
    [(i + 1, k + 1, 0), (i + 1, k + 1, 1), (i + 1, k + 1, rungSlot (2 * n) b i k)] ∈
      cliques m n b := mem_cliques.mpr (.inr ⟨i, hi, .inr (.inr ⟨k, hk, .inl rfl⟩)⟩)

private theorem pair_mem {m n : ℕ} {b : List Bool} {i k : ℕ} (hi : i < m) (hk : k < 2 * n) :
    [(i + 1, k + 1, 4), (i + 1, k + 1, 5)] ∈ cliques m n b :=
  mem_cliques.mpr (.inr ⟨i, hi, .inr (.inr ⟨k, hk, .inr rfl⟩)⟩)

section Sound

variable {m n : ℕ} {b : List Bool} {σ : Node → Bool} (hi : Indep m n b σ) (ht : Tight m n b σ)
include hi ht

omit ht in
private theorem off {a c : Node} (ha : a ∈ nodes m n b) (hc : c ∈ nodes m n b)
    (hadj : adj a c = true) (hs : σ a = true) : σ c = false := by
  by_contra h
  have h' := hi a ha c hc hs (by simpa using h)
  rw [hadj] at h'
  exact Bool.noConfusion h'

omit hi in
private theorem single {a : Node} (h : [a] ∈ cliques m n b) : σ a = true := by
  obtain ⟨c, hc, hs⟩ := ht _ h
  rwa [List.mem_singleton.mp hc] at hs

omit hi in
private theorem pair_on {i k : ℕ} (him : i < m) (hk : k < 2 * n) (h : σ (i + 1, k + 1, 4) = false) :
    σ (i + 1, k + 1, 5) = true := by
  obtain ⟨a, ha, hsa⟩ := ht _ (pair_mem (b := b) him hk)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · rw [h] at hsa; exact absurd hsa (by decide)
  · exact hsa

private theorem row_hit {i : ℕ} (him : i < m) :
    ∃ k < 2 * n, hitAt (2 * n) b i k = true ∧ σ (i + 1, k + 1, 3) = true := by
  have hg := single ht (west_mem (n := n) (b := b) him)
  have he := single ht (east_mem (n := n) (b := b) him)
  have xmem : ∀ K ≤ 2 * n, (i + 1, K, 0) ∈ nodes m n b := by
    intro K hK
    rcases K with _ | k
    · exact node_of (west_mem him) (by simp)
    · exact node_of (tri_mem (b := b) (k := k) him (by omega)) (by simp)
  have claim : ∀ K ≤ 2 * n, σ (i + 1, K, 0) = false →
      ∃ k < K, hitAt (2 * n) b i k = true ∧ σ (i + 1, k + 1, 3) = true := by
    intro K
    induction K with
    | zero => intro _ h; rw [hg] at h; exact absurd h (by decide)
    | succ K ih =>
      intro hK hx
      have hT := tri_mem (b := b) him (show K < 2 * n by omega)
      obtain ⟨a, ha, hsa⟩ := ht _ hT
      have hmem := node_of hT ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · rw [hx] at hsa; exact absurd hsa (by decide)
      · obtain ⟨k, hk, h⟩ := ih (by omega)
          (off hi hmem (xmem K (by omega)) (by simp [adj, link, near, entries]; omega) hsa)
        exact ⟨k, by omega, h⟩
      · by_cases hh : hitAt (2 * n) b i K = true
        · refine ⟨K, by omega, hh, ?_⟩
          simpa [rungSlot, hh] using hsa
        · have h2 : rungSlot (2 * n) b i K = 2 := by simp [rungSlot, hh]
          rw [h2] at hsa hmem
          obtain ⟨k, hk, h⟩ := ih (by omega)
            (off hi hmem (xmem K (by omega)) (by simp [adj, link, near, entries]; omega) hsa)
          exact ⟨k, by omega, h⟩
  exact claim (2 * n) le_rfl (off hi (node_of (east_mem him) (by simp)) (xmem _ le_rfl)
    (by simp [adj, link, near, entries]; omega) he)

private theorem col_up {k : ℕ} (hk : k < 2 * n) :
    ∀ i < m, σ (i + 1, k + 1, 5) = true → σ (1, k + 1, 5) = true := by
  intro i
  induction i with
  | zero => intro _ h; exact h
  | succ i ih =>
    intro him h
    refine ih (by omega) (pair_on ht (by omega) hk ?_)
    exact off hi (node_of (pair_mem him hk) (by simp))
      (node_of (pair_mem (show i < m by omega) hk) (by simp)) (by simp [adj, link, near, entries]) h

private theorem top_lit {k : ℕ} (hm : 0 < m) (hk : k < 2 * n) (h : σ (1, k + 1, 5) = true) :
    litTrue (fun j => σ (1, 2 * j + 1, 5)) k = true := by
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · simp only [litTrue_eq, decide_eq_true_eq]
    rw [show 2 * j / 2 = j by omega, show 2 * j % 2 = 0 by omega]
    simpa using h
  · have hj : j < n := by omega
    have hcap := cap_mem (m := m) (b := b) hj
    have hn2 : (1, 2 * j + 2, 5) ∈ nodes m n b :=
      node_of (pair_mem (b := b) (i := 0) (k := 2 * j + 1) hm hk) (by simp)
    have hn1 : (1, 2 * j + 1, 5) ∈ nodes m n b :=
      node_of (pair_mem (b := b) (i := 0) (k := 2 * j) hm (by omega)) (by simp)
    have h1 : σ (0, 2 * j + 2, 4) = false :=
      off hi hn2 (node_of hcap (by simp)) (by simp [adj, link, near, entries]) h
    obtain ⟨a, ha, hsa⟩ := ht _ hcap
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · have h2 : σ (1, 2 * j + 1, 5) = false :=
        off hi (node_of hcap (by simp)) hn1 (by simp [adj, link, near, entries]) hsa
      simp only [litTrue_eq, decide_eq_true_eq]
      rw [show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega]
      simpa using h2
    · rw [h1] at hsa; exact absurd hsa (by decide)

/-- The clause matrix accepts when an independent selection meets every clique in the chosen
partition. -/
theorem accepts_of_tight' : Accepts m (2 * n) b := by
  refine ⟨fun j => σ (1, 2 * j + 1, 5), fun i him => ?_⟩
  obtain ⟨k, hk, hh, hw⟩ := row_hit hi ht him
  refine ⟨k, hk, hh, top_lit hi ht (by omega) hk (col_up hi ht hk i him (pair_on ht him hk ?_))⟩
  have hr : rungSlot (2 * n) b i k = 3 := by simp [rungSlot, hh]
  have hT := tri_mem (b := b) him hk
  rw [hr] at hT
  exact off hi (node_of hT (by simp)) (node_of (pair_mem him hk) (by simp))
    (by simp [adj, link, near, entries]) hw

end Sound

theorem accepts_of_tight {m n : ℕ} {b : List Bool} {σ : Node → Bool} (hi : Indep m n b σ)
    (ht : Tight m n b σ) : Accepts m (2 * n) b := accepts_of_tight' hi ht

/-! ### Completeness -/

/-- The selection built from an assignment `x` and a choice `κ` of a true literal in each
clause. -/
private def pick (x : ℕ → Bool) (κ : ℕ → ℕ) (a : Node) : Bool :=
  if a.1 = 0 then decide (a.2.2 = 7 ∨ a.2.2 = 4) && !litTrue x (a.2.1 - 1)
  else if a.2.1 = 0 then decide (a.2.2 = 0)
  else if a.2.2 = 0 then decide (a.2.1 - 1 < κ (a.1 - 1))
  else if a.2.2 = 1 then decide (κ (a.1 - 1) < a.2.1 - 1) && !litTrue x (a.2.1 - 1)
  else if a.2.2 = 2 then decide (κ (a.1 - 1) < a.2.1 - 1) && litTrue x (a.2.1 - 1)
  else if a.2.2 = 3 then decide (κ (a.1 - 1) ≤ a.2.1 - 1) && litTrue x (a.2.1 - 1)
  else if a.2.2 = 4 then !litTrue x (a.2.1 - 1)
  else if a.2.2 = 5 then litTrue x (a.2.1 - 1)
  else decide (a.2.2 = 6)

private theorem node_cases {m n : ℕ} {b : List Bool} {a : Node} (ha : a ∈ nodes m n b) :
    (a.1 = 0 ∧ ∃ j < n, (a.2.1 = 2 * j + 1 ∧ a.2.2 = 7) ∨ (a.2.1 = 2 * j + 2 ∧ a.2.2 = 4)) ∨
      ∃ i < m, a.1 = i + 1 ∧ ((a.2.1 = 0 ∧ a.2.2 = 0) ∨ (a.2.1 = 2 * n + 1 ∧ a.2.2 = 6) ∨
        ∃ k < 2 * n, a.2.1 = k + 1 ∧ (a.2.2 = 0 ∨ a.2.2 = 1 ∨ a.2.2 = 2 ∨ a.2.2 = 3 ∨
          a.2.2 = 4 ∨ a.2.2 = 5)) := by
  obtain ⟨C, hC, haC⟩ := mem_nodes.mp ha
  rcases mem_cliques.mp hC with ⟨j, hj, rfl⟩ | ⟨i, hi, rfl | rfl | ⟨k, hk, rfl | rfl⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at haC
    rcases haC with rfl | rfl
    · exact .inl ⟨rfl, j, hj, .inl ⟨rfl, rfl⟩⟩
    · exact .inl ⟨rfl, j, hj, .inr ⟨rfl, rfl⟩⟩
  · rw [List.mem_singleton.mp haC]; exact .inr ⟨i, hi, rfl, .inl ⟨rfl, rfl⟩⟩
  · rw [List.mem_singleton.mp haC]; exact .inr ⟨i, hi, rfl, .inr (.inl ⟨rfl, rfl⟩)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at haC
    rcases rungSlot_cases (2 * n) b i k with h | h <;> rw [h] at haC <;>
      rcases haC with rfl | rfl | rfl <;> exact .inr ⟨i, hi, rfl, .inr (.inr ⟨k, hk, rfl, by simp⟩)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at haC
    rcases haC with rfl | rfl <;> exact .inr ⟨i, hi, rfl, .inr (.inr ⟨k, hk, rfl, by simp⟩)⟩

private theorem no_link {m n : ℕ} {b : List Bool} {x : ℕ → Bool} {κ : ℕ → ℕ}
    (hκ : ∀ i < m, κ i < 2 * n) {a c : Node} (ha : a ∈ nodes m n b) (hc : c ∈ nodes m n b)
    (hl : link a c = true) (hsa : pick x κ a = true) (hsc : pick x κ c = true) : False := by
  obtain ⟨I, K, t⟩ := a
  obtain ⟨I', K', t'⟩ := c
  simp only [link, near, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hl
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, he⟩ := hl
  simp only [entries, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he
  rcases he with ⟨rfl, rfl, e1, e2⟩ | ⟨rfl, rfl, e1, e2⟩ | ⟨rfl, rfl, e1, e2⟩ | ⟨rfl, rfl, e1, e2⟩ |
    ⟨rfl, rfl, e1, e2⟩ | ⟨rfl, rfl, e1, e2⟩ | ⟨rfl, rfl, e1, e2⟩ | ⟨rfl, rfl, e1, e2⟩ |
    ⟨rfl, rfl, e1, e2⟩ | ⟨rfl, rfl, e1, e2⟩ | ⟨rfl, rfl, e1, e2⟩ | ⟨rfl, rfl, e1, e2⟩ |
    ⟨rfl, rfl, e1, e2⟩ | ⟨rfl, rfl, e1, e2⟩ | ⟨rfl, rfl, e1, e2⟩
  · obtain rfl : I' = I := by omega
    obtain rfl : K' = K := by omega
    simp only [pick] at hsa hsc
    split_ifs at hsa hsc <;> simp_all
    omega
  · obtain rfl : I' = I := by omega
    obtain rfl : K' = K := by omega
    simp only [pick] at hsa hsc
    split_ifs at hsa hsc <;> simp_all
    omega
  · obtain rfl : I' = I := by omega
    obtain rfl : K' = K := by omega
    simp only [pick] at hsa hsc
    split_ifs at hsa hsc <;> simp_all
    omega
  · obtain rfl : I' = I := by omega
    obtain rfl : K' = K := by omega
    simp only [pick] at hsa hsc
    split_ifs at hsa hsc <;> simp_all
  · obtain rfl : I' = I := by omega
    obtain rfl : K' = K := by omega
    simp only [pick] at hsa hsc
    split_ifs at hsa hsc <;> simp_all
  · obtain rfl : I' = I := by omega
    obtain rfl : K' = K := by omega
    simp only [pick] at hsa hsc
    split_ifs at hsa hsc <;> simp_all
  · obtain rfl : I' = I := by omega
    obtain rfl : K' = K := by omega
    simp only [pick] at hsa hsc
    split_ifs at hsa hsc <;> simp_all
  · obtain rfl : I' = I := by omega
    obtain rfl : K' = K := by omega
    simp only [pick] at hsa hsc
    split_ifs at hsa hsc <;> simp_all
  · obtain rfl : I' = I := by omega
    obtain rfl : K' = K := by omega
    simp only [pick] at hsa hsc
    split_ifs at hsa hsc <;> simp_all
  · obtain rfl : I' = I := by omega
    have hK : K = K' + 1 := by omega
    subst hK
    simp only [pick] at hsa hsc
    split_ifs at hsa hsc <;> simp_all
    omega
  · obtain rfl : I' = I := by omega
    have hK : K = K' + 1 := by omega
    subst hK
    simp only [pick] at hsa hsc
    split_ifs at hsa hsc <;> simp_all
    omega
  · have hK : K = K' + 1 := by omega
    subst hK
    obtain rfl : I' = I := by omega
    rcases node_cases ha with ⟨_, j, _, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨i, hi, hI, h⟩
    · simp at h
    · simp at h
    · dsimp only at hI h
      rcases h with ⟨_, h⟩ | ⟨hK, _⟩ | ⟨k, _, _, h⟩
      · simp at h
      · have hk := hκ i hi
        subst hI
        have hK' : K' = 2 * n := by omega
        subst hK'
        have hn : 2 * n ≠ 0 := by omega
        simp only [pick, Nat.add_one_ne_zero, ↓reduceIte, hn, decide_eq_true_eq,
          Nat.add_sub_cancel] at hsc
        omega
      · omega
  · have hI : I = I' + 1 := by omega
    subst hI
    obtain rfl : K' = K := by omega
    by_cases hK0 : K' = 0
    · subst hK0; simp [pick] at hsa
    · have ha' : litTrue x (K' - 1) = true := by simpa [pick, hK0] using hsa
      by_cases hI0 : I' = 0
      · subst hI0; simp [pick, ha'] at hsc
      · simp [pick, hK0, hI0, ha'] at hsc
  · have hI : I = I' + 1 := by omega
    subst hI
    obtain rfl : K' = K := by omega
    by_cases hK0 : K' = 0
    · subst hK0; simp [pick] at hsa
    · have ha' : litTrue x (K' - 1) = true := by simpa [pick, hK0] using hsa
      by_cases hI0 : I' = 0
      · subst hI0; simp [pick, ha'] at hsc
      · simp [pick, hK0, hI0] at hsc
  · obtain rfl : I' = I := by omega
    have hK : K' = K + 1 := by omega
    subst hK
    rcases node_cases ha with ⟨hI, j, _, ⟨hK, _⟩ | ⟨_, h⟩⟩ | ⟨i, _, _, h⟩
    · dsimp only at hI hK
      subst hI hK
      have e1 : 2 * j + 1 - 1 = 2 * j := by omega
      have e2 : 2 * j + 1 + 1 - 1 = 2 * j + 1 := by omega
      have e3 : 2 * j / 2 = j := by omega
      have e4 : (2 * j + 1) / 2 = j := by omega
      have e5 : 2 * j % 2 = 0 := by omega
      have e6 : (2 * j + 1) % 2 = 1 := by omega
      simp only [pick, litTrue_eq, e1, e2, e3, e4, e5, e6] at hsa hsc
      cases x j <;> simp_all
    · simp at h
    · dsimp only at h
      rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨k, _, _, h⟩ <;> omega

private theorem picks_tight {m n : ℕ} {b : List Bool} {x : ℕ → Bool} {κ : ℕ → ℕ}
    (hκ : ∀ i < m, κ i < 2 * n ∧ hitAt (2 * n) b i (κ i) = true ∧ litTrue x (κ i) = true) :
    Tight m n b (pick x κ) := by
  intro C hC
  rcases mem_cliques.mp hC with ⟨j, hj, rfl⟩ | ⟨i, hi, rfl | rfl | ⟨k, hk, rfl | rfl⟩⟩
  · have e1 : 2 * j + 1 - 1 = 2 * j := by omega
    have e2 : 2 * j + 2 - 1 = 2 * j + 1 := by omega
    have e3 : 2 * j / 2 = j := by omega
    have e4 : (2 * j + 1) / 2 = j := by omega
    have e5 : 2 * j % 2 = 0 := by omega
    have e6 : (2 * j + 1) % 2 = 1 := by omega
    cases hx : x j
    · exact ⟨_, List.mem_cons_self, by simp [pick, litTrue_eq, e1, e3, e5, hx]⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
        by simp [pick, litTrue_eq, e2, e4, e6, hx]⟩
  · exact ⟨_, List.mem_cons_self, by simp [pick]⟩
  · exact ⟨_, List.mem_cons_self, by simp [pick]⟩
  · obtain ⟨hκk, hhit, hlit⟩ := hκ i hi
    rcases lt_trichotomy k (κ i) with h | rfl | h
    · exact ⟨_, List.mem_cons_self, by simp [pick, h]⟩
    · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
      simp [pick, rungSlot, hhit, hlit]
    · cases hl : litTrue x k
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp [pick, h, hl]⟩
      · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
        rcases rungSlot_cases (2 * n) b i k with hr | hr <;> rw [hr] <;>
          simp [pick, h, hl, h.le]
  · cases hl : litTrue x k
    · exact ⟨_, List.mem_cons_self, by simp [pick, hl]⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp [pick, hl]⟩

theorem tight_of_accepts {m n : ℕ} {b : List Bool} (h : Accepts m (2 * n) b) :
    ∃ σ, Indep m n b σ ∧ Tight m n b σ := by
  obtain ⟨x, hx⟩ := h
  choose! κ hκ using hx
  have hκ' : ∀ i < m, κ i < 2 * n ∧ hitAt (2 * n) b i (κ i) = true ∧ litTrue x (κ i) = true :=
    fun i hi => ⟨(hκ i hi).1, (hκ i hi).2⟩
  refine ⟨pick x κ, fun a ha c hc hsa hsc => ?_, picks_tight hκ'⟩
  simp only [adj, Bool.or_eq_false_iff]
  constructor
  · by_contra hl
    exact no_link (fun i hi => (hκ' i hi).1) ha hc (by simpa using hl) hsa hsc
  · by_contra hl
    exact no_link (fun i hi => (hκ' i hi).1) hc ha (by simpa using hl) hsc hsa

/-! ### Facts used by the drawing -/

/-- Pairs of slots that never share a row and a column. -/
def clash (t u : ℕ) : Bool := [(1, 6), (6, 1), (2, 3), (3, 2), (4, 7), (7, 4)].contains (t, u)

private theorem node_cases' {m n : ℕ} {b : List Bool} {a : Node} (ha : a ∈ nodes m n b) :
    (a.1 = 0 ∧ ∃ j < n, (a.2.1 = 2 * j + 1 ∧ a.2.2 = 7) ∨ (a.2.1 = 2 * j + 2 ∧ a.2.2 = 4)) ∨
      ∃ i < m, a.1 = i + 1 ∧ ((a.2.1 = 0 ∧ a.2.2 = 0) ∨ (a.2.1 = 2 * n + 1 ∧ a.2.2 = 6) ∨
        ∃ k < 2 * n, a.2.1 = k + 1 ∧ (a.2.2 = 0 ∨ a.2.2 = 1 ∨ a.2.2 = rungSlot (2 * n) b i k ∨
          a.2.2 = 4 ∨ a.2.2 = 5)) := by
  obtain ⟨C, hC, haC⟩ := mem_nodes.mp ha
  rcases mem_cliques.mp hC with ⟨j, hj, rfl⟩ | ⟨i, hi, rfl | rfl | ⟨k, hk, rfl | rfl⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at haC
    rcases haC with rfl | rfl
    · exact .inl ⟨rfl, j, hj, .inl ⟨rfl, rfl⟩⟩
    · exact .inl ⟨rfl, j, hj, .inr ⟨rfl, rfl⟩⟩
  · rw [List.mem_singleton.mp haC]; exact .inr ⟨i, hi, rfl, .inl ⟨rfl, rfl⟩⟩
  · rw [List.mem_singleton.mp haC]; exact .inr ⟨i, hi, rfl, .inr (.inl ⟨rfl, rfl⟩)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at haC
    rcases haC with rfl | rfl | rfl <;> exact .inr ⟨i, hi, rfl, .inr (.inr ⟨k, hk, rfl, by simp⟩)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at haC
    rcases haC with rfl | rfl <;> exact .inr ⟨i, hi, rfl, .inr (.inr ⟨k, hk, rfl, by simp⟩)⟩

theorem slot_lt {m n : ℕ} {b : List Bool} {a : Node} (ha : a ∈ nodes m n b) : a.2.2 < 8 := by
  rcases node_cases' ha with ⟨_, j, _, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨i, _, _, h⟩
  · omega
  · omega
  · rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨k, _, _, h⟩
    · omega
    · omega
    · rcases rungSlot_cases (2 * n) b i k with hr | hr <;> rw [hr] at h <;> omega

theorem no_clash {m n : ℕ} {b : List Bool} {a c : Node} (ha : a ∈ nodes m n b)
    (hc : c ∈ nodes m n b) (h1 : a.1 = c.1) (h2 : a.2.1 = c.2.1) : clash a.2.2 c.2.2 = false := by
  have key : ∀ t u : ℕ, clash t u = true → (t = 1 ∧ u = 6) ∨ (t = 6 ∧ u = 1) ∨ (t = 2 ∧ u = 3) ∨
      (t = 3 ∧ u = 2) ∨ (t = 4 ∧ u = 7) ∨ (t = 7 ∧ u = 4) := by
    intro t u h
    simpa [clash] using h
  by_contra hcl
  have hk := key _ _ (by simpa using hcl)
  rcases node_cases' ha with ⟨ha1, j, _, ⟨ha2, ha3⟩ | ⟨ha2, ha3⟩⟩ | ⟨i, _, ha1, ha⟩ <;>
    rcases node_cases' hc with ⟨hc1, j', _, ⟨hc2, hc3⟩ | ⟨hc2, hc3⟩⟩ | ⟨i', _, hc1, hc⟩
  all_goals try omega
  rcases ha with ⟨ha2, ha3⟩ | ⟨ha2, ha3⟩ | ⟨k, _, ha2, ha3⟩ <;>
    rcases hc with ⟨hc2, hc3⟩ | ⟨hc2, hc3⟩ | ⟨k', _, hc2, hc3⟩
  all_goals try omega
  have hii : i = i' := by omega
  have hkk : k = k' := by omega
  subst hii hkk
  rcases rungSlot_cases (2 * n) b i k with hr | hr <;> rw [hr] at ha3 hc3 <;> omega

/-! ### Facts used by the instance -/

private theorem cliques_pairwise (m n : ℕ) (b : List Bool) :
    (cliques m n b).Pairwise List.Disjoint := by
  have hcell : ∀ i k, ∀ C ∈ cellCliques (2 * n) b i k, ∀ a ∈ C,
      a.1 = i + 1 ∧ a.2.1 = k + 1 := by
    intro i k C hC a ha
    simp only [cellCliques, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at ha <;>
      rcases ha with rfl | rfl | rfl <;> simp
  have hrow : ∀ i, ∀ C ∈ rowCliques (2 * n) b i, ∀ a ∈ C, a.1 = i + 1 := by
    intro i C hC a ha
    simp only [rowCliques, List.mem_cons, List.mem_flatMap, List.mem_range] at hC
    rcases hC with rfl | rfl | ⟨k, _, hC⟩
    · simp at ha; simp [ha]
    · simp at ha; simp [ha]
    · exact (hcell i k C hC a ha).1
  simp only [cliques, List.pairwise_append, List.pairwise_flatMap]
  refine ⟨?_, ⟨fun i _ => ?_, ?_⟩, ?_⟩
  · simp only [capCliques, List.pairwise_map]
    refine List.pairwise_lt_range.imp_of_mem fun {j j'} _ _ hlt => ?_
    intro a ha hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with h | h <;> simp only [Prod.mk.injEq] at h <;> omega
  · simp only [rowCliques, List.pairwise_cons, List.mem_cons, List.mem_flatMap, List.mem_range]
    refine ⟨?_, ⟨?_, ?_⟩⟩
    · rintro C (rfl | ⟨k, _, hC⟩) a ha hb
      · simp only [List.mem_singleton] at ha hb
        rw [ha] at hb
        simp only [Prod.mk.injEq] at hb
        omega
      · simp only [List.mem_singleton] at ha
        obtain ⟨_, h2⟩ := hcell i k C hC a hb
        rw [ha] at h2
        simp at h2
    · rintro C ⟨k, hk, hC⟩ a ha hb
      simp only [List.mem_singleton] at ha
      obtain ⟨_, h2⟩ := hcell i k C hC a hb
      rw [ha] at h2
      simp only at h2
      omega
    · simp only [List.pairwise_flatMap]
      refine ⟨fun k _ => ?_, ?_⟩
      · simp only [cellCliques, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq]
        refine ⟨?_, by simp⟩
        intro a ha hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
        rcases rungSlot_cases (2 * n) b i k with hr | hr <;> rw [hr] at ha <;>
          rcases ha with rfl | rfl | rfl <;> rcases hb with h | h <;> simp at h
      · refine List.pairwise_lt_range.imp_of_mem fun {k k'} _ _ hlt => ?_
        intro C hC D hD a haC haD
        have h1 := hcell i k C hC a haC
        have h2 := hcell i k' D hD a haD
        omega
  · refine List.pairwise_lt_range.imp_of_mem fun {i i'} _ _ hlt => ?_
    intro C hC D hD a haC haD
    have h1 := hrow i C hC a haC
    have h2 := hrow i' D hD a haD
    omega
  · intro C hC D hD a haC haD
    simp only [capCliques, List.mem_map, List.mem_range] at hC
    obtain ⟨j, _, rfl⟩ := hC
    simp only [List.mem_flatMap, List.mem_range] at hD
    obtain ⟨i, _, hD⟩ := hD
    have h1 := hrow i D hD a haD
    simp only [List.mem_cons, List.not_mem_nil, or_false] at haC
    rcases haC with rfl | rfl <;> simp at h1

theorem nodes_nodup (m n : ℕ) (b : List Bool) : (nodes m n b).Nodup :=
  List.nodup_flatten.mpr ⟨fun _ hC => (clique_adj hC).1, cliques_pairwise m n b⟩

theorem cliques_ne_nil {m n : ℕ} {b : List Bool} {C : List Node} (hC : C ∈ cliques m n b) :
    C ≠ [] := by
  rcases mem_cliques.mp hC with ⟨j, _, rfl⟩ | ⟨i, _, rfl | rfl | ⟨k, _, rfl | rfl⟩⟩ <;> simp

theorem cliques_length_le (m n : ℕ) (b : List Bool) :
    (cliques m n b).length ≤ (nodes m n b).length := by
  rw [nodes, List.length_flatten]
  exact length_le_sum fun C hC => List.length_pos_iff.mpr (cliques_ne_nil hC)

theorem cliques_pos {m n : ℕ} (b : List Bool) (hm : 0 < m) : 0 < (cliques m n b).length := by
  apply List.length_pos_iff.mpr
  intro h
  have := west_mem (n := n) (b := b) hm
  rw [h] at this
  simp at this

end MetaMathlibExt.Complexity.NPComplete.IndependentSetPureThreeDir.Internal
