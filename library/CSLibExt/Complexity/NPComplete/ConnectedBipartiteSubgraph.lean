/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# CONNECTED BIPARTITE SUBGRAPH is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT25] BIPARTITE SUBGRAPH, comment:
"Remains NP-complete … if we require that the subgraph be connected";
M. Yannakakis, "Node- and edge-deletion NP-complete problems", Proceedings of
the 10th Annual ACM Symposium on Theory of Computing (STOC 1978), 253-264,
doi:10.1145/800133.804355 (Theorem 13 and the closing remark of Section 4).
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.Color
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import MathlibExt.Computability.TuringMachine.Iteration
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.Karp.HamPathCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ConnectedBipartiteSubgraph

/-!
# SAT reduces to CONNECTED BIPARTITE SUBGRAPH

INSTANCE: a graph `G = (V, E)` and a positive integer `K ≤ |E|`. QUESTION: is there a subset
`E' ⊆ E` with `|E'| ≥ K` such that `G' = (V, E')` is connected and bipartite?

This is BIPARTITE SUBGRAPH (Garey and Johnson [GT25], on `main` as the equivalent
`MaxCutDefs`) with the connectivity requirement of the [GT25] comment, credited to
[Yannakakis, 1978b]. Yannakakis (1978) proves the edge-deletion "bipartite" (simple max cut)
problem NP-complete (Theorem 13) and closes Section 4 with "for all the above properties the
edge deletion problem remains NP-complete if we include a connectivity requirement"; the
remaining graph of an edge-deletion problem is `(V, E')`, so the connectivity requirement is on
the spanning subgraph. It is in NP: `E'` is a certificate (a connected `(V, E')` needs
`|V| ≤ |E| + 1`, so instances with more vertices are rejected at once although `|V|` is binary).

`E'` is a sublist of the edge list; under `WellFormed` the edge list has no duplicate edges in
either orientation, so the sublist's length is `|E'|` and the edge list's length is `|E|`.
`G' = (V, E')` is `edgeGraph n E'` on all `n` vertices; "connected" is Mathlib's
`SimpleGraph.Connected` and "bipartite" Mathlib's `SimpleGraph.IsBipartite` (2-colorable).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The reduction starts with the loop-free lists from SAT to 3-COLOR. It allows repeated
edges. Vertices 0 and 1 are adjacent anchors. A four-clique containing 0 and three new
vertices cuts at most four edges, with equality precisely on a balanced split. The one
new vertex on the side of 0 chooses a color. For each source edge and each color, two
fresh vertices are joined to the corresponding slots of the endpoints and form a triangle
with 1. Cutting four of these five edges forces both slot edges across the cut and rules
out both endpoints choosing that color. Conversely, a proper coloring attains every
bound, and the crossing edges connect every vertex to the anchors.
-/

/-- An instance: vertex count `n` (vertices `Fin n`), edge list, bound `K`. -/
abbrev ConnectedBipartiteSubgraphInstance := ℕ × List (ℕ × ℕ) × ℕ

/-- Well-formedness of an instance: the edge list describes a simple graph on `Fin n` (no
duplicate edges in either orientation, no self-loops, endpoints in range), and
`0 < K ≤ |E|`, the length of the edge list. -/
def WellFormed (i : ConnectedBipartiteSubgraphInstance) : Prop :=
  (i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
    0 < i.2.2 ∧ i.2.2 ≤ i.2.1.length

/-- Some sublist `E'` of the edge list with at least `K` entries spans a connected bipartite
subgraph `(V, E')`. -/
def ConnectedBipartiteSubgraphFeasible (i : ConnectedBipartiteSubgraphInstance) : Prop :=
  ∃ es : List (ℕ × ℕ), es.Sublist i.2.1 ∧ i.2.2 ≤ es.length ∧
    (Cslib.Complexity.Karp.edgeGraph i.1 es).Connected ∧
      (Cslib.Complexity.Karp.edgeGraph i.1 es).IsBipartite

open Classical in
/-- CONNECTED BIPARTITE SUBGRAPH as a decision problem over bitstrings. -/
noncomputable def connectedBipartiteSubgraphDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := ConnectedBipartiteSubgraphInstance) x with
  | some i => decide (WellFormed i ∧ ConnectedBipartiteSubgraphFeasible i)
  | none => false

open Cslib.Complexity.Karp BitstringEncoding

private abbrev Edges := List (ℕ × ℕ)

private def slot (i : ℕ) := 2 + 3 * i

private def box (c : ℕ) : Edges :=
  [(0, c), (0, c + 1), (0, c + 2), (c, c + 1), (c, c + 2), (c + 1, c + 2)]

private def boxes (c : ℕ) : ℕ → Edges
  | 0 => []
  | n + 1 => box c ++ boxes (c + 3) n

private def fork (c x y : ℕ) : Edges :=
  [(x, c), (y, c + 1), (1, c), (1, c + 1), (c, c + 1)]

private def link (c x y : ℕ) : Edges :=
  fork c x y ++ fork (c + 2) (x + 1) (y + 1) ++ fork (c + 4) (x + 2) (y + 2)

private def links (c : ℕ) : Edges → Edges
  | [] => []
  | (u, v) :: es => link c (slot u) (slot v) ++ links (c + 6) es

private def target (n : ℕ) (es : Edges) : ConnectedBipartiteSubgraphInstance :=
  (slot n + 6 * es.length, [(0, 1)] ++ boxes 2 n ++ links (slot n) es,
    1 + 4 * n + 12 * es.length)

/-! ### Every new edge points to a newly allocated vertex -/

private def Fresh (a b : ℕ) (l : Edges) :=
  l.Nodup ∧ ∀ e ∈ l, e.1 < e.2 ∧ a ≤ e.2 ∧ e.2 < b

private theorem Fresh.append {a b c : ℕ} {l r : Edges} (hl : Fresh a b l) (hr : Fresh b c r)
    (hab : a ≤ b) (hbc : b ≤ c) : Fresh a c (l ++ r) := by
  refine ⟨List.nodup_append.mpr ⟨hl.1, hr.1, ?_⟩, ?_⟩
  · rintro e he _ hf rfl
    exact (not_lt_of_ge (hr.2 e hf).2.1) (hl.2 e he).2.2
  · intro e he
    rcases List.mem_append.mp he with h | h
    · obtain ⟨h₁, h₂, h₃⟩ := hl.2 e h
      exact ⟨h₁, h₂, h₃.trans_le hbc⟩
    · obtain ⟨h₁, h₂, h₃⟩ := hr.2 e h
      exact ⟨h₁, hab.trans h₂, h₃⟩

private theorem boxes_fresh (c n : ℕ) (hc : 2 ≤ c) : Fresh c (c + 3 * n) (boxes c n) := by
  induction n generalizing c with
  | zero => simp [Fresh, boxes]
  | succ n ih =>
    have hb : Fresh c (c + 3) (box c) := by
      simp [Fresh, box]
      omega
    rw [boxes, show c + 3 * (n + 1) = c + 3 + 3 * n by omega]
    exact hb.append (ih _ (by omega)) (by omega) (by omega)

private theorem fork_fresh (c x y : ℕ) (hx : 2 ≤ x) (hy : 2 ≤ y) (h : x < c) (k : y < c) :
    Fresh c (c + 2) (fork c x y) := by
  simp [Fresh, fork]
  omega

private theorem links_fresh (n c : ℕ) (es : Edges) (hc : slot n ≤ c)
    (hs : ∀ e ∈ es, e.1 < n ∧ e.2 < n) : Fresh c (c + 6 * es.length) (links c es) := by
  induction es generalizing c with
  | nil => simp [links, Fresh]
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    obtain ⟨hu, hv⟩ := hs (u, v) (by simp)
    simp only [slot] at hc hu hv
    have hf : Fresh c (c + 6) (link c (slot u) (slot v)) := by
      unfold link slot
      apply Fresh.append (b := c + 4) _ _ (by omega) (by omega)
      · apply Fresh.append (b := c + 2) _ _ (by omega) (by omega) <;>
          apply fork_fresh <;> omega
      · apply fork_fresh <;> omega
    rw [links, List.length_cons, show c + 6 * (es.length + 1) = c + 6 + 6 * es.length by omega]
    exact hf.append (ih _ (by unfold slot; omega) (fun e he => hs e (by simp [he])))
      (by omega) (by omega)

private theorem target_length (n : ℕ) (es : Edges) :
    (target n es).2.1.length = 1 + 6 * n + 15 * es.length := by
  have b (c m : ℕ) : (boxes c m).length = 6 * m := by
    induction m generalizing c with
    | zero => simp [boxes]
    | succ m ih => rw [boxes, List.length_append, ih]; simp [box]; omega
  have l (c : ℕ) (r : Edges) : (links c r).length = 15 * r.length := by
    induction r generalizing c with
    | nil => simp [links]
    | cons e r ih =>
      obtain ⟨u, v⟩ := e
      rw [links, List.length_append, ih]; simp [link, fork]; omega
  simp only [target, List.length_append, b, l, List.length_cons, List.length_nil]

private theorem target_good (n : ℕ) (es : Edges) (hs : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    WellFormed (target n es) := by
  have hb : Fresh 1 (slot n) ([(0, 1)] ++ boxes 2 n) :=
    Fresh.append (b := 2) (by simp [Fresh]) (boxes_fresh 2 n le_rfl)
      (by decide) (by unfold slot; omega)
  have hg := hb.append (links_fresh n (slot n) es le_rfl hs) (by unfold slot; omega) (by omega)
  refine ⟨⟨hg.1, fun e he => ?_⟩, by simp [target], ?_⟩
  · obtain ⟨hl, -, hr⟩ := hg.2 e he
    exact ⟨hl.trans hr, hr, hl.ne, fun h => (not_lt_of_ge hl.le) (hg.2 _ h).1⟩
  · rw [target_length]
    change 1 + 4 * n + 12 * es.length ≤ _
    omega

/-! ### Bounds for an arbitrary cut, and decoding a cut that attains them -/

private abbrev Paint := ℕ → Fin 2

private def crosses (f : Paint) (e : ℕ × ℕ) : Bool := decide (f e.1 ≠ f e.2)

private def score (f : Paint) (l : Edges) := (l.filter (crosses f)).length

private theorem score_add (f : Paint) (l r : Edges) :
    score f (l ++ r) = score f l + score f r := by simp [score]

private def diff (a b : Fin 2) : ℕ := if a = b then 0 else 1

private theorem score_cons (f : Paint) (x y : ℕ) (l : Edges) :
    score f ((x, y) :: l) = diff (f x) (f y) + score f l := by
  by_cases h : f x = f y <;> simp [score, crosses, diff, h, Nat.add_comm]

private theorem score_box (f : Paint) (c : ℕ) :
    score f (box c) ≤ 4 ∧ (score f (box c) = 4 → ∃ i : Fin 3, f (c + i.val) = f 0) := by
  have aux : ∀ a b d e : Fin 2,
      let s := diff a b + (diff a d + (diff a e + (diff b d + (diff b e + diff d e))))
      s ≤ 4 ∧ (s = 4 → b = a ∨ d = a ∨ e = a) := by decide
  simp only [box, score_cons, show score f [] = 0 from rfl, Nat.add_zero]
  obtain ⟨h, h'⟩ := aux (f 0) (f c) (f (c + 1)) (f (c + 2))
  refine ⟨h, fun he => ?_⟩
  rcases h' he with h₁ | h₂ | h₃
  · exact ⟨0, h₁⟩
  · exact ⟨1, h₂⟩
  · exact ⟨2, h₃⟩

private theorem score_boxes (f : Paint) (c n : ℕ) :
    score f (boxes c n) ≤ 4 * n ∧ (score f (boxes c n) = 4 * n →
      ∀ u < n, ∃ i : Fin 3, f (c + 3 * u + i.val) = f 0) := by
  induction n generalizing c with
  | zero => simp [boxes, score]
  | succ n ih =>
    rw [boxes, score_add]
    obtain ⟨h, hh⟩ := score_box f c
    obtain ⟨t, ht⟩ := ih (c + 3)
    refine ⟨by omega, fun he u hu => ?_⟩
    cases u with
    | zero => simpa using hh (by omega)
    | succ u => rw [show c + 3 * (u + 1) = c + 3 + 3 * u by omega]; exact ht (by omega) _ (by omega)

private theorem score_fork (f : Paint) (c x y : ℕ) :
    score f (fork c x y) ≤ 4 ∧ (score f (fork c x y) = 4 →
      f x ≠ f c ∧ f y ≠ f (c + 1) ∧ (f x ≠ f 0 ∨ f y ≠ f 0 ∨ f 0 = f 1)) := by
  have aux : ∀ a b x y p q : Fin 2,
      let s := diff x p + (diff y q + (diff b p + (diff b q + diff p q)))
      s ≤ 4 ∧ (s = 4 → x ≠ p ∧ y ≠ q ∧ (x ≠ a ∨ y ≠ a ∨ a = b)) := by decide
  simp only [fork, score_cons, show score f [] = 0 from rfl, Nat.add_zero]
  exact aux _ _ _ _ _ _

private theorem score_link (f : Paint) (c x y : ℕ) :
    score f (link c x y) ≤ 12 ∧ (score f (link c x y) = 12 → ∀ i : Fin 3,
      score f (fork (c + 2 * i.val) (x + i.val) (y + i.val)) = 4) := by
  have h₁ := (score_fork f c x y).1
  have h₂ := (score_fork f (c + 2) (x + 1) (y + 1)).1
  have h₃ := (score_fork f (c + 4) (x + 2) (y + 2)).1
  rw [link, score_add, score_add]
  refine ⟨by omega, fun he i => ?_⟩
  have e₁ : score f (fork c x y) = 4 := by omega
  have e₂ : score f (fork (c + 2) (x + 1) (y + 1)) = 4 := by omega
  have e₃ : score f (fork (c + 4) (x + 2) (y + 2)) = 4 := by omega
  fin_cases i
  · exact e₁
  · exact e₂
  · exact e₃

private theorem score_links (f : Paint) (c : ℕ) (es : Edges) :
    score f (links c es) ≤ 12 * es.length ∧ (score f (links c es) = 12 * es.length →
      ∀ e ∈ es, ∀ i : Fin 3,
        f (slot e.1 + i.val) ≠ f 0 ∨ f (slot e.2 + i.val) ≠ f 0 ∨ f 0 = f 1) := by
  induction es generalizing c with
  | nil => simp [links, score]
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    obtain ⟨h, hh⟩ := score_link f c (slot u) (slot v)
    obtain ⟨t, ht⟩ := ih (c + 6)
    rw [links, score_add, List.length_cons]
    refine ⟨by omega, fun he e hm i => ?_⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ((score_fork f _ _ _).2 (hh (by omega) i)).2.2
    · exact ht (by omega) e hm i

private theorem decode_cut (n : ℕ) (es : Edges) (hs : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (f : Paint) (hf : (target n es).2.2 ≤ score f (target n es).2.1) : ∃ g, ColProper g es := by
  have h₀ : score f [(0, 1)] ≤ 1 := List.length_filter_le _ _
  obtain ⟨h₁, b⟩ := score_boxes f 2 n
  obtain ⟨h₂, l⟩ := score_links f (slot n) es
  simp only [target, score_add] at hf
  have hne : f 0 ≠ f 1 := by
    intro h
    have hz : score f [(0, 1)] = 0 := by simp [score, crosses, h]
    omega
  have sel : ∀ u : ℕ, ∃ i : Fin 3, u < n → f (slot u + i.val) = f 0 := by
    intro u
    by_cases hu : u < n
    · obtain ⟨i, hi⟩ := b (by omega) u hu
      exact ⟨i, fun _ => hi⟩
    · exact ⟨0, fun h => (hu h).elim⟩
  choose g hg using sel
  refine ⟨g, fun e he h => ?_⟩
  have hu := hg e.1 (hs e he).1
  rw [h] at hu
  exact (l (by omega) e he (g e.2)).elim (· hu) (fun r => r.elim (· (hg _ (hs e he).2)) hne)

/-! ### Realizing a coloring and connecting the crossing edges -/

-- A predicate propagated along the cut edges reaches all newly allocated vertices.
private def Wins (f : Paint) (a b : ℕ) (l : Edges) (k : ℕ) :=
  score f l = k ∧ ∀ P : ℕ → Prop, (∀ i < a, P i) →
    (∀ e ∈ l, f e.1 ≠ f e.2 → (P e.1 ↔ P e.2)) → ∀ i < b, P i

private theorem Wins.append {f : Paint} {a b c k m : ℕ} {l r : Edges}
    (hl : Wins f a b l k) (hr : Wins f b c r m) : Wins f a c (l ++ r) (k + m) := by
  refine ⟨by rw [score_add, hl.1, hr.1], fun P h hp => ?_⟩
  exact hr.2 P (hl.2 P h (fun e he => hp e (List.mem_append_left _ he)))
    (fun e he => hp e (List.mem_append_right _ he))

private def shade (j : Fin 3) (i : ℕ) : Fin 2 := if j.val = i then 0 else 1

private def Paints (f : Paint) (g : ℕ → Fin 3) (n : ℕ) :=
  f 0 = 0 ∧ f 1 = 1 ∧ ∀ u < n, ∀ i : ℕ, i < 3 → f (slot u + i) = shade (g u) i

private theorem box_wins (f : Paint) (c : ℕ) (hc : 2 ≤ c) (j : Fin 3) (h₀ : f 0 = 0)
    (h : ∀ i : ℕ, i < 3 → f (c + i) = shade j i) : Wins f c (c + 3) (box c) 4 := by
  have h1 := h 0 (by decide)
  have h2 := h 1 (by decide)
  have h3 := h 2 (by decide)
  change f c = _ at h1
  constructor
  · simp only [box, score_cons, show score f [] = 0 from rfl, h₀, h1, h2, h3]
    fin_cases j <;> decide
  · intro P hp he i hi
    have p := hp 0 (by omega)
    simp only [box, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true, h₀, h1, h2, h3] at he
    have all : P c ∧ P (c + 1) ∧ P (c + 2) := by
      fin_cases j <;> norm_num [shade] at he <;> tauto
    have : i < c ∨ i = c ∨ i = c + 1 ∨ i = c + 2 := by omega
    rcases this with hlt | rfl | rfl | rfl
    · exact hp i hlt
    · exact all.1
    · exact all.2.1
    · exact all.2.2

private theorem boxes_win {f : Paint} {g : ℕ → Fin 3} {n : ℕ} (h : Paints f g n)
    (u m : ℕ) (hu : u + m = n) : Wins f (slot u) (slot n) (boxes (slot u) m) (4 * m) := by
  induction m generalizing u with
  | zero => simp only [Nat.add_zero] at hu; subst u; exact ⟨rfl, fun _ hp _ => hp⟩
  | succ m ih =>
    rw [boxes, show 4 * (m + 1) = 4 + 4 * m by omega,
      show slot u + 3 = slot (u + 1) by unfold slot; omega]
    have hb := box_wins f (slot u) (by unfold slot; omega) (g u) h.1 (h.2.2 u (by omega))
    rw [show slot u + 3 = slot (u + 1) by unfold slot; omega] at hb
    exact hb.append (ih (u + 1) (by omega))

private def flipShade (b : Fin 2) : Fin 2 := if b = 0 then 1 else 0

private theorem fork_wins (f : Paint) (c x y : ℕ) (hx : x < c) (hy : y < c)
    (h₁ : f 1 = 1) (h : f x ≠ 0 ∨ f y ≠ 0) (hp : f c = flipShade (f x))
    (hq : f (c + 1) = flipShade (f y)) : Wins f c (c + 2) (fork c x y) 4 := by
  have aux : ∀ a b : Fin 2, a ≠ 0 ∨ b ≠ 0 →
      diff a (flipShade a) + (diff b (flipShade b) + (diff 1 (flipShade a) +
        (diff 1 (flipShade b) + diff (flipShade a) (flipShade b)))) = 4 := by decide
  have ne : ∀ a : Fin 2, a ≠ flipShade a := by decide
  constructor
  · simp only [fork, score_cons, show score f [] = 0 from rfl, Nat.add_zero, h₁, hp, hq]
    exact aux _ _ h
  · intro P old he i hi
    have p : P c := (he (x, c) (by simp [fork]) (hp ▸ ne (f x))).mp (old x hx)
    have q : P (c + 1) := (he (y, c + 1) (by simp [fork]) (hq ▸ ne (f y))).mp (old y hy)
    have : i < c ∨ i = c ∨ i = c + 1 := by omega
    rcases this with hlt | rfl | rfl
    · exact old i hlt
    · exact p
    · exact q

private theorem links_win (g : ℕ → Fin 3) (n : ℕ) (es : Edges) (h : ColProper g es)
    (hs : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (c : ℕ) (hc : slot n ≤ c)
    (f : Paint) (hf : Paints f g n) :
    ∃ t : Paint, (∀ i < c, t i = f i) ∧
      Wins t c (c + 6 * es.length) (links c es) (12 * es.length) := by
  induction es generalizing c f with
  | nil => exact ⟨f, fun _ _ => rfl, rfl, fun _ hp _ => hp⟩
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    have huv : g u ≠ g v := h (u, v) (by simp)
    obtain ⟨hu, hv⟩ := hs (u, v) (by simp)
    change u < n at hu
    change v < n at hv
    unfold slot at hc
    let next : Paint := fun z => if z < c then f z else
      flipShade (f (slot (if (z - c) % 2 = 0 then u else v) + (z - c) / 2))
    have hn : ∀ i < c, next i = f i := fun i hi => ite_eq_left hi
    have hn' : Paints next g n := by
      refine ⟨(hn 0 (by omega)).trans hf.1, (hn 1 (by omega)).trans hf.2.1, ?_⟩
      intro w hw i hi
      rw [hn _ (by unfold slot; omega), hf.2.2 w hw i hi]
    obtain ⟨t, ht, hw⟩ := ih (fun e he => h e (by simp [he])) (fun e he => hs e (by simp [he]))
      (c + 6) (by unfold slot; omega) next hn'
    have old (i : ℕ) (hi : i < c) : t i = f i := (ht i (by omega)).trans (hn i hi)
    have win (i : ℕ) (hi : i < 3) : Wins t (c + 2 * i) (c + 2 * i + 2)
        (fork (c + 2 * i) (slot u + i) (slot v + i)) 4 := by
      apply fork_wins _ _ _ _ (by unfold slot; omega) (by unfold slot; omega)
        ((old 1 (by omega)).trans hf.2.1)
      · rw [old _ (by unfold slot; omega), old _ (by unfold slot; omega),
          hf.2.2 u hu i hi, hf.2.2 v hv i hi]
        simp [shade]
        omega
      · rw [ht _ (by omega), old _ (by unfold slot; omega)]
        simp only [next, ite_eq_right (show ¬c + 2 * i < c by omega),
          show (c + 2 * i - c) % 2 = 0 by omega, ite_true, show (c + 2 * i - c) / 2 = i by omega]
      · rw [ht _ (by omega), old _ (by unfold slot; omega)]
        simp only [next, ite_eq_right (show ¬c + 2 * i + 1 < c by omega),
          ite_eq_right (show ¬(c + 2 * i + 1 - c) % 2 = 0 by omega),
          show (c + 2 * i + 1 - c) / 2 = i by omega]
    refine ⟨t, old, ?_⟩
    rw [links, List.length_cons, show c + 6 * (es.length + 1) = c + 6 + 6 * es.length by omega,
      show 12 * (es.length + 1) = 12 + 12 * es.length by omega]
    exact (((win 0 (by decide)).append (win 1 (by decide))).append (win 2 (by decide))).append hw

private theorem realize (n : ℕ) (es : Edges) (hs : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (g : ℕ → Fin 3) (h : ColProper g es) :
    ∃ f : Paint, Wins f 1 (target n es).1 (target n es).2.1 (target n es).2.2 := by
  let f : Paint := fun i => if i = 0 then 0 else if i = 1 then 1 else
    shade (g ((i - 2) / 3)) ((i - 2) % 3)
  have hf : Paints f g n := by
    refine ⟨rfl, rfl, fun u _ i hi => ?_⟩
    simp only [f, slot, ite_eq_right (show 2 + 3 * u + i ≠ 0 by omega),
      ite_eq_right (show 2 + 3 * u + i ≠ 1 by omega), show (2 + 3 * u + i - 2) / 3 = u by omega,
      show (2 + 3 * u + i - 2) % 3 = i by omega]
  obtain ⟨t, ht, hw⟩ := links_win g n es h hs (slot n) le_rfl f hf
  have hp : Paints t g n := by
    refine ⟨ht 0 (by unfold slot; omega), ht 1 (by unfold slot; omega), fun u hu i hi => ?_⟩
    rw [ht _ (by unfold slot; omega), hf.2.2 u hu i hi]
  have ha : Wins t 1 2 [(0, 1)] 1 := by
    refine ⟨by simp [score, crosses, hp.1, hp.2.1], fun P hP he i hi => ?_⟩
    have p := hP 0 (by decide)
    have q := (he (0, 1) (by simp) (by simp [hp.1, hp.2.1])).mp p
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact p
    · exact q
  exact ⟨t, (ha.append (boxes_win hp 0 n (by omega))).append hw⟩

private theorem feasible_iff (n : ℕ) (es : Edges) (hs : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    ConnectedBipartiteSubgraphFeasible (target n es) ↔ ∃ g, ColProper g es := by
  let N := (target n es).1
  let l := (target n es).2.1
  have bound := (target_good n es hs).1.2
  constructor
  · rintro ⟨r, hr, hk, -, ⟨g⟩⟩
    let f : Paint := fun i => if hi : i < N then g ⟨i, hi⟩ else 0
    have sub : r.filter (crosses f) = r := by
      apply List.filter_eq_self.mpr
      intro e he
      obtain ⟨hx, hy, hn, -⟩ := bound e (hr.subset he)
      change e.1 < N at hx
      change e.2 < N at hy
      simp only [crosses, f, dite_eq_left hx, dite_eq_left hy, decide_eq_true_eq]
      exact g.valid ⟨fun h => hn (congrArg Fin.val h), Or.inl he⟩
    have len := (hr.filter (crosses f)).length_le
    rw [sub] at len
    exact decode_cut n es hs f (hk.trans len)
  · rintro ⟨g, hg⟩
    obtain ⟨f, hw, prop⟩ := realize n es hs g hg
    let r := l.filter (crosses f)
    refine ⟨r, List.filter_sublist, hw.ge, ?_, ?_⟩
    · let z : Fin N := ⟨0, by simp [N, target, slot]⟩
      let P := fun i : ℕ => ∀ hi : i < N, (edgeGraph N r).Reachable z ⟨i, hi⟩
      have hz : ∀ i < 1, P i := by
        intro i hi hi'
        obtain rfl : i = 0 := by omega
        exact SimpleGraph.Reachable.refl _
      apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
      refine ⟨z, fun i => prop P hz ?_ i.val i.isLt i.isLt⟩
      intro e he hne
      obtain ⟨hx, hy, hn, -⟩ := bound e he
      have a : (edgeGraph N r).Adj ⟨e.1, hx⟩ ⟨e.2, hy⟩ :=
        ⟨fun h => hn (congrArg Fin.val h), Or.inl (List.mem_filter.mpr ⟨he, decide_eq_true hne⟩)⟩
      exact ⟨fun p _ => (p hx).trans a.reachable, fun p _ => (p hy).trans a.reachable.symm⟩
    · refine ⟨SimpleGraph.Coloring.mk (fun i => f i.val) ?_⟩
      intro x y hxy
      rcases hxy.2 with hxy | hxy
      · exact of_decide_eq_true (List.mem_filter.mp hxy).2
      · exact Ne.symm (of_decide_eq_true (List.mem_filter.mp hxy).2)

/-! ### A polynomial-time transducer for the unary edge-list encoding

The work tape has four framed fields: the number of boxes left, the unprocessed edges,
the next free vertex and the current threshold. The suffix is the binary edge list so far.
We count in unary and use the vertex-count field of the graph-coloring transducer on an
edgeless graph to convert unary numbers to binary.
-/

open ComplexityTheory Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize)
open GraphColoring.Transducer (convF isPolyTime_convF)

private abbrev Bits := List Bool

private def unary (n : ℕ) : Bits := List.replicate n true

private theorem poly_length (f : Bits → Bits) (hf : IsPolyTime f) :
    IsPolyTime (fun s => unary (f s).length) := by
  let push (_ : Unit) (_ : Bool) := ((), [true])
  have e : (fun x : Bits => unary x.length) = scan push (fun _ => []) () := by
    funext x
    induction x with
    | nil => rfl
    | cons b x ih => rw [List.length_cons, scan, ← ih]; exact List.replicate_succ
  exact hf.comp (e.symm ▸ polyScan push (fun _ => []) ())

private def PolyNat (x : Bits → ℕ) := IsPolyTime fun s => unary (x s)

private theorem PolyNat.const (a : ℕ) : PolyNat (fun _ => a) := polyConst _

private theorem PolyNat.add {x y : Bits → ℕ} (hx : PolyNat x) (hy : PolyNat y) :
    PolyNat (fun s => x s + y s) := by
  simpa only [PolyNat, unary, List.replicate_add] using (polyAppend hx hy)

private theorem PolyNat.slot_of {x : Bits → ℕ} (hx : PolyNat x) :
    PolyNat (fun s => slot (x s)) := by
  have h : ∀ i : ℕ, 3 * i = i + i + i := by intro i; omega
  simpa only [slot, h] using (PolyNat.const 2).add ((hx.add hx).add hx)

private theorem PolyNat.binary {x : Bits → ℕ} (hx : PolyNat x) :
    IsPolyTime fun s => bitEncode (x s) := by
  have h := ((polyAppend hx (polyConst [false])).comp isPolyTime_convF).comp polyFirstFrame
  convert h using 2 with s
  change bitEncode (x s) = firstFrame (convF (encodeE (x s) []))
  rw [GraphColoring.Hardness.convF_encodeE]
  change _ = firstFrame (delimit (bitEncode (x s + 3 * ([] : Edges).length)) ++
    bitEncode ((GraphColoring.Hardness.gad (x s) [], 3) : Edges × ℕ))
  simp

private def PolyEdges (l : Bits → Edges) := IsPolyTime fun s => bitEncode (l s)

open GraphColoring.Hardness (bitEncode_append)

private theorem PolyEdges.cons {x y : Bits → ℕ} {l : Bits → Edges}
    (hx : PolyNat x) (hy : PolyNat y) (hl : PolyEdges l) :
    PolyEdges fun s => (x s, y s) :: l s :=
  polyPack (polyPack hx.binary hy.binary) hl

private theorem polyBox {c : Bits → ℕ} (hc : PolyNat c) : PolyEdges fun s => box (c s) := by
  have h₀ := PolyNat.const 0
  have h₁ := hc.add (.const 1)
  have h₂ := hc.add (.const 2)
  have nil : PolyEdges (fun _ => []) := polyConst []
  exact .cons h₀ hc (.cons h₀ h₁ (.cons h₀ h₂ (.cons hc h₁ (.cons hc h₂ (.cons h₁ h₂ nil)))))

private theorem polyFork {c x y : Bits → ℕ} (hc : PolyNat c) (hx : PolyNat x) (hy : PolyNat y) :
    PolyEdges fun s => fork (c s) (x s) (y s) := by
  have one := PolyNat.const 1
  have d := hc.add one
  have nil : PolyEdges (fun _ => []) := polyConst []
  exact .cons hx hc (.cons hy d (.cons one hc (.cons one d (.cons hc d nil))))

private theorem polyLink {c x y : Bits → ℕ} (hc : PolyNat c) (hx : PolyNat x) (hy : PolyNat y) :
    PolyEdges fun s => link (c s) (x s) (y s) := by
  simp only [PolyEdges, link, bitEncode_append]
  exact polyAppend (polyAppend (polyFork hc hx hy)
    (polyFork (hc.add (.const 2)) (hx.add (.const 1)) (hy.add (.const 1))))
    (polyFork (hc.add (.const 4)) (hx.add (.const 2)) (hy.add (.const 2)))

private def tape (v e c k out : Bits) :=
  delimit v ++ (delimit e ++ (delimit c ++ (delimit k ++ out)))

private theorem polyTape {v e c k out : Bits → Bits} (hv : IsPolyTime v) (he : IsPolyTime e)
    (hc : IsPolyTime c) (hk : IsPolyTime k) (ho : IsPolyTime out) :
    IsPolyTime fun s => tape (v s) (e s) (c s) (k s) (out s) :=
  polyPack hv (polyPack he (polyPack hc (polyPack hk ho)))

private def tick (s : Bits) : Bits :=
  let v := firstFrame s
  let e := firstFrame (afterFrame s)
  let c := firstFrame (afterFrame (afterFrame s))
  let r := afterFrame (afterFrame (afterFrame s))
  let k := firstFrame r
  let out := afterFrame r
  if v.isEmpty then
    if e.isEmpty then s else
      tape [] (afterFrame (afterFrame e)) (c ++ unary 6) (k ++ unary 12)
        (out ++ bitEncode (link c.length (slot (firstFrame e).length)
          (slot (firstFrame (afterFrame e)).length)))
  else tape v.tail e (c ++ unary 3) (k ++ unary 4) (out ++ bitEncode (box c.length))

private theorem polyTick : IsPolyTime tick := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have E := A.comp F
  have C := (A.comp A).comp F
  have R := (A.comp A).comp A
  have K := R.comp F
  have O := R.comp A
  have cn : PolyNat (fun s => (firstFrame (afterFrame (afterFrame s))).length) := poly_length _ C
  have xn : PolyNat (fun s => (firstFrame (firstFrame (afterFrame s))).length) :=
    poly_length _ (E.comp F)
  have yn : PolyNat (fun s => (firstFrame (afterFrame (firstFrame (afterFrame s)))).length) :=
    poly_length _ ((E.comp A).comp F)
  have self : IsPolyTime (fun s : Bits => s) := by
    exact MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyDecode
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode
  exact polyIte (F.comp polyIsEmpty) (polyIte (E.comp polyIsEmpty) self
    (polyTape (polyConst []) ((E.comp A).comp A) (polyAppend C (polyConst _))
      (polyAppend K (polyConst _)) (polyAppend O (polyLink cn xn.slot_of yn.slot_of))))
    (polyTape (F.comp polyTail) E (polyAppend C (polyConst _)) (polyAppend K (polyConst _))
      (polyAppend O (polyBox cn)))

private def frameInput := scan (fun (_ : Unit) (b : Bool) =>
  ((), if b then [true, true] else [false])) (fun _ => []) ()

private theorem frame_unary (n : ℕ) (r : Bits) :
    frameInput (unary n ++ false :: r) = delimit (unary n) ++ frameInput r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show unary (n + 1) = true :: unary n from List.replicate_succ]
    change true :: true :: frameInput (unary n ++ false :: r) = _
    rw [ih]; rfl

private def start (x : Bits) : Bits :=
  tape (firstFrame (frameInput x)) (afterFrame (frameInput x)) (unary 2) (unary 1)
    (bitEncode ([(0, 1)] : Edges))

private theorem polyStart : IsPolyTime start := by
  have hi : IsPolyTime frameInput := polyScan _ _ _
  exact polyTape (hi.comp polyFirstFrame) (hi.comp polyAfterFrame) (polyConst _)
    (polyConst _) (polyConst _)

private def finish (s : Bits) : Bits :=
  let r := afterFrame (afterFrame s)
  delimit (bitEncode (firstFrame r).length) ++ (delimit (afterFrame (afterFrame r)) ++
    bitEncode (firstFrame (afterFrame r)).length)

private theorem polyFinish : IsPolyTime finish := by
  have h := polyAfterFrame.comp polyAfterFrame
  have h' := h.comp polyAfterFrame
  exact polyPack (PolyNat.binary (poly_length _ (h.comp polyFirstFrame)))
    (polyPack (h'.comp polyAfterFrame) (PolyNat.binary (poly_length _ (h'.comp polyFirstFrame))))

private def state (n : ℕ) (es : Edges) (c k : ℕ) (out : Edges) :=
  tape (unary n) (frameInput (edgeBits es)) (unary c) (unary k) (bitEncode out)

private theorem start_eq (n : ℕ) (es : Edges) :
    start (encodeE n es) = state n es 2 1 [(0, 1)] := by
  rw [start, encodeE_eq, show List.replicate n true = unary n from rfl, frame_unary,
    firstFrame_delimit, afterFrame_delimit]; rfl

private theorem tick_box (n : ℕ) (es : Edges) (c k : ℕ) (out : Edges) :
    tick (state (n + 1) es c k out) = state n es (c + 3) (k + 4) (out ++ box c) := by
  simp only [tick, state, tape, firstFrame_delimit, afterFrame_delimit, bitEncode_append,
    show unary (n + 1) = true :: unary n from List.replicate_succ, List.isEmpty_cons,
    Bool.false_eq_true, ite_false, List.tail_cons]
  simp [unary, List.replicate_add]

private theorem tick_link (u v : ℕ) (es : Edges) (c k : ℕ) (out : Edges) :
    tick (state 0 ((u, v) :: es) c k out) =
      state 0 es (c + 6) (k + 12) (out ++ link c (slot u) (slot v)) := by
  have he : edgeBits ((u, v) :: es) = unary u ++ false :: (unary v ++ false :: edgeBits es) := by
    exact HamVerify.edgeBits_cons u v es
  have hne : (delimit (unary u) ++ (delimit (unary v) ++ frameInput (edgeBits es))).isEmpty =
      false := by cases unary u <;> rfl
  simp only [tick, state, tape, firstFrame_delimit, afterFrame_delimit, he, frame_unary, hne,
    show unary 0 = [] from rfl, List.isEmpty_nil, ite_true, Bool.false_eq_true, ite_false,
    bitEncode_append]
  simp [unary, List.replicate_add]

private theorem tick_done (c k : ℕ) (out : Edges) :
    tick (state 0 [] c k out) = state 0 [] c k out := by
  simp only [tick, state, tape, firstFrame_delimit, afterFrame_delimit,
    show frameInput (edgeBits []) = [] from rfl, show unary 0 = [] from rfl, List.isEmpty_nil,
    ite_true]

private theorem finish_eq (c k : ℕ) (out : Edges) :
    finish (state 0 [] c k out) = bitEncode (c, out, k) := by
  simp only [finish, state, tape, firstFrame_delimit, afterFrame_delimit, unary,
    List.length_replicate]
  rfl

/-! ### Bounding the iteration

`IsPolyTime.iterate` requires bounded growth per step, even on malformed states. Give the
initial state a quadratic reserve, then truncate each new framed state to the old tape length
using a zip with zeros. The complete list of output edges bounds every partial output, so
this truncation affects only padding on the inputs from the first reduction.
-/

private def zeros (n : ℕ) := List.replicate n false

private def advance (s : Bits) : Bits :=
  List.zipWith xor (delimit (tick (firstFrame s)) ++ zeros s.length) (zeros s.length)

private theorem polyAdvance : IsPolyTime advance := by
  have hz : IsPolyTime (fun s : Bits => zeros s.length) := by
    simpa only [Polynomial.eval_X, zeros] using polySize Polynomial.X
  exact (polyPair (polyPack (polyFirstFrame.comp polyTick) hz) hz).comp
    Cslib.Complexity.PolynomialEncoding.ZipXor.isPolyTime_zipWith_xor

private theorem advance_length (s : Bits) : (advance s).length = s.length := by
  simp [advance, zeros]

private theorem advance_frame (s : Bits) (h : (delimit (tick (firstFrame s))).length ≤ s.length) :
    firstFrame (advance s) = tick (firstFrame s) := by
  have zip (x : Bits) : List.zipWith xor x (zeros x.length) = x := by
    induction x with
    | nil => rfl
    | cons b x ih =>
      rw [List.length_cons, show zeros (x.length + 1) = false :: zeros x.length from
        List.replicate_succ, List.zipWith_cons_cons, Bool.xor_false, ih]
  let x := delimit (tick (firstFrame s))
  have hsplit : zeros s.length = zeros x.length ++ zeros (s.length - x.length) := by
    unfold zeros
    rw [← List.replicate_add, Nat.add_sub_of_le h]
  unfold advance
  rw [hsplit, List.zipWith_append (by simp [zeros, x]), zip, firstFrame_delimit]

private def preload (x : Bits) := delimit (start x) ++ zeros (2000 * (x.length + 1) ^ 2)

private def convertGraph : Bits → Bits :=
  finish ∘ (firstFrame ∘ ((fun s : Bits => advance^[(bitEncode s).length + 1] s) ∘ preload))

private theorem polyReserve : IsPolyTime (fun x : Bits => zeros (2000 * (x.length + 1) ^ 2)) := by
  have heval : ∀ n : ℕ, (Polynomial.C 2000 * (Polynomial.X + 1) ^ 2 : Polynomial ℕ).eval n =
      2000 * (n + 1) ^ 2 := by intro n; simp
  have h := polySize (Polynomial.C 2000 * (Polynomial.X + 1) ^ 2)
  simp only [heval] at h
  exact h

private theorem polyConvert : IsPolyTime convertGraph := by
  have hi : IsPolyTime preload := polyPack polyStart polyReserve
  have loop := polyAdvance.iterate 0 (fun s => by simp [length_bitEncode_bits, advance_length])
  exact ((hi.comp loop).comp polyFirstFrame).comp polyFinish

private def result (n : ℕ) (es : Edges) (c k : ℕ) (out : Edges) :
    ConnectedBipartiteSubgraphInstance :=
  (c + 3 * n + 6 * es.length, out ++ boxes c n ++ links (c + 3 * n) es,
    k + 4 * n + 12 * es.length)

private def space (n : ℕ) (es : Edges) (i : ConnectedBipartiteSubgraphInstance) :=
  4 * (n + (frameInput (edgeBits es)).length + i.1 + i.2.2) + 9 + 2 * (bitEncode i.2.1).length

private theorem state_fits (n : ℕ) (es : Edges) (c k : ℕ) (out : Edges) :
    (delimit (state n es c k out)).length ≤ space n es (result n es c k out) := by
  simp only [state, tape, space, result, unary, length_delimit, List.length_append,
    List.length_replicate, bitEncode_append]
  omega

private theorem frame_edge (u v : ℕ) (es : Edges) :
    frameInput (edgeBits ((u, v) :: es)) =
      delimit (unary u) ++ (delimit (unary v) ++ frameInput (edgeBits es)) := by
  rw [HamVerify.edgeBits_cons]
  exact (frame_unary u _).trans (congrArg (delimit (unary u) ++ ·) (frame_unary v _))

private theorem run (t n : ℕ) (es : Edges) (c k : ℕ) (out : Edges) (s : Bits)
    (ht : n + es.length ≤ t) (hs : firstFrame s = state n es c k out)
    (hb : space n es (result n es c k out) ≤ s.length) :
    finish (firstFrame (advance^[t] s)) = bitEncode (result n es c k out) := by
  induction t generalizing n es c k out s with
  | zero =>
    obtain rfl : n = 0 := by omega
    obtain rfl : es = [] := List.length_eq_zero_iff.mp (by omega)
    rw [Function.iterate_zero_apply, hs, finish_eq]
    simp [result, boxes, links]
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    have step (m : ℕ) (r : Edges) (d j : ℕ) (l : Edges) (ht' : m + r.length ≤ t)
        (htick : tick (state n es c k out) = state m r d j l)
        (heq : result m r d j l = result n es c k out)
        (hle : m + (frameInput (edgeBits r)).length ≤ n + (frameInput (edgeBits es)).length) :
        finish (firstFrame (advance^[t] (advance s))) = bitEncode (result n es c k out) := by
      have hb' : space m r (result m r d j l) ≤ s.length := by
        rw [heq]
        unfold space at hb ⊢
        omega
      rw [← heq]
      refine ih m r d j l (advance s) ht' ?_ (by rwa [advance_length])
      have h : tick (firstFrame s) = state m r d j l := hs ▸ htick
      rw [advance_frame s (by rw [h]; exact (state_fits _ _ _ _ _).trans hb'), h]
    cases n with
    | succ n =>
      apply step n es (c + 3) (k + 4) (out ++ box c) (by omega) (tick_box ..) _ (by omega)
      simp only [result, boxes, List.append_assoc, show c + 3 * (n + 1) = c + 3 + 3 * n by omega,
        show k + 4 * (n + 1) = k + 4 + 4 * n by omega]
    | zero =>
      cases es with
      | nil => exact step 0 [] c k out (by simp) (tick_done ..) rfl le_rfl
      | cons e es =>
        obtain ⟨u, v⟩ := e
        apply step 0 es (c + 6) (k + 12) (out ++ link c (slot u) (slot v))
          (by simp only [List.length_cons] at ht; omega) (tick_link ..)
        · simp only [result, boxes, List.append_nil, Nat.mul_zero, Nat.add_zero, links,
            List.length_cons, List.append_assoc,
            show c + 6 * (es.length + 1) = c + 6 + 6 * es.length by omega,
            show k + 12 * (es.length + 1) = k + 12 + 12 * es.length by omega]
        · rw [frame_edge, List.length_append, List.length_append]; omega

private theorem input_size (es : Edges) : es.length ≤ (edgeBits es).length ∧
    (frameInput (edgeBits es)).length ≤ 2 * (edgeBits es).length := by
  induction es with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    rw [frame_edge, HamVerify.edgeBits_cons]
    simp only [unary, List.length_append, List.length_cons, length_delimit]
    omega

private theorem encoded_bound (N : ℕ) (l : Edges) (h : ∀ e ∈ l, e.1 < N ∧ e.2 < N) :
    (bitEncode l).length ≤ (6 * N + 3) * l.length := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons e l ih =>
    obtain ⟨u, v⟩ := e
    have ht := ih (fun e he => h e (by simp [he]))
    have hu := h (u, v) (by simp)
    have a := EmitSS.encodeNat_length_le u
    have b := EmitSS.encodeNat_length_le v
    change (delimit (delimit (bitEncode u) ++ bitEncode v) ++ bitEncode l).length ≤ _
    simp only [List.length_cons, List.length_append, length_delimit,
      BinaryNatEncoding.bitEncode_nat, Nat.mul_succ] at *
    omega

private theorem convert_eq (n : ℕ) (es : Edges) (hs : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    convertGraph (encodeE n es) = bitEncode (target n es) := by
  let x := encodeE n es
  let s := preload x
  have hx : x.length = n + ((edgeBits es).length + 1) := by simp [x, encodeE_eq]
  have hp : 2000 * (x.length + 1) ^ 2 ≤ s.length := by simp [s, preload, zeros]
  obtain ⟨he, hf⟩ := input_size es
  have hr : result n es 2 1 [(0, 1)] = target n es := rfl
  rw [← hr]
  apply run (s := s)
  · rw [length_bitEncode_bits]
    nlinarith
  · unfold s preload
    rw [firstFrame_delimit]
    exact start_eq n es
  · rw [hr]
    apply le_trans _ hp
    have hg := (target_good n es hs).1.2
    have henc := encoded_bound (target n es).1 (target n es).2.1
      (fun e h => ⟨(hg e h).1, (hg e h).2.1⟩)
    rw [target_length] at henc
    have hsize : (target n es).1 ≤ 2 + 6 * x.length := by simp only [target, slot]; omega
    have hk : (target n es).2.2 ≤ 1 + 12 * x.length := by simp only [target]; omega
    have he' := henc.trans (Nat.mul_le_mul
      (show 6 * (target n es).1 + 3 ≤ 6 * (2 + 6 * x.length) + 3 by omega)
      (show 1 + 6 * n + 15 * es.length ≤ 1 + 15 * x.length by omega))
    unfold space
    nlinarith

/-- **SAT reduces to CONNECTED BIPARTITE SUBGRAPH.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT25], comment; Yannakakis
(1978). -/
public theorem satDec_polyManyOneRed_connectedBipartiteSubgraph :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec connectedBipartiteSubgraphDec := by
  refine ⟨convertGraph ∘ reduceCol, isPolyTime_reduceCol.comp polyConvert, fun x => ?_⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply]
  obtain ⟨n, es, hx, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  have hs : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  rw [hx, convert_eq n es hs, Bool.eq_iff_iff, col3Dec_encodeE_eq_true]
  simp only [connectedBipartiteSubgraphDec, bitDecode_bitEncode, decide_eq_true_eq,
    target_good n es hs, feasible_iff n es hs, colorable_iff_exists_colProper hb, true_and]
  exact and_iff_right hs

end MetaMathlibExt.Complexity.NPComplete.ConnectedBipartiteSubgraph
