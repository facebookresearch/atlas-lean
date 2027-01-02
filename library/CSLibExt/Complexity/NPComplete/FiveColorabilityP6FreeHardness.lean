/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FiveColorabilityP6FreeDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil

/-!
# SAT reduces to 5-colorability of $P_6$-free graphs

This module proves `satDec_polyManyOneRed_fiveColorabilityP6Free`. The reduction starts from the
loop-free edge lists of `GraphColoring.Hardness`, which are 3-colorable exactly when the given
formula is satisfiable.

## The clauses

Let `L` bound the vertices of an edge list `es`. For `u < L` and `k < 3`, a Boolean variable says
that `u` has color `k`. Each triple `(u, v, k)` with `u, v < L` gives a clause of three literals: if
`(u, v)` is in `es`, that `u` or `v` does not have color `k` (the literal of `v` is repeated), and
otherwise that `u` has one of the three colors.

## The graph

The graph `output L es` has

* for each variable, two adjacent literals, one positive and one negative, and a reference vertex;
* for each clause, a triangle, three ports, of which the `t`-th is joined to all but the `t`-th
  vertex of the triangle, and a hub joined to the three ports.

The `t`-th port is also joined to the `t`-th literal of the clause and to the reference vertex of
its variable, and all triangle and hub vertices are joined to all literals and reference vertices.

* `wellFormed_output`: the graph has no induced path on six vertices.
* `colorable_output`: the graph is 5-colorable exactly when `es` is 3-colorable.

The reduction takes for `L` the length of the unary encoding of the source graph. The target graph
has `30 * L ^ 2` vertices, and its edge list is written by testing all pairs of them.

The construction and the proofs are derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FiveColorabilityP6Free

open BitstringEncoding Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameLoop
open GraphColoring (GraphColoringInstance Graph)
open GraphColoring.Hardness (gad reduceCol_range wellFormed_target graphColoringDec_target
  convF_encodeE)
open GraphColoring.Transducer (convF isPolyTime_convF)

/-! ### The graph of a clause system -/

-- Vertex `10 * j + r` is the vertex of kind `r` at index `j`; an index names a clause and a
-- variable. Kinds 0, 1, 2 are the ports of the clause, 3, 4, 5 its triangle and 6 its hub.
-- Kinds 7 and 8 are the positive and the negative literal of the variable, 9 its reference vertex.
-- `gadget` lists the edges inside a clause, from the lower kind to the higher one.
private def gadget : List (ℕ × ℕ) :=
  [(0, 4), (0, 5), (0, 6), (1, 3), (1, 5), (1, 6), (2, 3), (2, 4), (2, 6), (3, 4), (3, 5), (4, 5)]

-- The five-cycle around a variable: corner 0 is any port with a negative literal on the variable,
-- corner 1 any port with a positive one, and corners 7, 8, 9 are kinds.
private def pentagon : List (ℕ × ℕ) := [(0, 8), (0, 9), (1, 7), (1, 9), (7, 8)]

private theorem gadget_info : ∀ e ∈ gadget,
    e.1 < e.2 ∧ 3 ≤ e.2 ∧ e.2 ≤ 6 ∧ e.2 ≠ e.1 + 3 ∧ (e.2 = 6 → e.1 < 3) := by decide

private theorem pentagon_info : ∀ e ∈ pentagon, e.1 < e.2 ∧ 7 ≤ e.2 := by decide

section Graph

-- Literal `t` of clause `j` is on the variable `var t j`, and it is negative when `neg j` holds.
variable (var : ℕ → ℕ → ℕ) (neg : ℕ → Bool)

-- The variable around which a port or a vertex of a variable lies, and its corner there.
private def site (r j : ℕ) : ℕ := if r < 3 then var r j else j

private def corner (r j : ℕ) : ℕ := if r < 3 then if neg j then 0 else 1 else r

-- Edges from the lower kind to the higher one: between clauses and variables, inside a clause, and
-- around a variable.
private def Arc (r j s i : ℕ) : Prop :=
  (3 ≤ r ∧ r ≤ 6 ∧ 7 ≤ s) ∨ (j = i ∧ (r, s) ∈ gadget) ∨
    (site var r j = site var s i ∧ (corner neg r j, corner neg s i) ∈ pentagon)

private instance instDecidableArc (r j s i : ℕ) : Decidable (Arc var neg r j s i) := by
  unfold Arc; infer_instance

private abbrev Link (p q : ℕ) : Prop := Arc var neg (p % 10) (p / 10) (q % 10) (q / 10)

variable {var neg}

private theorem corner_info {r j s i : ℕ} (h : (corner neg r j, corner neg s i) ∈ pentagon) :
    r < s ∧ 7 ≤ s := by
  have := pentagon_info _ h
  unfold corner at this
  split_ifs at this <;> omega

private theorem Arc.info {r j s i : ℕ} (h : Arc var neg r j s i) : r < s ∧ 3 ≤ s := by
  rcases h with h | h | h
  · omega
  · have := gadget_info _ h.2; omega
  · have := corner_info h.2; omega

private theorem Arc.port {t j s : ℕ} (ht : t < 3) (hs : s = 9 ∨ s = if neg j then 8 else 7) :
    Arc var neg t j s (var t j) := by
  right; right
  rcases hs with rfl | rfl <;> cases h : neg j <;> simp [site, corner, ht, h, pentagon]

/-! ### No induced path on six vertices -/

private theorem arc_clause {r j s i : ℕ} (hs : s < 7) :
    Arc var neg r j s i ↔ j = i ∧ (r, s) ∈ gadget := by
  refine ⟨?_, fun h => .inr (.inl h)⟩
  rintro (h | h | h)
  · omega
  · exact h
  · have := corner_info h.2; omega

private theorem arc_variable {r j s i : ℕ} (hr : 3 ≤ r → 6 < r) (hs : 3 ≤ s → 6 < s) :
    Arc var neg r j s i ↔
      site var r j = site var s i ∧ (corner neg r j, corner neg s i) ∈ pentagon := by
  refine ⟨?_, fun h => .inr (.inr h)⟩
  rintro (h | h | h)
  · omega
  · have := gadget_info _ h.2; omega
  · exact h

private def Meet (T : List (ℕ × ℕ)) (r s : ℕ) : Prop := (r, s) ∈ T ∨ (s, r) ∈ T

private instance instDecidableMeet (T : List (ℕ × ℕ)) (r s : ℕ) : Decidable (Meet T r s) :=
  inferInstanceAs (Decidable (_ ∨ _))

-- Let adjacency mean equal places `c` and kinds `k` that meet in the table `T`. A path stays at one
-- place, so the check `hT` of `T` excludes an induced path on five vertices.
private theorem trace {T : List (ℕ × ℕ)}
    (hT : ∀ a b : Fin 10, Meet T a b → ∀ c : Fin 10, Meet T b c ∧ ¬ Meet T a c →
      ∀ d : Fin 10, Meet T c d ∧ ¬ Meet T a d ∧ ¬ Meet T b d → ∀ e : Fin 10,
        ¬ (Meet T d e ∧ ¬ Meet T a e ∧ ¬ Meet T b e ∧ ¬ Meet T c e))
    {c k : Fin 6 → ℕ} (hk : ∀ i, k i < 10)
    (h : ∀ i j : Fin 6, (i.val + 1 = j.val ∨ j.val + 1 = i.val) ↔
      (c i = c j ∧ (k i, k j) ∈ T) ∨ (c j = c i ∧ (k j, k i) ∈ T)) : False := by
  have step (i j : Fin 6) (hij : i.val + 1 = j.val) : c i = c j ∧ Meet T (k i) (k j) :=
    ((h i j).mp (.inl hij)).elim (.imp_right .inl) (fun h => ⟨h.1.symm, .inr h.2⟩)
  have far (i j : Fin 6) (hij : i.val + 1 < j.val) (hc : c i = c j) : ¬ Meet T (k i) (k j) :=
    fun hm => absurd ((h i j).mpr (hm.imp (⟨hc, ·⟩) (⟨hc.symm, ·⟩))) (by omega)
  have e₁ := step 0 1 rfl
  have e₂ := step 1 2 rfl
  have e₃ := step 2 3 rfl
  have e₄ := step 3 4 rfl
  exact hT ⟨_, hk 0⟩ ⟨_, hk 1⟩ e₁.2 ⟨_, hk 2⟩ ⟨e₂.2, far 0 2 (by decide) (by omega)⟩
    ⟨_, hk 3⟩ ⟨e₃.2, far 0 3 (by decide) (by omega), far 1 3 (by decide) (by omega)⟩
    ⟨_, hk 4⟩ ⟨e₄.2, far 0 4 (by decide) (by omega), far 1 4 (by decide) (by omega),
      far 2 4 (by decide) (by omega)⟩

-- A triangle or hub vertex is joined to all vertices of variables. If the path has vertices of both
-- sorts, they are at most three in a row, so two of the other vertices are adjacent ports, but no
-- two ports are joined. Otherwise `trace` applies, inside a clause or around a variable.
private theorem no_path {f : Fin 6 → ℕ}
    (h : ∀ i j : Fin 6, (i.val + 1 = j.val ∨ j.val + 1 = i.val) ↔
      Link var neg (f i) (f j) ∨ Link var neg (f j) (f i)) : False := by
  have hf (i : Fin 6) : f i % 10 < 10 := Nat.mod_lt _ (by decide)
  by_cases hU : ∃ i, 3 ≤ f i % 10 ∧ f i % 10 ≤ 6
  · by_cases hB : ∃ j, 7 ≤ f j % 10
    · obtain ⟨i, hi⟩ := hU
      obtain ⟨j, hj⟩ := hB
      have join (i j : Fin 6) (hi : 3 ≤ f i % 10 ∧ f i % 10 ≤ 6) (hj : 7 ≤ f j % 10) :
          i.val + 1 = j.val ∨ j.val + 1 = i.val := (h i j).mpr (.inl (.inl ⟨hi.1, hi.2, hj⟩))
      have port (i j : Fin 6) (hij : i.val + 1 = j.val) : 3 ≤ f i % 10 ∨ 3 ≤ f j % 10 :=
        ((h i j).mp (.inl hij)).symm.imp (·.info.2) (·.info.2)
      obtain ⟨a, ha, ha'⟩ : ∃ a : Fin 6, a.val ≤ 1 ∧ 3 ≤ f a % 10 :=
        (port 0 1 rfl).elim (⟨0, by decide, ·⟩) (⟨1, by decide, ·⟩)
      obtain ⟨b, hb, hb'⟩ : ∃ b : Fin 6, 4 ≤ b.val ∧ 3 ≤ f b % 10 :=
        (port 4 5 rfl).elim (⟨4, by decide, ·⟩) (⟨5, by decide, ·⟩)
      grind
    · push Not at hB
      exact trace (by decide +kernel) hf fun i j =>
        (h i j).trans (or_congr (arc_clause (hB j)) (arc_clause (hB i)))
  · push Not at hU
    refine trace (by decide +kernel) (fun i => ?_) fun i j =>
      (h i j).trans (or_congr (arc_variable (hU i) (hU j)) (arc_variable (hU j) (hU i)))
    have := hf i
    unfold corner
    split_ifs <;> omega

/-! ### Colorings -/

-- The color of a vertex for an assignment `val` in which literal `pick j` of clause `j` is true.
variable (var neg) in
private def shade (val : ℕ → Bool) (pick : ℕ → ℕ) (r j : ℕ) : ℕ :=
  if r < 3 then if val (var r j) = neg j then r + 2 else 1
  else if r < 6 then r - 1
  else if r = 6 then pick j + 2
  else if r = 9 then 0
  else if val j = decide (r = 7) then 0 else 1

private theorem shade_lt {val : ℕ → Bool} {pick : ℕ → ℕ} (hp : ∀ j, pick j < 3) (r j : ℕ) :
    shade var neg val pick r j < 5 := by
  have := hp j
  unfold shade
  split_ifs <;> omega

private theorem shade_ne {val : ℕ → Bool} {pick : ℕ → ℕ}
    (hp : ∀ j, pick j < 3 ∧ val (var (pick j) j) ≠ neg j) {r j s i : ℕ} (hs : s < 10)
    (h : Arc var neg r j s i) : shade var neg val pick r j ≠ shade var neg val pick s i := by
  rcases h with ⟨h₁, h₂, h₃⟩ | ⟨rfl, h⟩ | ⟨h₁, h₂⟩
  · unfold shade; split_ifs <;> omega
  · have := gadget_info _ h
    have := hp j
    simp only [shade]
    grind
  · obtain ⟨-, h₃⟩ := corner_info h₂
    obtain rfl | rfl | rfl : s = 7 ∨ s = 8 ∨ s = 9 := by omega
    all_goals
      simp [pentagon, site, corner] at h₁ h₂
      simp only [shade]
      grind

-- Five distinct colors are all the colors.
private theorem five : ∀ a b : Fin 5, a ≠ b → ∀ c, a ≠ c ∧ b ≠ c → ∀ l, a ≠ l ∧ b ≠ l ∧ c ≠ l →
    ∀ d, a ≠ d ∧ b ≠ d ∧ c ≠ d ∧ l ≠ d → ∀ x, x ≠ l → x ≠ d → x = a ∨ x = b ∨ x = c := by
  decide +kernel

-- In a 5-coloring, let a variable be true when its positive literal has the color of its reference
-- vertex. Then every clause has a true literal: otherwise each port has the color of the triangle
-- vertex that it is not joined to, and the hub is joined to vertices of all five colors.
private theorem true_literal {Q : ℕ} {g : ℕ → ℕ → Fin 5}
    (hg : ∀ {r j s i}, s < 10 → j < Q → i < Q → Arc var neg r j s i → g r j ≠ g s i)
    {j : ℕ} (hj : j < Q) (hv : ∀ t < 3, var t j < Q) :
    ∃ t < 3, decide (g 7 (var t j) = g 9 (var t j)) ≠ neg j := by
  by_contra! hc
  let l := if neg j then 8 else 7
  have hl : 7 ≤ l ∧ l < 10 := by simp only [l]; split <;> decide
  have ne : ∀ e ∈ gadget, g e.1 j ≠ g e.2 j := fun e he =>
    hg (by have := gadget_info _ he; omega) hj hj (.inr (.inl ⟨rfl, he⟩))
  have join {r s t : ℕ} (hr : 3 ≤ r ∧ r ≤ 6) (hs : 7 ≤ s ∧ s < 10) (ht : t < 3) :
      g r j ≠ g s (var t j) := hg hs.2 hj (hv t ht) (.inl ⟨hr.1, hr.2, hs.1⟩)
  -- Only the colors of the triangle differ from those of a false literal and its reference vertex.
  have rest {t : ℕ} (ht : t < 3) {x : Fin 5} (hx : x ≠ g l (var t j)) (hx' : x ≠ g 9 (var t j)) :
      x = g 3 j ∨ x = g 4 j ∨ x = g 5 j := by
    have h₇ : g 7 (var t j) ≠ g 8 (var t j) :=
      hg (by decide) (hv t ht) (hv t ht) (.inr (.inr ⟨rfl, by simp [corner, pentagon]⟩))
    have h : g l (var t j) ≠ g 9 (var t j) := by
      cases hn : neg j
      · simpa [l, hn] using hc t ht
      · have : g 7 (var t j) = g 9 (var t j) := by simpa [hn] using hc t ht
        simpa [l, hn, ← this] using h₇.symm
    exact five _ _ (ne (3, 4) (by decide)) _ ⟨ne (3, 5) (by decide), ne (4, 5) (by decide)⟩
      _ ⟨join (by decide) hl ht, join (by decide) hl ht, join (by decide) hl ht⟩
      _ ⟨join (by decide) (by decide) ht, join (by decide) (by decide) ht,
        join (by decide) (by decide) ht, h⟩ x hx hx'
  have port {t : ℕ} (ht : t < 3) := rest ht (x := g t j)
    (hg hl.2 hj (hv t ht) (.port ht (.inr rfl))) (hg (by decide) hj (hv t ht) (.port ht (.inl rfl)))
  have h₀ := port (t := 0) (by decide)
  have h₁ := port (t := 1) (by decide)
  have h₂ := port (t := 2) (by decide)
  have hub := rest (t := 0) (by decide) (x := g 6 j) (join (by decide) hl (by decide))
    (join (by decide) (by decide) (by decide))
  simp only [gadget, List.forall_mem_cons] at ne
  grind

end Graph

/-! ### 3-colorings as assignments -/

section Source

-- Index `j = 3 * (L * u + v) + k` names the clause of `(u, v, k)`, and variable `3 * u + k` says
-- that `u` has color `k`. The literals of a clause are negative when `(u, v)` is an edge. Variables
-- from `3 * L` on occur in no clause.
variable (L : ℕ) (es : List (ℕ × ℕ))

private def isEdge (j : ℕ) : Bool := decide ((j / 3 / L, j / 3 % L) ∈ es)

private def litVar (t j : ℕ) : ℕ :=
  if isEdge L es j then 3 * (if t = 0 then j / 3 / L else j / 3 % L) + j % 3
  else 3 * (j / 3 / L) + t

private def size : ℕ := 3 * (L * L)

variable {L es}

private theorem litVar_lt {t j : ℕ} (hj : j < size L) (ht : t < 3) : litVar L es t j < size L := by
  have hj' : j / 3 < L * L := by unfold size at hj; omega
  have hL : 0 < L := Nat.pos_of_ne_zero (by rintro rfl; simp at hj')
  have hu : j / 3 / L < L := Nat.div_lt_of_lt_mul hj'
  have hv : j / 3 % L < L := Nat.mod_lt _ hL
  have : L ≤ L * L := Nat.le_mul_of_pos_left _ hL
  unfold litVar size
  split_ifs <;> omega

private theorem exists_assignment {c : ℕ → Fin 3} (hc : ColProper c es) :
    ∃ val : ℕ → Bool, ∀ j, ∃ t < 3, val (litVar L es t j) ≠ isEdge L es j := by
  refine ⟨fun i => decide ((c (i / 3)).val = i % 3), fun j => ?_⟩
  have digits (u : ℕ) {k : ℕ} (hk : k < 3) : (3 * u + k) / 3 = u ∧ (3 * u + k) % 3 = k := by omega
  have hj : j % 3 < 3 := Nat.mod_lt _ (by decide)
  cases h : isEdge L es j
  · exact ⟨c (j / 3 / L), (c _).isLt, by simp [litVar, h, digits _ (c _).isLt]⟩
  · have hne := hc (j / 3 / L, j / 3 % L) (by simpa [isEdge] using h)
    by_cases hk : (c (j / 3 / L)).val = j % 3
    · refine ⟨1, by decide, ?_⟩
      simpa [litVar, h, digits _ hj] using fun h' => hne (Fin.ext (hk.trans h'.symm))
    · exact ⟨0, by decide, by simpa [litVar, h, digits _ hj] using hk⟩

private theorem exists_colProper (hb : ∀ e ∈ es, e.1 < L ∧ e.2 < L ∧ e.1 ≠ e.2)
    {val : ℕ → Bool} (h : ∀ j < size L, ∃ t < 3, val (litVar L es t j) ≠ isEdge L es j) :
    ∃ c, ColProper c es := by
  have index {u v k : ℕ} (hu : u < L) (hv : v < L) (hk : k < 3) :
      ∃ j < size L, j / 3 / L = u ∧ j / 3 % L = v ∧ j % 3 = k := by
    have hj : (3 * (v + L * u) + k) / 3 = v + L * u := by omega
    refine ⟨3 * (v + L * u) + k, ?_, ?_, ?_, by omega⟩
    · have := Nat.mul_le_mul_left L (show u + 1 ≤ L from hu)
      rw [Nat.mul_add_one] at this
      unfold size
      omega
    · rw [hj, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hv, Nat.zero_add]
    · rw [hj, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
  have color (u : ℕ) : ∃ k : Fin 3, u < L → val (3 * u + k) = true := by
    by_cases hu : u < L
    · obtain ⟨j, hj, h₁, h₂, -⟩ := index hu hu (show 0 < 3 by decide)
      obtain ⟨t, ht, hv⟩ := h j hj
      have : isEdge L es j = false := by
        simpa [isEdge, h₁, h₂] using fun h' => (hb _ h').2.2 rfl
      exact ⟨⟨t, ht⟩, fun _ => by simpa [litVar, this, h₁] using hv⟩
    · exact ⟨0, fun h => (hu h).elim⟩
  choose c hc using color
  refine ⟨c, fun e he heq => ?_⟩
  obtain ⟨hu, hv, -⟩ := hb e he
  obtain ⟨j, hj, h₁, h₂, h₃⟩ := index hu hv (c e.1).isLt
  obtain ⟨t, -, ht⟩ := h j hj
  have : isEdge L es j = true := by simpa [isEdge, h₁, h₂] using he
  have hu := hc _ hu
  have hv := hc _ hv
  rw [← heq] at hv
  simp only [litVar, this, h₁, h₂, h₃, ite_true] at ht
  split at ht <;> simp_all

/-! ### The instance -/

variable (L es) in
private def edges : List (ℕ × ℕ) :=
  (List.range (10 * size L) ×ˢ List.range (10 * size L)).filter fun e =>
    decide (Link (litVar L es) (isEdge L es) e.1 e.2)

variable (L es) in
private def output : GraphColoringInstance := (10 * size L, edges L es, 5)

private theorem mem_edges {p q : ℕ} : (p, q) ∈ edges L es ↔
    (p < 10 * size L ∧ q < 10 * size L) ∧ Link (litVar L es) (isEdge L es) p q := by
  simp [edges, List.mem_filter]

private theorem adj_iff (p q : Fin (10 * size L)) : (Graph (output L es)).Adj p q ↔
    Link (litVar L es) (isEdge L es) p q ∨ Link (litVar L es) (isEdge L es) q p := by
  change (edgeGraph (10 * size L) (edges L es)).Adj p q ↔ _
  rw [edgeGraph, SimpleGraph.fromRel_adj, mem_edges, mem_edges]
  refine ⟨fun h => h.2.imp And.right And.right, fun h => ⟨?_, h.imp (⟨⟨p.2, q.2⟩, ·⟩)
    (⟨⟨q.2, p.2⟩, ·⟩)⟩⟩
  rintro rfl
  exact h.elim (·.info.1.false) (·.info.1.false)

private theorem wellFormed_output : WellFormed (output L es) := by
  refine ⟨⟨(List.nodup_range.product List.nodup_range).filter _, fun e he => ?_⟩, rfl, ?_⟩
  · obtain ⟨⟨h₁, h₂⟩, h⟩ := mem_edges.mp he
    refine ⟨h₁, h₂, fun heq => ?_, fun h' => h.info.1.asymm (mem_edges.mp h').2.info.1⟩
    rw [heq] at h
    exact h.info.1.false
  · rintro ⟨f⟩
    exact no_path (f := fun i => (f i).val) fun i j =>
      SimpleGraph.pathGraph_adj.symm.trans (f.map_adj_iff.symm.trans (adj_iff _ _))

private theorem colorable_output (hb : ∀ e ∈ es, e.1 < L ∧ e.2 < L ∧ e.1 ≠ e.2) :
    (Graph (output L es)).Colorable 5 ↔ ∃ c, ColProper c es := by
  constructor
  · rintro ⟨C⟩
    let g (r j : ℕ) : Fin 5 := if h : 10 * j + r < 10 * size L then C ⟨10 * j + r, h⟩ else 0
    refine exists_colProper hb (val := fun i => decide (g 7 i = g 9 i)) fun j hj =>
      true_literal (var := litVar L es) ?_ hj fun t ht => litVar_lt hj ht
    intro r j s i hs hj hi h
    have hr := h.info.1
    have h₁ : 10 * j + r < 10 * size L := by omega
    have h₂ : 10 * i + s < 10 * size L := by omega
    simp only [g, h₁, h₂, dite_true]
    refine C.valid ((adj_iff _ _).mpr (.inl ?_))
    have e₁ : (10 * j + r) % 10 = r ∧ (10 * j + r) / 10 = j := by omega
    have e₂ : (10 * i + s) % 10 = s ∧ (10 * i + s) / 10 = i := by omega
    simpa only [Link, e₁, e₂] using h
  · rintro ⟨c, hc⟩
    obtain ⟨val, hv⟩ := exists_assignment (L := L) hc
    choose pick hp using hv
    refine ⟨SimpleGraph.Coloring.mk (fun p => ⟨shade (litVar L es) (isEdge L es) val pick
      (p.val % 10) (p.val / 10), shade_lt (fun j => (hp j).1) _ _⟩) ?_⟩
    intro p q h heq
    have heq := congrArg Fin.val heq
    rcases (adj_iff p q).mp h with h | h
    · exact shade_ne hp (Nat.mod_lt _ (by decide)) h heq
    · exact shade_ne hp (Nat.mod_lt _ (by decide)) h heq.symm

end Source

/-! ### Polynomial time -/

open PolyRaw (fst snd pair const)

section Poly

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem polyAnd {P Q : α → Prop} [DecidablePred P] [DecidablePred Q]
    (hP : PolyRaw fun a => decide (P a)) (hQ : PolyRaw fun a => decide (Q a)) :
    PolyRaw fun a => decide (P a ∧ Q a) :=
  (PolyRaw.boolOp (· && ·) hP hQ).congr fun _ => (Bool.decide_and ..).symm

private theorem polyOr {P Q : α → Prop} [DecidablePred P] [DecidablePred Q]
    (hP : PolyRaw fun a => decide (P a)) (hQ : PolyRaw fun a => decide (Q a)) :
    PolyRaw fun a => decide (P a ∨ Q a) :=
  (PolyRaw.boolOp (· || ·) hP hQ).congr fun _ => (Bool.decide_or ..).symm

private theorem polyFilter {h : α → List β} {P : α → β → Bool} (hh : PolyRaw h)
    (hP : PolyRaw fun p : α × β => P p.1 p.2) : PolyRaw fun a => (h a).filter (P a) := by
  refine (PolyRaw.listFlatMap (f := fun a b => if P a b then [b] else []) hh
    (hP.ite snd.singleton .nil)).congr fun a => ?_
  induction h a with
  | nil => rfl
  | cons b l ih => rw [List.flatMap_cons, ih, List.filter_cons]; split <;> rfl

variable {f g : α → ℕ}

private theorem polyEq (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw fun a => decide (f a = g a) :=
  (hf.pair hg).comp .natEq

private theorem polyLe (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw fun a => decide (f a ≤ g a) :=
  (hf.pair hg).comp BinaryNatArith.natLe_raw

private theorem polyMod (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw fun a => f a % g a :=
  (hf.pair hg).comp BinaryNatArith.natMod_raw

private theorem polyMem {h : α → List (ℕ × ℕ)} (hh : PolyRaw h) (hf : PolyRaw f)
    (hg : PolyRaw g) : PolyRaw fun a => decide ((f a, g a) ∈ h a) := by
  have hm := polyFilter (P := fun a e => decide (e.1 = f a ∧ e.2 = g a)) hh
    (polyAnd (polyEq (snd.comp fst) (fst.comp hf)) (polyEq (snd.comp snd) (fst.comp hg)))
  refine (polyLe (const 1) (hm.comp .length)).congr fun a => ?_
  rw [decide_eq_decide, Nat.one_le_iff_ne_zero, ne_eq, List.length_eq_zero_iff,
    List.filter_eq_nil_iff]
  simp

variable {L r j s i : α → ℕ} {es : α → List (ℕ × ℕ)}

private theorem polyIsEdge (hL : PolyRaw L) (he : PolyRaw es) (hj : PolyRaw j) :
    PolyRaw fun a => isEdge (L a) (es a) (j a) :=
  polyMem he ((hj.natDiv (const 3)).natDiv hL) (polyMod (hj.natDiv (const 3)) hL)

private theorem polySite (hL : PolyRaw L) (he : PolyRaw es) (hr : PolyRaw r) (hj : PolyRaw j) :
    PolyRaw fun a => site (litVar (L a) (es a)) (r a) (j a) := by
  have hu := (hj.natDiv (const 3)).natDiv hL
  have hv := polyMod (hj.natDiv (const 3)) hL
  refine ((polyLe hr (const 2)).ite ((polyIsEdge hL he hj).ite
    (((const 3).natMul ((polyEq hr (const 0)).ite hu hv)).natAdd (polyMod hj (const 3)))
    (((const 3).natMul hu).natAdd hr)) hj).congr fun a => ?_
  simp [site, litVar, Nat.lt_succ_iff]

private theorem polyCorner (hL : PolyRaw L) (he : PolyRaw es) (hr : PolyRaw r) (hj : PolyRaw j) :
    PolyRaw fun a => corner (isEdge (L a) (es a)) (r a) (j a) :=
  ((polyLe hr (const 2)).ite ((polyIsEdge hL he hj).ite (const 0) (const 1)) hr).congr fun a => by
    simp [corner, Nat.lt_succ_iff]

private theorem polyArc (hL : PolyRaw L) (he : PolyRaw es) (hr : PolyRaw r) (hj : PolyRaw j)
    (hs : PolyRaw s) (hi : PolyRaw i) : PolyRaw fun a =>
      decide (Arc (litVar (L a) (es a)) (isEdge (L a) (es a)) (r a) (j a) (s a) (i a)) := by
  have h₁ := polyAnd (polyLe (const 3) hr) (polyAnd (polyLe hr (const 6)) (polyLe (const 7) hs))
  have h₂ := polyAnd (polyEq hj hi) (polyMem (const gadget) hr hs)
  have h₃ := polyAnd (polyEq (polySite hL he hr hj) (polySite hL he hs hi))
    (polyMem (const pentagon) (polyCorner hL he hr hj) (polyCorner hL he hs hi))
  exact (polyOr h₁ (polyOr h₂ h₃)).congr fun a => decide_eq_decide.mpr Iff.rfl

end Poly

-- The length of the first component is the bound `L`, so ranges up to `10 * size L` are short.
private theorem polyOutput :
    PolyRaw fun a : List Bool × GraphColoringInstance => output a.1.length a.2.2.1 := by
  have hL := (fst (α := List Bool) (β := GraphColoringInstance)).comp .length
  have he := (PolyRaw.snd_snd (β := List Bool) (γ := ℕ) (δ := List (ℕ × ℕ) × ℕ)).comp fst
  have hN := (const 10).natMul ((const 3).natMul (hL.natMul hL))
  have hr := hN.range (30 * Polynomial.X ^ 2) fun a => by
    have h : a.1.length ≤ (bitEncode a).length := by
      rw [PolyRaw.encode_prod, List.length_append, length_delimit, length_bitEncode_bits]
      omega
    have := Nat.mul_le_mul h h
    simp only [pow_two, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
    omega
  have hp := PolyRaw.listFlatMap (f := fun a p => (List.range (10 * size a.1.length)).map (p, ·))
    hr (PolyRaw.listMap (f := fun q e => (q.2, e)) (fst.comp hr) (pair (fst.comp snd) snd))
  have hp₁ := PolyRaw.snd_fst (β := List Bool × GraphColoringInstance) (γ := ℕ) (δ := ℕ)
  have hp₂ := PolyRaw.snd_snd (β := List Bool × GraphColoringInstance) (γ := ℕ) (δ := ℕ)
  exact hN.pair (pair (polyFilter hp (polyArc (fst.comp hL) (fst.comp he) (polyMod hp₁ (const 10))
    (hp₁.natDiv (const 10)) (polyMod hp₂ (const 10)) (hp₂.natDiv (const 10)))) (const 5))

private theorem length_encodeE (n : ℕ) {es : List (ℕ × ℕ)} (hne : ∀ e ∈ es, e.1 ≠ e.2) :
    n + 3 * es.length < (encodeE n es).length := by
  have h := List.length_nsmul_le_sum (es.map fun e => e.1 + (e.2 + 1 + 1)) 3 (by
    intro m hm
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
    have := hne e he
    omega)
  simp [encodeE, List.length_flatMap] at h ⊢
  omega

/-- **SAT reduces to 5-COLORABILITY OF P6-FREE GRAPHS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT4]; Huang (2016). -/
public theorem satDec_polyManyOneRed_fiveColorabilityP6Free :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec fiveColorabilityP6FreeDec := by
  obtain ⟨F, hF, henc⟩ := polyOutput
  -- The unary encoding of the source graph goes in front of the graph, as a bound.
  refine ⟨fun x => F (delimit (bitEncode (reduceCol x)) ++ convF (reduceCol x)),
    (isPolyTime_reduceCol.comp (polyPack KeyTheorems.PHCollapse.polyEncode isPolyTime_convF)).comp
      hF, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
  have hw := wellFormed_target (n := n) (es := es) fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have ht : ∀ e ∈ gad n es, e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 :=
    fun e he => ⟨(hw.2 e he).1, (hw.2 e he).2.1, (hw.2 e he).2.2.1⟩
  dsimp only
  rw [satDec_eq_col3Dec_reduceCol, hx, convF_encodeE, ← graphColoringDec_target hb,
    ← PolyRaw.encode_pair, henc, Bool.eq_iff_iff]
  simp only [GraphColoring.graphColoringDec, fiveColorabilityP6FreeDec, bitDecode_bitEncode,
    decide_eq_true_eq, hw, wellFormed_output, true_and]
  refine (colorable_iff_exists_colProper ht).trans (colorable_output fun e he => ?_).symm
  have := ht e he
  have := length_encodeE n fun e he => (hb e he).2.2
  omega

end MetaMathlibExt.Complexity.NPComplete.FiveColorabilityP6Free
