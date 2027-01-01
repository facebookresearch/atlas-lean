/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Approximation.VertexCover
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Covering edges online: both ends of each uncovered edge, within a factor 2; no rule does better

**Question.** The edges of a graph arrive one at a time, and each must be covered on arrival by
adding vertices to a cover that never shrinks. How large must such a cover be, compared with the
smallest vertex cover of the whole graph?

**Model.** A deterministic rule sees the earlier edges and the new one, and returns the vertices
it adds; it is valid when every edge has an end in the cover right after its arrival. The rule may
also add vertices before their edges arrive.

* `Rule`, `cover`, `Rule.IsValid`: the model.
* `bothEnds`, `cover_bothEnds`, `bothEnds_isValid`, `card_cover_bothEnds_le`: the rule of
  `Approximation.VertexCover` run edge by edge adds both ends of every edge not yet covered; it
  gives a cover at most twice as large as every vertex cover.
* `exists_two_mul_le_card_cover`: for every valid deterministic rule and every $n$, some edges
  with a vertex cover of $n$ vertices make the rule take at least $2n$ vertices.

**Reading.** The factor $2$ of taking both ends is the best factor of deterministic online rules.

## References

* M. Demange and V. Th. Paschos, *On-line vertex-covering*, Theoretical Computer Science 332
  (2005), 83–108.
* T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*, third
  edition, MIT Press (2009), Section 35.1.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Online.OnlineVertexCover

open Cslib.Algorithms.Lean.TimeM

/-! ### The model -/

/-- **Deterministic rule for covering edges online.** A rule receives the earlier edges and the new
edge, as pairs of vertices, and returns the finite set of vertices that it adds to its cover.

Source: introduced here. -/
abbrev Rule (V : Type*) := List (V × V) → V × V → Finset V

variable {V : Type*} [DecidableEq V]

/-- **Cover of a rule.** For a rule $\rho$ and a list $E$ of edges, the union of the sets of
vertices that $\rho$ adds when the edges of $E$ arrive in order, starting from the empty cover.

Source: introduced here. -/
def cover (ρ : Rule V) (E : List (V × V)) : Finset V :=
  (E.foldl (fun st e => (st.1 ++ [e], st.2 ∪ ρ st.1 e)) ([], ∅)).2

/-- **Valid rule.** A rule is valid when, for all earlier edges and every new edge, one end of the
new edge lies in the cover right after its arrival; this is asked on every input.

Source: introduced here. -/
def Rule.IsValid (ρ : Rule V) : Prop :=
  ∀ E e, e.1 ∈ cover ρ E ∪ ρ E e ∨ e.2 ∈ cover ρ E ∪ ρ E e

-- The run records the edges so far.
private theorem foldl_step_fst (ρ : Rule V) (E : List (V × V)) :
    (E.foldl (fun st e => (st.1 ++ [e], st.2 ∪ ρ st.1 e)) (([] : List (V × V)), ∅)).1 = E := by
  induction E using List.reverseRecOn with
  | nil => rfl
  | append_singleton E e ih => simp [List.foldl_append, ih]

-- One more edge adds the vertices the rule chooses for it.
private theorem cover_append_singleton (ρ : Rule V) (E : List (V × V)) (e : V × V) :
    cover ρ (E ++ [e]) = cover ρ E ∪ ρ E e := by
  unfold cover
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil, foldl_step_fst]

-- The cover never shrinks.
private theorem cover_subset_cover (ρ : Rule V) (E F : List (V × V)) :
    cover ρ E ⊆ cover ρ (E ++ F) := by
  induction F using List.reverseRecOn with
  | nil => simp
  | append_singleton F e ih =>
    rw [← List.append_assoc, cover_append_singleton]
    exact ih.trans Finset.subset_union_left

-- A valid rule covers each edge on arrival.
private theorem mem_cover_of_isValid {ρ : Rule V} (hρ : ρ.IsValid) (E : List (V × V))
    (e : V × V) : e.1 ∈ cover ρ (E ++ [e]) ∨ e.2 ∈ cover ρ (E ++ [e]) := by
  rw [cover_append_singleton]
  exact hρ E e

/-! ### Taking both ends -/

/-- **Taking both ends.** The rule that, for a new edge with no end in the cover that
APPROX-VERTEX-COVER returns on the earlier edges, adds both of its ends, and otherwise adds
nothing: the scan APPROX-VERTEX-COVER of Cormen, Leiserson, Rivest and Stein, Section 35.1, run
edge by edge.

Source: introduced here. -/
def bothEnds : Rule V := fun E e =>
  if e.1 ∈ (approxVertexCover E).ret ∨ e.2 ∈ (approxVertexCover E).ret then ∅ else {e.1, e.2}

-- The scan of `Approximation.VertexCover` on one more edge.
private theorem ret_scan_append_singleton (C : Finset V) (E : List (V × V)) (e : V × V) :
    (vertexCoverScan C (E ++ [e])).ret =
      if e.1 ∈ (vertexCoverScan C E).ret ∨ e.2 ∈ (vertexCoverScan C E).ret then
        (vertexCoverScan C E).ret
      else insert e.1 (insert e.2 (vertexCoverScan C E).ret) := by
  induction E generalizing C with
  | nil =>
    obtain ⟨u, v⟩ := e
    by_cases h : u ∈ C ∨ v ∈ C <;> simp [vertexCoverScan, h]
  | cons f E ih =>
    obtain ⟨u, v⟩ := f
    by_cases h : u ∈ C ∨ v ∈ C <;> simp only [List.cons_append, vertexCoverScan, h] <;> simp [ih]

/-- **Taking both ends is APPROX-VERTEX-COVER run edge by edge.** For every list $E$ of edges, the
cover of the rule that takes both ends of every edge not yet covered is the cover that
APPROX-VERTEX-COVER returns on $E$.

Source: derived here. -/
theorem cover_bothEnds (E : List (V × V)) : cover bothEnds E = (approxVertexCover E).ret := by
  induction E using List.reverseRecOn with
  | nil => simp [cover, approxVertexCover, vertexCoverScan]
  | append_singleton E e ih =>
    rw [cover_append_singleton, ih]
    simp only [approxVertexCover, bothEnds] at *
    rw [ret_scan_append_singleton]
    split_ifs with h
    · simp [h]
    · ext a; simp [h]

/-- **Taking both ends covers every edge on arrival.** The rule that takes both ends of every edge
not yet covered is valid.

Source: derived here. -/
theorem bothEnds_isValid : (bothEnds : Rule V).IsValid := by
  intro E e
  rw [← cover_append_singleton, cover_bothEnds]
  simp only [approxVertexCover]
  rw [ret_scan_append_singleton]
  split_ifs with h
  · exact h
  · simp

/-- **For edges with distinct ends, taking both ends of every edge not yet covered gives a cover at
most twice as large as every vertex cover.** Let $E$ be a list of edges with distinct ends and $D$ a
finite set of vertices that contains an end of every edge of $E$. Then the cover of the rule that
takes both ends of every edge not yet covered has at most $2|D|$ vertices.

Source: T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
third edition, Theorem 35.1, for APPROX-VERTEX-COVER; its online reading is derived here. -/
theorem card_cover_bothEnds_le {E : List (V × V)} (hE : ∀ e ∈ E, e.1 ≠ e.2) {D : Finset V}
    (hD : ∀ e ∈ E, e.1 ∈ D ∨ e.2 ∈ D) : (cover bothEnds E).card ≤ 2 * D.card := by
  let G : SimpleGraph V := SimpleGraph.fromRel fun a b => (a, b) ∈ E
  have hsound : ∀ e ∈ E, G.Adj e.1 e.2 := fun e he =>
    (SimpleGraph.fromRel_adj _ _ _).2 ⟨hE e he, Or.inl (by simpa using he)⟩
  have hcov : G.IsVertexCover (D : Set V) := by
    intro v w hvw
    rcases ((SimpleGraph.fromRel_adj _ _ _).1 hvw).2 with h | h
    · simpa using hD _ h
    · simpa [or_comm] using hD _ h
  have h := card_approxVertexCover_le_two_mul G E hsound _ hcov
  rw [Set.encard_coe_eq_coe_finsetCard, ← cover_bothEnds] at h
  exact_mod_cast h

/-! ### No rule does better -/

-- The first edge of gadget `i`.
private def firstEdge (i : ℕ) : ℕ × ℕ := (3 * i, 3 * i + 1)

-- The end of the first edge of gadget `i` that the second edge uses: the second end when the rule
-- holds the first, and the first end otherwise.
private noncomputable def freeEnd (ρ : Rule ℕ) (E : List (ℕ × ℕ)) (i : ℕ) : ℕ :=
  open Classical in if 3 * i ∈ cover ρ (E ++ [firstEdge i]) then 3 * i + 1 else 3 * i

-- The two edges of gadget `i`, after the edges `E`.
private noncomputable def gadget (ρ : Rule ℕ) (E : List (ℕ × ℕ)) (i : ℕ) : List (ℕ × ℕ) :=
  [firstEdge i, (freeEnd ρ E i, 3 * i + 2)]

-- The edges of the first `n` gadgets.
private noncomputable def edgesUpTo (ρ : Rule ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | i + 1 => edgesUpTo ρ i ++ gadget ρ (edgesUpTo ρ i) i

-- The vertices of gadget `i`.
private def block (i : ℕ) : Finset ℕ := {3 * i, 3 * i + 1, 3 * i + 2}

-- After gadget `i`, the cover holds two vertices of the gadget.
private theorem two_le_card_block {ρ : Rule ℕ} (hρ : ρ.IsValid) (E : List (ℕ × ℕ)) (i : ℕ) :
    2 ≤ ((cover ρ (E ++ gadget ρ E i)).filter (· ∈ block i)).card := by
  classical
  have h1 := mem_cover_of_isValid hρ E (firstEdge i)
  have hE2 : E ++ gadget ρ E i = (E ++ [firstEdge i]) ++ [(freeEnd ρ E i, 3 * i + 2)] := by
    simp [gadget]
  have h2 := mem_cover_of_isValid hρ (E ++ [firstEdge i]) (freeEnd ρ E i, 3 * i + 2)
  rw [← hE2] at h2
  have hsub := cover_subset_cover ρ (E ++ [firstEdge i]) [(freeEnd ρ E i, 3 * i + 2)]
  rw [← hE2] at hsub
  simp only [firstEdge] at h1
  -- Two distinct vertices of the gadget in the cover.
  obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b, a ≠ b ∧ (a ∈ block i ∧ a ∈ cover ρ (E ++ gadget ρ E i)) ∧
      (b ∈ block i ∧ b ∈ cover ρ (E ++ gadget ρ E i)) := by
    by_cases hc : 3 * i ∈ cover ρ (E ++ [firstEdge i])
    · have hf : freeEnd ρ E i = 3 * i + 1 := by simp [freeEnd, hc]
      rw [hf] at h2
      rcases h2 with h2 | h2
      · exact ⟨3 * i, 3 * i + 1, by omega, ⟨by simp [block], hsub hc⟩, ⟨by simp [block], h2⟩⟩
      · exact ⟨3 * i, 3 * i + 2, by omega, ⟨by simp [block], hsub hc⟩, ⟨by simp [block], h2⟩⟩
    · have hf : freeEnd ρ E i = 3 * i := by simp [freeEnd, hc]
      have hc' : 3 * i + 1 ∈ cover ρ (E ++ [firstEdge i]) := h1.resolve_left hc
      rw [hf] at h2
      rcases h2 with h2 | h2
      · exact ⟨3 * i + 1, 3 * i, by omega, ⟨by simp [block], hsub hc'⟩, ⟨by simp [block], h2⟩⟩
      · exact ⟨3 * i + 1, 3 * i + 2, by omega, ⟨by simp [block], hsub hc'⟩, ⟨by simp [block], h2⟩⟩
  calc 2 = ({a, b} : Finset ℕ).card := (Finset.card_pair hab).symm
    _ ≤ _ := Finset.card_le_card fun x hx => by
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact Finset.mem_filter.2 ⟨ha.2, ha.1⟩
        · rw [Finset.mem_singleton] at hx; subst hx; exact Finset.mem_filter.2 ⟨hb.2, hb.1⟩

-- The edges of the first `n` gadgets start with those of every earlier gadget.
private theorem edgesUpTo_prefix (ρ : Rule ℕ) {i n : ℕ} (hin : i < n) :
    ∃ F, edgesUpTo ρ n = edgesUpTo ρ i ++ gadget ρ (edgesUpTo ρ i) i ++ F := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hin with h | rfl
    · obtain ⟨F, hF⟩ := ih h
      exact ⟨F ++ gadget ρ (edgesUpTo ρ n) n, by rw [edgesUpTo, hF]; simp⟩
    · exact ⟨[], by simp [edgesUpTo]⟩

-- Every edge of the first `n` gadgets lies in one of them.
private theorem mem_edgesUpTo (ρ : Rule ℕ) {n : ℕ} {e : ℕ × ℕ} (he : e ∈ edgesUpTo ρ n) :
    ∃ i < n, e ∈ gadget ρ (edgesUpTo ρ i) i := by
  induction n with
  | zero => simp [edgesUpTo] at he
  | succ n ih =>
    rw [edgesUpTo, List.mem_append] at he
    rcases he with he | he
    · obtain ⟨i, hi, h⟩ := ih he
      exact ⟨i, by omega, h⟩
    · exact ⟨n, by omega, he⟩

-- The end used by the second edge of gadget `i` lies in the gadget's first edge.
private theorem freeEnd_mem (ρ : Rule ℕ) (E : List (ℕ × ℕ)) (i : ℕ) :
    freeEnd ρ E i = 3 * i ∨ freeEnd ρ E i = 3 * i + 1 := by
  unfold freeEnd
  split_ifs <;> simp

/-- **For every deterministic rule and every n, some edges with a vertex cover of n vertices make
the rule take at least 2n vertices.** Let $\rho$ be a valid deterministic rule and $n \ge 0$.
For $i < n$, the edge $\{3i, 3i + 1\}$ arrives; then the edge $\{y, 3i + 2\}$, with $y = 3i + 1$
if the cover holds $3i$ and $y = 3i$ otherwise. These edges have distinct ends and the vertex cover
of the $n$ vertices $y$, while the cover of the rule holds two vertices of each gadget
$\{3i, 3i + 1, 3i + 2\}$; this count also covers the vertices that the rule adds before their
edges arrive. So the rule takes at least $2n$ vertices.

Source: M. Demange and V. Th. Paschos, *On-line vertex-covering*, Theoretical Computer Science
332 (2005), in substance. -/
theorem exists_two_mul_le_card_cover (ρ : Rule ℕ) (hρ : ρ.IsValid) (n : ℕ) :
    ∃ E : List (ℕ × ℕ), (∀ e ∈ E, e.1 ≠ e.2) ∧
      (∃ D : Finset ℕ, D.card = n ∧ ∀ e ∈ E, e.1 ∈ D ∨ e.2 ∈ D) ∧
      2 * n ≤ (cover ρ E).card := by
  classical
  refine ⟨edgesUpTo ρ n, fun e he => ?_, ⟨(Finset.range n).image fun i =>
    freeEnd ρ (edgesUpTo ρ i) i, ?_, fun e he => ?_⟩, ?_⟩
  · obtain ⟨i, -, h⟩ := mem_edgesUpTo ρ he
    simp only [gadget, firstEdge, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · simp
    · rcases freeEnd_mem ρ (edgesUpTo ρ i) i with h | h <;> simp only [h] <;> omega
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a _ b _ hab
    simp only at hab
    rcases freeEnd_mem ρ (edgesUpTo ρ a) a with h | h <;>
      rcases freeEnd_mem ρ (edgesUpTo ρ b) b with h' | h' <;> rw [h, h'] at hab <;> omega
  · obtain ⟨i, hi, h⟩ := mem_edgesUpTo ρ he
    have hy : freeEnd ρ (edgesUpTo ρ i) i ∈ (Finset.range n).image fun i =>
        freeEnd ρ (edgesUpTo ρ i) i := Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, rfl⟩
    simp only [gadget, firstEdge, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · rcases freeEnd_mem ρ (edgesUpTo ρ i) i with h | h
      · exact Or.inl (h ▸ hy)
      · exact Or.inr (h ▸ hy)
    · exact Or.inl hy
  · have hdisj : ((Finset.range n : Set ℕ)).PairwiseDisjoint fun i =>
        (cover ρ (edgesUpTo ρ n)).filter (· ∈ block i) := by
      intro a _ b _ hab
      refine Finset.disjoint_left.2 fun x hxa hxb => hab ?_
      have h1 := (Finset.mem_filter.1 hxa).2
      have h2 := (Finset.mem_filter.1 hxb).2
      simp only [block, Finset.mem_insert, Finset.mem_singleton] at h1 h2
      omega
    calc 2 * n = ∑ _i ∈ Finset.range n, 2 := by simp [mul_comm]
      _ ≤ ∑ i ∈ Finset.range n, ((cover ρ (edgesUpTo ρ n)).filter (· ∈ block i)).card := by
          refine Finset.sum_le_sum fun i hi => ?_
          obtain ⟨F, hF⟩ := edgesUpTo_prefix ρ (Finset.mem_range.1 hi)
          refine (two_le_card_block hρ (edgesUpTo ρ i) i).trans (Finset.card_le_card ?_)
          intro x hx
          rw [Finset.mem_filter] at hx ⊢
          exact ⟨hF ▸ cover_subset_cover ρ _ F hx.1, hx.2⟩
      _ = ((Finset.range n).biUnion fun i =>
            (cover ρ (edgesUpTo ρ n)).filter (· ∈ block i)).card :=
          (Finset.card_biUnion hdisj).symm
      _ ≤ (cover ρ (edgesUpTo ρ n)).card :=
          Finset.card_le_card (Finset.biUnion_subset.2 fun _ _ => Finset.filter_subset _ _)

end Cslib.Algorithms.Lean.Online.OnlineVertexCover
