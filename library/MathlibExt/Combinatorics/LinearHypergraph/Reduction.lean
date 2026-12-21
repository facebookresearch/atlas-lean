/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.Basic
import MathlibExt.Combinatorics.LinearHypergraph.Counting

/-!
# Removing small edges before colouring a linear hypergraph

Empty edges and one-vertex edges do not affect edge colourability with $n$ colours of a
linear hypergraph on $n$ vertices. So to prove the Erdős–Faber–Lovász theorem
(D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture*, Ann. of Math. 198 (2023), 537–618) one may assume that every edge has at least two
vertices, as the paper does.

## Main results

* `edgeColorable_iff_erase_empty`: removing the empty edge preserves $k$-edge-colourability.
* `IsLinear.edgeColorable_of_filter_two_le`: a linear hypergraph on $n$ vertices whose edges of
  size at least two are $n$-edge-colourable is itself $n$-edge-colourable.
* `edgeColorable_of_forall_two_le_card`: it suffices to $n$-edge-colour linear hypergraphs all of
  whose edges have at least two vertices.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph

open Finset

variable {V : Type*} [DecidableEq V] {H : Finset (Finset V)}

/- **The empty edge does not affect edge colourability.** Let $H$ be a finite hypergraph on a type
$V$ and $k \in \mathbb{N}$. Then $H$ is $k$-edge-colourable if and only if
$H \setminus \{\emptyset\}$ is $k$-edge-colourable. -/
theorem edgeColorable_iff_erase_empty {k : ℕ} :
    EdgeColorable H k ↔ EdgeColorable (H.erase ∅) k := by
  refine ⟨fun h => h.mono (Finset.erase_subset _ _), fun ⟨c, hc⟩ => ⟨c, ?_⟩⟩
  intro e he f hf hne hint
  have hene : e ≠ ∅ := (hint.mono Finset.inter_subset_left).ne_empty
  have hfne : f ≠ ∅ := (hint.mono Finset.inter_subset_right).ne_empty
  exact hc e (Finset.mem_erase.2 ⟨hene, he⟩) f (Finset.mem_erase.2 ⟨hfne, hf⟩) hne hint

/-- **One-vertex edges can be coloured greedily.** Let $V$ be a finite type with $n = |V|$ elements,
and let $H$ be a linear hypergraph on $V$. If $\{e \in H : |e| \ge 2\}$ is $n$-edge-colourable, then
$H$ is $n$-edge-colourable. (When $V$ is empty the hypothesis fails, since no hypergraph is
$0$-edge-colourable.)

The empty edge meets no edge, distinct one-vertex edges are disjoint, and the vertex of a one-vertex
edge lies in at most $n - 1$ edges with at least two vertices, so each edge with at most one vertex
can take a colour unused at its vertex.

This result is derived here. -/
theorem IsLinear.edgeColorable_of_filter_two_le [Fintype V] (hH : IsLinear H)
    (h₂ : EdgeColorable (H.filter fun e => 2 ≤ #e) (Fintype.card V)) :
    EdgeColorable H (Fintype.card V) := by
  obtain ⟨c, hc⟩ := h₂
  have hfree : ∀ e ∈ H, #e < 2 → ∃ i : Fin (Fintype.card V),
      ∀ f ∈ H.filter (fun e => 2 ≤ #e), (f ∩ e).Nonempty → c f ≠ i := by
    intro e _ hcard
    rcases e.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · exact ⟨c ∅, fun f _ hf => absurd hf (by simp)⟩
    · have : Nonempty V := ⟨v⟩
      have hlt : #(((H.filter fun e => 2 ≤ #e).filter fun f => v ∈ f).image c) <
          #(Finset.univ : Finset (Fin (Fintype.card V))) :=
        calc _ ≤ #((H.filter fun e => 2 ≤ #e).filter fun f => v ∈ f) := Finset.card_image_le
          _ ≤ Fintype.card V - 1 := hH.degree_filter_two_le_card_le v
          _ < Fintype.card V := Nat.sub_lt Fintype.card_pos one_pos
          _ = _ := by simp
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      refine ⟨i, fun f hf ⟨w, hw⟩ hci =>
        hi (Finset.mem_image.2 ⟨f, Finset.mem_filter.2 ⟨hf, ?_⟩, hci⟩)⟩
      rw [Finset.mem_inter] at hw
      exact Finset.card_le_one.1 (by omega) w hw.2 v hv ▸ hw.1
  choose g hg using hfree
  refine ⟨fun e => if h : e ∈ H ∧ #e < 2 then g e h.1 h.2 else c e, ?_⟩
  intro e he f hf hne hint
  have key : ∀ a ∈ H, ¬ #a < 2 → a ∈ H.filter (fun e => 2 ≤ #e) :=
    fun a ha h => Finset.mem_filter.2 ⟨ha, by omega⟩
  by_cases he2 : #e < 2 <;> by_cases hf2 : #f < 2
  · obtain ⟨w, hw⟩ := hint
    rw [Finset.mem_inter] at hw
    refine absurd ?_ hne
    rw [Finset.eq_singleton_iff_unique_mem.2
        ⟨hw.1, fun x hx => Finset.card_le_one.1 (by omega) x hx w hw.1⟩,
      Finset.eq_singleton_iff_unique_mem.2
        ⟨hw.2, fun x hx => Finset.card_le_one.1 (by omega) x hx w hw.2⟩]
  · simp only [he, he2, hf, hf2, and_self, and_false, dite_true, dite_false]
    exact (hg e he he2 f (key f hf hf2) (by rwa [Finset.inter_comm])).symm
  · simp only [he, he2, hf, hf2, and_self, and_false, dite_true, dite_false]
    exact hg f hf hf2 e (key e he he2) hint
  · simp only [he2, hf2, and_false, dite_false]
    exact hc e (key e he he2) f (key f hf hf2) hne hint

/-- **Reduction to edges with at least two vertices.** Let $V$ be a finite type with $n = |V|$
elements. Suppose every linear hypergraph on $V$ all of whose edges have at least two vertices is
$n$-edge-colourable. Then every linear hypergraph on $V$ is $n$-edge-colourable.

This step is derived here. -/
theorem edgeColorable_of_forall_two_le_card [Fintype V]
    (h : ∀ H : Finset (Finset V), IsLinear H → (∀ e ∈ H, 2 ≤ #e) →
      EdgeColorable H (Fintype.card V))
    {H : Finset (Finset V)} (hH : IsLinear H) : EdgeColorable H (Fintype.card V) :=
  hH.edgeColorable_of_filter_two_le
    (h _ (hH.mono (Finset.filter_subset _ _)) fun _ he => (Finset.mem_filter.1 he).2)

end MathlibExt.Combinatorics.LinearHypergraph
