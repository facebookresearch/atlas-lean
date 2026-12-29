/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module


public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.Search

/-!
# From extension checks to representatives

An extension certificate for a given core requires a list of relabeling entries that serves the
whole search. At each surviving leaf an entry must give a relabeling into the target catalogue
or some vertex must have degree below `d`. The latter is impossible for a leaf labeling a
finite graph of minimum degree at least `d`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate.ThreeNine

/-- Test whether a label has fewer than `d` neighbors among the other labels. -/
def lowDegree (r : Array ℕ) (d : ℕ) : Bool :=
  (List.range r.size).any fun i =>
    decide (((List.range r.size).filter fun j => i != j && link r i j).length < d)

/-- Check whether an entry in `es` relabels the extension given by `ks` into `cs` or some
vertex in the extension has degree below `d`. -/
def leaf (r : Array ℕ) (d : ℕ) (cs : List (Array ℕ)) (es : List Entry) (ks : List ℕ) :=
  covered r cs es ks || lowDegree (glue r ks) d

private theorem minimum {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : Array ℕ} {d : ℕ} (L : Labels G Finset.univ r)
    (hmin : ∀ x, d ≤ G.degree x) : lowDegree r d = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨i, hi, hlow⟩ := List.any_eq_true.mp h
  have him : i ∈ Finset.univ.map L.f := L.codes ▸ Finset.mem_range.mpr (List.mem_range.mp hi)
  obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp him
  apply Nat.not_le_of_lt (of_decide_eq_true hlow)
  apply (hmin x).trans
  rw [← G.card_neighborFinset_eq_degree, ← Finset.card_map L.f]
  refine (Finset.card_le_card ?_).trans (List.toFinset_card_le _)
  intro j hj
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hj
  have hxy := (G.mem_neighborFinset _ _).mp hy
  apply List.mem_toFinset.mpr
  refine List.mem_filter.mpr ⟨List.mem_range.mpr ?_, (Bool.and_eq_true ..).mpr ⟨?_, ?_⟩⟩
  · exact Finset.mem_range.mp (L.codes ▸ Finset.mem_map_of_mem L.f (Finset.mem_univ y))
  · exact bne_iff_ne.mpr (L.f.injective.ne hxy.ne)
  · exact (link_eq L (Finset.mem_univ _) (Finset.mem_univ _) hxy.ne).mp hxy

/-- There exists a list `es` of relabeling entries for which `Complete` holds on core `r` with
tests of size below `k` and `d` rows of sizes in `[d - 1, k)` totaling at most `room`. At every
surviving leaf an entry from this same list relabels the extension into `cs` or some vertex has
degree below `d`. -/
def Extension (r : Array ℕ) (k d room : ℕ) (cs : List (Array ℕ)) : Prop :=
  ∃ es, Complete r k d (d - 1) room (leaf r d cs es)

/-- In a finite triangle-free graph, let a root of minimum degree `d` have core labeled by `r`
and rows of sizes in `[d - 1, k)` totaling at most `room`. Suppose each independent core set
together with the neighbors of the root missing it has size at most `k`. If one list of entries
certifies the complete extension search at these bounds, then the graph has a representative in
`cs`. -/
theorem Extension.realize {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : Array ℕ} {k d room : ℕ} {cs : List (Array ℕ)}
    (h : Extension r k d room cs) (ht : G.CliqueFree 3) (v : V)
    (hd : G.degree v = d) (hmin : ∀ x, d ≤ G.degree x) (L : Labels G (Gᶜ.neighborFinset v) r)
    (sizes : ∀ x ∈ G.neighborFinset v, let s := (Gᶜ.neighborFinset v).filter (G.Adj x)
      d - 1 ≤ s.card ∧ s.card < k)
    (budget : ∑ x ∈ G.neighborFinset v, ((Gᶜ.neighborFinset v).filter (G.Adj x)).card ≤ room)
    (cut : ∀ s ⊆ Gᶜ.neighborFinset v, G.IsIndepSet s →
      s.card + ((G.neighborFinset v).filter (fun x => ∀ y ∈ s, ¬ G.Adj x y)).card ≤ k) :
    Nonempty (Representative G cs) := by
  obtain ⟨es, complete⟩ := h
  obtain ⟨ks, hpost, ⟨full⟩⟩ := complete.realize ht v hd L sizes budget cut
  rw [leaf, minimum full hmin, Bool.or_false] at hpost
  exact ⟨representative (covered_sound hpost full)⟩

end MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate.ThreeNine
