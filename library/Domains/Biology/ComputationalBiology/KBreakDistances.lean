/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.IntermediateGenomes
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Ring.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# k-break distances and lower bounds on breakpoint reuse

The model is the circular breakpoint graph of `IntermediateGenomes`. A genome on a finite set `V`
of block extremities is an involution of `V` with no fixed point: `v` and `X v` form an
adjacency, a black edge, so a circular genome on `n` synteny blocks has `n = |V|/2` adjacencies.
`breakpointGraph P Q` is the union of the adjacencies of `P` and `Q`, and `numCycles P Q` counts
its connected components, the black-gray cycles; an adjacency common to `P` and `Q` is a cycle
with one black and one gray edge. A `k`-break (`IsKBreak k`) cuts at most `k` adjacencies and
joins their extremities in a new way. It makes `numBreaks X Y` breaks, the number of adjacencies
of `X` that are not adjacencies of `Y`, and it is complete when it makes `k` breaks. The `k`-break
distance (`kBreakDist k`) is the least number of `k`-breaks from one genome to another, and
`numOddCycles P Q` counts the cycles with an odd number of black edges.

## Main results

* `kBreak_distances_breakpoint_reuse`: the `2`-break distance is `d_2 = n - c` and the `3`-break
  distance is `d_3 = (n - c_odd)/2` (Alekseyev and Pevzner, Theorems 1 and 2). Every series of `m`
  `k`-breaks makes at least `m + d_2` breaks, and some series of `d_3` `3`-breaks makes exactly
  `d_3 + d_2` (Theorem 4). A series of `m` `3`-breaks with `t` complete ones has
  `m ≥ max (d_2 - t) d_3`, which is attained with at most `t` complete ones (Theorem 6); so it
  makes at least `d_2 + max (d_2 - t) d_3` breaks, and at least `2 d_2 - t` when `t ≤ d_2 - d_3`
  (Corollary 7). Breaks placed at `b` breakpoints reuse them at least `breaks - b` times, and for
  the source's human and mouse values `n = 281`, `d_2 = 246` and `d_3 = 139`, every series of
  `3`-breaks makes at least `385` breaks and `104` reuses, a reuse rate of at least `385/281`
  (Corollary 5), as `b ≤ n`.

## Proof

A `2`-break between genomes covering all vertices is a DCJ (`isKBreak_two_iff`), so `d_2` is the
DCJ distance and `dcjDist_eq` gives `d_2 = n - c`. For a rearrangement from `X` to `Y` and a genome
`Z`, the cycles of `X ∪ Z` and of `Y ∪ Z` that hold no vertex whose partner changes are the same
(`numCycles_add_card_eq`, `numOddCycles_add_card_eq`). Each of the other cycles of `Y ∪ Z` holds an
adjacency of `Y` that `X` lacks, so there are at most `β` of them for a rearrangement making `β`
breaks; at least one cycle of `X ∪ Z` is touched; and the touched cycles carry as many black edges
before as after (`sum_numBlackEdges_eq`). Hence one step raises the number of cycles by at most
`β - 1` (`numCycles_add_one_le`), which gives the lower bounds on breaks and on `m`, and a step
making at most three breaks raises the number of odd cycles by at most two
(`numOddCycles_le_add_two`), which gives `d_3 ≥ (n - c_odd)/2`. Conversely, a complete `3`-break
cuts two trivial cycles off a cycle with at least three black edges, adding two cycles and two odd
cycles (`exists_complete_threeBreak_step`), and a DCJ creating an adjacency of the target adds one
cycle (`exists_twoBreak_step`). As in the source, `min t (d_2 - d_3)` steps of the first kind
followed by steps of the second make the series of Theorems 2, 4 and 6 (`exists_series`).

A `k`-break here cuts at most `k` adjacencies, so a `2`-break is a `3`-break, as in the source. For
genomes with at least `k` adjacencies these are the source's `k`-breaks, which cut exactly `k`
adjacencies and may join some extremities again as they were (`isKBreak_iff_exists_card_eq`). The
human and mouse values are the source's data for circularized genomes on 281 synteny blocks. A
breakpoint reuse is a break placed at a breakpoint that an earlier break of the series took. The
source's comparison of this reuse rate with simulations of the random breakage model (its
Figure 7) is empirical and is not stated here.

## References

* M. A. Alekseyev and P. A. Pevzner, "Are there rearrangement hotspots in the human genome?",
  PLoS Comput. Biol. 3(11) (2007) e209, Results: Multi-break Rearrangements and Breakpoint Graphs;
  Multi-Break Distance between Circular Genomes (Theorems 1 and 2); Transpositions and breakpoint
  re-use (Theorem 4, Corollary 5, Theorem 6 and Corollary 7).
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.KBreakDistances

open SimpleGraph Domains.Biology.ComputationalBiology.IntermediateGenomes

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The model -/

/-- **k-break on the circular breakpoint graph.** For genomes on the vertex set `V` (involutions
of `V`: `v` and `X v` form an adjacency, a black edge, when `X v ≠ v`), `Y` is obtained from `X`
by one `k`-break: `Y` is an involution of `V` with no fixed point that differs from `X`, and there
is a set `S` of at most `2 k` vertices, closed under `X`, outside which `Y` agrees with `X`. The
adjacencies of `X` within `S`, at most `k` of them, are cut and their extremities are joined in a
new way.

Source: M. A. Alekseyev and P. A. Pevzner, "Are there rearrangement hotspots in the human
genome?", PLoS Comput. Biol. 3(11) (2007) e209, Results, Multi-break Rearrangements and
Breakpoint Graphs (`k`-breaks). The source's `k`-breaks cut exactly `k` adjacencies, a `2`-break
being a `3`-break that keeps its third adjacency; this definition allows at most `k`. -/
def IsKBreak (k : ℕ) (X Y : V → V) : Prop :=
  Function.Involutive Y ∧ (∀ v, Y v ≠ v) ∧ Y ≠ X ∧
    ∃ S : Finset V, S.card ≤ 2 * k ∧ (∀ v ∈ S, X v ∈ S) ∧ ∀ v ∉ S, Y v = X v

-- The vertices whose partner differs in `X` and `Y`.
def changed (X Y : V → V) : Finset V := Finset.univ.filter fun v => Y v ≠ X v

-- The adjacencies of `X`: the pairs `{v, X v}` with `X v ≠ v`.
def adjacencies (X : V → V) : Finset (Sym2 V) :=
  (Finset.univ.filter fun v => X v ≠ v).image fun v => s(v, X v)

/-- **Number of breaks of a rearrangement on the circular breakpoint graph.** For genomes `X` and
`Y` on the vertex set `V`, the number of adjacencies of `X` (pairs `{v, X v}` with `X v ≠ v`) that
are not adjacencies of `Y`: the adjacencies that a rearrangement from `X` to `Y` breaks. A `k`-break
is complete when it makes `k` breaks. For genomes `P` and `Q`, `numBreaks P Q` is also the number
of breakpoints of `P` and `Q`, the adjacencies of `P` that are not adjacencies of `Q`.

Source: M. A. Alekseyev and P. A. Pevzner, "Are there rearrangement hotspots in the human
genome?", PLoS Comput. Biol. 3(11) (2007) e209, Results, Transpositions and breakpoint re-use
(breaks made by a `k`-break; complete and incomplete `3`-breaks). -/
def numBreaks (X Y : V → V) : ℕ := (adjacencies X \ adjacencies Y).card

/-- **k-break distance on the circular breakpoint graph.** The least number `m` of `k`-breaks
(`IsKBreak k`) transforming the genome `X` into the genome `Y`: the least length of a list `l`
with `X :: l` a chain of `k`-breaks ending at `Y`; it is `0` when no such chain exists.

Source: M. A. Alekseyev and P. A. Pevzner, "Are there rearrangement hotspots in the human
genome?", PLoS Comput. Biol. 3(11) (2007) e209, Results, Multi-Break Distance between Circular
Genomes (the `k`-break distance `d_k(P, Q)`). -/
noncomputable def kBreakDist (k : ℕ) (X Y : V → V) : ℕ :=
  sInf {m | ∃ l : List (V → V), (X :: l).IsChain (IsKBreak k) ∧ (X :: l).getLast? = some Y ∧
    l.length = m}

-- The number of pairs `{v, X v}` with `v` in the component `K`: its black edges.
noncomputable def numBlackEdges (X : V → V) {G : SimpleGraph V} (K : G.ConnectedComponent) : ℕ :=
  ((fun v => s(v, X v)) '' K.supp).ncard

/-- **Number of odd cycles of the circular breakpoint graph.** For genomes `X` and `Y` on the
vertex set `V`, the number of connected components `K` of their breakpoint graph
`breakpointGraph X Y` (its black-gray cycles) in which the number of pairs `{v, X v}` with `v` in
`K` is odd: these pairs are the black edges of `K` when `X` has no fixed point.

Source: M. A. Alekseyev and P. A. Pevzner, "Are there rearrangement hotspots in the human
genome?", PLoS Comput. Biol. 3(11) (2007) e209, Results, Multi-Break Distance between Circular
Genomes (`c_odd(P, Q)`). -/
noncomputable def numOddCycles (X Y : V → V) : ℕ :=
  Nat.card {K : (breakpointGraph X Y).ConnectedComponent // Odd (numBlackEdges X K)}

-- The number of breaks made along the series of genomes `X :: l`.
def numBreaksAlong : (V → V) → List (V → V) → ℕ
  | _, [] => 0
  | X, Y :: l => numBreaks X Y + numBreaksAlong Y l

-- The number of steps of the series `X :: l` that make exactly `k` breaks (complete `k`-breaks).
def numCompleteAlong (k : ℕ) : (V → V) → List (V → V) → ℕ
  | _, [] => 0
  | X, Y :: l => (if numBreaks X Y = k then 1 else 0) + numCompleteAlong k Y l

-- The number of reuses in a list of positions: entries at a position that occurs earlier.
def numReuses {α : Type*} [DecidableEq α] (pos : List α) : ℕ := pos.length - pos.dedup.length

/-! ### Counting -/

section Counting

omit [Fintype V] in
-- A set closed under a fixed-point-free involution has twice as many elements as the pairs it
-- holds.
private theorem card_eq_two_mul_card_image {X : V → V} (hX : Function.Involutive X)
    (hXf : ∀ v, X v ≠ v) (S : Finset V) (hS : ∀ v ∈ S, X v ∈ S) :
    S.card = 2 * (S.image fun v => s(v, X v)).card := by
  rw [Finset.card_eq_sum_card_image (fun v => s(v, X v)) S, mul_comm, ← smul_eq_mul,
    ← Finset.sum_const]
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 he
  have : S.filter (fun w => s(w, X w) = s(v, X v)) = {v, X v} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
    constructor
    · rintro ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩
      · exact Or.inl h
      · exact Or.inr h
    · rintro (rfl | rfl)
      · exact ⟨hv, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨hS v hv, Or.inr ⟨rfl, hX v⟩⟩
  rw [this, Finset.card_pair (hXf v).symm]

-- The parity of a sum is the parity of the number of odd terms
-- (`Finset.even_sum_iff_even_card_odd`, read modulo `2`).
private theorem card_filter_odd_mod_two {α : Type*} (s : Finset α) (f : α → ℕ) :
    (s.filter fun a => Odd (f a)).card % 2 = (∑ a ∈ s, f a) % 2 := by
  have := Finset.even_sum_iff_even_card_odd (s := s) f
  rw [Nat.even_iff, Nat.even_iff] at this
  omega

-- Two maps that identify the same elements of `s` have images of the same size.
private theorem card_image_eq_card_image {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    {s : Finset α} {f : α → β} {g : α → γ} (h : ∀ a ∈ s, ∀ b ∈ s, f a = f b ↔ g a = g b) :
    (s.image f).card = (s.image g).card := by
  have h1 : ((s.image fun a => (f a, g a)).image Prod.fst) = s.image f := by
    rw [Finset.image_image]; rfl
  have h2 : ((s.image fun a => (f a, g a)).image Prod.snd) = s.image g := by
    rw [Finset.image_image]; rfl
  have i1 : ((s.image fun a => (f a, g a)).image Prod.fst).card =
      (s.image fun a => (f a, g a)).card := by
    refine Finset.card_image_of_injOn ?_
    rintro ⟨x1, y1⟩ hx ⟨x2, y2⟩ hy hxy
    obtain ⟨a, ha, he⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    obtain ⟨b, hb, hf⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    simp only [Prod.mk.injEq] at he hf hxy
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨rfl, rfl⟩ := hf
    rw [hxy, (h a ha b hb).1 hxy]
  have i2 : ((s.image fun a => (f a, g a)).image Prod.snd).card =
      (s.image fun a => (f a, g a)).card := by
    refine Finset.card_image_of_injOn ?_
    rintro ⟨x1, y1⟩ hx ⟨x2, y2⟩ hy hxy
    obtain ⟨a, ha, he⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    obtain ⟨b, hb, hf⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    simp only [Prod.mk.injEq] at he hf hxy
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨rfl, rfl⟩ := hf
    rw [hxy, (h a ha b hb).2 hxy]
  rw [← h1, ← h2, i1, i2]

end Counting

/-! ### Changed vertices and k-breaks -/

section Changed

variable {X Y : V → V} {k : ℕ}

@[simp] theorem mem_changed {v : V} : v ∈ changed X Y ↔ Y v ≠ X v := by simp [changed]

theorem changed_comm (X Y : V → V) : changed X Y = changed Y X := by
  ext v; simp [ne_comm]

theorem mem_changed_left (hX : Function.Involutive X) (hY : Function.Involutive Y) {v : V}
    (hv : v ∈ changed X Y) : X v ∈ changed X Y := by
  rw [mem_changed] at hv ⊢
  intro h
  rw [hX v] at h
  apply hv
  calc Y v = Y (Y (X v)) := by rw [h]
    _ = X v := hY _

theorem mem_changed_right (hX : Function.Involutive X) (hY : Function.Involutive Y) {v : V}
    (hv : v ∈ changed X Y) : Y v ∈ changed X Y := by
  rw [changed_comm] at hv ⊢
  exact mem_changed_left hY hX hv

theorem changed_nonempty (h : Y ≠ X) : (changed X Y).Nonempty := by
  by_contra hc
  rw [Finset.not_nonempty_iff_eq_empty] at hc
  apply h
  funext v
  by_contra hv
  have : v ∈ changed X Y := mem_changed.2 hv
  rw [hc] at this
  exact Finset.notMem_empty v this

-- The adjacencies of `X` that `Y` lacks are those at the changed vertices.
theorem adjacencies_sdiff_eq (hXf : ∀ v, X v ≠ v) (hY : Function.Involutive Y) :
    adjacencies X \ adjacencies Y = (changed X Y).image fun v => s(v, X v) := by
  ext e
  simp only [adjacencies, Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, mem_changed]
  constructor
  · rintro ⟨⟨v, hv, rfl⟩, hn⟩
    refine ⟨v, fun h => hn ⟨v, ?_, ?_⟩, rfl⟩
    · rw [h]; exact hv
    · rw [h]
  · rintro ⟨v, hv, rfl⟩
    refine ⟨⟨v, hXf v, rfl⟩, ?_⟩
    rintro ⟨w, -, he⟩
    rw [Sym2.eq_iff] at he
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1
      exact hv h2
    · apply hv
      calc Y v = Y (Y w) := by rw [h2]
        _ = w := hY w
        _ = X v := h1

theorem two_mul_numBreaks (hX : Function.Involutive X) (hXf : ∀ v, X v ≠ v)
    (hY : Function.Involutive Y) : 2 * numBreaks X Y = (changed X Y).card := by
  rw [numBreaks, adjacencies_sdiff_eq hXf hY]
  exact (card_eq_two_mul_card_image hX hXf _ fun v hv => mem_changed_left hX hY hv).symm

theorem card_changed_le_of_agree {S : Finset V} (hS : ∀ v ∉ S, Y v = X v) :
    (changed X Y).card ≤ S.card := by
  refine Finset.card_le_card fun v hv => ?_
  by_contra h
  exact (mem_changed.1 hv) (hS v h)

theorem IsKBreak.card_changed_le (h : IsKBreak k X Y) : (changed X Y).card ≤ 2 * k := by
  obtain ⟨-, -, -, S, hS, -, hS'⟩ := h
  exact (card_changed_le_of_agree hS').trans hS

theorem IsKBreak.numBreaks_le (hX : Function.Involutive X) (hXf : ∀ v, X v ≠ v)
    (h : IsKBreak k X Y) : numBreaks X Y ≤ k := by
  have := h.card_changed_le
  have := two_mul_numBreaks hX hXf h.1
  omega

omit [Fintype V] [DecidableEq V] in
theorem IsKBreak.mono {k' : ℕ} (hk : k ≤ k') (h : IsKBreak k X Y) : IsKBreak k' X Y := by
  obtain ⟨h1, h2, h3, S, hS, hS1, hS2⟩ := h
  exact ⟨h1, h2, h3, S, by omega, hS1, hS2⟩

-- A `k`-break is a change of at most `2 k` partners.
theorem isKBreak_iff (hX : Function.Involutive X) :
    IsKBreak k X Y ↔ Function.Involutive Y ∧ (∀ v, Y v ≠ v) ∧ Y ≠ X ∧
      (changed X Y).card ≤ 2 * k := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1, h.2.2.1, h.card_changed_le⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, changed X Y, h4, fun v hv => mem_changed_left hX h1 hv, fun v hv => ?_⟩
    by_contra h
    exact hv (mem_changed.2 h)

end Changed

/-! ### How one rearrangement changes the cycles -/

section Framework

variable {X Y Z : V → V}

omit [Fintype V] [DecidableEq V] in
-- Edges at a vertex whose partner is the same in `X` and `Y` are the same in both union graphs.
theorem adj_iff_of_eq (hX : Function.Involutive X) (hY : Function.Involutive Y)
    (hZ : Function.Involutive Z) {a b : V} (ha : Y a = X a) :
    (breakpointGraph X Z).Adj a b ↔ (breakpointGraph Y Z).Adj a b := by
  rw [breakpointGraph_adj hX hZ, breakpointGraph_adj hY hZ, ha]

-- A vertex whose cycle in `X ∪ Z` has no changed vertex reaches in `Y ∪ Z` only what it reaches
-- in `X ∪ Z`.
theorem reachable_of_reachable_of_avoid (hX : Function.Involutive X)
    (hY : Function.Involutive Y) (hZ : Function.Involutive Z) {a b : V}
    (hav : ∀ u ∈ changed X Y, ¬ (breakpointGraph X Z).Reachable a u)
    (h : (breakpointGraph Y Z).Reachable a b) : (breakpointGraph X Z).Reachable a b := by
  have h' := (reachable_iff_reflTransGen a b).1 h
  clear h
  induction h' with
  | refl => exact Reachable.refl a
  | @tail c d _ hcd hac =>
    have hc : Y c = X c := by
      by_contra hc
      exact hav c (mem_changed.2 hc) hac
    exact hac.trans ((adj_iff_of_eq hX hY hZ hc).2 hcd).reachable

theorem avoid_iff (hX : Function.Involutive X) (hY : Function.Involutive Y)
    (hZ : Function.Involutive Z) {a : V} :
    (∀ u ∈ changed X Y, ¬ (breakpointGraph X Z).Reachable a u) ↔
      ∀ u ∈ changed X Y, ¬ (breakpointGraph Y Z).Reachable a u := by
  constructor
  · intro hav u hu h
    exact hav u hu (reachable_of_reachable_of_avoid hX hY hZ hav h)
  · intro hav u hu h
    rw [changed_comm] at hav hu
    exact hav u hu (reachable_of_reachable_of_avoid hY hX hZ hav h)

theorem reachable_iff_of_avoid (hX : Function.Involutive X) (hY : Function.Involutive Y)
    (hZ : Function.Involutive Z) {a b : V}
    (hav : ∀ u ∈ changed X Y, ¬ (breakpointGraph X Z).Reachable a u) :
    (breakpointGraph X Z).Reachable a b ↔ (breakpointGraph Y Z).Reachable a b := by
  constructor
  · intro h
    have hav' := (avoid_iff hX hY hZ).1 hav
    rw [changed_comm] at hav'
    exact reachable_of_reachable_of_avoid hY hX hZ hav' h
  · exact reachable_of_reachable_of_avoid hX hY hZ hav

open Classical in
-- The vertices whose component in `G` contains no vertex of `D`.
private noncomputable def avoidSet (G : SimpleGraph V) (D : Finset V) : Finset V :=
  Finset.univ.filter fun a => ∀ u ∈ D, ¬ G.Reachable a u

private theorem mem_avoidSet {G : SimpleGraph V} {D : Finset V} {a : V} :
    a ∈ avoidSet G D ↔ ∀ u ∈ D, ¬ G.Reachable a u := by
  simp [avoidSet]

open Classical in
-- The components of `G` satisfying `p`, split by whether they contain a vertex of `D`.
private theorem card_filter_connectedComponent_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Finset V)
    (p : G.ConnectedComponent → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card =
      (((avoidSet G D).filter fun a => p (G.connectedComponentMk a)).image
          G.connectedComponentMk).card +
        ((D.image G.connectedComponentMk).filter p).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext K
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
    induction K using ConnectedComponent.ind with
    | h v =>
      constructor
      · intro hp
        by_cases hv : v ∈ avoidSet G D
        · exact Or.inl ⟨v, ⟨hv, hp⟩, rfl⟩
        · rw [mem_avoidSet] at hv
          push Not at hv
          obtain ⟨u, hu, hvu⟩ := hv
          exact Or.inr ⟨⟨u, hu, (ConnectedComponent.eq.2 hvu).symm⟩, hp⟩
      · rintro (⟨a, ⟨-, ha⟩, h⟩ | ⟨-, hp⟩)
        · rwa [← h]
        · exact hp
  · rw [Finset.disjoint_left]
    intro K hK hK'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hK
    obtain ⟨u, hu, hua⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hK').1
    exact mem_avoidSet.1 (Finset.mem_filter.1 ha).1 u hu (ConnectedComponent.eq.1 hua).symm

private theorem avoidSet_eq (hX : Function.Involutive X) (hY : Function.Involutive Y)
    (hZ : Function.Involutive Z) :
    avoidSet (breakpointGraph Y Z) (changed X Y) =
      avoidSet (breakpointGraph X Z) (changed X Y) := by
  ext a
  rw [mem_avoidSet, mem_avoidSet]
  exact (avoid_iff hX hY hZ).symm

private theorem supp_eq_of_mem_avoidSet (hX : Function.Involutive X) (hY : Function.Involutive Y)
    (hZ : Function.Involutive Z) {a : V} (ha : a ∈ avoidSet (breakpointGraph X Z) (changed X Y)) :
    ((breakpointGraph X Z).connectedComponentMk a).supp =
      ((breakpointGraph Y Z).connectedComponentMk a).supp := by
  ext b
  simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
  rw [reachable_comm, reachable_comm (G := breakpointGraph Y Z)]
  exact reachable_iff_of_avoid hX hY hZ (mem_avoidSet.1 ha)

private theorem numBlackEdges_eq_of_mem_avoidSet (hX : Function.Involutive X)
    (hY : Function.Involutive Y) (hZ : Function.Involutive Z) {a : V}
    (ha : a ∈ avoidSet (breakpointGraph X Z) (changed X Y)) :
    numBlackEdges X ((breakpointGraph X Z).connectedComponentMk a) =
      numBlackEdges Y ((breakpointGraph Y Z).connectedComponentMk a) := by
  unfold numBlackEdges
  rw [← supp_eq_of_mem_avoidSet hX hY hZ ha]
  congr 1
  refine Set.image_congr fun b hb => ?_
  rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hb
  have hb' : Y b = X b := by
    by_contra h
    exact mem_avoidSet.1 ha b (mem_changed.2 h) hb.symm
  rw [hb']

theorem numCycles_eq_card (X Y : V → V) :
    numCycles X Y = (Finset.univ : Finset (breakpointGraph X Y).ConnectedComponent).card := by
  rw [numCycles, Nat.card_eq_fintype_card, Finset.card_univ]

theorem numOddCycles_eq_card (X Y : V → V) :
    numOddCycles X Y = (Finset.univ.filter fun K : (breakpointGraph X Y).ConnectedComponent =>
      Odd (numBlackEdges X K)).card := by
  rw [numOddCycles, Nat.card_eq_fintype_card, Fintype.card_subtype]

open Classical in
/-- Let `V` be finite with decidable equality, let `X`, `Y`, `Z` be involutions of `V`, and let
`p` and `q` be decidable predicates on the connected components of `breakpointGraph X Z` and
`breakpointGraph Y Z`. Suppose that for every vertex whose `X ∪ Z` component avoids all changed
vertices, `q` holds at its `Y ∪ Z` component iff `p` holds at its `X ∪ Z` component. Then the
numbers of components satisfying `q` and `p` differ as the numbers of components meeting the
changed vertices and satisfying `q` and `p` do. -/
private theorem card_filter_components_add_card_touched_eq (hX : Function.Involutive X)
    (hY : Function.Involutive Y) (hZ : Function.Involutive Z)
    (p : (breakpointGraph X Z).ConnectedComponent → Prop) [DecidablePred p]
    (q : (breakpointGraph Y Z).ConnectedComponent → Prop) [DecidablePred q]
    (hpq : ∀ a ∈ avoidSet (breakpointGraph X Z) (changed X Y),
      q ((breakpointGraph Y Z).connectedComponentMk a) ↔
        p ((breakpointGraph X Z).connectedComponentMk a)) :
    (Finset.univ.filter q).card +
        (((changed X Y).image (breakpointGraph X Z).connectedComponentMk).filter p).card =
      (Finset.univ.filter p).card +
        (((changed X Y).image (breakpointGraph Y Z).connectedComponentMk).filter q).card := by
  have h1 := card_filter_connectedComponent_eq (breakpointGraph X Z) (changed X Y) p
  have h2 := card_filter_connectedComponent_eq (breakpointGraph Y Z) (changed X Y) q
  rw [avoidSet_eq hX hY hZ, Finset.filter_congr hpq] at h2
  have h3 := card_image_eq_card_image (s := (avoidSet (breakpointGraph X Z) (changed X Y)).filter
      fun a => p ((breakpointGraph X Z).connectedComponentMk a))
    (f := (breakpointGraph X Z).connectedComponentMk)
    (g := (breakpointGraph Y Z).connectedComponentMk) fun a ha b _ => by
      rw [ConnectedComponent.eq, ConnectedComponent.eq]
      exact reachable_iff_of_avoid hX hY hZ (mem_avoidSet.1 (Finset.mem_filter.1 ha).1)
  omega

open Classical in
-- The cycles of `X ∪ Z` and of `Y ∪ Z` that contain no changed vertex are the same, so the numbers
-- of cycles differ as the numbers of cycles through changed vertices do.
theorem numCycles_add_card_eq (hX : Function.Involutive X) (hY : Function.Involutive Y)
    (hZ : Function.Involutive Z) :
    numCycles Y Z + ((changed X Y).image (breakpointGraph X Z).connectedComponentMk).card =
      numCycles X Z + ((changed X Y).image (breakpointGraph Y Z).connectedComponentMk).card := by
  have h := card_filter_components_add_card_touched_eq hX hY hZ (fun _ => True) (fun _ => True)
    fun _ _ => Iff.rfl
  simp only [Finset.filter_true] at h
  rw [numCycles_eq_card, numCycles_eq_card]
  omega

open Classical in
theorem numOddCycles_add_card_eq (hX : Function.Involutive X) (hY : Function.Involutive Y)
    (hZ : Function.Involutive Z) :
    numOddCycles Y Z + (((changed X Y).image (breakpointGraph X Z).connectedComponentMk).filter
        fun K => Odd (numBlackEdges X K)).card =
      numOddCycles X Z + (((changed X Y).image (breakpointGraph Y Z).connectedComponentMk).filter
        fun K => Odd (numBlackEdges Y K)).card := by
  have h := card_filter_components_add_card_touched_eq hX hY hZ
    (fun K => Odd (numBlackEdges X K)) (fun K => Odd (numBlackEdges Y K)) fun a ha => by
      rw [numBlackEdges_eq_of_mem_avoidSet hX hY hZ ha]
  rw [numOddCycles_eq_card, numOddCycles_eq_card]
  omega

open Classical in
omit [DecidableEq V] in
private theorem supp_eq_filter {G : SimpleGraph V} (K : G.ConnectedComponent) :
    K.supp = ↑(Finset.univ.filter fun v => G.connectedComponentMk v = K) := by
  ext v
  simp [ConnectedComponent.mem_supp_iff]

open Classical in
omit [DecidableEq V] in
-- A cycle of `X ∪ Z` has twice as many vertices as black edges.
theorem two_mul_numBlackEdges (hX : Function.Involutive X) (hXf : ∀ v, X v ≠ v)
    (K : (breakpointGraph X Z).ConnectedComponent) :
    2 * numBlackEdges X K =
      (Finset.univ.filter fun v => (breakpointGraph X Z).connectedComponentMk v = K).card := by
  set S := Finset.univ.filter fun v => (breakpointGraph X Z).connectedComponentMk v = K
  have hS : ∀ v ∈ S, X v ∈ S := by
    intro v hv
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact (ConnectedComponent.eq.2 (reachable_left v)).symm.trans hv
  rw [card_eq_two_mul_card_image hX hXf S hS, numBlackEdges, supp_eq_filter, ← Finset.coe_image,
    Set.ncard_coe_finset]

open Classical in
omit [DecidableEq V] in
-- The vertices of the cycles in `A` are those whose cycle is in `A`.
private theorem sum_card_filter_eq (G : SimpleGraph V)
    (A : Finset G.ConnectedComponent) :
    ∑ K ∈ A, (Finset.univ.filter fun v => G.connectedComponentMk v = K).card =
      (Finset.univ.filter fun v => G.connectedComponentMk v ∈ A).card := by
  exact Finset.sum_card_fiberwise_eq_card_filter Finset.univ A G.connectedComponentMk

open Classical in
private theorem mem_image_changed_iff (G : SimpleGraph V) (D : Finset V) (a : V) :
    G.connectedComponentMk a ∈ D.image G.connectedComponentMk ↔ a ∉ avoidSet G D := by
  rw [mem_avoidSet, Finset.mem_image]
  push Not
  constructor
  · rintro ⟨u, hu, h⟩
    exact ⟨u, hu, (ConnectedComponent.eq.1 h).symm⟩
  · rintro ⟨u, hu, h⟩
    exact ⟨u, hu, (ConnectedComponent.eq.2 h).symm⟩

open Classical in
omit [DecidableEq V] in
/-- Let `V` be finite, `X` a fixed-point-free involution of `V`, `Z : V → V` arbitrary, and `A` a
finite set of connected components of `breakpointGraph X Z`. Then twice the total number of black
edges of the components in `A` is the number of vertices whose component is in `A`. -/
private theorem two_mul_sum_numBlackEdges (hX : Function.Involutive X) (hXf : ∀ v, X v ≠ v)
    (A : Finset (breakpointGraph X Z).ConnectedComponent) :
    2 * ∑ K ∈ A, numBlackEdges X K =
      (Finset.univ.filter fun v => (breakpointGraph X Z).connectedComponentMk v ∈ A).card := by
  rw [Finset.mul_sum]
  simp_rw [two_mul_numBlackEdges hX hXf]
  exact sum_card_filter_eq _ A

open Classical in
-- The cycles touched by a rearrangement carry as many black edges before as after it.
theorem sum_numBlackEdges_eq (hX : Function.Involutive X) (hXf : ∀ v, X v ≠ v)
    (hY : Function.Involutive Y) (hYf : ∀ v, Y v ≠ v) (hZ : Function.Involutive Z) :
    ∑ K ∈ (changed X Y).image (breakpointGraph X Z).connectedComponentMk, numBlackEdges X K =
      ∑ K ∈ (changed X Y).image (breakpointGraph Y Z).connectedComponentMk, numBlackEdges Y K := by
  have h1 := two_mul_sum_numBlackEdges hX hXf
    ((changed X Y).image (breakpointGraph X Z).connectedComponentMk)
  have h2 := two_mul_sum_numBlackEdges hY hYf
    ((changed X Y).image (breakpointGraph Y Z).connectedComponentMk)
  simp_rw [mem_image_changed_iff, avoidSet_eq hX hY hZ] at h1 h2
  omega

open Classical in
-- Each cycle of `Y ∪ Z` through a changed vertex holds two changed vertices, so there are at most
-- half as many such cycles as changed vertices.
theorem two_mul_card_image_le (hX : Function.Involutive X) (hY : Function.Involutive Y)
    (hYf : ∀ v, Y v ≠ v) :
    2 * ((changed X Y).image (breakpointGraph Y Z).connectedComponentMk).card ≤
      (changed X Y).card := by
  rw [Finset.card_eq_sum_card_image (breakpointGraph Y Z).connectedComponentMk (changed X Y),
    mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun K hK => ?_
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hK
  have hsub : ({u, Y u} : Finset V) ⊆ (changed X Y).filter fun v =>
      (breakpointGraph Y Z).connectedComponentMk v =
        (breakpointGraph Y Z).connectedComponentMk u := by
    intro v hv
    rw [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact Finset.mem_filter.2 ⟨hu, rfl⟩
    · exact Finset.mem_filter.2 ⟨mem_changed_right hX hY hu,
        (ConnectedComponent.eq.2 (reachable_left u)).symm⟩
  have := Finset.card_le_card hsub
  rwa [Finset.card_pair (hYf u).symm] at this

-- One rearrangement making `β` breaks raises the number of cycles by at most `β - 1`.
theorem numCycles_add_one_le (hX : Function.Involutive X) (hXf : ∀ v, X v ≠ v)
    (hY : Function.Involutive Y) (hYf : ∀ v, Y v ≠ v) (hZ : Function.Involutive Z)
    (hne : Y ≠ X) : numCycles Y Z + 1 ≤ numCycles X Z + numBreaks X Y := by
  classical
  have h1 := numCycles_add_card_eq hX hY hZ
  have h2 := two_mul_card_image_le (Z := Z) hX hY hYf
  have h3 : 1 ≤ ((changed X Y).image (breakpointGraph X Z).connectedComponentMk).card :=
    Finset.card_pos.2 ((changed_nonempty hne).image _)
  have h4 := two_mul_numBreaks hX hXf hY
  omega

-- One rearrangement making at most three breaks raises the number of odd cycles by at most two.
theorem numOddCycles_le_add_two (hX : Function.Involutive X) (hXf : ∀ v, X v ≠ v)
    (hY : Function.Involutive Y) (hYf : ∀ v, Y v ≠ v) (hZ : Function.Involutive Z)
    (h3 : numBreaks X Y ≤ 3) : numOddCycles Y Z ≤ numOddCycles X Z + 2 := by
  classical
  have h1 := numOddCycles_add_card_eq hX hY hZ
  have h2 := two_mul_card_image_le (Z := Z) hX hY hYf
  have h4 := two_mul_numBreaks hX hXf hY
  have h5 := Finset.card_filter_le ((changed X Y).image (breakpointGraph Y Z).connectedComponentMk)
    fun K => Odd (numBlackEdges Y K)
  have p1 := card_filter_odd_mod_two
    ((changed X Y).image (breakpointGraph X Z).connectedComponentMk) fun K => numBlackEdges X K
  have p2 := card_filter_odd_mod_two
    ((changed X Y).image (breakpointGraph Y Z).connectedComponentMk) fun K => numBlackEdges Y K
  rw [sum_numBlackEdges_eq hX hXf hY hYf hZ] at p1
  omega

end Framework

/-! ### Trivial cycles and the counts of cycles -/

section Trivial

variable {X Z : V → V}

omit [Fintype V] [DecidableEq V] in
-- A common adjacency is a cycle of its own, with one black edge.
theorem supp_eq_pair (hX : Function.Involutive X) (hZ : Function.Involutive Z) {v : V}
    (h : X v = Z v) : ((breakpointGraph X Z).connectedComponentMk v).supp = {v, X v} := by
  ext w
  simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  refine ⟨fun hw => eq_or_eq_of_reachable_of_eq hX hZ h hw.symm, ?_⟩
  rintro (rfl | rfl)
  · rfl
  · exact (reachable_left v).symm

omit [Fintype V] [DecidableEq V] in
theorem numBlackEdges_eq_one (hX : Function.Involutive X) (hZ : Function.Involutive Z) {v : V}
    (h : X v = Z v) : numBlackEdges X ((breakpointGraph X Z).connectedComponentMk v) = 1 := by
  rw [numBlackEdges, supp_eq_pair hX hZ h, Set.image_pair, hX v, Sym2.eq_swap,
    Set.pair_eq_singleton, Set.ncard_singleton]

omit [Fintype V] [DecidableEq V] in
-- In `X ∪ X` every cycle is trivial and odd.
theorem numOddCycles_self (hX : Function.Involutive X) :
    numOddCycles X X = numCycles X X := by
  rw [numOddCycles, numCycles]
  refine Nat.card_congr (Equiv.subtypeUnivEquiv fun K => ?_)
  induction K using ConnectedComponent.ind with
  | h v => rw [numBlackEdges_eq_one hX hX rfl]; exact odd_one

omit [DecidableEq V] in
theorem numCycles_self (hX : Function.Involutive X) (hXf : ∀ v, X v ≠ v) :
    numCycles X X = Fintype.card V / 2 := by
  have := two_mul_numCycles_self hX hXf
  rw [Nat.card_eq_fintype_card] at this
  omega

omit [Fintype V] [DecidableEq V] in
theorem numOddCycles_le_numCycles [Finite V] (X Z : V → V) : numOddCycles X Z ≤ numCycles X Z := by
  classical
  have := Fintype.ofFinite V
  rw [numOddCycles, numCycles, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_subtype_le _

omit [DecidableEq V] in
theorem numCycles_le (hX : Function.Involutive X) (hXf : ∀ v, X v ≠ v) (Z : V → V) :
    numCycles Z X ≤ Fintype.card V / 2 :=
  (numCycles_le_numCycles_self Z X).trans (numCycles_self hX hXf).le

open Classical in
-- The black edges of all cycles of `X ∪ Z` are the `n` adjacencies of `X`.
theorem sum_numBlackEdges (hX : Function.Involutive X) (hXf : ∀ v, X v ≠ v) :
    2 * ∑ K : (breakpointGraph X Z).ConnectedComponent, numBlackEdges X K = Fintype.card V := by
  rw [two_mul_sum_numBlackEdges hX hXf]
  simp

omit [Fintype V] [DecidableEq V] in
theorem one_le_numBlackEdges [Finite V] (hX : Function.Involutive X) (hXf : ∀ v, X v ≠ v)
    (K : (breakpointGraph X Z).ConnectedComponent) : 1 ≤ numBlackEdges X K := by
  classical
  have := Fintype.ofFinite V
  have h := two_mul_numBlackEdges hX hXf K
  induction K using ConnectedComponent.ind with
  | h v =>
    have hsub : ({v, X v} : Finset V) ⊆ Finset.univ.filter fun w =>
        (breakpointGraph X Z).connectedComponentMk w =
          (breakpointGraph X Z).connectedComponentMk v := by
      intro w hw
      rw [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · simp
      · simpa using (ConnectedComponent.eq.2 (reachable_left v)).symm
    have := Finset.card_le_card hsub
    rw [Finset.card_pair (hXf v).symm] at this
    omega

open Classical in
-- `∑_K (2 - [K odd]) = 2 c - c_odd`.
theorem sum_ite_odd (X Z : V → V) :
    (∑ K : (breakpointGraph X Z).ConnectedComponent,
        if Odd (numBlackEdges X K) then 1 else 2) + numOddCycles X Z = 2 * numCycles X Z := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one,
    numOddCycles_eq_card, numCycles_eq_card,
    ← Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun K => Odd (numBlackEdges X K))]
  ring

-- Every odd cycle has at least one black edge and every even cycle at least two, so
-- `2 c - c_odd ≤ n`.
omit [DecidableEq V] in
theorem two_mul_numCycles_le (hX : Function.Involutive X) (hXf : ∀ v, X v ≠ v) :
    2 * numCycles X Z ≤ Fintype.card V / 2 + numOddCycles X Z := by
  classical
  have h1 := sum_numBlackEdges (Z := Z) hX hXf
  have h2 := sum_ite_odd X Z
  have h3 : (∑ K : (breakpointGraph X Z).ConnectedComponent,
      if Odd (numBlackEdges X K) then 1 else 2) ≤
        ∑ K : (breakpointGraph X Z).ConnectedComponent, numBlackEdges X K := by
    refine Finset.sum_le_sum fun K _ => ?_
    have := one_le_numBlackEdges hX hXf K
    split_ifs with h
    · exact this
    · rcases Nat.even_or_odd (numBlackEdges X K) with he | ho
      · obtain ⟨r, hr⟩ := he; omega
      · exact absurd ho h
  omega

-- When `2 (n - c) > n - c_odd`, some cycle of `X ∪ Z` has at least three black edges.
omit [DecidableEq V] in
theorem exists_three_le_numBlackEdges (hX : Function.Involutive X) (hXf : ∀ v, X v ≠ v)
    (h : (Fintype.card V / 2 - numOddCycles X Z) / 2 < Fintype.card V / 2 - numCycles X Z) :
    ∃ v, 3 ≤ numBlackEdges X ((breakpointGraph X Z).connectedComponentMk v) := by
  classical
  by_contra hc
  push Not at hc
  have h1 := sum_numBlackEdges (Z := Z) hX hXf
  have h2 := sum_ite_odd X Z
  have h3 : ∑ K : (breakpointGraph X Z).ConnectedComponent, numBlackEdges X K ≤
      ∑ K : (breakpointGraph X Z).ConnectedComponent,
        if Odd (numBlackEdges X K) then 1 else 2 := by
    refine Finset.sum_le_sum fun K _ => ?_
    induction K using ConnectedComponent.ind with
    | h v =>
      have := hc v
      split_ifs with ho
      · obtain ⟨r, hr⟩ := ho; omega
      · omega
  have h4 := numOddCycles_le_numCycles X Z
  omega

end Trivial

omit [DecidableEq V] in
theorem numOddCycles_mod_two {X Z : V → V} (hX : Function.Involutive X) (hXf : ∀ v, X v ≠ v) :
    numOddCycles X Z % 2 = (Fintype.card V / 2) % 2 := by
  classical
  have h1 := sum_numBlackEdges (Z := Z) hX hXf
  have h2 := card_filter_odd_mod_two
    (Finset.univ : Finset (breakpointGraph X Z).ConnectedComponent) fun K => numBlackEdges X K
  rw [← numOddCycles_eq_card] at h2
  omega

/-! ### Two-breaks are DCJs -/

section TwoBreak

variable {X Y : V → V}

omit [Fintype V] in
theorem isKBreak_two_of_isDCJ (hX : Function.Involutive X) (hXf : ∀ v, X v ≠ v)
    (h : IsDCJ X Y) : IsKBreak 2 X Y := by
  obtain ⟨p, r, hp, hr, hpr, hXpr, rfl⟩ := h
  refine ⟨dcj_involutive hX hp hr hpr hXpr, dcj_ne_self hX hXf hpr hXpr, ?_,
    [p, X p, r, X r].toFinset, (List.toFinset_card_le _).trans (by simp), ?_, ?_⟩
  · intro h
    have := congrFun h p
    rw [dcj_apply_left] at this
    exact hXpr this.symm
  · intro v hv
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
    rcases hv with rfl | rfl | rfl | rfl <;> simp [hX _]
  · intro v hv
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false, not_or] at hv
    exact dcj_apply_of_ne hv.1 hv.2.2.1 hv.2.1 hv.2.2.2

omit [Fintype V] in
theorem isDCJ_of_isKBreak_two [Finite V] (hX : Function.Involutive X) (hXf : ∀ v, X v ≠ v)
    (h : IsKBreak 2 X Y) : IsDCJ X Y := by
  have := Fintype.ofFinite V
  have hcard := h.card_changed_le
  obtain ⟨hY, hYf, hne, -⟩ := h
  obtain ⟨p, hp⟩ := changed_nonempty hne
  have hp' : Y p ≠ X p := mem_changed.1 hp
  have h1 : X p ≠ p := hXf p
  have h2 : X (Y p) ≠ Y p := hXf (Y p)
  have h3 : p ≠ Y p := fun h => hYf p h.symm
  have h4 : X p ≠ Y p := fun h => hp' h.symm
  have h5 : X (Y p) ≠ p := fun h => h4 (by
    calc X p = X (X (Y p)) := by rw [h]
      _ = Y p := hX _)
  have h6 : X (Y p) ≠ X p := fun h => h3 (hX.injective h).symm
  have mr : Y p ∈ changed X Y := mem_changed_right hX hY hp
  have mXp : X p ∈ changed X Y := mem_changed_left hX hY hp
  have mXr : X (Y p) ∈ changed X Y := mem_changed_left hX hY mr
  have hall : ∀ w ∈ changed X Y, w = p ∨ w = Y p ∨ w = X p ∨ w = X (Y p) := by
    intro w hw
    by_contra hw'
    push Not at hw'
    have hsub : [w, p, Y p, X p, X (Y p)].toFinset ⊆ changed X Y := by
      intro x hx
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
    have hnd : [w, p, Y p, X p, X (Y p)].Nodup := by
      simp [hw'.1, hw'.2.1, hw'.2.2.1, hw'.2.2.2, h3, h1.symm, h5.symm, h4.symm, h2.symm,
        h6.symm]
    have := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd] at this
    simp only [List.length_cons, List.length_nil] at this
    omega
  have hYXp : Y (X p) = X (Y p) := by
    rcases hall _ (mem_changed_right hX hY mXp) with h | h | h | h
    · exact absurd (by
        calc X p = Y (Y (X p)) := (hY _).symm
          _ = Y p := by rw [h]) h4
    · exact absurd (hY.injective h) h1
    · exact absurd h (hYf (X p))
    · exact h
  refine ⟨p, Y p, h1, h2, h3, h4, ?_⟩
  funext v
  by_cases hv1 : v = p
  · subst hv1; rw [dcj_apply_left]
  by_cases hv2 : v = Y p
  · subst hv2; rw [dcj_apply_right h3]; exact hY p
  by_cases hv3 : v = X p
  · subst hv3; rw [dcj_apply_left_partner h1 h4]; exact hYXp
  by_cases hv4 : v = X (Y p)
  · subst hv4; rw [dcj_apply_right_partner hX h2 h3 h4, ← hYXp, hY]
  · rw [dcj_apply_of_ne hv1 hv2 hv3 hv4]
    by_contra hc
    rcases hall v (mem_changed.2 hc) with h | h | h | h <;> contradiction

omit [Fintype V] in
-- On genomes covering all vertices, `2`-breaks are the DCJs.
theorem isKBreak_two_iff [Finite V] (hX : Function.Involutive X) (hXf : ∀ v, X v ≠ v) :
    IsKBreak 2 X Y ↔ IsDCJ X Y :=
  ⟨isDCJ_of_isKBreak_two hX hXf, isKBreak_two_of_isDCJ hX hXf⟩

omit [Fintype V] in
theorem isChain_isKBreak_two_iff [Finite V] : ∀ (l : List (V → V)) (X : V → V),
    Function.Involutive X → (∀ v, X v ≠ v) →
      ((X :: l).IsChain (IsKBreak 2) ↔ (X :: l).IsChain IsDCJ)
  | [], _, _, _ => by simp
  | Y :: l, X, hX, hXf => by
    rw [List.isChain_cons_cons, List.isChain_cons_cons]
    constructor
    · rintro ⟨h, hc⟩
      exact ⟨isDCJ_of_isKBreak_two hX hXf h, (isChain_isKBreak_two_iff l Y h.1 h.2.1).1 hc⟩
    · rintro ⟨h, hc⟩
      have h' := isKBreak_two_of_isDCJ hX hXf h
      exact ⟨h', (isChain_isKBreak_two_iff l Y h'.1 h'.2.1).2 hc⟩

omit [Fintype V] in
theorem kBreakDist_two_eq_dcjDist [Finite V] (hX : Function.Involutive X) (hXf : ∀ v, X v ≠ v) :
    kBreakDist 2 X Y = dcjDist X Y := by
  unfold kBreakDist dcjDist
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq]
  constructor <;> rintro ⟨l, hc, hl, hm⟩ <;> refine ⟨l, ?_, hl, hm⟩
  · exact (isChain_isKBreak_two_iff l X hX hXf).1 hc
  · exact (isChain_isKBreak_two_iff l X hX hXf).2 hc

end TwoBreak

/-! ### Steps that split cycles -/

section Steps

variable {W Z : V → V}

-- A DCJ creating an adjacency of `Z` is a `2`-break with two breaks that adds one cycle.
theorem exists_twoBreak_step (hW : Function.Involutive W) (hWf : ∀ v, W v ≠ v)
    (hZ : Function.Involutive Z) (hZf : ∀ v, Z v ≠ v) (hne : W ≠ Z) :
    ∃ W', IsKBreak 2 W W' ∧ numBreaks W W' = 2 ∧ numCycles W' Z = numCycles W Z + 1 := by
  obtain ⟨p, hp⟩ : ∃ p, W p ≠ Z p := by
    by_contra h
    push Not at h
    exact hne (funext h)
  have hD : IsDCJ W (dcj W p (Z p)) := ⟨p, Z p, hWf p, hWf (Z p), (hZf p).symm, hp, rfl⟩
  have hK := isKBreak_two_of_isDCJ hW hWf hD
  have hc : numCycles (dcj W p (Z p)) Z = numCycles W Z + 1 := by
    rw [numCycles_comm, numCycles_dcj_split hZ hW hZf hWf hp, numCycles_comm]
  refine ⟨_, hK, le_antisymm (hK.numBreaks_le hW hWf) ?_, hc⟩
  have := numCycles_add_one_le hW hWf hK.1 hK.2.1 hZ hK.2.2.1
  omega

open Classical in
-- In a cycle of `W ∪ Z` with at least three black edges, a complete `3`-break cuts off two trivial
-- cycles: it adds two cycles and two odd cycles.
theorem exists_complete_threeBreak_step (hW : Function.Involutive W) (hWf : ∀ v, W v ≠ v)
    (hZ : Function.Involutive Z) (hZf : ∀ v, Z v ≠ v) {p : V}
    (hp : 3 ≤ numBlackEdges W ((breakpointGraph W Z).connectedComponentMk p)) :
    ∃ W', IsKBreak 3 W W' ∧ numBreaks W W' = 3 ∧ numCycles W' Z = numCycles W Z + 2 ∧
      numOddCycles W' Z = numOddCycles W Z + 2 := by
  have hpZ : W p ≠ Z p := by
    intro h
    rw [numBlackEdges_eq_one hW hZ h] at hp
    omega
  have hq : W (Z p) ≠ Z (W p) := by
    intro h
    have hZW : Z (W (Z p)) = W p := by rw [h, hZ]
    have hsub : ∀ w, (breakpointGraph W Z).Reachable p w →
        w = p ∨ w = W p ∨ w = Z p ∨ w = W (Z p) := by
      intro w hw
      have hw' := (reachable_iff_reflTransGen p w).1 hw
      clear hw
      induction hw' with
      | refl => exact Or.inl rfl
      | @tail a b _ hab ha =>
        rw [breakpointGraph_adj hW hZ] at hab
        obtain ⟨-, hb | hb⟩ := hab <;> rw [← hb] <;> rcases ha with ha | ha | ha | ha <;>
          rw [ha] <;> simp [hW p, hW (Z p), hZ p, ← h, hZW]
    have hcard := two_mul_numBlackEdges hW hWf ((breakpointGraph W Z).connectedComponentMk p)
    have hsub' : (Finset.univ.filter fun v => (breakpointGraph W Z).connectedComponentMk v =
        (breakpointGraph W Z).connectedComponentMk p) ⊆ [p, W p, Z p, W (Z p)].toFinset := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have := hsub w (ConnectedComponent.eq.1 hw).symm
      simpa using this
    have := (Finset.card_le_card hsub').trans (List.toFinset_card_le _)
    simp only [List.length_cons, List.length_nil] at this
    omega
  set W1 := dcj W p (Z p) with hW1
  have hW1i : Function.Involutive W1 := dcj_involutive hW (hWf p) (hWf (Z p)) (hZf p).symm hpZ
  have hW1f : ∀ v, W1 v ≠ v := dcj_ne_self hW hWf (hZf p).symm hpZ
  have hc1 : numCycles W1 Z = numCycles W Z + 1 := by
    rw [numCycles_comm, hW1, numCycles_dcj_split hZ hW hZf hWf hpZ, numCycles_comm]
  have hW1Wp : W1 (W p) = W (Z p) := dcj_apply_left_partner (hWf p) hpZ
  have hW1p : W1 p = Z p := dcj_apply_left W p (Z p)
  have a1 : Z (W p) ≠ p := fun h => hpZ (by
    calc W p = Z (Z (W p)) := (hZ _).symm
      _ = Z p := by rw [h])
  have a2 : Z (W p) ≠ Z p := fun h => hWf p (hZ.injective h)
  have a3 : Z (W p) ≠ W p := hZf (W p)
  have a4 : Z (W p) ≠ W (Z p) := fun h => hq h.symm
  have hW1Z : W1 (Z (W p)) = W (Z (W p)) := dcj_apply_of_ne a1 a2 a3 a4
  have hq' : W1 (W p) ≠ Z (W p) := by rw [hW1Wp]; exact hq
  set W2 := dcj W1 (W p) (Z (W p)) with hW2
  have hW2i : Function.Involutive W2 :=
    dcj_involutive hW1i (hW1f _) (hW1f _) (hZf (W p)).symm hq'
  have hW2f : ∀ v, W2 v ≠ v := dcj_ne_self hW1i hW1f (hZf (W p)).symm hq'
  have hc2 : numCycles W2 Z = numCycles W1 Z + 1 := by
    rw [numCycles_comm, hW2, numCycles_dcj_split hZ hW1i hZf hW1f hq', numCycles_comm]
  have hW2Wp : W2 (W p) = Z (W p) := dcj_apply_left _ _ _
  have b1 : p ≠ W p := (hWf p).symm
  have b2 : p ≠ Z (W p) := a1.symm
  have b3 : p ≠ W (Z p) := fun h => hpZ (by
    calc W p = W (W (Z p)) := by rw [← h]
      _ = Z p := hW _)
  have b4 : p ≠ W (Z (W p)) := fun h => a3 (by
    calc Z (W p) = W (W (Z (W p))) := (hW _).symm
      _ = W p := by rw [← h])
  have hW2p : W2 p = Z p := by
    rw [hW2, dcj_apply_of_ne b1 b2 (by rw [hW1Wp]; exact b3) (by rw [hW1Z]; exact b4), hW1p]
  set S : Finset V := [p, W p, Z p, W (Z p), Z (W p), W (Z (W p))].toFinset with hS
  have hagree : ∀ v ∉ S, W2 v = W v := by
    intro v hv
    simp only [hS, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false, not_or] at hv
    obtain ⟨v1, v2, v3, v4, v5, v6⟩ := hv
    rw [hW2, dcj_apply_of_ne v2 v5 (by rw [hW1Wp]; exact v4) (by rw [hW1Z]; exact v6), hW1,
      dcj_apply_of_ne v1 v3 v2 v4]
  have hne : W2 ≠ W := by
    intro h
    rw [h] at hc2
    omega
  have hS3 : S.card ≤ 2 * 3 := (List.toFinset_card_le _).trans (by simp)
  have hSc : ∀ v ∈ S, W v ∈ S := by
    intro v hv
    simp only [hS, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
    rcases hv with h | h | h | h | h | h <;> rw [h] <;> simp [hW p, hW (Z p), hW (Z (W p))]
  have hK : IsKBreak 3 W W2 := ⟨hW2i, hW2f, hne, S, hS3, hSc, hagree⟩
  have hb : numBreaks W W2 = 3 := by
    refine le_antisymm (hK.numBreaks_le hW hWf) ?_
    have := numCycles_add_one_le hW hWf hW2i hW2f hZ hne
    omega
  refine ⟨W2, hK, hb, by omega, ?_⟩
  -- the changed vertices all lie on the cycle of `p`
  have hreach : ∀ v ∈ S, (breakpointGraph W Z).Reachable p v := by
    intro v hv
    simp only [hS, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hv
    have r1 : (breakpointGraph W Z).Reachable p (W p) := reachable_left p
    have r2 : (breakpointGraph W Z).Reachable p (Z p) := reachable_right p
    have r3 : (breakpointGraph W Z).Reachable p (W (Z p)) := r2.trans (reachable_left _)
    have r4 : (breakpointGraph W Z).Reachable p (Z (W p)) := r1.trans (reachable_right _)
    have r5 : (breakpointGraph W Z).Reachable p (W (Z (W p))) := r4.trans (reachable_left _)
    rcases hv with h | h | h | h | h | h <;> rw [h] <;> assumption
  have hpch : p ∈ changed W W2 := mem_changed.2 (by rw [hW2p]; exact hpZ.symm)
  have hA : (changed W W2).image (breakpointGraph W Z).connectedComponentMk =
      {(breakpointGraph W Z).connectedComponentMk p} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_image.2 ⟨p, hpch, rfl⟩, ?_⟩
    intro K hK
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hK
    have hvS : v ∈ S := by
      by_contra h
      exact (mem_changed.1 hv) (hagree v h)
    exact (ConnectedComponent.eq.2 (hreach v hvS)).symm
  have hF := numCycles_add_card_eq hW hW2i hZ
  rw [hA, Finset.card_singleton] at hF
  have hpA : (breakpointGraph W2 Z).connectedComponentMk p ∈
      (changed W W2).image (breakpointGraph W2 Z).connectedComponentMk :=
    Finset.mem_image.2 ⟨p, hpch, rfl⟩
  have hWpA : (breakpointGraph W2 Z).connectedComponentMk (W p) ∈
      (changed W W2).image (breakpointGraph W2 Z).connectedComponentMk :=
    Finset.mem_image.2 ⟨W p, mem_changed.2 (by rw [hW2Wp, hW p]; exact a1), rfl⟩
  have hdist : (breakpointGraph W2 Z).connectedComponentMk (W p) ≠
      (breakpointGraph W2 Z).connectedComponentMk p := by
    intro h
    have hmem : W p ∈ ((breakpointGraph W2 Z).connectedComponentMk p).supp := by
      rw [ConnectedComponent.mem_supp_iff]; exact h
    rw [supp_eq_pair hW2i hZ hW2p, hW2p] at hmem
    rcases hmem with h | h
    · exact hWf p h
    · exact hpZ h
  have hodd1 := numBlackEdges_eq_one hW2i hZ hW2p
  have hodd2 := numBlackEdges_eq_one hW2i hZ hW2Wp
  have hge : 2 ≤ (((changed W W2).image (breakpointGraph W2 Z).connectedComponentMk).filter
      fun K => Odd (numBlackEdges W2 K)).card := by
    have hsub : ({(breakpointGraph W2 Z).connectedComponentMk p,
        (breakpointGraph W2 Z).connectedComponentMk (W p)} : Finset _) ⊆
        ((changed W W2).image (breakpointGraph W2 Z).connectedComponentMk).filter
          fun K => Odd (numBlackEdges W2 K) := by
      intro K hK
      rw [Finset.mem_insert, Finset.mem_singleton] at hK
      rcases hK with rfl | rfl
      · exact Finset.mem_filter.2 ⟨hpA, by rw [hodd1]; exact odd_one⟩
      · exact Finset.mem_filter.2 ⟨hWpA, by rw [hodd2]; exact odd_one⟩
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair hdist.symm] at this
  have hle := Finset.card_filter_le
    ((changed W W2).image (breakpointGraph W2 Z).connectedComponentMk)
    fun K => Odd (numBlackEdges W2 K)
  have hO := numOddCycles_add_card_eq hW hW2i hZ
  rw [hA] at hO
  have p1 := card_filter_odd_mod_two
    ((changed W W2).image (breakpointGraph W2 Z).connectedComponentMk) fun K => numBlackEdges W2 K
  have hsum := sum_numBlackEdges_eq hW hWf hW2i hW2f hZ
  rw [hA, Finset.sum_singleton] at hsum
  rw [← hsum] at p1
  rcases Nat.even_or_odd (numBlackEdges W ((breakpointGraph W Z).connectedComponentMk p)) with
    he | ho
  · have he' : ¬ Odd (numBlackEdges W ((breakpointGraph W Z).connectedComponentMk p)) :=
      Nat.not_odd_iff_even.2 he
    have h0 : (({(breakpointGraph W Z).connectedComponentMk p} : Finset _).filter
        fun K => Odd (numBlackEdges W K)).card = 0 := by
      simp [Finset.filter_singleton, he']
    have := Nat.even_iff.1 he
    omega
  · have h1 : (({(breakpointGraph W Z).connectedComponentMk p} : Finset _).filter
        fun K => Odd (numBlackEdges W K)).card = 1 := by
      simp [Finset.filter_singleton, ho]
    have := Nat.odd_iff.1 ho
    omega

end Steps

/-! ### Series of k-breaks -/

section Series

variable {Z : V → V}

omit [Fintype V] [DecidableEq V] in
theorem kBreakDist_le {k : ℕ} {X Y : V → V} {l : List (V → V)}
    (hc : (X :: l).IsChain (IsKBreak k)) (hl : (X :: l).getLast? = some Y) :
    kBreakDist k X Y ≤ l.length :=
  Nat.sInf_le ⟨l, hc, hl, rfl⟩

-- Along a series of `k`-breaks, each step making `β` breaks adds at most `β - 1` cycles.
theorem numCycles_add_length_le (hZ : Function.Involutive Z) {k : ℕ} :
    ∀ (l : List (V → V)) (X W : V → V), Function.Involutive X → (∀ v, X v ≠ v) →
      (X :: l).IsChain (IsKBreak k) → (X :: l).getLast? = some W →
      numCycles W Z + l.length ≤ numCycles X Z + numBreaksAlong X l
  | [], X, W, _, _, _, hl => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hl; simp [numBreaksAlong]
  | Y :: l, X, W, hX, hXf, hc, hl => by
    rw [List.isChain_cons_cons] at hc
    obtain ⟨h, hc⟩ := hc
    have ih := numCycles_add_length_le hZ l Y W h.1 h.2.1 hc (by simpa using hl)
    have := numCycles_add_one_le hX hXf h.1 h.2.1 hZ h.2.2.1
    simp only [List.length_cons, numBreaksAlong]
    omega

-- Along a series of `3`-breaks, each step adds at most two odd cycles.
omit [Fintype V] [DecidableEq V] in
theorem numOddCycles_le_add_length [Finite V] (hZ : Function.Involutive Z) :
    ∀ (l : List (V → V)) (X W : V → V), Function.Involutive X → (∀ v, X v ≠ v) →
      (X :: l).IsChain (IsKBreak 3) → (X :: l).getLast? = some W →
      numOddCycles W Z ≤ numOddCycles X Z + 2 * l.length
  | [], X, W, _, _, _, hl => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hl; simp
  | Y :: l, X, W, hX, hXf, hc, hl => by
    classical
    have := Fintype.ofFinite V
    rw [List.isChain_cons_cons] at hc
    obtain ⟨h, hc⟩ := hc
    have ih := numOddCycles_le_add_length hZ l Y W h.1 h.2.1 hc (by simpa using hl)
    have := numOddCycles_le_add_two hX hXf h.1 h.2.1 hZ (h.numBreaks_le hX hXf)
    simp only [List.length_cons]
    omega

-- Along a series of `3`-breaks, a complete step adds at most two cycles and any other at most one.
theorem numCycles_le_add_numComplete (hZ : Function.Involutive Z) :
    ∀ (l : List (V → V)) (X W : V → V), Function.Involutive X → (∀ v, X v ≠ v) →
      (X :: l).IsChain (IsKBreak 3) → (X :: l).getLast? = some W →
      numCycles W Z ≤ numCycles X Z + l.length + numCompleteAlong 3 X l
  | [], X, W, _, _, _, hl => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hl; simp
  | Y :: l, X, W, hX, hXf, hc, hl => by
    rw [List.isChain_cons_cons] at hc
    obtain ⟨h, hc⟩ := hc
    have ih := numCycles_le_add_numComplete hZ l Y W h.1 h.2.1 hc (by simpa using hl)
    have h1 := numCycles_add_one_le hX hXf h.1 h.2.1 hZ h.2.2.1
    have h2 := h.numBreaks_le hX hXf
    simp only [List.length_cons, numCompleteAlong]
    split_ifs with hb <;> omega

omit [Fintype V] [DecidableEq V] in
-- Two series, from `X` to `M` and from `M` on, join into one (`List.IsChain.append`).
private theorem chain_append {R : (V → V) → (V → V) → Prop} {l₁ l₂ : List (V → V)}
    {X M : V → V} (hc₁ : (X :: l₁).IsChain R) (hl₁ : (X :: l₁).getLast? = some M)
    (hc₂ : (M :: l₂).IsChain R) :
    (X :: (l₁ ++ l₂)).IsChain R ∧ (X :: (l₁ ++ l₂)).getLast? = (M :: l₂).getLast? := by
  rw [← List.cons_append]
  refine ⟨hc₁.append (List.isChain_cons.1 hc₂).2 fun x hx y hy => ?_, ?_⟩
  · rw [hl₁, Option.mem_some_iff] at hx
    subst hx
    exact (List.isChain_cons.1 hc₂).1 y hy
  · rw [List.getLast?_append, hl₁]
    cases l₂ <;> simp [List.getLast?_cons]

-- The breaks and the complete steps of two joined series add up.
private theorem numBreaksAlong_append :
    ∀ (l₁ : List (V → V)) (X M : V → V) (l₂ : List (V → V)), (X :: l₁).getLast? = some M →
      numBreaksAlong X (l₁ ++ l₂) = numBreaksAlong X l₁ + numBreaksAlong M l₂ ∧
        numCompleteAlong 3 X (l₁ ++ l₂) = numCompleteAlong 3 X l₁ + numCompleteAlong 3 M l₂
  | [], X, M, l₂, hl => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hl
    simp [numBreaksAlong, numCompleteAlong]
  | Y :: l₁, X, M, l₂, hl => by
    obtain ⟨h1, h2⟩ := numBreaksAlong_append l₁ Y M l₂ (by simpa using hl)
    rw [List.cons_append, numBreaksAlong, numBreaksAlong, h1, numCompleteAlong, numCompleteAlong,
      h2]
    omega

-- From `W`, `n - c(W, Z)` cycle-splitting `2`-breaks reach `Z`.
theorem exists_twoBreak_series (hZ : Function.Involutive Z) (hZf : ∀ v, Z v ≠ v) :
    ∀ (j : ℕ) (W : V → V), Function.Involutive W → (∀ v, W v ≠ v) →
      Fintype.card V / 2 - numCycles W Z = j →
      ∃ l : List (V → V), (W :: l).IsChain (IsKBreak 3) ∧ (W :: l).getLast? = some Z ∧
        l.length = j ∧ numBreaksAlong W l = 2 * j ∧ numCompleteAlong 3 W l = 0
  | 0, W, hW, hWf, hj => by
    have hWZ : W = Z := by
      by_contra hne
      obtain ⟨W', hK, -, hc⟩ := exists_twoBreak_step hW hWf hZ hZf hne
      have h1 := numCycles_le hZ hZf W'
      have h2 := numCycles_le hZ hZf W
      omega
    subst hWZ
    exact ⟨[], List.isChain_singleton _, rfl, rfl, rfl, rfl⟩
  | j + 1, W, hW, hWf, hj => by
    have hne : W ≠ Z := by
      rintro rfl
      rw [numCycles_self hW hWf] at hj
      omega
    obtain ⟨W', hK, hb, hc⟩ := exists_twoBreak_step hW hWf hZ hZf hne
    have h1 := numCycles_le hZ hZf W'
    obtain ⟨l, hl1, hl2, hl3, hl4, hl5⟩ :=
      exists_twoBreak_series hZ hZf j W' hK.1 hK.2.1 (by omega)
    refine ⟨W' :: l, List.IsChain.cons_cons (hK.mono (by norm_num)) hl1, by simpa using hl2,
      by simp [hl3], ?_, ?_⟩
    · simp only [numBreaksAlong, hb, hl4]
      ring
    · simp [numCompleteAlong, hb, hl5]

-- From `W`, `s` complete `3`-breaks each cut off two trivial cycles, while
-- `s + (n - c_odd)/2 ≤ n - c`.
theorem exists_complete_series (hZ : Function.Involutive Z) (hZf : ∀ v, Z v ≠ v) :
    ∀ (s : ℕ) (W : V → V), Function.Involutive W → (∀ v, W v ≠ v) →
      s + (Fintype.card V / 2 - numOddCycles W Z) / 2 ≤ Fintype.card V / 2 - numCycles W Z →
      ∃ (W' : V → V) (l : List (V → V)), (W :: l).IsChain (IsKBreak 3) ∧
        (W :: l).getLast? = some W' ∧ Function.Involutive W' ∧ (∀ v, W' v ≠ v) ∧
        l.length = s ∧ numCycles W' Z = numCycles W Z + 2 * s ∧
        numOddCycles W' Z = numOddCycles W Z + 2 * s ∧ numBreaksAlong W l = 3 * s ∧
        numCompleteAlong 3 W l = s
  | 0, W, hW, hWf, _ =>
    ⟨W, [], List.isChain_singleton _, rfl, hW, hWf, rfl, by simp, by simp, rfl, rfl⟩
  | s + 1, W, hW, hWf, hs => by
    obtain ⟨p, hp⟩ := exists_three_le_numBlackEdges (Z := Z) hW hWf (by omega)
    obtain ⟨W1, hK, hb, hc, ho⟩ := exists_complete_threeBreak_step hW hWf hZ hZf hp
    have h1 := numCycles_le hZ hZf W1
    have h2 := numOddCycles_le_numCycles W Z
    obtain ⟨W', l, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9⟩ :=
      exists_complete_series hZ hZf s W1 hK.1 hK.2.1 (by omega)
    refine ⟨W', W1 :: l, List.IsChain.cons_cons hK hl1, by simpa using hl2, hl3, hl4,
      by simp [hl5], by omega, by omega, ?_, ?_⟩
    · simp only [numBreaksAlong, hb, hl8]
      ring
    · simp only [numCompleteAlong, hb, hl9, ite_true]
      ring

-- The series of the source: `min t (d₂ - d₃)` complete `3`-breaks cutting off two trivial cycles
-- each, then `2`-breaks cutting off one each.
theorem exists_series {X : V → V} (hX : Function.Involutive X) (hXf : ∀ v, X v ≠ v)
    (hZ : Function.Involutive Z) (hZf : ∀ v, Z v ≠ v) (t : ℕ) :
    ∃ l : List (V → V), (X :: l).IsChain (IsKBreak 3) ∧ (X :: l).getLast? = some Z ∧
      l.length = max (Fintype.card V / 2 - numCycles X Z - t)
        ((Fintype.card V / 2 - numOddCycles X Z) / 2) ∧
      numCompleteAlong 3 X l ≤ t ∧
      numBreaksAlong X l = 2 * (Fintype.card V / 2 - numCycles X Z) -
        min t (Fintype.card V / 2 - numCycles X Z -
          (Fintype.card V / 2 - numOddCycles X Z) / 2) := by
  have hc := numCycles_le hZ hZf X
  have ho := numOddCycles_le_numCycles X Z
  have h2 := two_mul_numCycles_le (Z := Z) hX hXf
  have hpar := numOddCycles_mod_two (Z := Z) hX hXf
  obtain ⟨W', l₁, hl1, hl2, hW', hW'f, hl3, hl4, hl5, hl6, hl7⟩ :=
    exists_complete_series hZ hZf
      (min t (Fintype.card V / 2 - numCycles X Z - (Fintype.card V / 2 - numOddCycles X Z) / 2))
      X hX hXf (by omega)
  have hc' := numCycles_le hZ hZf W'
  obtain ⟨l₂, hm1, hm2, hm3, hm4, hm5⟩ :=
    exists_twoBreak_series hZ hZf _ W' hW' hW'f rfl
  obtain ⟨j1, j2⟩ := chain_append hl1 hl2 hm1
  obtain ⟨j3, j4⟩ := numBreaksAlong_append l₁ X W' l₂ hl2
  refine ⟨l₁ ++ l₂, j1, j2.trans hm2, ?_, ?_, ?_⟩
  · rw [List.length_append, hl3, hm3]
    omega
  · rw [j4, hl7, hm5]
    omega
  · rw [j3, hl6, hm4]
    omega

end Series

/-! ### Exactly `k` adjacencies -/

section Exact

variable {X Y : V → V}

omit [DecidableEq V] in
-- An `X`-closed set grows by adjacencies of `X` to any even size up to `|V|`.
private theorem exists_superset_card_eq (hX : Function.Involutive X) (hXf : ∀ v, X v ≠ v) :
    ∀ (m : ℕ) (S : Finset V), (∀ v ∈ S, X v ∈ S) → S.card + 2 * m ≤ Fintype.card V →
      ∃ T : Finset V, S ⊆ T ∧ T.card = S.card + 2 * m ∧ ∀ v ∈ T, X v ∈ T
  | 0, S, hS, _ => ⟨S, subset_rfl, by simp, hS⟩
  | m + 1, S, hS, hcard => by
    classical
    obtain ⟨w, hw⟩ : ∃ w, w ∉ S := by
      by_contra h
      push Not at h
      rw [Finset.eq_univ_of_forall h, Finset.card_univ] at hcard
      omega
    have hXw : X w ∉ S := fun h => hw (by rw [← hX w]; exact hS _ h)
    have hw' : w ∉ insert (X w) S := by
      rw [Finset.mem_insert, not_or]
      exact ⟨(hXf w).symm, hw⟩
    have hc : (insert w (insert (X w) S)).card = S.card + 2 := by
      rw [Finset.card_insert_of_notMem hw', Finset.card_insert_of_notMem hXw]
    have hS' : ∀ v ∈ insert w (insert (X w) S), X v ∈ insert w (insert (X w) S) := by
      intro v hv
      simp only [Finset.mem_insert] at hv ⊢
      rcases hv with rfl | rfl | hv
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (hX _)
      · exact Or.inr (Or.inr (hS v hv))
    obtain ⟨T, hT1, hT2, hT3⟩ := exists_superset_card_eq hX hXf m _ hS' (by omega)
    refine ⟨T, fun v hv => hT1 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv)), ?_, hT3⟩
    omega

omit [DecidableEq V] in
-- For genomes with at least `k` adjacencies, `k`-breaks are the source's: they cut exactly `k`
-- adjacencies of `X` and join their extremities in a new way.
theorem isKBreak_iff_exists_card_eq (hX : Function.Involutive X) (hXf : ∀ v, X v ≠ v) {k : ℕ}
    (hk : 2 * k ≤ Fintype.card V) :
    IsKBreak k X Y ↔ Function.Involutive Y ∧ (∀ v, Y v ≠ v) ∧ Y ≠ X ∧
      ∃ S : Finset V, S.card = 2 * k ∧ (∀ v ∈ S, X v ∈ S) ∧ ∀ v ∉ S, Y v = X v := by
  classical
  constructor
  · intro h
    have hcard := h.card_changed_le
    obtain ⟨hY, hYf, hne, -⟩ := h
    have heven := two_mul_numBreaks hX hXf hY
    obtain ⟨T, hT1, hT2, hT3⟩ := exists_superset_card_eq hX hXf (k - numBreaks X Y) (changed X Y)
      (fun v hv => mem_changed_left hX hY hv) (by omega)
    refine ⟨hY, hYf, hne, T, by omega, hT3, fun v hv => ?_⟩
    by_contra h'
    exact hv (hT1 (mem_changed.2 h'))
  · rintro ⟨hY, hYf, hne, S, hS, hS1, hS2⟩
    exact ⟨hY, hYf, hne, S, hS.le, hS1, hS2⟩

end Exact

/-! ### The distances and the bounds on breaks -/

section Main

variable {P Q : V → V}

omit [DecidableEq V] in
theorem kBreakDist_two_eq (hP : Function.Involutive P) (hPf : ∀ v, P v ≠ v)
    (hQ : Function.Involutive Q) (hQf : ∀ v, Q v ≠ v) :
    kBreakDist 2 P Q = Fintype.card V / 2 - numCycles P Q := by
  classical
  rw [kBreakDist_two_eq_dcjDist hP hPf, dcjDist_eq hP hPf hQ hQf, Nat.card_eq_fintype_card]

omit [DecidableEq V] in
theorem kBreakDist_three_eq (hP : Function.Involutive P) (hPf : ∀ v, P v ≠ v)
    (hQ : Function.Involutive Q) (hQf : ∀ v, Q v ≠ v) :
    kBreakDist 3 P Q = (Fintype.card V / 2 - numOddCycles P Q) / 2 := by
  classical
  have hc := numCycles_le hQ hQf P
  have h2 := two_mul_numCycles_le (Z := Q) hP hPf
  obtain ⟨l, hc1, hl, hlen, -, -⟩ :=
    exists_series hP hPf hQ hQf (Fintype.card V / 2 - numCycles P Q)
  apply le_antisymm
  · calc kBreakDist 3 P Q ≤ l.length := kBreakDist_le hc1 hl
      _ = _ := by rw [hlen]; omega
  · refine le_csInf ⟨_, l, hc1, hl, rfl⟩ ?_
    rintro m ⟨l', hc', hl', rfl⟩
    have := numOddCycles_le_add_length hQ l' P Q hP hPf hc' hl'
    rw [numOddCycles_self hQ, numCycles_self hQ hQf] at this
    omega

theorem length_add_kBreakDist_two_le (hP : Function.Involutive P) (hPf : ∀ v, P v ≠ v)
    (hQ : Function.Involutive Q) (hQf : ∀ v, Q v ≠ v) {k : ℕ} {l : List (V → V)}
    (hc : (P :: l).IsChain (IsKBreak k)) (hl : (P :: l).getLast? = some Q) :
    l.length + kBreakDist 2 P Q ≤ numBreaksAlong P l := by
  have h1 := numCycles_add_length_le hQ l P Q hP hPf hc hl
  rw [numCycles_self hQ hQf] at h1
  have h2 := numCycles_le hQ hQf P
  rw [kBreakDist_two_eq hP hPf hQ hQf]
  omega

-- Pigeonhole: breaks placed at `b` breakpoints reuse one at least `breaks - b` times.
theorem sub_le_numReuses {pos : List (Sym2 V)}
    (h : ∀ e ∈ pos, e ∈ adjacencies P \ adjacencies Q) :
    pos.length - numBreaks P Q ≤ numReuses pos := by
  have hsub : pos.dedup.toFinset ⊆ adjacencies P \ adjacencies Q := by
    intro e he
    rw [List.mem_toFinset, List.mem_dedup] at he
    exact h e he
  have hd : pos.dedup.toFinset.card = pos.dedup.length :=
    List.toFinset_card_of_nodup (List.nodup_dedup pos)
  have h1 := Finset.card_le_card hsub
  unfold numReuses numBreaks
  omega

end Main

/-- **k-break distances and lower bounds on breakpoint reuse.** Let `P` and `Q` be genomes on the
vertex set `V` of their circular breakpoint graph, involutions of `V` with no fixed point, so that
each has `n = |V|/2` adjacencies (black edges; `n = |P|`, the number of synteny blocks). Let
`c = numCycles P Q` be the number of cycles of their breakpoint graph and
`c_odd = numOddCycles P Q` the number of those with an odd number of black edges, and write `d_k`
for the `k`-break distance `kBreakDist k P Q`. A series of `m` `k`-breaks from `P` to `Q` is a
list `l` of length `m` such that `P :: l` is a chain of `k`-breaks (`IsKBreak k`) ending at `Q`;
its number of breaks `numBreaksAlong P l` is the sum of `numBreaks` over its steps, and
`numCompleteAlong 3 P l` counts its steps making exactly three breaks, its complete `3`-breaks.
Then, with subtraction truncated at `0`:
1. `d_2 = n - c`;
2. `d_3 = (n - c_odd)/2`;
3. every series of `m` `k`-breaks from `P` to `Q` makes at least `m + d_2` breaks, and some series
   of `d_3` `3`-breaks from `P` to `Q` makes exactly `d_3 + d_2` breaks;
4. every series of `m` `3`-breaks from `P` to `Q` with `t` complete `3`-breaks has
   `m ≥ max (d_2 - t) d_3`; for every `t`, some series of exactly `max (d_2 - t) d_3` `3`-breaks
   from `P` to `Q` has at most `t` complete `3`-breaks; and every series of `3`-breaks from `P` to
   `Q` with `t` complete `3`-breaks makes at least `d_2 + max (d_2 - t) d_3` breaks, and at least
   `2 d_2 - t` breaks when `t ≤ d_2 - d_3`;
5. let `b = numBreaks P Q` be the number of breakpoints of `P` and `Q`, the adjacencies of `P`
   that are not adjacencies of `Q` (`adjacencies P \ adjacencies Q`). If the breaks of a series
   of `k`-breaks from `P` to `Q` are placed at breakpoints, as a list of breakpoints with one
   entry per break, then at least `(number of breaks) - b` entries repeat an earlier entry
   (`numReuses`): the series reuses breakpoints at least that many times. If moreover `n = 281`,
   `d_2 = 246` and `d_3 = 139`, the values the source reports for the circularized human and
   mouse genomes on 281 synteny blocks, then every series of `3`-breaks from `P` to `Q` makes at
   least `385` breaks, reuses breakpoints at least `104` times however its breaks are placed at
   breakpoints, and has reuse rate `(number of breaks)/b` at least `385/281`, as `0 < b ≤ n`.

A `k`-break here cuts at most `k` adjacencies and joins their extremities in a new way, so a
`2`-break is also a `3`-break, as in the source.

Source: M. A. Alekseyev and P. A. Pevzner, "Are there rearrangement hotspots in the human
genome?", PLoS Comput. Biol. 3(11) (2007) e209, Results: Theorems 1 and 2 (Multi-Break Distance
between Circular Genomes), Theorem 4, Corollary 5, Theorem 6 and Corollary 7 (Transpositions and
breakpoint re-use); the human and mouse values are the source's data. -/
theorem kBreak_distances_breakpoint_reuse {P Q : V → V} (hP : Function.Involutive P)
    (hPf : ∀ v, P v ≠ v) (hQ : Function.Involutive Q) (hQf : ∀ v, Q v ≠ v) :
    kBreakDist 2 P Q = Fintype.card V / 2 - numCycles P Q ∧
    kBreakDist 3 P Q = (Fintype.card V / 2 - numOddCycles P Q) / 2 ∧
    ((∀ (k : ℕ) (l : List (V → V)), (P :: l).IsChain (IsKBreak k) →
        (P :: l).getLast? = some Q → l.length + kBreakDist 2 P Q ≤ numBreaksAlong P l) ∧
      ∃ l : List (V → V), (P :: l).IsChain (IsKBreak 3) ∧ (P :: l).getLast? = some Q ∧
        l.length = kBreakDist 3 P Q ∧
        numBreaksAlong P l = kBreakDist 3 P Q + kBreakDist 2 P Q) ∧
    ((∀ l : List (V → V), (P :: l).IsChain (IsKBreak 3) → (P :: l).getLast? = some Q →
        max (kBreakDist 2 P Q - numCompleteAlong 3 P l) (kBreakDist 3 P Q) ≤ l.length) ∧
      (∀ t : ℕ, ∃ l : List (V → V), (P :: l).IsChain (IsKBreak 3) ∧
        (P :: l).getLast? = some Q ∧ l.length = max (kBreakDist 2 P Q - t) (kBreakDist 3 P Q) ∧
        numCompleteAlong 3 P l ≤ t) ∧
      (∀ l : List (V → V), (P :: l).IsChain (IsKBreak 3) → (P :: l).getLast? = some Q →
        kBreakDist 2 P Q + max (kBreakDist 2 P Q - numCompleteAlong 3 P l) (kBreakDist 3 P Q) ≤
          numBreaksAlong P l) ∧
      (∀ l : List (V → V), (P :: l).IsChain (IsKBreak 3) → (P :: l).getLast? = some Q →
        numCompleteAlong 3 P l ≤ kBreakDist 2 P Q - kBreakDist 3 P Q →
        2 * kBreakDist 2 P Q - numCompleteAlong 3 P l ≤ numBreaksAlong P l)) ∧
    ((∀ (k : ℕ) (l : List (V → V)) (pos : List (Sym2 V)), (P :: l).IsChain (IsKBreak k) →
        (P :: l).getLast? = some Q → pos.length = numBreaksAlong P l →
        (∀ e ∈ pos, e ∈ adjacencies P \ adjacencies Q) →
          numBreaksAlong P l - numBreaks P Q ≤ numReuses pos) ∧
      (Fintype.card V = 2 * 281 → kBreakDist 2 P Q = 246 → kBreakDist 3 P Q = 139 →
        ∀ l : List (V → V), (P :: l).IsChain (IsKBreak 3) → (P :: l).getLast? = some Q →
          385 ≤ numBreaksAlong P l ∧
          (∀ pos : List (Sym2 V), pos.length = numBreaksAlong P l →
            (∀ e ∈ pos, e ∈ adjacencies P \ adjacencies Q) → 104 ≤ numReuses pos) ∧
          (385 / 281 : ℚ) ≤ (numBreaksAlong P l : ℚ) / numBreaks P Q)) := by
  have h1 := kBreakDist_two_eq hP hPf hQ hQf
  have h2 := kBreakDist_three_eq hP hPf hQ hQf
  have hc := numCycles_le hQ hQf P
  have hc2 := two_mul_numCycles_le (Z := Q) hP hPf
  -- every series of `3`-breaks has `d_2 ≤ m + t` and `d_3 ≤ m`
  have hm : ∀ l : List (V → V), (P :: l).IsChain (IsKBreak 3) → (P :: l).getLast? = some Q →
      max (kBreakDist 2 P Q - numCompleteAlong 3 P l) (kBreakDist 3 P Q) ≤ l.length := by
    intro l hl1 hl2
    have := numCycles_le_add_numComplete hQ l P Q hP hPf hl1 hl2
    rw [numCycles_self hQ hQf] at this
    have h3 := kBreakDist_le hl1 hl2
    omega
  have hb : ∀ l : List (V → V), (P :: l).IsChain (IsKBreak 3) → (P :: l).getLast? = some Q →
      kBreakDist 2 P Q + max (kBreakDist 2 P Q - numCompleteAlong 3 P l) (kBreakDist 3 P Q) ≤
        numBreaksAlong P l := by
    intro l hl1 hl2
    have := hm l hl1 hl2
    have := length_add_kBreakDist_two_le hP hPf hQ hQf hl1 hl2
    omega
  have hr : ∀ (k : ℕ) (l : List (V → V)) (pos : List (Sym2 V)), (P :: l).IsChain (IsKBreak k) →
      (P :: l).getLast? = some Q → pos.length = numBreaksAlong P l →
      (∀ e ∈ pos, e ∈ adjacencies P \ adjacencies Q) →
          numBreaksAlong P l - numBreaks P Q ≤ numReuses pos := by
    intro k l pos _ _ hlen hpos
    rw [← hlen]
    exact sub_le_numReuses hpos
  refine ⟨h1, h2, ⟨fun k l hl1 hl2 => length_add_kBreakDist_two_le hP hPf hQ hQf hl1 hl2, ?_⟩,
    ⟨hm, ?_, hb, ?_⟩, ⟨hr, ?_⟩⟩
  · obtain ⟨l, hl1, hl2, hlen, -, hbr⟩ := exists_series hP hPf hQ hQf
      (Fintype.card V / 2 - numCycles P Q - (Fintype.card V / 2 - numOddCycles P Q) / 2)
    refine ⟨l, hl1, hl2, ?_, ?_⟩
    · rw [hlen, h2]; omega
    · rw [hbr, h1, h2]; omega
  · intro t
    obtain ⟨l, hl1, hl2, hlen, hcomp, -⟩ := exists_series hP hPf hQ hQf t
    exact ⟨l, hl1, hl2, by rw [hlen, h1, h2], hcomp⟩
  · intro l hl1 hl2 ht
    have := hb l hl1 hl2
    omega
  · intro hn hd2 hd3 l hl1 hl2
    have hbr : 385 ≤ numBreaksAlong P l := by
      have := length_add_kBreakDist_two_le hP hPf hQ hQf hl1 hl2
      have := kBreakDist_le hl1 hl2
      omega
    -- `0 < b ≤ n = 281`: `P ≠ Q` as `d_2 ≠ 0`, and `2 b` vertices change
    have hb2 := two_mul_numBreaks hP hPf hQ
    have hcard : (changed P Q).card ≤ Fintype.card V := Finset.card_le_univ _
    have hne : Q ≠ P := by
      rintro rfl
      have h0 : kBreakDist 2 Q Q ≤ 0 := kBreakDist_le (l := []) (List.isChain_singleton Q) rfl
      omega
    have hpos : 0 < numBreaks P Q := by
      have := Finset.card_pos.2 (changed_nonempty hne)
      omega
    refine ⟨hbr, fun pos hlen hpos' => ?_, ?_⟩
    · have := hr 3 l pos hl1 hl2 hlen hpos'
      omega
    · have hb : (numBreaks P Q : ℚ) ≤ 281 := by exact_mod_cast (by omega : numBreaks P Q ≤ 281)
      have hbpos : (0 : ℚ) < numBreaks P Q := by exact_mod_cast hpos
      have h385 : (385 : ℚ) ≤ numBreaksAlong P l := by exact_mod_cast hbr
      rw [div_le_div_iff₀ (by norm_num) hbpos]
      nlinarith

end Domains.Biology.ComputationalBiology.KBreakDistances
