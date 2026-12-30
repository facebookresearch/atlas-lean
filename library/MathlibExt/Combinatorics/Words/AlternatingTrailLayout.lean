/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.AlternatingSelections

/-! # Incidence blocks of ordered alternating trails -/

@[expose] public section

namespace AlternatingSelections

variable {E : Type*}

/-- An ordered trail is given by its paired-head arcs, with the unpaired head arcs listed
separately at the ends. A crown has at least two head pairs, a W-fence at least one; an N-fence
has a final unpaired head, and an M-fence both initial and final unpaired heads. Distinctness
of the arcs is imposed when using an ordering for a graph.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, §4.1, https://doi.org/10.1137/19M1297403. -/
inductive Layout (E : Type*) where
  | crown (a b c d : E) (rest : List (E × E))
  | nFence (core : List (E × E)) (last : E)
  | mFence (first : E) (core : List (E × E)) (last : E)
  | wFence (a b : E) (rest : List (E × E))

/-- Flatten an ordered list of head pairs into its arc sequence, first arc before second.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, §4.3, https://doi.org/10.1137/19M1297403. -/
abbrev flatPairs (p : List (E × E)) : List E := p.flatMap fun x => [x.1, x.2]

/-- Regard each ordered pair as a two-arc head block without joining consecutive blocks.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, §4.3, https://doi.org/10.1137/19M1297403. -/
abbrev headPairs (p : List (E × E)) : List (List E) := p.map fun x => [x.1, x.2]

/-- Between successive head pairs a tail block consists of the second arc of the preceding
pair and the first of the following one. The lists `l` and `r` supply the outside arcs at the
two ends; in trail layouts each is either empty or a singleton.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, §4.3, https://doi.org/10.1137/19M1297403. -/
def gaps (l r : List E) : List (E × E) → List (List E)
  | [] => [l ++ r]
  | (a, b) :: p => (l ++ [a]) :: gaps [b] r p

/-- The shape of an ordered trail, with length determined by its actual number of head pairs.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, §4.1, https://doi.org/10.1137/19M1297403. -/
def Layout.shape : Layout E → Shape
  | .crown _ _ _ _ p => .crown p.length
  | .nFence p _ => .nFence p.length
  | .mFence _ p _ => .mFence p.length
  | .wFence _ _ p => .wFence p.length

/-- The ordered arc list flattens the head pairs and includes the unpaired ends, if present.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, §4.3, https://doi.org/10.1137/19M1297403. -/
def Layout.arcs : Layout E → List E
  | .crown a b c d p => a :: b :: c :: d :: flatPairs p
  | .nFence p z => flatPairs p ++ [z]
  | .mFence z p t => z :: (flatPairs p ++ [t])
  | .wFence a b p => a :: b :: flatPairs p

/-- Head fibers in an ordered trail: the head pairs, plus any singleton head at a fence end.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, §4.3, https://doi.org/10.1137/19M1297403. -/
def Layout.heads : Layout E → List (List E)
  | .crown a b c d p => [a, b] :: [c, d] :: headPairs p
  | .nFence p z => headPairs p ++ [[z]]
  | .mFence z p t => [z] :: (headPairs p ++ [[t]])
  | .wFence a b p => [a, b] :: headPairs p

/-- Tail fibers in an ordered trail: the inter-pair gaps with the listed fence ends, or,
for a crown, the gaps after cutting at a head pair and wrapping around to its first arc.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, §4.3, https://doi.org/10.1137/19M1297403. -/
def Layout.tails : Layout E → List (List E)
  | .crown a b c d p => gaps [b] [a] ((c, d) :: p)
  | .nFence p z => gaps [] [z] p
  | .mFence z p t => gaps [z] [t] p
  | .wFence a b p => gaps [] [] ((a, b) :: p)

private def oneEach (f : E → Bool) (bs : List (List E)) : Prop :=
  ∀ B ∈ bs, (B.filter f).length = 1

private def someEach (f : E → Bool) (bs : List (List E)) : Prop :=
  ∀ B ∈ bs, B.any f = true

private lemma len_flat (p : List (E × E)) : (flatPairs p).length = 2 * p.length := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    change (flatPairs p).length + 1 + 1 = 2 * (p.length + 1)
    omega

private lemma one_pair (f : E → Bool) (a b : E) :
    (([a, b] : List E).filter f).length = 1 ↔ f a ≠ f b := by
  cases ha : f a <;> cases hb : f b <;> simp [ha, hb]

private lemma join_fit (f : E → Bool) (l r : List E) (p : List (E × E)) :
    Fits (l.any f) (r.any f) ((flatPairs p).map f) ↔
      oneEach f (headPairs p) ∧ someEach f (gaps l r p) := by
  induction p generalizing l with
  | nil =>
    simp only [flatPairs, List.flatMap_nil, List.map_nil, Fits, headPairs, gaps, oneEach, someEach,
      List.not_mem_nil, false_implies, implies_true, true_and, List.forall_mem_singleton,
      List.any_append, Bool.or_eq_true]
  | cons x p ih =>
    rcases x with ⟨a, b⟩
    change ((l.any f = true ∨ f a = true) ∧ f a ≠ f b ∧
      Fits (f b) (r.any f) ((flatPairs p).map f)) ↔ _
    have h := ih [b]
    simp only [List.any_cons, List.any_nil, Bool.or_false] at h
    rw [h]
    simp only [headPairs, List.map_cons, oneEach, someEach, List.forall_mem_cons, one_pair,
      gaps, List.any_append, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at *
    tauto

private lemma crown_join (a b : Bool) (w : List Bool) :
    (Fits false true (a :: b :: w) ∨ Fits true false (a :: b :: w)) ↔ a ≠ b ∧ Fits b a w := by
  have hn : ¬ Fits false false w := by simp [fits_iff]
  cases a <;> cases b <;> simp [Fits.eq_3, hn]

/-- For any ordered layout and any Boolean selection on its arcs, the selected word satisfies
its shape constraints exactly when each head block has one set bit and each tail block has
some set bit. Occurrences are counted in head blocks; no distinctness assumption is needed.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, Theorem 4.8, https://doi.org/10.1137/19M1297403. -/
theorem Layout.accepts_map_iff (o : Layout E) (f : E → Bool) :
    o.shape.Accepts (o.arcs.map f) ↔
      (∀ B ∈ o.heads, (B.filter f).length = 1) ∧ (∀ B ∈ o.tails, B.any f = true) := by
  have sz (p : List (E × E)) : ((flatPairs p).map f).length = 2 * p.length := by
    rw [List.length_map, len_flat]
  have single (a : E) : (([a] : List E).filter f).length = 1 ↔ f a = true := by
    cases ha : f a <;> simp [ha]
  cases o with
  | nFence p z =>
    have hj := join_fit f [] [z] p
    simp only [List.any_nil, List.any_cons, Bool.or_false] at hj
    simp only [shape, Shape.Accepts, arcs, List.map_append, List.map_cons, List.map_nil,
      heads, tails, List.forall_mem_append, List.forall_mem_singleton, single]
    cases hz : f z
    · simp
    · simpa [hz, sz, oneEach, someEach] using hj
  | mFence z p t =>
    have hj := join_fit f [z] [t] p
    simp only [List.any_cons, List.any_nil, Bool.or_false] at hj
    simp only [shape, Shape.Accepts, arcs, List.map_cons, List.map_append, List.map_nil,
      heads, tails, List.forall_mem_cons, List.forall_mem_append, single]
    cases hz : f z <;> cases ht : f t
    · simp
    · simp
    · simp
    · simpa [hz, ht, sz, oneEach, someEach] using hj
  | wFence a b p =>
    have hj := join_fit f [] [] ((a, b) :: p)
    simp only [List.any_nil] at hj
    have hl := sz ((a, b) :: p)
    change _ ∧ Fits false false (((flatPairs ((a, b) :: p))).map f) ↔ _
    exact (and_iff_right hl).trans hj
  | crown a b c d p =>
    let q := (c, d) :: p
    have hj := join_fit f [b] [a] q
    simp only [List.any_cons, List.any_nil, Bool.or_false] at hj
    have hl : ((crown a b c d p).arcs.map f).length = 2 * (p.length + 2) :=
      sz ((a, b) :: q)
    change _ ∧ (Fits false true (f a :: f b :: ((flatPairs q).map f)) ∨
      Fits true false (f a :: f b :: ((flatPairs q).map f))) ↔ _
    rw [and_iff_right hl, crown_join, hj]
    change (_ ∧ oneEach f _ ∧ _) ↔ (oneEach f ([a, b] :: headPairs q) ∧ _)
    simp only [oneEach, List.forall_mem_cons, one_pair]
    tauto

/-- Flattening the head blocks of an ordered layout lists all its arcs in trail order.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, §4.3, https://doi.org/10.1137/19M1297403. -/
theorem Layout.flatten_heads (o : Layout E) : o.heads.flatten = o.arcs := by
  cases o <;> simp [heads, arcs, headPairs, flatPairs, List.flatMap]

/-- Every accepted word on an ordered layout has precisely as many bits as there are arcs.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, arXiv:1811.05849v4, equation (1),
https://arxiv.org/abs/1811.05849v4. -/
theorem Layout.length_of_accepts (o : Layout E) {w : List Bool} (h : o.shape.Accepts w) :
    w.length = o.arcs.length := by
  cases o with
  | crown a b c d p =>
    have hl : w.length = 2 * (p.length + 2) := h.1
    simp only [arcs, List.length_cons, len_flat]
    omega
  | nFence p z =>
    obtain ⟨u, rfl, hl, _⟩ := h
    simp only [arcs, List.length_append, List.length_cons, List.length_nil, hl, len_flat]
  | mFence z p t =>
    obtain ⟨u, rfl, hl, _⟩ := h
    simp only [arcs, List.length_append, List.length_cons, List.length_nil, hl, len_flat]
  | wFence a b p =>
    have hl : w.length = 2 * (p.length + 1) := h.1
    simp only [arcs, List.length_cons, len_flat]
    omega

end AlternatingSelections
