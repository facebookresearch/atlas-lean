/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Logic.Relation
import Mathlib.Tactic

@[expose] public section

/-!
# Overlap labelings, readability and the HUB number

A string `x` *overlaps* a string `y` by `i` when `1 ≤ i ≤ min |x| |y|` and the length-`i`
suffix of `x` equals the length-`i` prefix of `y`; `ov x y` is the least such `i`, or `0`
when there is none. Chikhi, Medvedev, Milanič and Raskhodnikova measure how long reads must
be to produce a given overlap digraph:

* an *overlap labeling* of a digraph `D` of length `r` gives every vertex a string of length
  `r` so that `(u, v)` is an arc exactly when `0 < ov (ℓ u) (ℓ v) < r`, and the *readability*
  `readability D` is the least length of an injective overlap labeling;
* for a bipartite graph `R : S → P → Prop` (edges join `S` to `P`), an overlap labeling asks
  `R u v ↔ 0 < ov (ℓs u) (ℓp v)`, and `bipReadability R` is the least length.

## Main results

All results listed here assume that the vertex types are finite, except where a statement says
otherwise.

* `exists_equiv_bipReadability_lt_readability`: there is a bijection `ψ` from relations on
  `Fin n` to digraphs on `Fin n` with `r(G) < r(ψ G) ≤ 2 r(G) + 1`, for every `G` such that
  `2 ≤ n` or `G` has an edge (Theorem 2.1 of the source).
* `hub_le_bipReadability` and `bipReadability_le_two_pow_hub_sub_one`: for a bipartite graph
  on finite vertex types, `hub R ≤ bipReadability R ≤ 2 ^ hub R - 1` (Theorem 3.3).
* `isHUBDecomposition_ovDecomposition`: the overlap lengths of any overlap labeling form a
  decomposition satisfying the HUB rule (Lemma 3.4); no finiteness is assumed.
* `exists_isBipOverlapLabeling_of_isHUBDecomposition`: a decomposition of size `k` satisfying
  the HUB rule is realized by an overlap labeling of length `2 ^ k - 1` (Lemma 3.5); no
  finiteness is assumed.
* `hub_le_one_iff`: on finite vertex types, `hub R ≤ 1` exactly when `R` is a disjoint union
  of bicliques.

## Representation

Strings are lists over an alphabet type `α`. Readability quantifies over alphabets in the
universe of the vertex types; the alphabet size is unrestricted. A bipartite graph with a
given bipartition `(S, P)` is a relation `R : S → P → Prop`. A decomposition of size `k` is a
function `w : S → P → ℕ` whose values on edges lie in `[1, k]`; its values off the edges are
ignored. Two vertices on opposite sides have neighbourhoods in different parts, so the
twin condition of the HUB rule is stated for pairs on the same side.

The construction behind Lemma 3.5 is the Braga–Meidanis operation applied layer by layer. To
keep all labels of the same length, an isolated vertex of a layer is padded on its outer side
with a fresh character repeated, and all vertices of a biclique get the label built from the
old labels of one of its edges, which suits every vertex of the biclique because its vertices
on each side are twins in the earlier layers.
-/

namespace MathlibExt.Combinatorics.Digraph.OverlapReadability

universe u

section Overlap

variable {α : Type*}

/-- **Overlap of two strings by a length.**
`OverlapsBy x y i` holds when `0 < i`, `i ≤ |x|`, `i ≤ |y|` and the length-`i` suffix of `x`
equals the length-`i` prefix of `y`, that is `x.drop (|x| - i) = y.take i`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Section 2. -/
def OverlapsBy (x y : List α) (i : ℕ) : Prop :=
  0 < i ∧ i ≤ x.length ∧ i ≤ y.length ∧ x.drop (x.length - i) = y.take i

/-- **Deciding an overlap.**
Over an alphabet with decidable equality, `OverlapsBy x y i` is decidable.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Section 2. -/
instance [DecidableEq α] (x y : List α) (i : ℕ) : Decidable (OverlapsBy x y i) := by
  unfold OverlapsBy; infer_instance

open Classical in
/-- **Shortest overlap length.**
`ov x y` is the least `i` with `OverlapsBy x y i`, and `0` when no such `i` exists.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Section 2. -/
noncomputable def ov (x y : List α) : ℕ :=
  if h : ∃ i, OverlapsBy x y i then Nat.find h else 0

/-- **An overlap length is positive.**
If `x` overlaps `y` by `i`, then `0 < i`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Section 2. -/
theorem OverlapsBy.pos {x y : List α} {i : ℕ} (h : OverlapsBy x y i) : 0 < i := h.1

/-- **An overlap fits in the first string.**
If `x` overlaps `y` by `i`, then `i ≤ |x|`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Section 2. -/
theorem OverlapsBy.le_left {x y : List α} {i : ℕ} (h : OverlapsBy x y i) : i ≤ x.length :=
  h.2.1

/-- **An overlap fits in the second string.**
If `x` overlaps `y` by `i`, then `i ≤ |y|`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Section 2. -/
theorem OverlapsBy.le_right {x y : List α} {i : ℕ} (h : OverlapsBy x y i) : i ≤ y.length :=
  h.2.2.1

/-- **Positive overlap length means an overlap.**
`0 < ov x y` exactly when `x` overlaps `y` by some length.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Section 2. -/
theorem ov_pos_iff {x y : List α} : 0 < ov x y ↔ ∃ i, OverlapsBy x y i := by
  classical
  unfold ov
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => (Nat.find_spec h).pos⟩
  · simp [h]

/-- **The shortest overlap is an overlap.**
If `0 < ov x y`, then `x` overlaps `y` by `ov x y`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Section 2. -/
theorem overlapsBy_ov {x y : List α} (h : 0 < ov x y) : OverlapsBy x y (ov x y) := by
  classical
  have h' := ov_pos_iff.mp h
  unfold ov
  simp only [h', ↓reduceDIte]
  exact Nat.find_spec h'

/-- **The shortest overlap is shortest.**
If `x` overlaps `y` by `i`, then `0 < ov x y ≤ i`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Section 2. -/
theorem ov_le {x y : List α} {i : ℕ} (h : OverlapsBy x y i) : ov x y ≤ i := by
  classical
  have h' : ∃ i, OverlapsBy x y i := ⟨i, h⟩
  unfold ov
  simp only [h', ↓reduceDIte]
  exact Nat.find_min' h' h

/-- **No overlap shorter than the shortest one.**
If `j < ov x y`, then `x` does not overlap `y` by `j`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Section 2. -/
theorem not_overlapsBy_of_lt_ov {x y : List α} {j : ℕ} (hj : j < ov x y) :
    ¬ OverlapsBy x y j := fun h => absurd (ov_le h) (by omega)

/-- **Characterization of the shortest overlap length.**
For `0 < i`, `ov x y = i` exactly when `x` overlaps `y` by `i` and by no shorter length.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Section 2. -/
theorem ov_eq_iff {x y : List α} {i : ℕ} (hi : 0 < i) :
    ov x y = i ↔ OverlapsBy x y i ∧ ∀ j < i, ¬ OverlapsBy x y j := by
  constructor
  · rintro rfl
    exact ⟨overlapsBy_ov hi, fun j hj => not_overlapsBy_of_lt_ov hj⟩
  · rintro ⟨h, hmin⟩
    have h1 := ov_le h
    have h2 : 0 < ov x y := ov_pos_iff.mpr ⟨i, h⟩
    by_contra hne
    exact hmin _ (by omega) (overlapsBy_ov h2)

/-- **Proper overlaps.**
`0 < ov x y < n` exactly when `x` overlaps `y` by some length less than `n`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Section 2. -/
theorem ov_pos_lt_iff {x y : List α} {n : ℕ} :
    (0 < ov x y ∧ ov x y < n) ↔ ∃ i < n, OverlapsBy x y i := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨_, h2, overlapsBy_ov h1⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨ov_pos_iff.mpr ⟨i, h⟩, lt_of_le_of_lt (ov_le h) hi⟩

/-- **The shortest overlap length is at most the first length.**
`ov x y ≤ |x|`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Section 2. -/
theorem ov_le_length_left {x y : List α} : ov x y ≤ x.length := by
  rcases Nat.eq_zero_or_pos (ov x y) with h | h
  · omega
  · exact (overlapsBy_ov h).le_left

/-- **Bounded search for an overlap.**
`0 < ov x y` exactly when `x` overlaps `y` by some length less than `|x| + 1`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Section 2. -/
theorem ov_pos_iff_exists_lt {x y : List α} :
    0 < ov x y ↔ ∃ i < x.length + 1, OverlapsBy x y i :=
  ⟨fun h => ⟨_, Nat.lt_succ_of_le ov_le_length_left, overlapsBy_ov h⟩,
    fun ⟨i, _, h⟩ => ov_pos_iff.mpr ⟨i, h⟩⟩

/-- **Overlaps survive an injective recoding.**
For an injective `f`, `x.map f` overlaps `y.map f` by `i` exactly when `x` overlaps `y` by `i`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Section 2. -/
theorem overlapsBy_map_iff {β : Type*} {f : α → β} (hf : Function.Injective f)
    {x y : List α} {i : ℕ} : OverlapsBy (x.map f) (y.map f) i ↔ OverlapsBy x y i := by
  unfold OverlapsBy
  simp only [List.length_map, ← List.map_drop, ← List.map_take,
    (List.map_injective_iff.mpr hf).eq_iff]

/-- **Overlaps of length at most the inner part.**
Let `|T| = |T'| = L` and `|A| = |B| = L + 1`. For `i ≤ L`, `A ++ T` overlaps `T' ++ B` by `i`
exactly when `T` overlaps `T'` by `i`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Appendix A.3, proof of Lemma 3.5. -/
theorem overlapsBy_append_iff_of_le {A T T' B : List α} {L i : ℕ} (hT : T.length = L)
    (hT' : T'.length = L) (hA : A.length = L + 1) (hB : B.length = L + 1) (hi : i ≤ L) :
    OverlapsBy (A ++ T) (T' ++ B) i ↔ OverlapsBy T T' i := by
  unfold OverlapsBy
  simp only [List.length_append, hT, hT', hA, hB]
  have e1 : (A ++ T).drop (L + 1 + L - i) = T.drop (L - i) := by
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), hA,
      List.nil_append]
    congr 1
    omega
  have e2 : (T' ++ B).take i = T'.take i := by
    rw [List.take_append, hT', show i - L = 0 by omega, List.take_zero,
      List.append_nil]
  rw [e1, e2]
  constructor
  · rintro ⟨h0, -, -, h⟩
    exact ⟨h0, by omega, by omega, h⟩
  · rintro ⟨h0, -, -, h⟩
    exact ⟨h0, by omega, by omega, h⟩

/-- **No overlaps through a fresh separator.**
Let `|T| = |T'| = L`, `|A₀| = L` and `|B| = L + 1`, and let `c` not occur in `T'`. Then
`A₀ ++ [c] ++ T` overlaps `T' ++ B` by no length `i` with `L < i < 2 L + 1`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Appendix A.3, proof of Lemma 3.5. -/
theorem not_overlapsBy_append_of_lt {A₀ T T' B : List α} {c : α} {L i : ℕ}
    (hT : T.length = L) (hT' : T'.length = L) (hA : A₀.length = L)
    (hc : c ∉ T') (hi : L < i) (hi' : i < 2 * L + 1) :
    ¬ OverlapsBy (A₀ ++ [c] ++ T) (T' ++ B) i := by
  rintro ⟨-, -, -, h⟩
  have hlen : (A₀ ++ [c] ++ T).length = 2 * L + 1 := by simp [hT, hA]; omega
  rw [hlen] at h
  have h1 := congrArg (fun l => l[i - L - 1]?) h
  have e1 : (List.drop (2 * L + 1 - i) (A₀ ++ [c] ++ T))[i - L - 1]? = some c := by
    rw [List.getElem?_drop, show 2 * L + 1 - i + (i - L - 1) = L by omega, List.append_assoc,
      List.getElem?_append_right (by omega), hA, Nat.sub_self]
    rfl
  have e2 : (List.take i (T' ++ B))[i - L - 1]? = T'[i - L - 1]? := by
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_append_left (by omega)]
  rw [e1, e2] at h1
  exact hc (List.mem_of_getElem? h1.symm)

/-- **Overlaps of padded labels.**
Let `|T| = |T'| = L`, `|A₀| = L`, `|B| = L + 1`, and let `c` not occur in `T'`. Then
`A₀ ++ [c] ++ T` overlaps `T' ++ B` (by some length) exactly when `T` overlaps `T'` or the
two strings are equal; and it overlaps `T' ++ B` by a length less than `2 L + 1` exactly when `T`
overlaps `T'`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Appendix A.3, proof of Lemma 3.5. -/
theorem exists_overlapsBy_append_iff {A₀ T T' B : List α} {c : α} {L : ℕ}
    (hT : T.length = L) (hT' : T'.length = L) (hA : A₀.length = L) (hB : B.length = L + 1)
    (hc : c ∉ T') :
    ((∃ i, OverlapsBy (A₀ ++ [c] ++ T) (T' ++ B) i) ↔
        (∃ i, OverlapsBy T T' i) ∨ A₀ ++ [c] ++ T = T' ++ B) ∧
      ((∃ i < 2 * L + 1, OverlapsBy (A₀ ++ [c] ++ T) (T' ++ B) i) ↔
        ∃ i, OverlapsBy T T' i) := by
  have hA' : (A₀ ++ [c]).length = L + 1 := by simp [hA]
  have hlen : (A₀ ++ [c] ++ T).length = 2 * L + 1 := by simp [hT, hA]; omega
  have hlen' : (T' ++ B).length = 2 * L + 1 := by simp [hT', hB]; omega
  have low : ∀ i, OverlapsBy T T' i → OverlapsBy (A₀ ++ [c] ++ T) (T' ++ B) i := fun i h =>
    (overlapsBy_append_iff_of_le hT hT' hA' hB (h.le_left.trans hT.le)).mpr h
  have split : ∀ i, OverlapsBy (A₀ ++ [c] ++ T) (T' ++ B) i →
      OverlapsBy T T' i ∨ i = 2 * L + 1 := by
    intro i h
    rcases le_or_gt i L with hi | hi
    · exact Or.inl ((overlapsBy_append_iff_of_le hT hT' hA' hB hi).mp h)
    · rcases lt_or_ge i (2 * L + 1) with hi' | hi'
      · exact absurd h (not_overlapsBy_append_of_lt hT hT' hA hc hi hi')
      · exact Or.inr (le_antisymm (h.le_left.trans hlen.le) hi')
  have full : OverlapsBy (A₀ ++ [c] ++ T) (T' ++ B) (2 * L + 1) ↔
      A₀ ++ [c] ++ T = T' ++ B := by
    unfold OverlapsBy
    rw [hlen, hlen', Nat.sub_self, List.drop_zero, ← hlen', List.take_length]
    exact ⟨fun h => h.2.2.2, fun h => ⟨by omega, le_rfl, le_rfl, h⟩⟩
  refine ⟨⟨fun ⟨i, h⟩ => ?_, ?_⟩, ⟨fun ⟨i, hi, h⟩ => ?_, fun ⟨i, h⟩ => ⟨i, ?_, low i h⟩⟩⟩
  · rcases split i h with h' | rfl
    · exact Or.inl ⟨i, h'⟩
    · exact Or.inr (full.mp h)
  · rintro (⟨i, h⟩ | h)
    · exact ⟨i, low i h⟩
    · exact ⟨_, full.mpr h⟩
  · rcases split i h with h' | rfl
    · exact ⟨i, h'⟩
    · omega
  · have := h.le_left; omega

end Overlap

/-! ### Overlap labelings and readability -/

section Labelings

variable {α : Type*}

/-- **Overlap labeling of a digraph.**
`IsOverlapLabeling D ℓ r` says that every label `ℓ v` has length `r` and that, for all
vertices `u` and `v`, `D.Adj u v ↔ 0 < ov (ℓ u) (ℓ v) ∧ ov (ℓ u) (ℓ v) < r`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Section 2. -/
def IsOverlapLabeling {V : Type*} (D : Digraph V) (ℓ : V → List α) (r : ℕ) : Prop :=
  (∀ v, (ℓ v).length = r) ∧ ∀ u v, D.Adj u v ↔ 0 < ov (ℓ u) (ℓ v) ∧ ov (ℓ u) (ℓ v) < r

/-- **Readability of a digraph.**
`readability D` is the least `r` such that, for some alphabet `α` in the universe of `V`,
there is an injective `ℓ : V → List α` with `IsOverlapLabeling D ℓ r`; it is `0` when no
such `r` exists (the infimum of the empty set of naturals).

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Section 2. -/
noncomputable def readability {V : Type u} (D : Digraph V) : ℕ :=
  sInf {r | ∃ (β : Type u) (ℓ : V → List β), Function.Injective ℓ ∧ IsOverlapLabeling D ℓ r}

/-- **Overlap labeling of a bipartite graph.**
For `R : S → P → Prop`, `IsBipOverlapLabeling R ℓs ℓp r` says that every label `ℓs u` and
`ℓp v` has length `r` and that `R u v ↔ 0 < ov (ℓs u) (ℓp v)` for all `u : S`, `v : P`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Section 2. -/
def IsBipOverlapLabeling {S P : Type*} (R : S → P → Prop) (ℓs : S → List α) (ℓp : P → List α)
    (r : ℕ) : Prop :=
  (∀ u, (ℓs u).length = r) ∧ (∀ v, (ℓp v).length = r) ∧ ∀ u v, R u v ↔ 0 < ov (ℓs u) (ℓp v)

/-- **Readability of a bipartite graph.**
`bipReadability R` is the least `r` such that, for some alphabet `α` in the universe of the
vertex types, there are labelings `ℓs`, `ℓp` with `IsBipOverlapLabeling R ℓs ℓp r`; it is `0`
when no such `r` exists. Labels need not be distinct and overlaps need not be proper.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Section 2. -/
noncomputable def bipReadability {S P : Type u} (R : S → P → Prop) : ℕ :=
  sInf {r | ∃ (β : Type u) (ℓs : S → List β) (ℓp : P → List β), IsBipOverlapLabeling R ℓs ℓp r}

/-- **Trimming a digraph labeling to a bipartite one.**
If `ℓ` is an overlap labeling of `D` of length `r + 1`, then dropping the first character of
each label on the `S` side and the last character on the `P` side gives an overlap labeling
of length `r` of the bipartite graph `D.Adj : V → V → Prop`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Appendix A.1, Lemma A.1. -/
theorem isBipOverlapLabeling_of_isOverlapLabeling {V : Type*} {D : Digraph V}
    {ℓ : V → List α} {r : ℕ} (h : IsOverlapLabeling D ℓ (r + 1)) :
    IsBipOverlapLabeling D.Adj (fun v => (ℓ v).drop 1) (fun v => (ℓ v).take r) r := by
  obtain ⟨hlen, hadj⟩ := h
  refine ⟨fun v => by simp [hlen], fun v => by simp [hlen], fun u v => ?_⟩
  rw [hadj, ov_pos_lt_iff, ov_pos_iff]
  have key : ∀ i, OverlapsBy ((ℓ u).drop 1) ((ℓ v).take r) i ↔
      i < r + 1 ∧ OverlapsBy (ℓ u) (ℓ v) i := by
    intro i
    unfold OverlapsBy
    simp only [List.length_drop, List.length_take, hlen, List.drop_drop, List.take_take]
    constructor
    · rintro ⟨h0, h1, -, h3⟩
      rw [show min i r = i by omega] at h3
      refine ⟨by omega, h0, by omega, by omega, ?_⟩
      rw [show r + 1 - i = 1 + (r + 1 - 1 - i) by omega, h3]
    · rintro ⟨hi, h0, -, -, h3⟩
      refine ⟨h0, by omega, by omega, ?_⟩
      rw [show 1 + (r + 1 - 1 - i) = r + 1 - i by omega, h3, show min i r = i by omega]
  exact ⟨fun ⟨i, hi, h⟩ => ⟨i, (key i).mpr ⟨hi, h⟩⟩, fun ⟨i, h⟩ => ⟨i, (key i).mp h⟩⟩

/-- **Doubling a bipartite labeling to a digraph labeling.**
If `ℓs`, `ℓp` form an overlap labeling of length `r` of `R : V → V → Prop`, then
`v ↦ ℓp v ++ [v] ++ ℓs v` (over the alphabet `α ⊕ V`) is an injective overlap labeling of
length `2 r + 1` of the digraph with adjacency `R`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Appendix A.1, Lemma A.2. -/
theorem isOverlapLabeling_of_isBipOverlapLabeling {V : Type*} {R : V → V → Prop}
    {ℓs ℓp : V → List α} {r : ℕ} (h : IsBipOverlapLabeling R ℓs ℓp r) :
    Function.Injective (fun v => (ℓp v).map Sum.inl ++ [Sum.inr v] ++ (ℓs v).map Sum.inl) ∧
      IsOverlapLabeling (⟨R⟩ : Digraph V)
        (fun v => (ℓp v).map Sum.inl ++ [Sum.inr v] ++ (ℓs v).map Sum.inl) (2 * r + 1) := by
  obtain ⟨hs, hp, hR⟩ := h
  refine ⟨fun u v huv => ?_, fun v => by simp [hs, hp]; omega, fun u v => ?_⟩
  · have hmid : ∀ w, ((ℓp w).map Sum.inl ++ [Sum.inr w] ++ (ℓs w).map Sum.inl :
        List (α ⊕ V))[r]? = some (Sum.inr w) := by
      intro w
      rw [List.append_assoc, List.getElem?_append_right (by simp [hp]), List.length_map, hp,
        Nat.sub_self]
      rfl
    have h1 : _ = _ := congrArg (fun l => l[r]?) huv
    dsimp only at h1
    rw [hmid, hmid] at h1
    simpa using h1
  · have key := (exists_overlapsBy_append_iff (A₀ := (ℓp u).map Sum.inl)
      (c := (Sum.inr u : α ⊕ V)) (T := (ℓs u).map Sum.inl) (T' := (ℓp v).map Sum.inl)
      (B := Sum.inr v :: (ℓs v).map Sum.inl) (L := r) (by simp [hs]) (by simp [hp])
      (by simp [hp]) (by simp [hs]) (by simp)).2
    change R u v ↔ _
    dsimp only
    rw [ov_pos_lt_iff, show (ℓp v).map Sum.inl ++ [(Sum.inr v : α ⊕ V)] ++
      (ℓs v).map Sum.inl = (ℓp v).map Sum.inl ++ (Sum.inr v :: (ℓs v).map Sum.inl) by simp,
      key, hR, ov_pos_iff]
    simp only [overlapsBy_map_iff Sum.inl_injective]

end Labelings

/-! ### Decompositions and the HUB rule -/

section Decomposition

variable {S P : Type*}

/-- **Bipartite adjacency on the disjoint union.**
For `R : S → P → Prop`, `bipAdj R` is the symmetric relation on `S ⊕ P` with
`bipAdj R (inl u) (inr v) = bipAdj R (inr v) (inl u) = R u v` and no other related pairs.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Section 2. -/
def bipAdj (R : S → P → Prop) : S ⊕ P → S ⊕ P → Prop
  | .inl u, .inr v => R u v
  | .inr v, .inl u => R u v
  | _, _ => False

/-- **Disjoint union of bicliques.**
`IsBicliqueUnion R` holds when every `u : S` and `v : P` joined by a path of the graph
`bipAdj R` on `S ⊕ P` are adjacent, that is, when every connected component is complete
bipartite between its two sides (a single vertex counts as a biclique).

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Sections 2 and 3.2. -/
def IsBicliqueUnion (R : S → P → Prop) : Prop :=
  ∀ u v, Relation.ReflTransGen (bipAdj R) (.inl u) (.inr v) → R u v

/-- **Bicliques through the path condition.**
`R` is a disjoint union of bicliques exactly when every path `u - v - u' - v'` (edges `uv`,
`u'v`, `u'v'`) has `u` adjacent to `v'`, that is, when no four-vertex path is induced.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Appendix A.3, proof of Lemma 3.4. -/
theorem isBicliqueUnion_iff {R : S → P → Prop} :
    IsBicliqueUnion R ↔ ∀ u u' v v', R u v → R u' v → R u' v' → R u v' := by
  constructor
  · intro h u u' v v' h1 h2 h3
    refine h u v' ?_
    exact ((Relation.ReflTransGen.single (show bipAdj R (.inl u) (.inr v) from h1)).tail
      (show bipAdj R (.inr v) (.inl u') from h2)).tail (show bipAdj R (.inl u') (.inr v') from h3)
  · intro h u v hp
    suffices key : ∀ z, Relation.ReflTransGen (bipAdj R) (.inl u) z →
        (∀ v, z = .inr v → R u v) ∧ (∀ u', z = .inl u' → u' = u ∨ ∃ v₀, R u v₀ ∧ R u' v₀) from
      (key _ hp).1 v rfl
    intro z hz
    induction hz with
    | refl => exact ⟨fun _ h => (by cases h), fun u' h => Or.inl (Sum.inl_injective h).symm⟩
    | @tail b c _ hbc ih =>
      rcases b with u₁ | v₁ <;> rcases c with u₂ | v₂
      · exact absurd hbc (by simp [bipAdj])
      · refine ⟨fun v' hv => ?_, fun _ h => (by cases h)⟩
        have hv' : v₂ = v' := Sum.inr_injective hv
        subst hv'
        rcases ih.2 u₁ rfl with rfl | ⟨v₀, h1, h2⟩
        · exact hbc
        · exact h u u₁ v₀ v₂ h1 h2 hbc
      · refine ⟨fun _ h => (by cases h), fun u' hu => ?_⟩
        cases hu
        exact Or.inr ⟨v₁, ih.1 v₁ rfl, hbc⟩
      · exact absurd hbc (by simp [bipAdj])

/-- **Layer of a decomposition.**
For `w : S → P → ℕ`, `layer R w i` is the relation `R u v ∧ w u v = i`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Section 3.2. -/
def layer (R : S → P → Prop) (w : S → P → ℕ) (i : ℕ) : S → P → Prop :=
  fun u v => R u v ∧ w u v = i

/-- **Deciding layer membership.**
For a decidable relation `R`, each layer `layer R w i` is decidable.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Section 3.2. -/
instance {R : S → P → Prop} [DecidableRel R] {w : S → P → ℕ} {i : ℕ} :
    DecidableRel (layer R w i) := fun u v => by unfold layer; infer_instance

/-- **Decomposition of size `k`.**
`IsDecomposition R w k` says that `1 ≤ w u v ≤ k` for every edge `R u v`; the values of `w`
off the edges are ignored.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Section 3.1. -/
def IsDecomposition (R : S → P → Prop) (w : S → P → ℕ) (k : ℕ) : Prop :=
  ∀ u v, R u v → 1 ≤ w u v ∧ w u v ≤ k

/-- **Twins on the left side.**
`IsTwinLeft R u u'` says that `u u' : S` have the same neighbours: `R u v ↔ R u' v` for all
`v : P`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Section 2. -/
def IsTwinLeft (R : S → P → Prop) (u u' : S) : Prop := ∀ v, R u v ↔ R u' v

/-- **Twins on the right side.**
`IsTwinRight R v v'` says that `v v' : P` have the same neighbours: `R u v ↔ R u v'` for all
`u : S`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Section 2. -/
def IsTwinRight (R : S → P → Prop) (v v' : P) : Prop := ∀ u, R u v ↔ R u v'

/-- **Decomposition satisfying the HUB rule.**
`IsHUBDecomposition R w k` says that `w` is a decomposition of size `k` (`IsDecomposition`)
and

1. for every `i ∈ [1, k]`, the layer `layer R w i` is a disjoint union of bicliques;
2. for every `i ∈ [2, k]` and `j ∈ [1, i - 1]`, two distinct vertices on the same side that
   are twins in `layer R w i` and have a neighbour there (non-isolated twins) are twins in
   `layer R w j`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Section 3.2. -/
def IsHUBDecomposition (R : S → P → Prop) (w : S → P → ℕ) (k : ℕ) : Prop :=
  IsDecomposition R w k ∧ (∀ i, 1 ≤ i → i ≤ k → IsBicliqueUnion (layer R w i)) ∧
    ∀ i, 2 ≤ i → i ≤ k → ∀ j, 1 ≤ j → j < i →
      (∀ u u', u ≠ u' → (∃ v, layer R w i u v) → IsTwinLeft (layer R w i) u u' →
        IsTwinLeft (layer R w j) u u') ∧
      (∀ v v', v ≠ v' → (∃ u, layer R w i u v) → IsTwinRight (layer R w i) v v' →
        IsTwinRight (layer R w j) v v')

/-- **HUB number.**
`hub R` is the least `k` for which some `w` satisfies `IsHUBDecomposition R w k`; it is `0`
when no such `k` exists.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Section 3.2. -/
noncomputable def hub (R : S → P → Prop) : ℕ :=
  sInf {k | ∃ w, IsHUBDecomposition R w k}

end Decomposition

/-! ### Overlap lengths satisfy the HUB rule -/

section HubRule

variable {α : Type*}

private theorem drop_eq_drop_of_le {x x' : List α} {n m j : ℕ}
    (hj : j ≤ m) (h : x.drop (n - m) = x'.drop (n - m)) :
    x.drop (n - j) = x'.drop (n - j) := by
  rcases le_or_gt m n with hm | hm
  · have e : n - j = n - m + (m - j) := by omega
    rw [e, ← List.drop_drop, ← List.drop_drop, h]
  · rw [show n - m = 0 by omega, List.drop_zero, List.drop_zero] at h
    rw [h]

private theorem take_eq_take_of_le {y y' : List α} {m j : ℕ} (hj : j ≤ m)
    (h : y.take m = y'.take m) : y.take j = y'.take j := by
  rw [← min_eq_left hj, ← List.take_take, ← List.take_take, h]

private theorem overlapsBy_congr_left {x x' y : List α} {n m j : ℕ} (hx : x.length = n)
    (hx' : x'.length = n) (hj : j ≤ m) (h : x.drop (n - m) = x'.drop (n - m)) :
    OverlapsBy x y j ↔ OverlapsBy x' y j := by
  unfold OverlapsBy
  rw [hx, hx', drop_eq_drop_of_le hj h]

private theorem overlapsBy_congr_right {x y y' : List α} {m j : ℕ}
    (hj : j ≤ m) (h : y.take m = y'.take m) :
    OverlapsBy x y j ↔ OverlapsBy x y' j := by
  have hl : min m y.length = min m y'.length := by
    rw [← List.length_take, ← List.length_take, h]
  unfold OverlapsBy
  rw [take_eq_take_of_le hj h]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨h0, h1, by omega, h3⟩
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨h0, h1, by omega, h3⟩

private theorem ov_congr_left {x x' y : List α} {n m j : ℕ} (hx : x.length = n)
    (hx' : x'.length = n) (hj0 : 0 < j) (hj : j ≤ m)
    (h : x.drop (n - m) = x'.drop (n - m)) : ov x y = j ↔ ov x' y = j := by
  rw [ov_eq_iff hj0, ov_eq_iff hj0, overlapsBy_congr_left hx hx' hj h]
  refine and_congr_right fun _ => forall_congr' fun j' => imp_congr_right fun hj' => ?_
  rw [overlapsBy_congr_left hx hx' (by omega) h]

private theorem ov_congr_right {x y y' : List α} {m j : ℕ}
    (hj0 : 0 < j) (hj : j ≤ m) (h : y.take m = y'.take m) :
    ov x y = j ↔ ov x y' = j := by
  rw [ov_eq_iff hj0, ov_eq_iff hj0, overlapsBy_congr_right hj h]
  refine and_congr_right fun _ => forall_congr' fun j' => imp_congr_right fun hj' => ?_
  rw [overlapsBy_congr_right (by omega) h]

private theorem drop_eq_take_of_ov_eq {x y : List α} {n i : ℕ} (hx : x.length = n)
    (h : ov x y = i) : x.drop (n - i) = y.take i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [Nat.sub_zero, List.take_zero, ← hx, List.drop_length]
  have := overlapsBy_ov (h ▸ hi : 0 < ov x y)
  rw [h] at this
  rw [← hx]
  exact this.2.2.2

private theorem le_of_ov_eq {x y : List α} {n i : ℕ} (hx : x.length = n)
    (h : ov x y = i) : i ≤ n := by
  rw [← h, ← hx]
  exact ov_le_length_left

/-- **The overlap decomposition satisfies the HUB rule.**
If `ℓs`, `ℓp` form an overlap labeling of length `r` of `R : S → P → Prop`, then
`w u v = ov (ℓs u) (ℓp v)` is a decomposition of size `r` satisfying the HUB rule.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Lemma 3.4 (proof in Appendix A.3). -/
theorem isHUBDecomposition_ovDecomposition {S P : Type*} {R : S → P → Prop}
    {ℓs : S → List α} {ℓp : P → List α} {r : ℕ} (h : IsBipOverlapLabeling R ℓs ℓp r) :
    IsHUBDecomposition R (fun u v => ov (ℓs u) (ℓp v)) r := by
  obtain ⟨hs, hp, hR⟩ := h
  have hlayer : ∀ i, 1 ≤ i → ∀ u v,
      layer R (fun u v => ov (ℓs u) (ℓp v)) i u v ↔ ov (ℓs u) (ℓp v) = i := by
    intro i hi u v
    refine ⟨fun h => h.2, fun h => ⟨(hR u v).mpr (by omega), h⟩⟩
  refine ⟨fun u v huv => ⟨(hR u v).mp huv, (hs u) ▸ ov_le_length_left⟩, ?_, ?_⟩
  · intro i hi hik
    rw [isBicliqueUnion_iff]
    intro u u' v v' h1 h2 h3
    rw [hlayer i hi] at h1 h2 h3 ⊢
    have e1 := drop_eq_take_of_ov_eq (hs u) h1
    have e2 := drop_eq_take_of_ov_eq (hs u') h2
    exact (ov_congr_left (hs u) (hs u') hi le_rfl (e1.trans e2.symm)).mpr h3
  · intro i hi2 hik j hj1 hji
    have hi : 1 ≤ i := by omega
    refine ⟨fun u u' _ ⟨v, hv⟩ htw y => ?_, fun v v' _ ⟨u, hu⟩ htw x => ?_⟩
    · have hv' := (htw v).mp hv
      rw [hlayer i hi] at hv hv'
      have e := (drop_eq_take_of_ov_eq (hs u) hv).trans
        (drop_eq_take_of_ov_eq (hs u') hv').symm
      rw [hlayer j hj1, hlayer j hj1]
      exact ov_congr_left (hs u) (hs u') hj1 hji.le e
    · have hu' := (htw u).mp hu
      rw [hlayer i hi] at hu hu'
      have e := (drop_eq_take_of_ov_eq (hs u) hu).symm.trans
        (drop_eq_take_of_ov_eq (hs u) hu')
      rw [hlayer j hj1, hlayer j hj1]
      exact ov_congr_right hj1 hji.le e

end HubRule

/-! ### The generalized Braga–Meidanis construction -/

section Construction

variable {S P : Type u}

open Classical in
private noncomputable def repL (N : S → P → Prop) (u : S) (h : ∃ v, N u v) : S × P :=
  (@Classical.epsilon S ⟨u⟩ (fun z => N z (@Classical.epsilon P ⟨h.choose⟩ (N u))),
    @Classical.epsilon P ⟨h.choose⟩ (N u))

open Classical in
private noncomputable def repR (N : S → P → Prop) (v : P) (h : ∃ u, N u v) : S × P :=
  (@Classical.epsilon S ⟨h.choose⟩ (fun z => N z v),
    @Classical.epsilon P ⟨v⟩ (N (@Classical.epsilon S ⟨h.choose⟩ (fun z => N z v))))

private theorem repL_spec {N : S → P → Prop} (hN : ∀ u u' v v', N u v → N u' v → N u' v' → N u v')
    (u : S) (h : ∃ v, N u v) :
    N (repL N u h).1 (repL N u h).2 ∧ IsTwinLeft N u (repL N u h).1 := by
  have h1 : N u (repL N u h).2 := Classical.epsilon_spec (p := N u) h
  have h2 : N (repL N u h).1 (repL N u h).2 :=
    Classical.epsilon_spec (p := fun z => N z (repL N u h).2) ⟨u, h1⟩
  exact ⟨h2, fun y => ⟨fun hy => hN _ _ _ _ h2 h1 hy, fun hy => hN _ _ _ _ h1 h2 hy⟩⟩

private theorem repR_spec {N : S → P → Prop} (hN : ∀ u u' v v', N u v → N u' v → N u' v' → N u v')
    (v : P) (h : ∃ u, N u v) :
    N (repR N v h).1 v ∧ IsTwinRight N v (repR N v h).2 := by
  have h1 : N (repR N v h).1 v := Classical.epsilon_spec (p := fun z => N z v) h
  have h2 : N (repR N v h).1 (repR N v h).2 :=
    Classical.epsilon_spec (p := N (repR N v h).1) ⟨v, h1⟩
  exact ⟨h1, fun x => ⟨fun hx => hN _ _ _ _ hx h1 h2, fun hx => hN _ _ _ _ hx h2 h1⟩⟩

private theorem repL_eq_repR {N : S → P → Prop}
    (hN : ∀ u u' v v', N u v → N u' v → N u' v' → N u v') {u : S} {v : P} (huv : N u v) :
    repL N u ⟨v, huv⟩ = repR N v ⟨u, huv⟩ := by
  have hv1 : N u (@Classical.epsilon P ⟨v⟩ (N u)) := Classical.epsilon_spec (p := N u) ⟨v, huv⟩
  have hp : (fun z => N z (@Classical.epsilon P ⟨v⟩ (N u))) = (fun z => N z v) := by
    funext z
    exact propext ⟨fun hz => hN _ _ _ _ hz hv1 huv, fun hz => hN _ _ _ _ hz huv hv1⟩
  have hu2 : N (@Classical.epsilon S ⟨u⟩ (fun z => N z v)) v :=
    Classical.epsilon_spec (p := fun z => N z v) ⟨u, huv⟩
  have hq : N u = N (@Classical.epsilon S ⟨u⟩ (fun z => N z v)) := by
    funext y
    exact propext ⟨fun hy => hN _ _ _ _ hu2 huv hy, fun hy => hN _ _ _ _ huv hu2 hy⟩
  unfold repL repR
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · simp only [hp]
  · simp only [hq]

private theorem sep_eq_of_eq {β : Type*} {A₀ T T' B : List β} {c c' : β} {L : ℕ}
    (hA : A₀.length = L) (hT' : T'.length = L) (h : A₀ ++ [c] ++ T = T' ++ c' :: B) :
    c = c' := by
  have h1 := congrArg (fun l => l[L]?) h
  have e1 : (A₀ ++ [c] ++ T)[L]? = some c := by
    rw [List.append_assoc, List.getElem?_append_right (by omega), hA, Nat.sub_self]; rfl
  have e2 : (T' ++ c' :: B)[L]? = some c' := by
    rw [List.getElem?_append_right (by omega), hT', Nat.sub_self]; rfl
  simp only [e1, e2, Option.some.injEq] at h1
  exact h1

private theorem exists_overlapsBy_map_iff {α : Type u} {R : S → P → Prop} {ts : S → List α}
    {tp : P → List α} {L : ℕ} (ht : IsBipOverlapLabeling R ts tp L) (a : S) (b : P) :
    (∃ i, OverlapsBy ((ts a).map (Sum.inl : α → α ⊕ (S ⊕ P))) ((tp b).map Sum.inl) i) ↔
      R a b := by
  simp only [overlapsBy_map_iff Sum.inl_injective, ← ov_pos_iff, ht.2.2]

/-- **One Braga–Meidanis layer.**
Let `ts`, `tp` be an overlap labeling of length `L` of `R : S → P → Prop`, and let
`N : S → P → Prop` be a disjoint union of bicliques such that any two vertices on the same
side that are twins in `N` and have a neighbour in `N` are twins in `R`. Then the relation
`R u v ∨ N u v` has an overlap labeling of length `2 L + 1` over the alphabet `α ⊕ (S ⊕ P)`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Section 3.2 and Appendix A.3, proof of Lemma 3.5. -/
theorem exists_isBipOverlapLabeling_or {α : Type u} {R N : S → P → Prop} {ts : S → List α}
    {tp : P → List α} {L : ℕ} (ht : IsBipOverlapLabeling R ts tp L) (hN : IsBicliqueUnion N)
    (hS : ∀ u u', (∃ v, N u v) → IsTwinLeft N u u' → IsTwinLeft R u u')
    (hP : ∀ v v', (∃ u, N u v) → IsTwinRight N v v' → IsTwinRight R v v') :
    ∃ (ts' : S → List (α ⊕ (S ⊕ P))) (tp' : P → List (α ⊕ (S ⊕ P))),
      IsBipOverlapLabeling (fun u v => R u v ∨ N u v) ts' tp' (2 * L + 1) := by
  classical
  have hc := isBicliqueUnion_iff.mp hN
  obtain ⟨hs, hp, hR⟩ := ht
  let ts' : S → List (α ⊕ (S ⊕ P)) := fun u =>
    if h : ∃ v, N u v then (tp (repL N u h).2).map Sum.inl ++ [Sum.inr (Sum.inl (repL N u h).1)]
      ++ (ts (repL N u h).1).map Sum.inl
    else List.replicate L (Sum.inr (Sum.inl u)) ++ [Sum.inr (Sum.inl u)] ++ (ts u).map Sum.inl
  let tp' : P → List (α ⊕ (S ⊕ P)) := fun v =>
    if h : ∃ u, N u v then (tp (repR N v h).2).map Sum.inl ++
      (Sum.inr (Sum.inl (repR N v h).1) :: (ts (repR N v h).1).map Sum.inl)
    else (tp v).map Sum.inl ++ (Sum.inr (Sum.inr v) :: List.replicate L (Sum.inr (Sum.inr v)))
  refine ⟨ts', tp', fun u => ?_, fun v => ?_, fun u v => ?_⟩
  · simp only [ts']; split_ifs <;> simp [hs, hp] <;> omega
  · simp only [tp']; split_ifs <;> simp [hs, hp] <;> omega
  rw [ov_pos_iff]
  have aux : ∀ (a : S) (b : P) (A₀ B : List (α ⊕ (S ⊕ P))) (c c' : α ⊕ (S ⊕ P)),
      A₀.length = L → B.length = L → (∀ x, c ≠ Sum.inl x) →
      ((∃ i, OverlapsBy (A₀ ++ [c] ++ (ts a).map Sum.inl) ((tp b).map Sum.inl ++ c' :: B) i) ↔
        R a b ∨ A₀ ++ [c] ++ (ts a).map Sum.inl = (tp b).map Sum.inl ++ c' :: B) := by
    intro a b A₀ B c c' hA hB hcx
    rw [(exists_overlapsBy_append_iff (T := (ts a).map Sum.inl) (T' := (tp b).map Sum.inl)
      (B := c' :: B) (by simp [hs]) (by simp [hp]) hA (by simp [hB])
      (by simp only [List.mem_map, not_exists, not_and]; exact fun x _ hx => hcx x hx.symm)).1,
      exists_overlapsBy_map_iff ⟨hs, hp, hR⟩]
  have nR : ∀ x y, (Sum.inr x : α ⊕ (S ⊕ P)) ≠ Sum.inl y := fun _ _ h => by cases h
  by_cases hu : ∃ v, N u v <;> by_cases hv : ∃ u, N u v
  · have tl := hS u _ hu (repL_spec hc u hu).2
    have tr := hP v _ hv (repR_spec hc v hv).2
    simp only [ts', tp', hu, hv, ↓reduceDIte]
    rw [aux _ _ _ _ _ _ (by simp [hp]) (by simp [hs]) (nR _), ← (tr u).trans (tl _)]
    refine or_congr Iff.rfl ⟨fun huv => ?_, fun hXY => ?_⟩
    · rw [show repL N u hu = repR N v hv from repL_eq_repR hc huv]
      simp
    · have e := sep_eq_of_eq (L := L) (by simp [hp]) (by simp [hp]) hXY
      simp only [Sum.inr.injEq, Sum.inl.injEq] at e
      exact ((repL_spec hc u hu).2 v).mpr (e ▸ (repR_spec hc v hv).1)
  · have tl := hS u _ hu (repL_spec hc u hu).2
    simp only [ts', tp', hu, hv, ↓reduceDIte]
    rw [aux _ _ _ _ _ _ (by simp [hp]) (by simp) (nR _), ← tl v]
    refine or_congr Iff.rfl ⟨fun huv => absurd ⟨u, huv⟩ hv, fun hXY => ?_⟩
    have e := sep_eq_of_eq (L := L) (by simp [hp]) (by simp [hp]) hXY
    simp at e
  · have tr := hP v _ hv (repR_spec hc v hv).2
    simp only [ts', tp', hu, hv, ↓reduceDIte]
    rw [aux _ _ _ _ _ _ (by simp) (by simp [hs]) (nR _), ← tr u]
    refine or_congr Iff.rfl ⟨fun huv => absurd ⟨v, huv⟩ hu, fun hXY => ?_⟩
    have e := sep_eq_of_eq (L := L) (by simp) (by simp [hp]) hXY
    simp only [Sum.inr.injEq, Sum.inl.injEq] at e
    exact absurd ⟨v, e ▸ (repR_spec hc v hv).1⟩ hu
  · simp only [ts', tp', hu, hv, ↓reduceDIte]
    rw [aux _ _ _ _ _ _ (by simp) (by simp) (nR _)]
    refine or_congr Iff.rfl ⟨fun huv => absurd ⟨v, huv⟩ hu, fun hXY => ?_⟩
    have e := sep_eq_of_eq (L := L) (by simp) (by simp [hp]) hXY
    simp at e

/-- **Generalized Braga–Meidanis labeling.**
If `w` is a decomposition of size `k` of `R : S → P → Prop` satisfying the HUB rule, then `R`
has an overlap labeling of length `2 ^ k - 1` over some alphabet in the universe of `S` and
`P`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Lemma 3.5 (Section 3.2 and Appendix A.3). -/
theorem exists_isBipOverlapLabeling_of_isHUBDecomposition {R : S → P → Prop}
    {w : S → P → ℕ} {k : ℕ} (hw : IsHUBDecomposition R w k) :
    ∃ (β : Type u) (ℓs : S → List β) (ℓp : P → List β),
      IsBipOverlapLabeling R ℓs ℓp (2 ^ k - 1) := by
  obtain ⟨hdec, hbic, htw⟩ := hw
  suffices key : ∀ m, m ≤ k → ∃ (β : Type u) (ℓs : S → List β) (ℓp : P → List β),
      IsBipOverlapLabeling (fun u v => R u v ∧ w u v ≤ m) ℓs ℓp (2 ^ m - 1) by
    obtain ⟨β, ℓs, ℓp, h1, h2, h3⟩ := key k le_rfl
    refine ⟨β, ℓs, ℓp, h1, h2, fun u v => ?_⟩
    rw [← h3]
    exact ⟨fun h => ⟨h, (hdec u v h).2⟩, fun h => h.1⟩
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨PUnit, fun _ => [], fun _ => [], fun _ => rfl, fun _ => rfl, fun u v => ?_⟩
    rw [ov_pos_iff]
    refine ⟨fun h => absurd (hdec u v h.1).1 (by omega), fun ⟨i, hi⟩ => ?_⟩
    have h1 := hi.le_left
    have h2 := hi.pos
    simp only [List.length_nil] at h1
    omega
  | succ m ih =>
    intro hm
    obtain ⟨β, ℓs, ℓp, hl⟩ := ih (by omega)
    have hS : ∀ u u', (∃ v, layer R w (m + 1) u v) → IsTwinLeft (layer R w (m + 1)) u u' →
        IsTwinLeft (fun u v => R u v ∧ w u v ≤ m) u u' := by
      intro u u' hu htwin y
      by_cases huu : u = u'
      · subst huu; exact Iff.rfl
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · exact ⟨fun h => absurd (hdec _ _ h.1).1 (by omega),
          fun h => absurd (hdec _ _ h.1).1 (by omega)⟩
      have t := fun j hj1 hj => (htw (m + 1) (by omega) hm j hj1 hj).1 u u' huu hu htwin
      constructor
      · rintro ⟨h1, h2⟩
        have := ((t (w u y) (hdec u y h1).1 (by omega)) y).mp ⟨h1, rfl⟩
        exact ⟨this.1, this.2 ▸ h2⟩
      · rintro ⟨h1, h2⟩
        have := ((t (w u' y) (hdec u' y h1).1 (by omega)) y).mpr ⟨h1, rfl⟩
        exact ⟨this.1, this.2 ▸ h2⟩
    have hP : ∀ v v', (∃ u, layer R w (m + 1) u v) → IsTwinRight (layer R w (m + 1)) v v' →
        IsTwinRight (fun u v => R u v ∧ w u v ≤ m) v v' := by
      intro v v' hv htwin x
      by_cases hvv : v = v'
      · subst hvv; exact Iff.rfl
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · exact ⟨fun h => absurd (hdec _ _ h.1).1 (by omega),
          fun h => absurd (hdec _ _ h.1).1 (by omega)⟩
      have t := fun j hj1 hj => (htw (m + 1) (by omega) hm j hj1 hj).2 v v' hvv hv htwin
      constructor
      · rintro ⟨h1, h2⟩
        have := ((t (w x v) (hdec x v h1).1 (by omega)) x).mp ⟨h1, rfl⟩
        exact ⟨this.1, this.2 ▸ h2⟩
      · rintro ⟨h1, h2⟩
        have := ((t (w x v') (hdec x v' h1).1 (by omega)) x).mpr ⟨h1, rfl⟩
        exact ⟨this.1, this.2 ▸ h2⟩
    obtain ⟨ts', tp', h1, h2, h3⟩ :=
      exists_isBipOverlapLabeling_or hl (hbic (m + 1) (by omega) hm) hS hP
    have hlen : 2 * (2 ^ m - 1) + 1 = 2 ^ (m + 1) - 1 := by
      have := Nat.one_le_two_pow (n := m); rw [pow_succ]; omega
    refine ⟨_, ts', tp', hlen ▸ h1, hlen ▸ h2, fun u v => ?_⟩
    rw [← h3]
    simp only [layer]
    constructor
    · rintro ⟨h, hle⟩
      rcases Nat.lt_or_ge (w u v) (m + 1) with hlt | hge
      · exact Or.inl ⟨h, by omega⟩
      · exact Or.inr ⟨h, by omega⟩
    · rintro (⟨h, hle⟩ | ⟨h, heq⟩)
      · exact ⟨h, by omega⟩
      · exact ⟨h, by omega⟩

/-- **A HUB decomposition into single edges.**
If `S` and `P` are finite, every `R : S → P → Prop` has a decomposition satisfying the HUB rule
(numbering the edges one by one).

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Section 3.2. -/
theorem exists_isHUBDecomposition [Finite S] [Finite P] (R : S → P → Prop) :
    ∃ k w, IsHUBDecomposition R w k := by
  classical
  let E := {p : S × P // R p.1 p.2}
  let e : E ≃ Fin (Nat.card E) := Finite.equivFin E
  let w : S → P → ℕ := fun u v => if h : R u v then (e ⟨(u, v), h⟩ : ℕ) + 1 else 0
  have hw : ∀ u v (h : R u v), w u v = (e ⟨(u, v), h⟩ : ℕ) + 1 := fun u v h => by
    simp only [w, h, ↓reduceDIte]
  have huniq : ∀ i u v u' v', layer R w i u v → layer R w i u' v' → u = u' ∧ v = v' := by
    rintro i u v u' v' ⟨h1, rfl⟩ ⟨h2, he⟩
    rw [hw _ _ h1, hw _ _ h2] at he
    have he' : e ⟨(u, v), h1⟩ = e ⟨(u', v'), h2⟩ := Fin.ext (by omega)
    have := e.injective he'
    exact Prod.mk.inj (congrArg Subtype.val this)
  refine ⟨Nat.card E, w, fun u v h => ?_, fun i _ _ => ?_, fun i _ _ j _ _ => ⟨?_, ?_⟩⟩
  · rw [hw _ _ h]; exact ⟨by omega, by have := (e ⟨(u, v), h⟩).isLt; omega⟩
  · rw [isBicliqueUnion_iff]
    intro u u' v v' h1 h2 h3
    obtain ⟨rfl, -⟩ := huniq _ _ _ _ _ h1 h2
    obtain ⟨-, rfl⟩ := huniq _ _ _ _ _ h2 h3
    exact h1
  · intro u u' hne ⟨v, hv⟩ htwin
    exact absurd (huniq _ _ _ _ _ hv ((htwin v).mp hv)).1 hne
  · intro v v' hne ⟨u, hu⟩ htwin
    exact absurd (huniq _ _ _ _ _ hu ((htwin u).mp hu)).2 hne

/-- **Every finite bipartite graph has an overlap labeling.**
If `S` and `P` are finite, every `R : S → P → Prop` has an overlap labeling of some length.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Section 3.2 (after M. D. V. Braga and J. Meidanis,
*An algorithm that builds a set of strings given its overlap graph*, LATIN 2002, pp. 52–63). -/
theorem exists_isBipOverlapLabeling [Finite S] [Finite P] (R : S → P → Prop) :
    ∃ (r : ℕ) (β : Type u) (ℓs : S → List β) (ℓp : P → List β), IsBipOverlapLabeling R ℓs ℓp r := by
  obtain ⟨k, w, hw⟩ := exists_isHUBDecomposition R
  obtain ⟨β, ℓs, ℓp, h⟩ := exists_isBipOverlapLabeling_of_isHUBDecomposition hw
  exact ⟨_, β, ℓs, ℓp, h⟩

/-- **Bipartite readability is attained.**
If `S` and `P` are finite, then `R : S → P → Prop` has an overlap labeling of length
`bipReadability R`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Sections 2 and 3.2. -/
theorem bipReadability_spec [Finite S] [Finite P] (R : S → P → Prop) :
    ∃ (β : Type u) (ℓs : S → List β) (ℓp : P → List β),
      IsBipOverlapLabeling R ℓs ℓp (bipReadability R) := by
  obtain ⟨r, h⟩ := exists_isBipOverlapLabeling R
  have hne : Set.Nonempty {r | ∃ (β : Type u) (ℓs : S → List β) (ℓp : P → List β),
      IsBipOverlapLabeling R ℓs ℓp r} := ⟨r, h⟩
  exact Nat.sInf_mem hne

/-- **Bipartite readability is at most any labeling length.**
If `ℓs`, `ℓp` form an overlap labeling of length `r` of `R`, then `bipReadability R ≤ r`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Section 2. -/
theorem bipReadability_le {R : S → P → Prop} {β : Type u} {ℓs : S → List β} {ℓp : P → List β}
    {r : ℕ} (h : IsBipOverlapLabeling R ℓs ℓp r) : bipReadability R ≤ r :=
  Nat.sInf_le ⟨β, ℓs, ℓp, h⟩

/-- **The HUB number is at most any HUB decomposition size.**
If `w` is a decomposition of size `k` of `R` satisfying the HUB rule, then `hub R ≤ k`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Section 3.2. -/
theorem hub_le {R : S → P → Prop} {w : S → P → ℕ} {k : ℕ} (h : IsHUBDecomposition R w k) :
    hub R ≤ k :=
  Nat.sInf_le ⟨w, h⟩

/-- **The HUB number is attained.**
If `S` and `P` are finite, then `R : S → P → Prop` has a decomposition of size `hub R`
satisfying the HUB rule.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Section 3.2. -/
theorem hub_spec [Finite S] [Finite P] (R : S → P → Prop) :
    ∃ w, IsHUBDecomposition R w (hub R) := by
  obtain ⟨k, w, hw⟩ := exists_isHUBDecomposition R
  have hne : Set.Nonempty {k | ∃ w, IsHUBDecomposition R w k} := ⟨k, w, hw⟩
  exact Nat.sInf_mem hne

/-- **HUB number at most readability.**
If `S` and `P` are finite, then `hub R ≤ bipReadability R` for every `R : S → P → Prop`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Theorem 3.3 (first inequality). -/
theorem hub_le_bipReadability [Finite S] [Finite P] (R : S → P → Prop) :
    hub R ≤ bipReadability R := by
  obtain ⟨β, ℓs, ℓp, h⟩ := bipReadability_spec R
  exact Nat.sInf_le ⟨_, isHUBDecomposition_ovDecomposition h⟩

/-- **Readability at most an exponential of the HUB number.**
If `S` and `P` are finite, then `bipReadability R ≤ 2 ^ hub R - 1` for every
`R : S → P → Prop`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Theorem 3.3 (second inequality). -/
theorem bipReadability_le_two_pow_hub_sub_one [Finite S] [Finite P] (R : S → P → Prop) :
    bipReadability R ≤ 2 ^ hub R - 1 := by
  obtain ⟨w, hw⟩ := hub_spec R
  obtain ⟨β, ℓs, ℓp, h⟩ := exists_isBipOverlapLabeling_of_isHUBDecomposition hw
  exact bipReadability_le h

/-- **HUB number at most one.**
If `S` and `P` are finite, then `hub R ≤ 1` exactly when `R` is a disjoint union of
bicliques.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Section 3.2. -/
theorem hub_le_one_iff [Finite S] [Finite P] (R : S → P → Prop) :
    hub R ≤ 1 ↔ IsBicliqueUnion R := by
  constructor
  · intro h
    obtain ⟨w, hdec, hbic, -⟩ := hub_spec R
    rw [isBicliqueUnion_iff]
    intro u u' v v' h1 h2 h3
    have hk : 1 ≤ hub R := (hdec u v h1).1.trans (hdec u v h1).2
    have e : ∀ x y, R x y → layer R w 1 x y := fun x y hxy =>
      ⟨hxy, by obtain ⟨a, b⟩ := hdec x y hxy; omega⟩
    exact (isBicliqueUnion_iff.mp (hbic 1 le_rfl hk) u u' v v' (e _ _ h1) (e _ _ h2)
      (e _ _ h3)).1
  · intro h
    refine Nat.sInf_le ⟨fun _ _ => 1, fun _ _ _ => ⟨le_rfl, le_rfl⟩, fun i hi hi' => ?_,
      fun i hi hi' => absurd hi' (by omega)⟩
    rw [isBicliqueUnion_iff] at h ⊢
    intro u u' v v' h1 h2 h3
    exact ⟨h u u' v v' h1.1 h2.1 h3.1, h1.2⟩

end Construction


/-! ### Readability of digraphs and the bipartite transformation -/

section Digraphs

variable {V : Type u}

/-- **Digraph readability is at most any injective labeling length.**
If `ℓ` is an injective overlap labeling of length `r` of `D`, then `readability D ≤ r`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Section 2. -/
theorem readability_le {D : Digraph V} {β : Type u} {ℓ : V → List β} {r : ℕ}
    (hinj : Function.Injective ℓ) (h : IsOverlapLabeling D ℓ r) : readability D ≤ r :=
  Nat.sInf_le ⟨β, ℓ, hinj, h⟩

/-- **Digraph readability is attained.**
If `V` is finite, then every digraph `D` on `V` has an injective overlap labeling of length
`readability D`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Section 2 and Appendix A.1. -/
theorem readability_spec [Finite V] (D : Digraph V) :
    ∃ (β : Type u) (ℓ : V → List β), Function.Injective ℓ ∧
      IsOverlapLabeling D ℓ (readability D) := by
  obtain ⟨β, ℓs, ℓp, h⟩ := bipReadability_spec D.Adj
  have h' := isOverlapLabeling_of_isBipOverlapLabeling h
  have hne : Set.Nonempty {r | ∃ (β : Type u) (ℓ : V → List β), Function.Injective ℓ ∧
      IsOverlapLabeling D ℓ r} := ⟨_, β ⊕ V, _, h'⟩
  exact Nat.sInf_mem hne

/-- **Digraph readability is at most twice the bipartite one, plus one.**
If `V` is finite, then `readability D ≤ 2 * bipReadability D.Adj + 1` for every digraph `D`
on `V`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Appendix A.1, Lemma A.2. -/
theorem readability_le_two_mul_bipReadability_add_one [Finite V] (D : Digraph V) :
    readability D ≤ 2 * bipReadability D.Adj + 1 := by
  obtain ⟨β, ℓs, ℓp, h⟩ := bipReadability_spec D.Adj
  exact Nat.sInf_le ⟨β ⊕ V, _, isOverlapLabeling_of_isBipOverlapLabeling h⟩

/-- **Bipartite readability is less than digraph readability.**
If `V` is finite and either `V` has at least two elements or `D` has an arc, then
`bipReadability D.Adj < readability D`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Appendix A.1, Lemma A.1. -/
theorem bipReadability_lt_readability [Finite V] (D : Digraph V)
    (h : 2 ≤ Nat.card V ∨ ∃ u v, D.Adj u v) : bipReadability D.Adj < readability D := by
  obtain ⟨β, ℓ, hinj, hl⟩ := readability_spec D
  rcases Nat.eq_zero_or_pos (readability D) with h0 | hpos
  · exfalso
    rw [h0] at hl
    rcases h with h2 | ⟨u, v, huv⟩
    · obtain ⟨u, v, huv⟩ :=
        ((Finite.one_lt_card_iff_nontrivial (α := V)).mp (by omega)).exists_pair_ne
      exact huv (hinj ((List.length_eq_zero_iff.mp (hl.1 u)).trans
        (List.length_eq_zero_iff.mp (hl.1 v)).symm))
    · have := ((hl.2 u v).mp huv).2; omega
  · obtain ⟨r, hr⟩ : ∃ r, readability D = r + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    rw [hr] at hl ⊢
    exact Nat.lt_succ_of_le (bipReadability_le (isBipOverlapLabeling_of_isOverlapLabeling hl))

/-- **Readability of digraphs and of balanced bipartite graphs.**
For every `n`, the bijection `ψ` that sends `G : Fin n → Fin n → Prop` (a balanced bipartite
graph with parts `Fin n`) to the digraph on `Fin n` with adjacency `G` satisfies
`bipReadability G < readability (ψ G) ≤ 2 * bipReadability G + 1` for every `G` such that
`2 ≤ n` or `G` has an edge.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Theorem 2.1 (proof in Appendix A.1). -/
theorem exists_equiv_bipReadability_lt_readability (n : ℕ) :
    ∃ ψ : (Fin n → Fin n → Prop) ≃ Digraph (Fin n), ∀ G : Fin n → Fin n → Prop,
      (2 ≤ n ∨ ∃ i j, G i j) →
        bipReadability G < readability (ψ G) ∧ readability (ψ G) ≤ 2 * bipReadability G + 1 :=
  ⟨⟨fun G => ⟨G⟩, Digraph.Adj, fun _ => rfl, fun _ => rfl⟩, fun G hG =>
    ⟨bipReadability_lt_readability (⟨G⟩ : Digraph (Fin n)) (by simpa using hG),
      readability_le_two_mul_bipReadability_add_one (⟨G⟩ : Digraph (Fin n))⟩⟩

end Digraphs

end MathlibExt.Combinatorics.Digraph.OverlapReadability
