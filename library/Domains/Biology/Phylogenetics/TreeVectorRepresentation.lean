/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Order.Interval.Finset.Nat
public import MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.InsertIdx
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Vector representation of rooted binary phylogenetic trees

Chauve, Colijn and Zhang encode a rooted binary phylogenetic tree on the taxa `1, …, n` by a list
of length `2 n` in which every taxon occurs twice, the *tree representation* (`IsTreeRep`). The
definitions here follow their encoding algorithm: every internal node of a planar drawing `t` of
the tree is labelled by the larger of the smallest leaf labels of its two subtrees (`minLeaf`),
the labelling taxon sequence `labellingSeq t j` of a taxon `j` collects, by recursion on `t`, the
labels of the internal nodes whose two subtrees have smallest leaf labels with minimum `j`, and
the encoding `treeVector n t` is `1, L₁, 1, L₂, 2, …, Lₙ, n`. Trees are the `RootedBinaryTree` of
`MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount`: planar drawings up to exchanging
children.

The HOP rearrangement (`hop`, `IsHop`) moves the first occurrence of a taxon `i ≥ 2` to a new
position after the leading `1` and before the second occurrence of `i - 1`; `hopGraph` is the
graph it defines on tree representations.

## Main results

* `bijective_treeRepOf_and_nat_card`: the encoding `treeRepOf` is a bijection from the rooted
  binary phylogenetic trees on `1, …, n` onto the tree representations on `1, …, n`, which are
  `(2 n - 3)‼` in number for `n ≥ 1`.
* `hopGraph_connected_and_ediam_le`: for `n ≥ 1` the HOP graph is connected, with diameter at
  most `n - 2`.

## Proof sketch

A representation on `1, …, k + 1` is a representation on `1, …, k` with a first copy of `k + 1`
inserted strictly after the leading `1` and before the last entry, at one of `2 k - 1` positions,
and a second copy appended (`isTreeRep_succ_iff`); by induction there are `(2 n - 3)‼`
representations. Conversely, a list `1, s 1, 1, s 2, 2, …, s n, n` whose blocks `s j` hold taxa
larger than `j`, each of `2, …, n` once, is a representation (`isTreeRep_blocks`), which applies to
the encoding of a drawing. Grafting a new largest taxon onto an edge of a drawing inserts it into
one labelling taxon sequence, at any chosen position (`exists_graft`), so every representation is
an encoding. The encoding is unchanged by exchanging children, so it is defined on trees, and a
surjection between two finite sets with `(2 n - 3)‼` elements (`nat_card_rootedBinaryTree`) is a
bijection.

For the HOP graph, a HOP of a representation is undone by a HOP (`IsTreeRep.isHop_symm`). A HOP
between two representations on `1, …, k` extends to a HOP between representations on
`1, …, k + 1`: for every position of the new first copy of `k + 1` in the first list there is
one in the second (`IsTreeRep.isHop_extend`). Moving the first copy of `k + 1` to another
position is one more HOP (`IsTreeRep.isHop_reslot`). So the distance between two representations
on `1, …, k + 1` is at most one more than the distance between the representations on `1, …, k`
they extend. There is a single representation for `n = 1` and for `n = 2` (and none for
`n = 0`), so induction gives the bound `n - 2`.

## References

* [C. Chauve, C. Colijn and L. Zhang, *A Vector Representation for Phylogenetic Trees*
  (Sections 2, 3.1 and 3.2, Theorem 1, Proposition 1, the appendix)][chauve2024vector]
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.TreeVectorRepresentation

open MathlibExt.Biology.Phylogenetics.TreeCount
open scoped Nat

/-- **Position of the second occurrence.** For a natural number $a$ and a list $v$ of natural
numbers, defined by recursion on $v$: it is $0$ for the empty list; for a list with first entry $b$
and rest $l$ it is one more than the position of the first $a$ in $l$ (the length of $l$ when $a$
does not occur in $l$) if $b = a$, and one more than its value on $l$ otherwise. Positions are
counted from $0$. When $a$ occurs exactly twice in $v$, this is the position of the second
occurrence of $a$; when $a$ occurs fewer than twice, it is the length of $v$.

Source: introduced here. -/
def secondIdx (a : ℕ) : List ℕ → ℕ
  | [] => 0
  | b :: l => if b = a then l.idxOf a + 1 else secondIdx a l + 1

section ListLemmas

private theorem idxOf_cons' (a b : ℕ) (l : List ℕ) :
    (b :: l).idxOf a = if b = a then 0 else l.idxOf a + 1 := by
  by_cases h : b = a
  · subst h; simp
  · simp [List.idxOf_cons_ne _ h, h]

private theorem secondIdx_eq_length {a : ℕ} :
    ∀ {v : List ℕ}, v.count a < 2 → secondIdx a v = v.length
  | [], _ => rfl
  | b :: l, h => by
    by_cases hb : b = a
    · subst hb
      have : b ∉ l := by
        intro hm; have := List.count_pos_iff.mpr hm; simp at h; omega
      simp [secondIdx, List.idxOf_eq_length this]
    · have : l.count a < 2 := by simpa [List.count_cons, hb] using h
      simp [secondIdx, hb, secondIdx_eq_length this]

private theorem idxOf_lt_secondIdx {a : ℕ} :
    ∀ {v : List ℕ}, a ∈ v → v.idxOf a < secondIdx a v
  | [], h => by simp at h
  | b :: l, h => by
    by_cases hb : b = a
    · subst hb; simp [secondIdx]
    · have hl : a ∈ l := by simpa [Ne.symm hb] using h
      simp [secondIdx, hb, idxOf_lt_secondIdx hl]

private theorem secondIdx_lt_length {a : ℕ} :
    ∀ {v : List ℕ}, 2 ≤ v.count a → secondIdx a v < v.length
  | [], h => by simp at h
  | b :: l, h => by
    by_cases hb : b = a
    · subst hb
      have : b ∈ l := List.count_pos_iff.mp (by rw [List.count_cons_self] at h; omega)
      simp [secondIdx, List.idxOf_lt_length_iff.mpr this]
    · have : 2 ≤ l.count a := by simpa [List.count_cons, hb] using h
      simp [secondIdx, hb, secondIdx_lt_length this]

private theorem getElem_secondIdx {a : ℕ} :
    ∀ {v : List ℕ} (h : 2 ≤ v.count a), v[secondIdx a v]'(secondIdx_lt_length h) = a
  | [], h => by simp at h
  | b :: l, h => by
    by_cases hb : b = a
    · subst hb
      have : b ∈ l := List.count_pos_iff.mp (by rw [List.count_cons_self] at h; omega)
      simp [secondIdx]
    · have h' : 2 ≤ l.count a := by simpa [List.count_cons, hb] using h
      simp only [secondIdx, hb, ↓reduceIte, List.getElem_cons_succ]
      exact getElem_secondIdx h'

private theorem eq_idxOf_of_count_eq_one {a : ℕ} :
    ∀ {v : List ℕ}, v.count a = 1 → ∀ {p : ℕ} (hp : p < v.length), v[p] = a → p = v.idxOf a
  | [], _, _, hp, _ => by simp at hp
  | b :: l, h, p, hp, hpa => by
    rcases p with _ | p
    · simp at hpa; simp [hpa]
    · simp only [List.getElem_cons_succ] at hpa
      have hb : b ≠ a := by
        rintro rfl
        have : b ∈ l := hpa ▸ List.getElem_mem _
        have := List.count_pos_iff.mpr this
        simp at h; omega
      have h' : l.count a = 1 := by simpa [List.count_cons, hb] using h
      simp [hb, eq_idxOf_of_count_eq_one h' (by simpa using hp) hpa]

private theorem eq_idxOf_or_eq_secondIdx {a : ℕ} :
    ∀ {v : List ℕ}, v.count a = 2 → ∀ {p : ℕ} (hp : p < v.length), v[p] = a →
      p = v.idxOf a ∨ p = secondIdx a v
  | [], _, _, hp, _ => by simp at hp
  | b :: l, h, p, hp, hpa => by
    rcases p with _ | p
    · simp at hpa; simp [hpa]
    · simp only [List.getElem_cons_succ] at hpa
      by_cases hb : b = a
      · subst hb
        have h' : l.count b = 1 := by simpa using h
        right; simp [secondIdx, eq_idxOf_of_count_eq_one h' (by simpa using hp) hpa]
      · have h' : l.count a = 2 := by simpa [List.count_cons, hb] using h
        rcases eq_idxOf_or_eq_secondIdx h' (by simpa using hp) hpa with e | e
        · left; simp [hb, e]
        · right; simp [secondIdx, hb, e]

/-- Inserting `b ≠ a` shifts the first occurrence of `a` when it is at or after the slot. -/
private theorem idxOf_insertIdx {a b : ℕ} (hab : a ≠ b) :
    ∀ {u : List ℕ} {g : ℕ}, g ≤ u.length →
      (u.insertIdx g b).idxOf a = if u.idxOf a < g then u.idxOf a else u.idxOf a + 1
  | u, 0, _ => by simp [Ne.symm hab]
  | [], _ + 1, h => by simp at h
  | c :: u, g + 1, h => by
    rw [List.insertIdx_succ_cons, idxOf_cons', idxOf_cons',
      idxOf_insertIdx hab (by simpa using h)]
    by_cases hc : c = a
    · simp [hc]
    · simp only [hc, ↓reduceIte]
      split_ifs <;> omega

private theorem secondIdx_insertIdx {a b : ℕ} (hab : a ≠ b) :
    ∀ {u : List ℕ} {g : ℕ}, g ≤ u.length →
      secondIdx a (u.insertIdx g b) = if secondIdx a u < g then secondIdx a u
        else secondIdx a u + 1
  | u, 0, _ => by simp [secondIdx, Ne.symm hab]
  | [], _ + 1, h => by simp at h
  | c :: u, g + 1, h => by
    rw [List.insertIdx_succ_cons]
    by_cases hc : c = a
    · simp only [secondIdx, hc, ↓reduceIte, idxOf_insertIdx hab (by simpa using h : g ≤ u.length)]
      split_ifs <;> omega
    · simp only [secondIdx, hc, ↓reduceIte, secondIdx_insertIdx hab (by simpa using h)]
      split_ifs <;> omega

/-- Inserting `a` at or before its first occurrence makes the inserted copy the first one. -/
private theorem idxOf_insertIdx_self {a : ℕ} :
    ∀ {u : List ℕ} {g : ℕ}, g ≤ u.idxOf a → (u.insertIdx g a).idxOf a = g
  | u, 0, _ => by simp
  | [], _ + 1, h => by simp at h
  | c :: u, g + 1, h => by
    have hc : c ≠ a := by rintro rfl; simp at h
    rw [List.insertIdx_succ_cons, idxOf_cons',
      idxOf_insertIdx_self (by simpa [idxOf_cons', hc] using h)]
    simp [hc]

private theorem secondIdx_insertIdx_self {a : ℕ} :
    ∀ {u : List ℕ} {g : ℕ}, g ≤ u.idxOf a → secondIdx a (u.insertIdx g a) = u.idxOf a + 1
  | u, 0, _ => by simp [secondIdx]
  | [], _ + 1, h => by simp at h
  | c :: u, g + 1, h => by
    have hc : c ≠ a := by rintro rfl; simp at h
    rw [List.insertIdx_succ_cons]
    simp only [secondIdx, hc, ↓reduceIte, idxOf_cons']
    rw [secondIdx_insertIdx_self (by simpa [idxOf_cons', hc] using h)]

/-- Inserting `a` after its first occurrence keeps that occurrence first. -/
private theorem idxOf_insertIdx_of_lt {a : ℕ} :
    ∀ {u : List ℕ} {g : ℕ}, u.idxOf a < g → (u.insertIdx g a).idxOf a = u.idxOf a
  | [], g, _ => by cases g <;> simp_all
  | _ :: _, 0, h => by simp at h
  | c :: u, g + 1, h => by
    rw [List.insertIdx_succ_cons, idxOf_cons', idxOf_cons']
    by_cases hc : c = a
    · simp [hc]
    · simp only [idxOf_cons', hc, ↓reduceIte] at h
      simp [hc, idxOf_insertIdx_of_lt (by omega : u.idxOf a < g)]

private theorem count_insertIdx (a b : ℕ) {u : List ℕ} {g : ℕ} (hg : g ≤ u.length) :
    (u.insertIdx g b).count a = u.count a + if b = a then 1 else 0 := by
  rw [(List.perm_insertIdx b u hg).count_eq, List.count_cons]
  simp [beq_iff_eq]

end ListLemmas

/-- **Tree representations of rooted binary phylogenetic trees.** A list `v` of natural numbers
is a tree representation on the taxa $X = \{1, \dots, n\}$ when

1. every entry of $v$ lies in $X$, and every $i \in X$ occurs exactly twice in $v$ (so $v$ has
   length $2n$);
2. the first entry of $v$ is $1$;
3. for every $i \in X \setminus \{1\}$, the first occurrence of $i$ comes before the second
   occurrence of $i - 1$;
4. for every $i \in X \setminus \{1\}$, the second occurrence of $i$ comes after the second
   occurrence of $i - 1$.

Positions are counted from $0$: `v.idxOf i` is the position of the first occurrence of $i$ and
`secondIdx i v` that of the second.

Source: [C. Chauve, C. Colijn and L. Zhang, *A Vector Representation for Phylogenetic Trees*
(Definition 1, p. 4)][chauve2024vector]. -/
def IsTreeRep (n : ℕ) (v : List ℕ) : Prop :=
  (∀ x ∈ v, x ∈ Finset.Icc 1 n) ∧ (∀ i ∈ Finset.Icc 1 n, v.count i = 2) ∧ v.head? = some 1 ∧
    (∀ i ∈ Finset.Icc 2 n, v.idxOf i < secondIdx (i - 1) v) ∧
    ∀ i ∈ Finset.Icc 2 n, secondIdx (i - 1) v < secondIdx i v

instance instDecidablePredIsTreeRep (n : ℕ) : DecidablePred (IsTreeRep n) := fun v => by
  unfold IsTreeRep; infer_instance

section RepLemmas

variable {n : ℕ} {v : List ℕ}

private theorem IsTreeRep.length_eq (hv : IsTreeRep n v) : v.length = 2 * n := by
  obtain ⟨hmem, hcount, -, -, -⟩ := hv
  have h := Multiset.toFinset_sum_count_eq (v : Multiset ℕ)
  rw [Multiset.coe_card] at h
  rw [← h, Finset.sum_subset (s₂ := Finset.Icc 1 n)]
  · rw [Finset.sum_congr rfl (fun i hi => (Multiset.coe_count i v).trans (hcount i hi))]
    simp [mul_comm]
  · intro x hx; exact hmem x (by simpa using hx)
  · intro x _ hx; exact Multiset.count_eq_zero.mpr (by simpa using hx)

private theorem IsTreeRep.secondIdx_mono (hv : IsTreeRep n v) {x y : ℕ} (hx : 1 ≤ x)
    (hxy : x ≤ y) (hy : y ≤ n) : secondIdx x v ≤ secondIdx y v := by
  induction y, hxy using Nat.le_induction with
  | base => exact le_rfl
  | succ y hxy ih =>
    have := hv.2.2.2.2 (y + 1) (by simp; omega)
    simp only [Nat.add_sub_cancel] at this
    exact (ih (by omega)).trans this.le

private theorem IsTreeRep.secondIdx_top (hv : IsTreeRep n v) (hn : 1 ≤ n) :
    secondIdx n v = 2 * n - 1 := by
  have hlen := hv.length_eq
  have hcn : v.count n = 2 := hv.2.1 n (by simp; omega)
  have hlt := secondIdx_lt_length (a := n) (v := v) (by omega)
  have hp : 2 * n - 1 < v.length := by omega
  set x := v[2 * n - 1] with hxdef
  have hxm : x ∈ Finset.Icc 1 n := hv.1 x (List.getElem_mem _)
  rw [Finset.mem_Icc] at hxm
  have hcx : v.count x = 2 := hv.2.1 x (by simpa using hxm)
  rcases eq_idxOf_or_eq_secondIdx hcx hp hxdef.symm with h | h
  · have h1 := idxOf_lt_secondIdx (a := x) (v := v) (List.count_pos_iff.mp (by omega))
    have h2 := hv.secondIdx_mono hxm.1 hxm.2 le_rfl
    omega
  · have h2 := hv.secondIdx_mono hxm.1 hxm.2 le_rfl
    omega

private theorem IsTreeRep.ne_nil (hv : IsTreeRep n v) : v ≠ [] := by
  rintro rfl; simp [IsTreeRep] at hv

/-- The position map of an insertion at slot `g`. -/
private theorem shift_lt_shift {g p q : ℕ} :
    ((if p < g then p else p + 1) < if q < g then q else q + 1) ↔ p < q := by
  split_ifs <;> omega

/-- Positions of the occurrences of `x ≠ b` after inserting `b` at a slot and appending `b`. -/
private theorem idx_insert_append {b x g : ℕ} {w : List ℕ} (hxb : x ≠ b) (hg : g ≤ w.length)
    (hx : 2 ≤ w.count x) :
    (w.insertIdx g b ++ [b]).idxOf x = (if w.idxOf x < g then w.idxOf x else w.idxOf x + 1) ∧
      secondIdx x (w.insertIdx g b ++ [b]) =
        if secondIdx x w < g then secondIdx x w else secondIdx x w + 1 := by
  have hlen : (w.insertIdx g b).length = w.length + 1 := List.length_insertIdx_of_le_length hg _
  have hxw : x ∈ w := List.count_pos_iff.mp (by omega)
  have h1 := idxOf_lt_secondIdx hxw
  have h2 := secondIdx_lt_length hx
  rw [← List.insertIdx_length_self]
  rw [idxOf_insertIdx hxb (le_refl _), secondIdx_insertIdx hxb (le_refl _),
    idxOf_insertIdx hxb hg, secondIdx_insertIdx hxb hg, hlen]
  constructor <;> split_ifs <;> omega

private theorem count_insert_append (x b g : ℕ) {w : List ℕ} (hg : g ≤ w.length) :
    (w.insertIdx g b ++ [b]).count x = w.count x + 2 * if b = x then 1 else 0 := by
  rw [List.count_append, count_insertIdx x b hg]
  by_cases h : b = x <;> simp [h]

private theorem secondIdx_append_self {a : ℕ} {u : List ℕ} (h : u.count a = 1) :
    secondIdx a (u ++ [a]) = u.length := by
  have hc : (u ++ [a]).count a = 2 := by simp [h]
  have hp : u.length < (u ++ [a]).length := by simp
  rcases eq_idxOf_or_eq_secondIdx hc hp (by simp) with e | e
  · have hu : a ∈ u := List.count_pos_iff.mp (by omega)
    rw [List.idxOf_append_of_mem hu] at e
    have := List.idxOf_lt_length_iff.mpr hu
    omega
  · exact e.symm

/-- **Peeling off the largest taxon.** For `k ≥ 1`, a tree representation on `1, …, k + 1` is
exactly a tree representation `w` on `1, …, k` with a first copy of `k + 1` inserted at a
position `g` with `1 ≤ g ≤ 2k - 1` and a second copy appended. -/
private theorem isTreeRep_succ_iff {k : ℕ} (hk : 1 ≤ k) {v : List ℕ} :
    IsTreeRep (k + 1) v ↔ ∃ w g, IsTreeRep k w ∧ 1 ≤ g ∧ g ≤ 2 * k - 1 ∧
      v = w.insertIdx g (k + 1) ++ [k + 1] := by
  constructor
  · intro hv
    have hlen := hv.length_eq
    have htop := hv.secondIdx_top (by omega)
    have hcnt : v.count (k + 1) = 2 := hv.2.1 (k + 1) (by simp)
    have hne := hv.ne_nil
    -- the last entry is the second copy of `k + 1`
    have hlast : v.getLast hne = k + 1 := by
      rw [List.getLast_eq_getElem]
      have := getElem_secondIdx (a := k + 1) (v := v) (by omega)
      simp only [htop] at this
      convert this using 2; omega
    set u := v.dropLast with hu
    have hvu : v = u ++ [k + 1] := by rw [← hlast]; exact (List.dropLast_append_getLast hne).symm
    have hulen : u.length = 2 * k + 1 := by simp [hu, hlen]; omega
    set f := v.idxOf (k + 1) with hf
    have hfv : f < secondIdx k v := by
      have := hv.2.2.2.1 (k + 1) (by simp; omega); simpa using this
    have hsk : secondIdx k v < 2 * k + 1 := by
      have := hv.2.2.2.2 (k + 1) (by simp; omega); simp at this; omega
    have hfu : f < u.length := by omega
    have huf : u[f] = k + 1 := by
      have h1 : v[f]'(by omega) = k + 1 := by
        simp only [hf]; exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr
          (List.count_pos_iff.mp (by omega)))
      simpa [hu, List.getElem_dropLast] using h1
    set w := u.eraseIdx f with hw
    have hwlen : w.length = 2 * k := by simp [hw, List.length_eraseIdx_of_lt hfu, hulen]
    have huw : u = w.insertIdx f (k + 1) := by
      rw [hw, ← huf]; exact (List.insertIdx_eraseIdx_getElem hfu).symm
    have hvw : v = w.insertIdx f (k + 1) ++ [k + 1] := by rw [hvu, huw]
    have hf0 : f ≠ 0 := by
      intro h0
      obtain ⟨c, l, rfl⟩ : ∃ c l, v = c :: l := List.exists_cons_of_ne_nil hne
      have hc : c = 1 := by simpa using hv.2.2.1
      have : (c :: l).idxOf (k + 1) = 0 := by rw [← hf]; exact h0
      rw [idxOf_cons'] at this
      split_ifs at this with h'
      omega
    have hfle : f ≤ w.length := by omega
    have hcw : ∀ x, w.count x = v.count x - 2 * if k + 1 = x then 1 else 0 := by
      intro x; rw [hvw, count_insert_append x (k + 1) f hfle]; omega
    have hpos : ∀ x ∈ Finset.Icc 1 k,
        v.idxOf x = (if w.idxOf x < f then w.idxOf x else w.idxOf x + 1) ∧
        secondIdx x v = if secondIdx x w < f then secondIdx x w else secondIdx x w + 1 := by
      intro x hx
      rw [Finset.mem_Icc] at hx
      have hcx : v.count x = 2 := hv.2.1 x (by simp; omega)
      rw [hvw]
      exact idx_insert_append (by omega) hfle
        (by rw [hcw x]; simp [show k + 1 ≠ x by omega]; omega)
    refine ⟨w, f, ⟨?_, ?_, ?_, ?_, ?_⟩, by omega, by omega, hvw⟩
    · intro x hx
      have hc := hcw x
      have hxw : 0 < w.count x := List.count_pos_iff.mpr hx
      have hxk : k + 1 ≠ x := by
        rintro rfl; rw [hcnt] at hc; simp at hc; omega
      have hxv : x ∈ v := List.count_pos_iff.mp (by simp [hxk] at hc; omega)
      have hxm := hv.1 x hxv
      rw [Finset.mem_Icc] at hxm ⊢
      omega
    · intro i hi
      rw [Finset.mem_Icc] at hi
      rw [hcw i, hv.2.1 i (by simp; omega)]; simp [show k + 1 ≠ i by omega]
    · obtain ⟨c, l, hcl⟩ : ∃ c l, w = c :: l :=
        List.exists_cons_of_ne_nil (by intro h; simp [h] at hwlen; omega)
      have hv1 : v.idxOf 1 = 0 := by
        obtain ⟨c', l', rfl⟩ : ∃ c l, v = c :: l := List.exists_cons_of_ne_nil hne
        have : c' = 1 := by simpa using hv.2.2.1
        simp [this]
      have h1 := (hpos 1 (by simp; omega)).1
      rw [hv1] at h1
      have hw0 : w.idxOf 1 = 0 := by
        split_ifs at h1
        omega
      rw [hcl, idxOf_cons'] at hw0
      by_cases h' : c = 1
      · simp [hcl, h']
      · simp [h'] at hw0
    · intro i hi
      rw [Finset.mem_Icc] at hi
      have h := hv.2.2.2.1 i (by simp; omega)
      rw [(hpos i (by simp; omega)).1, (hpos (i - 1) (by simp; omega)).2] at h
      exact shift_lt_shift.mp h
    · intro i hi
      rw [Finset.mem_Icc] at hi
      have h := hv.2.2.2.2 i (by simp; omega)
      rw [(hpos i (by simp; omega)).2, (hpos (i - 1) (by simp; omega)).2] at h
      exact shift_lt_shift.mp h
  · rintro ⟨w, g, hw, hg1, hg2, rfl⟩
    have hwlen := hw.length_eq
    have hgle : g ≤ w.length := by omega
    have hcnt : ∀ x, (w.insertIdx g (k + 1) ++ [k + 1]).count x =
        w.count x + 2 * if k + 1 = x then 1 else 0 := fun x => count_insert_append x _ g hgle
    have hnotin : k + 1 ∉ w := fun h => by
      have := hw.1 _ h; simp at this
    have hpos : ∀ x ∈ Finset.Icc 1 k,
        (w.insertIdx g (k + 1) ++ [k + 1]).idxOf x =
          (if w.idxOf x < g then w.idxOf x else w.idxOf x + 1) ∧
        secondIdx x (w.insertIdx g (k + 1) ++ [k + 1]) =
          if secondIdx x w < g then secondIdx x w else secondIdx x w + 1 := by
      intro x hx
      rw [Finset.mem_Icc] at hx
      exact idx_insert_append (by omega) hgle (by rw [hw.2.1 x (by simp; omega)])
    have hwtop := hw.secondIdx_top hk
    have hfirst : (w.insertIdx g (k + 1) ++ [k + 1]).idxOf (k + 1) = g := by
      have hmem : k + 1 ∈ w.insertIdx g (k + 1) := by
        rw [List.mem_insertIdx hgle]; simp
      rw [List.idxOf_append_of_mem hmem, idxOf_insertIdx_self]
      rw [List.idxOf_eq_length hnotin]; exact hgle
    have hsecond : secondIdx (k + 1) (w.insertIdx g (k + 1) ++ [k + 1]) = 2 * k + 1 := by
      rw [secondIdx_append_self, List.length_insertIdx_of_le_length hgle, hwlen]
      rw [count_insertIdx _ _ hgle, List.count_eq_zero_of_not_mem hnotin]; simp
    have hk2 : secondIdx k (w.insertIdx g (k + 1) ++ [k + 1]) = 2 * k := by
      rw [(hpos k (by simp; omega)).2, hwtop]; split_ifs <;> omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [List.mem_append, List.mem_insertIdx hgle] at hx
      rcases hx with (rfl | hx) | hx
      · simp
      · have := hw.1 x hx; simp at this ⊢; omega
      · simp at hx; simp [hx]
    · intro i hi
      rw [hcnt]
      rw [Finset.mem_Icc] at hi
      by_cases hik : k + 1 = i
      · subst hik; rw [List.count_eq_zero_of_not_mem hnotin]; simp
      · rw [hw.2.1 i (by simp; omega)]; simp [hik]
    · obtain ⟨c, l, hcl⟩ : ∃ c l, w = c :: l := List.exists_cons_of_ne_nil hw.ne_nil
      have hc : c = 1 := by have := hw.2.2.1; rw [hcl] at this; simpa using this
      obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
      simp [hcl, hc, List.insertIdx_succ_cons]
    · intro i hi
      rw [Finset.mem_Icc] at hi
      by_cases hik : i = k + 1
      · subst hik; simp only [Nat.add_sub_cancel]; rw [hfirst, hk2]; omega
      · have h := hw.2.2.2.1 i (by simp; omega)
        rw [(hpos i (by simp; omega)).1, (hpos (i - 1) (by simp; omega)).2]
        exact shift_lt_shift.mpr h
    · intro i hi
      rw [Finset.mem_Icc] at hi
      by_cases hik : i = k + 1
      · subst hik; simp only [Nat.add_sub_cancel]; rw [hsecond, hk2]; omega
      · have h := hw.2.2.2.2 i (by simp; omega)
        rw [(hpos i (by simp; omega)).2, (hpos (i - 1) (by simp; omega)).2]
        exact shift_lt_shift.mpr h

private theorem isTreeRep_one_iff : IsTreeRep 1 v ↔ v = [1, 1] := by
  constructor
  · intro hv
    have hlen := hv.length_eq
    obtain ⟨hmem, hcnt, -, -, -⟩ := hv
    match v, hlen with
    | [a, b], _ =>
      have ha := hmem a (by simp); have hb := hmem b (by simp)
      simp at ha hb; simp [ha, hb]
  · rintro rfl; decide

private theorem not_isTreeRep_zero : ¬ IsTreeRep 0 v := by
  intro hv
  exact hv.ne_nil (List.eq_nil_of_length_eq_zero (by simpa using hv.length_eq))

end RepLemmas

section Count

/-- All tree representations on `1, …, n`, built by inserting the taxa one at a time. -/
private def treeReps : ℕ → Finset (List ℕ)
  | 0 => ∅
  | 1 => {[1, 1]}
  | k + 2 => (treeReps (k + 1)).biUnion fun w =>
      (Finset.Icc 1 (2 * k + 1)).image fun g => w.insertIdx g (k + 2) ++ [k + 2]

private theorem mem_treeReps : ∀ {n : ℕ} {v : List ℕ}, v ∈ treeReps n ↔ IsTreeRep n v
  | 0, v => by simp [treeReps, not_isTreeRep_zero]
  | 1, v => by simp [treeReps, isTreeRep_one_iff]
  | k + 2, v => by
    have h := isTreeRep_succ_iff (k := k + 1) (by omega) (v := v)
    rw [show k + 1 + 1 = k + 2 from rfl, show 2 * (k + 1) - 1 = 2 * k + 1 by omega] at h
    rw [h]
    simp only [treeReps, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc, mem_treeReps]
    constructor
    · rintro ⟨w, hw, g, ⟨hg1, hg2⟩, rfl⟩; exact ⟨w, g, hw, hg1, hg2, rfl⟩
    · rintro ⟨w, g, hw, hg1, hg2, rfl⟩; exact ⟨w, hw, g, ⟨hg1, hg2⟩, rfl⟩

private theorem insert_append_inj {b : ℕ} {w w' : List ℕ} {g g' : ℕ} (hw : b ∉ w)
    (hw' : b ∉ w') (hg : g ≤ w.length) (hg' : g' ≤ w'.length)
    (h : w.insertIdx g b ++ [b] = w'.insertIdx g' b ++ [b]) : w = w' ∧ g = g' := by
  have h1 : w.insertIdx g b = w'.insertIdx g' b := List.append_cancel_right h
  have h2 : g = g' := by
    have e1 : (w.insertIdx g b).idxOf b = g :=
      idxOf_insertIdx_self (by rw [List.idxOf_eq_length hw]; exact hg)
    have e2 : (w'.insertIdx g' b).idxOf b = g' :=
      idxOf_insertIdx_self (by rw [List.idxOf_eq_length hw']; exact hg')
    rw [← e1, ← e2, h1]
  subst h2
  refine ⟨?_, rfl⟩
  have := congrArg (fun l => l.eraseIdx g) h1
  simpa [List.eraseIdx_insertIdx_self] using this

private theorem doubleFactorial_step (k : ℕ) :
    (2 * (k + 2) - 3)‼ = (2 * k + 1) * (2 * (k + 1) - 3)‼ := by
  rcases k with _ | k
  · rfl
  · rw [show 2 * (k + 1 + 2) - 3 = (2 * k + 1) + 2 by omega, Nat.doubleFactorial_add_two,
      show 2 * (k + 1 + 1) - 3 = 2 * k + 1 by omega]
    ring

private theorem card_treeReps : ∀ n, 1 ≤ n → (treeReps n).card = (2 * n - 3)‼
  | 1, _ => by simp [treeReps]
  | k + 2, _ => by
    have hrep : ∀ w ∈ treeReps (k + 1), w.length = 2 * (k + 1) ∧ k + 2 ∉ w := by
      intro w hw
      have hwr := mem_treeReps.mp hw
      exact ⟨hwr.length_eq, fun h => by have := hwr.1 _ h; simp at this⟩
    rw [treeReps, Finset.card_biUnion, Finset.sum_congr rfl (g := fun _ => 2 * k + 1),
      Finset.sum_const, smul_eq_mul, card_treeReps (k + 1) (by omega), doubleFactorial_step,
      mul_comm]
    · intro w hw
      obtain ⟨hlen, hnot⟩ := hrep w hw
      rw [Finset.card_image_of_injOn, Nat.card_Icc]
      · omega
      intro g hg g' hg' he
      simp only [Finset.coe_Icc, Set.mem_Icc] at hg hg'
      exact (insert_append_inj hnot hnot (by omega) (by omega) he).2
    · intro w hw w' hw' hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv hv'
      simp only [Finset.mem_image, Finset.mem_Icc] at hv hv'
      obtain ⟨g, hg, rfl⟩ := hv
      obtain ⟨g', hg', he⟩ := hv'
      obtain ⟨hlen, hnot⟩ := hrep w hw
      obtain ⟨hlen', hnot'⟩ := hrep w' hw'
      exact hne (insert_append_inj hnot' hnot (by omega) (by omega) he).1.symm

private theorem treeRepEquiv_aux (n : ℕ) :
    Nonempty ({v : List ℕ // v ∈ treeReps n} ≃ {v : List ℕ // IsTreeRep n v}) :=
  ⟨Equiv.subtypeEquivRight fun _ => mem_treeReps⟩

-- There are finitely many tree representations on `1, …, n`.
theorem finite_treeRep (n : ℕ) : Finite {v : List ℕ // IsTreeRep n v} :=
  Finite.of_equiv _ (treeRepEquiv_aux n).some

instance instFiniteTreeRep (n : ℕ) : Finite {v : List ℕ // IsTreeRep n v} := finite_treeRep n

private theorem nat_card_treeRep (n : ℕ) (hn : 1 ≤ n) :
    Nat.card {v : List ℕ // IsTreeRep n v} = (2 * n - 3)‼ := by
  rw [← Nat.card_congr (treeRepEquiv_aux n).some, Nat.card_eq_fintype_card, Fintype.card_coe,
    card_treeReps n hn]

end Count

section Blocks

/-- The blocks `L 1, 1, L 2, 2, …, L n, n` of a representation, without its leading `1`. -/
private def blocks (s : ℕ → List ℕ) (n : ℕ) : List ℕ :=
  (List.range' 1 n).flatMap fun j => s j ++ [j]

private theorem blocks_succ (s : ℕ → List ℕ) (n : ℕ) :
    blocks s (n + 1) = blocks s n ++ (s (n + 1) ++ [n + 1]) := by
  simp [blocks, List.range'_1_concat, Nat.add_comm]

private theorem blocks_congr {s s' : ℕ → List ℕ} {n : ℕ} (h : ∀ j, 1 ≤ j → j ≤ n → s j = s' j) :
    blocks s n = blocks s' n := by
  apply List.flatMap_congr
  intro j hj
  rw [List.mem_range'_1] at hj
  rw [h j (by omega) (by omega)]

private theorem insertIdx_append_left {A B : List ℕ} {g : ℕ} (x : ℕ) (hg : g ≤ A.length) :
    (A ++ B).insertIdx g x = A.insertIdx g x ++ B := by
  induction A generalizing g with
  | nil =>
    obtain rfl : g = 0 := by simpa using hg
    simp
  | cons c A ih =>
    cases g with
    | zero => simp
    | succ g => simp [List.insertIdx_succ_cons, ih (by simpa using hg)]

private theorem insertIdx_append_right {A B : List ℕ} {o : ℕ} (x : ℕ) :
    (A ++ B).insertIdx (A.length + o) x = A ++ B.insertIdx o x :=
  List.modifyTailIdx_add (List.cons x) o A B

/-- An insertion into the blocks is an insertion into one of the lists `s j`. -/
private theorem blocks_insertIdx {s : ℕ → List ℕ} {x : ℕ} : ∀ {n g : ℕ},
    g < (blocks s n).length → ∃ j o, 1 ≤ j ∧ j ≤ n ∧ o ≤ (s j).length ∧
      (blocks s n).insertIdx g x = blocks (Function.update s j ((s j).insertIdx o x)) n
  | 0, g, h => by simp [blocks] at h
  | n + 1, g, h => by
    rw [blocks_succ] at h ⊢
    by_cases hg : g < (blocks s n).length
    · obtain ⟨j, o, hj1, hjn, ho, he⟩ := blocks_insertIdx hg
      refine ⟨j, o, hj1, by omega, ho, ?_⟩
      rw [insertIdx_append_left _ hg.le, he, blocks_succ,
        Function.update_of_ne (show n + 1 ≠ j by omega)]
    · have hlen : g - (blocks s n).length ≤ (s (n + 1)).length := by simp at h; omega
      refine ⟨n + 1, g - (blocks s n).length, by omega, le_rfl, hlen, ?_⟩
      rw [blocks_succ, Function.update_self,
        blocks_congr (s := Function.update s (n + 1) _) (s' := s)
          (fun j _ hj => Function.update_of_ne (show j ≠ n + 1 by omega) _ _)]
      conv_lhs => rw [show g = (blocks s n).length + (g - (blocks s n).length) by omega]
      rw [insertIdx_append_right, insertIdx_append_left _ hlen]

/-- An insertion into one of the lists `s j` is an insertion into the blocks. -/
private theorem insertIdx_blocks {s : ℕ → List ℕ} {x : ℕ} : ∀ {n j o : ℕ}, 1 ≤ j → j ≤ n →
    o ≤ (s j).length → ∃ g, g < (blocks s n).length ∧
      blocks (Function.update s j ((s j).insertIdx o x)) n = (blocks s n).insertIdx g x
  | 0, _, _, h1, h2, _ => by omega
  | n + 1, j, o, h1, h2, ho => by
    rw [blocks_succ, blocks_succ]
    by_cases hj : j ≤ n
    · obtain ⟨g, hg, he⟩ := insertIdx_blocks (x := x) h1 hj ho
      refine ⟨g, by simp; omega, ?_⟩
      rw [he, Function.update_of_ne (show n + 1 ≠ j by omega), insertIdx_append_left _ hg.le]
    · obtain rfl : j = n + 1 := by omega
      refine ⟨(blocks s n).length + o, by simp; omega, ?_⟩
      rw [Function.update_self,
        blocks_congr (s' := s) (fun j _ hj => Function.update_of_ne (show j ≠ n + 1 by omega) _ _),
        insertIdx_append_right, insertIdx_append_left _ ho]

private theorem flatMap_update_perm {f : ℕ → List ℕ} {j x : ℕ} {L : List ℕ}
    (hL : L.Perm (x :: f j)) : ∀ {l : List ℕ}, l.Nodup → j ∈ l →
      (l.flatMap (Function.update f j L)).Perm (x :: l.flatMap f)
  | [], _, h => by simp at h
  | c :: l, hn, h => by
    rw [List.nodup_cons] at hn
    rw [List.flatMap_cons, List.flatMap_cons]
    by_cases hc : c = j
    · subst hc
      rw [Function.update_self, List.flatMap_congr (g := f) (fun y hy =>
        Function.update_of_ne (by rintro rfl; exact hn.1 hy) _ _)]
      exact hL.append_right _
    · have hl : j ∈ l := by simpa [Ne.symm hc] using h
      rw [Function.update_of_ne hc]
      exact ((flatMap_update_perm hL hn.2 hl).append_left _).trans List.perm_middle

/-- **Block form.** If the lists `s j` hold only taxa larger than `j` and at most `n`, and
together hold each of `2, …, n` exactly once, then `1, s 1, 1, s 2, 2, …, s n, n` is a tree
representation. -/
private theorem isTreeRep_blocks : ∀ {n : ℕ} {s : ℕ → List ℕ}, 1 ≤ n →
    (∀ j, 1 ≤ j → ∀ x ∈ s j, j < x ∧ x ≤ n) →
    ((List.range' 1 n).flatMap s).Perm (List.range' 2 (n - 1)) →
    IsTreeRep n (1 :: blocks s n)
  | 0, _, h, _, _ => by omega
  | 1, s, _, ha, _ => by
    have hs : s 1 = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx => by
      have := ha 1 le_rfl x hx; omega
    rw [isTreeRep_one_iff]
    simp [blocks, hs]
  | m + 2, s, _, ha, hb => by
    have hs : s (m + 1 + 1) = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx => by
      have := ha _ (by omega) x hx; omega
    have hb' : ((List.range' 1 (m + 1)).flatMap s).Perm (List.range' 2 m ++ [m + 2]) := by
      have e1 : List.range' 1 (m + 2) = List.range' 1 (m + 1) ++ [m + 1 + 1] := by
        rw [show m + 2 = (m + 1) + 1 from rfl, List.range'_1_concat,
          show 1 + (m + 1) = m + 1 + 1 by omega]
      have e2 : List.range' 2 (m + 2 - 1) = List.range' 2 m ++ [m + 2] := by
        rw [show m + 2 - 1 = m + 1 by omega, List.range'_1_concat, show 2 + m = m + 2 by omega]
      rw [e1, e2, List.flatMap_append] at hb
      simpa [hs] using hb
    have hmem : m + 2 ∈ (List.range' 1 (m + 1)).flatMap s := hb'.symm.subset (by simp)
    obtain ⟨j₀, hj₀, hxj₀⟩ := List.mem_flatMap.mp hmem
    rw [List.mem_range'_1] at hj₀
    set o := (s j₀).idxOf (m + 2) with ho
    have hol : o < (s j₀).length := List.idxOf_lt_length_iff.mpr hxj₀
    have hget : (s j₀)[o]'hol = m + 2 := List.getElem_idxOf hol
    set s' := Function.update s j₀ ((s j₀).eraseIdx o) with hs'
    have hsj : s j₀ = (s' j₀).insertIdx o (m + 2) := by
      rw [hs', Function.update_self, ← hget, List.insertIdx_eraseIdx_getElem hol]
    have hss : s = Function.update s' j₀ ((s' j₀).insertIdx o (m + 2)) := by
      rw [← hsj, hs', Function.update_idem, Function.update_eq_self]
    have hlen' : o ≤ (s' j₀).length := by
      rw [hs', Function.update_self, List.length_eraseIdx_of_lt hol]; omega
    have hperm : ((List.range' 1 (m + 1)).flatMap s').Perm (List.range' 2 m) := by
      have h1 := flatMap_update_perm (f := s') (j := j₀) (x := m + 2)
        (L := (s' j₀).insertIdx o (m + 2)) (List.perm_insertIdx _ _ hlen')
        List.nodup_range' (by rw [List.mem_range'_1]; omega)
      rw [← hss] at h1
      exact (h1.symm.trans (hb'.trans (List.perm_append_singleton _ _))).cons_inv
    have ha' : ∀ j, 1 ≤ j → ∀ x ∈ s' j, j < x ∧ x ≤ m + 1 := by
      intro j hj1 x hx
      have hxs : x ∈ s j := by
        by_cases hj : j = j₀
        · subst hj; rw [hs', Function.update_self] at hx; exact List.mem_of_mem_eraseIdx hx
        · rwa [hs', Function.update_of_ne hj] at hx
      have := ha j hj1 x hxs
      refine ⟨this.1, ?_⟩
      by_contra hcon
      obtain rfl : x = m + 2 := by omega
      have hjm : j ≤ m + 1 := by omega
      have : m + 2 ∈ (List.range' 1 (m + 1)).flatMap s' :=
        List.mem_flatMap.mpr ⟨j, by rw [List.mem_range'_1]; omega, hx⟩
      have := hperm.subset this
      simp at this
      omega
    have IH := isTreeRep_blocks (n := m + 1) (s := s') (by omega) ha' (by simpa using hperm)
    obtain ⟨g, hg, he⟩ := insertIdx_blocks (s := s') (x := m + 2) (n := m + 1) (j := j₀)
      (o := o) (by omega) (by omega) hlen'
    rw [← hss] at he
    have hlen := IH.length_eq
    simp only [List.length_cons] at hlen
    have hk := (isTreeRep_succ_iff (k := m + 1) (by omega) (v := 1 :: blocks s (m + 1 + 1))).mpr
      ⟨1 :: blocks s' (m + 1), g + 1, IH, by omega, by omega, by
        rw [blocks_succ, hs, he]; simp [List.insertIdx_succ_cons]⟩
    exact hk

end Blocks

section Trees

/-- **Smallest leaf label of a planar tree.** The smallest of the labels of the leaves of a planar
rooted binary tree whose leaves are labelled by natural numbers.

Source: introduced here, for the smallest taxon of the clade below a node of
[C. Chauve, C. Colijn and L. Zhang, *A Vector Representation for Phylogenetic Trees*
(Section 2, p. 3)][chauve2024vector], which is defined there for the nodes of a rooted binary
phylogenetic tree on a set of taxa. -/
def minLeaf : PlaneTree ℕ → ℕ
  | .leaf a => a
  | .node l r => min (minLeaf l) (minLeaf r)

/-- **Labelling taxon sequences.** For a planar rooted binary tree $t$ whose leaves are labelled
by natural numbers, label each internal node by the larger of the smallest leaf labels of its two
subtrees. The sequence $L_j(t)$ of a natural number $j$ is defined recursively: it is empty when
$t$ is a leaf; when $t$ has subtrees $l$ and $r$ with smallest leaf labels $m_l$ and $m_r$, it is
the label $\max(m_l, m_r)$ of the root followed by $L_j(l)$ and then $L_j(r)$ if
$j = \min(m_l, m_r)$, and $L_j(l)$ followed by $L_j(r)$ otherwise.

Source: introduced here, for the labelling taxon sequences of
[C. Chauve, C. Colijn and L. Zhang, *A Vector Representation for Phylogenetic Trees*
(Section 3.1, encoding algorithm, p. 5, and Definition 2)][chauve2024vector], which are defined
there for a rooted binary phylogenetic tree on $\{1, \dots, n\}$: the sequence of a taxon $j$
lists the labels of the nodes strictly between the non-leaf node labelled $j$ and the leaf $j$. -/
def labellingSeq : PlaneTree ℕ → ℕ → List ℕ
  | .leaf _, _ => []
  | .node l r, j =>
      (if j = min (minLeaf l) (minLeaf r) then [max (minLeaf l) (minLeaf r)] else []) ++
        (labellingSeq l j ++ labellingSeq r j)

/-- **Vector encoding of a planar tree.** For a planar rooted binary tree $t$ with leaves
labelled by natural numbers and its labelling taxon sequences $L_j$, the list
$(1, L_1, 1, L_2, 2, \dots, L_n, n)$: a leading $1$, then for $j = 1, \dots, n$ the sequence
$L_j$ followed by $j$.

Source: introduced here, for the tree representation of
[C. Chauve, C. Colijn and L. Zhang, *A Vector Representation for Phylogenetic Trees*
(Section 3.1, encoding algorithm, p. 5)][chauve2024vector], which is defined there for rooted
binary phylogenetic trees on $\{1, \dots, n\}$. -/
def treeVector (n : ℕ) (t : PlaneTree ℕ) : List ℕ :=
  1 :: (List.range' 1 n).flatMap fun j => labellingSeq t j ++ [j]

private theorem treeVector_eq (n : ℕ) (t : PlaneTree ℕ) :
    treeVector n t = 1 :: blocks (labellingSeq t) n := rfl

private theorem minLeaf_mem : ∀ t : PlaneTree ℕ, minLeaf t ∈ t.leaves
  | .leaf a => by simp [minLeaf, PlaneTree.leaves]
  | .node l r => by
    simp only [minLeaf, PlaneTree.leaves, Multiset.mem_add]
    rcases min_choice (minLeaf l) (minLeaf r) with h | h <;> rw [h]
    · exact .inl (minLeaf_mem l)
    · exact .inr (minLeaf_mem r)

private theorem minLeaf_le : ∀ {t : PlaneTree ℕ} {x : ℕ}, x ∈ t.leaves → minLeaf t ≤ x
  | .leaf a, x, h => by simp [minLeaf, PlaneTree.leaves] at h ⊢; omega
  | .node l r, x, h => by
    simp only [PlaneTree.leaves, Multiset.mem_add] at h
    simp only [minLeaf]
    rcases h with h | h
    · exact (min_le_left _ _).trans (minLeaf_le h)
    · exact (min_le_right _ _).trans (minLeaf_le h)

private theorem minLeaf_eq_of_leaves_eq {s t : PlaneTree ℕ} (h : s.leaves = t.leaves) :
    minLeaf s = minLeaf t :=
  le_antisymm (minLeaf_le (h ▸ minLeaf_mem t)) (minLeaf_le (h.symm ▸ minLeaf_mem s))

private theorem labellingSeq_eq_nil : ∀ {t : PlaneTree ℕ} {j : ℕ}, j ∉ t.leaves →
    labellingSeq t j = []
  | .leaf _, _, _ => rfl
  | .node l r, j, h => by
    simp only [PlaneTree.leaves, Multiset.mem_add, not_or] at h
    have hj : j ≠ min (minLeaf l) (minLeaf r) := by
      rcases min_choice (minLeaf l) (minLeaf r) with e | e <;> rw [e] <;> rintro rfl
      · exact h.1 (minLeaf_mem l)
      · exact h.2 (minLeaf_mem r)
    simp [labellingSeq, hj, labellingSeq_eq_nil h.1, labellingSeq_eq_nil h.2]

private theorem minLeaf_ne {l r : PlaneTree ℕ} (h : (l.leaves + r.leaves).Nodup) :
    minLeaf l ≠ minLeaf r := by
  intro e
  have hd := (Multiset.nodup_add.mp h).2.2
  exact Multiset.disjoint_left.mp hd (minLeaf_mem l) (e ▸ minLeaf_mem r)

private theorem mem_labellingSeq : ∀ {t : PlaneTree ℕ}, t.leaves.Nodup → ∀ {j x : ℕ},
    x ∈ labellingSeq t j → j < x ∧ x ∈ t.leaves
  | .leaf _, _, _, _, h => by simp [labellingSeq] at h
  | .node l r, hn, j, x, h => by
    have hl := (Multiset.nodup_add.mp hn).1
    have hr := (Multiset.nodup_add.mp hn).2.1
    have hne := minLeaf_ne hn
    simp only [labellingSeq, List.mem_append] at h
    simp only [PlaneTree.leaves, Multiset.mem_add]
    rcases h with h | h | h
    · split_ifs at h with hj
      · simp only [List.mem_singleton] at h
        subst h hj
        refine ⟨by omega, ?_⟩
        rcases max_choice (minLeaf l) (minLeaf r) with e | e <;> rw [e]
        · exact .inl (minLeaf_mem l)
        · exact .inr (minLeaf_mem r)
      · simp at h
    · exact ⟨(mem_labellingSeq hl h).1, .inl (mem_labellingSeq hl h).2⟩
    · exact ⟨(mem_labellingSeq hr h).1, .inr (mem_labellingSeq hr h).2⟩

private theorem labellingSeq_swap {s t : PlaneTree ℕ} (h : PlaneTree.Swap s t)
    (hn : s.leaves.Nodup) : labellingSeq s = labellingSeq t := by
  induction h with
  | root l r =>
    funext j
    have hd := (Multiset.nodup_add.mp hn).2.2
    simp only [labellingSeq, min_comm (minLeaf r), max_comm (minLeaf r)]
    congr 1
    by_cases hj : j ∈ l.leaves
    · rw [labellingSeq_eq_nil (Multiset.disjoint_left.mp hd hj)]; simp
    · rw [labellingSeq_eq_nil hj]; simp
  | left r h ih =>
    have e := minLeaf_eq_of_leaves_eq (swap_leaves h)
    funext j
    simp only [labellingSeq, e, ih (Multiset.nodup_add.mp hn).1]
  | right l h ih =>
    have e := minLeaf_eq_of_leaves_eq (swap_leaves h)
    funext j
    simp only [labellingSeq, e, ih (Multiset.nodup_add.mp hn).2.1]

private theorem labellingSeq_eqvGen {s t : PlaneTree ℕ} (h : Relation.EqvGen PlaneTree.Swap s t) :
    s.leaves = t.leaves ∧ (s.leaves.Nodup → labellingSeq s = labellingSeq t) := by
  induction h with
  | rel s t h => exact ⟨swap_leaves h, labellingSeq_swap h⟩
  | refl => exact ⟨rfl, fun _ => rfl⟩
  | symm s t _ ih => exact ⟨ih.1.symm, fun hn => (ih.2 (ih.1 ▸ hn)).symm⟩
  | trans s t v _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun hn => (ih.2 hn).trans (ih'.2 (ih.1 ▸ hn))⟩

private theorem flatMap_ite_singleton {μ M : ℕ} : ∀ {J : List ℕ}, J.Nodup → μ ∈ J →
    (J.flatMap fun j => if j = μ then [M] else []) = [M]
  | [], _, h => by simp at h
  | c :: J, hn, h => by
    rw [List.nodup_cons] at hn
    rw [List.flatMap_cons]
    by_cases hc : c = μ
    · subst hc
      have : (J.flatMap fun j => if j = c then [M] else []) = [] :=
        List.flatMap_eq_nil_iff.mpr fun j hj => by
          have : j ≠ c := by rintro rfl; exact hn.1 hj
          simp [this]
      simp [this]
    · simp [hc, flatMap_ite_singleton hn.2 (by simpa [Ne.symm hc] using h)]

private theorem coe_flatMap_node (J : List ℕ) (l r : PlaneTree ℕ) :
    ((J.flatMap (labellingSeq (.node l r)) : List ℕ) : Multiset ℕ) =
      ((J.flatMap fun j => if j = min (minLeaf l) (minLeaf r) then
          [max (minLeaf l) (minLeaf r)] else [] : List ℕ) : Multiset ℕ) +
        ((J.flatMap (labellingSeq l) : List ℕ) : Multiset ℕ) +
        ((J.flatMap (labellingSeq r) : List ℕ) : Multiset ℕ) := by
  induction J with
  | nil => simp
  | cons c J ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
      ← Multiset.coe_add, ih, labellingSeq.eq_2]
    simp only [← Multiset.coe_add]
    abel

private theorem coe_flatMap_labellingSeq : ∀ {t : PlaneTree ℕ}, t.leaves.Nodup →
    ∀ {J : List ℕ}, J.Nodup → (∀ x ∈ t.leaves, x ∈ J) →
      ((J.flatMap (labellingSeq t) : List ℕ) : Multiset ℕ) = t.leaves.erase (minLeaf t)
  | .leaf a, _, J, _, _ => by simp [labellingSeq, PlaneTree.leaves, minLeaf]
  | .node l r, hn, J, hJ, hsub => by
    have hl := (Multiset.nodup_add.mp hn).1
    have hr := (Multiset.nodup_add.mp hn).2.1
    have hne := minLeaf_ne hn
    have hlJ : ∀ x ∈ l.leaves, x ∈ J := fun x hx => hsub x (by simp [PlaneTree.leaves, hx])
    have hrJ : ∀ x ∈ r.leaves, x ∈ J := fun x hx => hsub x (by simp [PlaneTree.leaves, hx])
    have hμ : min (minLeaf l) (minLeaf r) ∈ J := by
      rcases min_choice (minLeaf l) (minLeaf r) with e | e <;> rw [e]
      · exact hlJ _ (minLeaf_mem l)
      · exact hrJ _ (minLeaf_mem r)
    rw [coe_flatMap_node, flatMap_ite_singleton hJ hμ, coe_flatMap_labellingSeq hl hJ hlJ,
      coe_flatMap_labellingSeq hr hJ hrJ]
    simp only [PlaneTree.leaves, minLeaf]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [min_eq_left h.le, max_eq_right h.le, Multiset.erase_add_left_pos _ (minLeaf_mem l)]
      conv_rhs => rw [← Multiset.cons_erase (minLeaf_mem r)]
      rw [Multiset.coe_singleton, ← Multiset.singleton_add]
      abel
    · rw [min_eq_right h.le, max_eq_left h.le, Multiset.erase_add_right_pos _ (minLeaf_mem r)]
      conv_rhs => rw [← Multiset.cons_erase (minLeaf_mem l)]
      rw [Multiset.coe_singleton, ← Multiset.singleton_add]

private theorem Icc_val (n : ℕ) : (Finset.Icc 1 n).val = (List.range' 1 n : Multiset ℕ) := by
  rfl

-- The vector encoding of a planar rooted binary tree whose leaves are labelled by `1, …, n`,
-- each exactly once, is a tree representation on `1, …, n`.
theorem isTreeRep_treeVector {n : ℕ} {t : PlaneTree ℕ} (ht : t.leaves = (Finset.Icc 1 n).val) :
    IsTreeRep n (treeVector n t) := by
  have hn : t.leaves.Nodup := ht ▸ (Finset.Icc 1 n).nodup
  have hpos : 1 ≤ n := by
    by_contra h
    have : t.leaves = 0 := by rw [ht]; simp; omega
    exact t.leaves_ne_zero this
  have hmin : minLeaf t = 1 := by
    have h1 : (1 : ℕ) ∈ t.leaves := by rw [ht]; simp; omega
    have h2 := minLeaf_mem t
    rw [ht] at h2; simp at h2
    have := minLeaf_le h1; omega
  rw [treeVector_eq]
  apply isTreeRep_blocks hpos
  · intro j _ x hx
    obtain ⟨h1, h2⟩ := mem_labellingSeq hn hx
    rw [ht] at h2; simp at h2; omega
  · rw [← Multiset.coe_eq_coe, coe_flatMap_labellingSeq hn List.nodup_range'
      (fun x hx => by rw [ht, Icc_val] at hx; exact hx), ht, Icc_val, hmin]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp [List.range'_succ]

/-- Grafting a new largest taxon `x` onto an edge of a planar tree inserts `x` into one labelling
taxon sequence, at any chosen position. -/
private theorem exists_graft {x : ℕ} : ∀ {t : PlaneTree ℕ}, t.leaves.Nodup →
    (∀ y ∈ t.leaves, y < x) → ∀ {j o : ℕ}, j ∈ t.leaves → o ≤ (labellingSeq t j).length →
    ∃ t' : PlaneTree ℕ, t'.leaves = t.leaves + {x} ∧ minLeaf t' = minLeaf t ∧
      labellingSeq t' = Function.update (labellingSeq t) j ((labellingSeq t j).insertIdx o x)
  | .leaf a, _, hx, j, o, hj, ho => by
    have hja : j = a := by simpa [PlaneTree.leaves] using hj
    subst hja
    have hax : j < x := hx j (by simp [PlaneTree.leaves])
    have ho0 : o = 0 := by simpa [labellingSeq] using ho
    subst ho0
    refine ⟨.node (.leaf j) (.leaf x), by simp [PlaneTree.leaves], by simp [minLeaf]; omega, ?_⟩
    funext j'
    simp only [labellingSeq, minLeaf, min_eq_left hax.le, max_eq_right hax.le, List.append_nil,
      Function.update_apply]
    split_ifs <;> simp
  | .node l r, hn, hx, j, o, hj, ho => by
    have hl := (Multiset.nodup_add.mp hn).1
    have hr := (Multiset.nodup_add.mp hn).2.1
    have hd := (Multiset.nodup_add.mp hn).2.2
    have hxl : ∀ y ∈ l.leaves, y < x := fun y hy => hx y (by simp [PlaneTree.leaves, hy])
    have hxr : ∀ y ∈ r.leaves, y < x := fun y hy => hx y (by simp [PlaneTree.leaves, hy])
    set μ := min (minLeaf l) (minLeaf r) with hμ
    set M := max (minLeaf l) (minLeaf r) with hM
    have hμx : μ < x := by
      have := hx _ (minLeaf_mem (.node l r)); simpa [minLeaf, hμ] using this
    by_cases h0 : j = μ ∧ o = 0
    · obtain ⟨rfl, rfl⟩ := h0
      refine ⟨.node (.node l r) (.leaf x), by simp [PlaneTree.leaves], ?_, ?_⟩
      · simp only [minLeaf]; omega
      · funext j'
        have e1 : minLeaf (.node l r) = μ := rfl
        have e2 : minLeaf (.leaf x) = x := rfl
        have e3 : labellingSeq (.leaf x) j' = [] := rfl
        rw [labellingSeq.eq_2, e1, e2, e3, min_eq_left hμx.le, max_eq_right hμx.le,
          List.append_nil, Function.update_apply, List.insertIdx_zero]
        split_ifs with h' <;> simp [h']
    · simp only [PlaneTree.leaves, Multiset.mem_add] at hj
      rcases hj with hj | hj
      · have hjr : labellingSeq r j = [] := labellingSeq_eq_nil (Multiset.disjoint_left.mp hd hj)
        have hlen : (labellingSeq (.node l r) j).length =
            (if j = μ then 1 else 0) + (labellingSeq l j).length := by
          simp only [labellingSeq, ← hμ, ← hM, hjr]; split_ifs <;> simp [Nat.add_comm]
        obtain ⟨l', hl'1, hl'2, hl'3⟩ := exists_graft (x := x) hl hxl hj
          (o := if j = μ then o - 1 else o) (by split_ifs at hlen ⊢ <;> omega)
        refine ⟨.node l' r, by simp [PlaneTree.leaves, hl'1, add_right_comm], ?_, ?_⟩
        · simp [minLeaf, hl'2]
        · funext j'
          simp only [labellingSeq, hl'2, hl'3, ← hμ, ← hM, Function.update_apply]
          by_cases hj' : j' = j
          · subst hj'
            simp only [ite_true, hjr, List.append_nil]
            by_cases hjμ : j' = μ
            · obtain ⟨o', rfl⟩ : ∃ o', o = o' + 1 := ⟨o - 1, by omega⟩
              simp [hjμ, List.insertIdx_succ_cons]
            · simp [hjμ]
          · simp [hj']
      · have hjl : labellingSeq l j = [] := labellingSeq_eq_nil (Multiset.disjoint_right.mp hd hj)
        have hlen : (labellingSeq (.node l r) j).length =
            (if j = μ then 1 else 0) + (labellingSeq r j).length := by
          simp only [labellingSeq, ← hμ, ← hM, hjl]; split_ifs <;> simp [Nat.add_comm]
        obtain ⟨r', hr'1, hr'2, hr'3⟩ := exists_graft (x := x) hr hxr hj
          (o := if j = μ then o - 1 else o) (by split_ifs at hlen ⊢ <;> omega)
        refine ⟨.node l r', by simp [PlaneTree.leaves, hr'1, add_assoc], ?_, ?_⟩
        · simp [minLeaf, hr'2]
        · funext j'
          simp only [labellingSeq, hr'2, hr'3, ← hμ, ← hM, Function.update_apply]
          by_cases hj' : j' = j
          · subst hj'
            simp only [ite_true, hjl, List.nil_append]
            by_cases hjμ : j' = μ
            · obtain ⟨o', rfl⟩ : ∃ o', o = o' + 1 := ⟨o - 1, by omega⟩
              simp [hjμ, List.insertIdx_succ_cons]
            · simp [hjμ]
          · simp [hj']

private theorem exists_treeVector : ∀ {n : ℕ} {v : List ℕ}, IsTreeRep n v →
    ∃ t : PlaneTree ℕ, t.leaves = (Finset.Icc 1 n).val ∧ treeVector n t = v
  | 0, _, hv => (not_isTreeRep_zero hv).elim
  | 1, v, hv => ⟨.leaf 1, by rw [Icc_val]; rfl, by rw [isTreeRep_one_iff.mp hv]; rfl⟩
  | k + 2, v, hv => by
    obtain ⟨w, g, hw, hg1, hg2, rfl⟩ := (isTreeRep_succ_iff (k := k + 1) (by omega)).mp hv
    obtain ⟨t, ht, rfl⟩ := exists_treeVector hw
    have hn : t.leaves.Nodup := ht ▸ (Finset.Icc 1 (k + 1)).nodup
    have hlen := hw.length_eq
    rw [treeVector_eq, List.length_cons] at hlen
    obtain ⟨j, o, hj1, hjk, ho, he⟩ := blocks_insertIdx (s := labellingSeq t) (x := k + 2)
      (n := k + 1) (g := g - 1) (by omega)
    have hjt : j ∈ t.leaves := by rw [ht]; simp; omega
    obtain ⟨t', ht'1, -, ht'3⟩ := exists_graft (x := k + 2) hn
      (fun y hy => by rw [ht] at hy; simp at hy; omega) hjt ho
    refine ⟨t', ?_, ?_⟩
    · rw [ht'1, ht, Icc_val, Icc_val]
      have e : List.range' 1 (k + 2) = List.range' 1 (k + 1) ++ [k + 2] := by
        rw [show k + 2 = (k + 1) + 1 from rfl, List.range'_1_concat,
          show 1 + (k + 1) = k + 1 + 1 by omega]
      rw [e, ← Multiset.coe_add, Multiset.coe_singleton]
    · have hnil : labellingSeq t' (k + 1 + 1) = [] := by
        rw [ht'3, Function.update_of_ne (show k + 1 + 1 ≠ j by omega)]
        exact labellingSeq_eq_nil (by rw [ht]; simp)
      rw [treeVector_eq, treeVector_eq, show k + 2 = (k + 1) + 1 from rfl, blocks_succ, hnil,
        ht'3, ← he]
      obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
      simp [List.insertIdx_succ_cons]

-- Drawings of the same rooted binary tree have the same vector encoding.
theorem treeVector_eq_of_eqvGen (n : ℕ) {s t : PlaneTree ℕ}
    (h : Relation.EqvGen PlaneTree.Swap s t) (hn : s.leaves.Nodup) :
    treeVector n s = treeVector n t := by
  rw [treeVector_eq, treeVector_eq, (labellingSeq_eqvGen h).2 hn]

/-- **The vector representation of a rooted binary phylogenetic tree.** The map sending a rooted
binary phylogenetic tree $T$ on the taxa $\{1, \dots, n\}$ to the vector encoding
$(1, L_1, 1, L_2, 2, \dots, L_n, n)$ of a planar drawing of $T$, where $L_j$ is the labelling taxon
sequence of $j$ (all drawings of $T$ have the same encoding), as a tree representation on
$\{1, \dots, n\}$.

Source: [C. Chauve, C. Colijn and L. Zhang, *A Vector Representation for Phylogenetic Trees*
(Section 3.1, encoding algorithm, p. 5)][chauve2024vector]. -/
def treeRepOf (n : ℕ) : RootedBinaryTree (Finset.Icc 1 n) → {v : List ℕ // IsTreeRep n v} :=
  Quotient.lift (fun t => ⟨treeVector n t.1, isTreeRep_treeVector t.2⟩) fun s _ h =>
    Subtype.ext (treeVector_eq_of_eqvGen n h (s.2.symm ▸ (Finset.Icc 1 n).nodup))

private theorem treeRepOf_bijective (n : ℕ) : Function.Bijective (treeRepOf n) := by
  have hsurj : Function.Surjective (treeRepOf n) := by
    rintro ⟨v, hv⟩
    obtain ⟨t, ht, he⟩ := exists_treeVector hv
    exact ⟨Quotient.mk _ ⟨t, ht⟩, Subtype.ext he⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty (RootedBinaryTree (Finset.Icc 1 0)) := by
      rw [show Finset.Icc 1 0 = (∅ : Finset ℕ) by simp]; infer_instance
    exact ⟨fun a => isEmptyElim a, hsurj⟩
  · have hcard : Nat.card (RootedBinaryTree (Finset.Icc 1 n)) = (2 * n - 3)‼ := by
      rw [nat_card_rootedBinaryTree _ (by simp; omega), Nat.card_Icc, Nat.add_sub_cancel]
    have : Finite (RootedBinaryTree (Finset.Icc 1 n)) :=
      Nat.finite_of_card_ne_zero (by rw [hcard]; exact (Nat.doubleFactorial_pos _).ne')
    exact hsurj.bijective_of_nat_card_le (by rw [hcard, nat_card_treeRep n hn])

/-- **Rooted binary phylogenetic trees and tree representations.** For every $n$, the vector
encoding is a one-to-one correspondence between the rooted binary phylogenetic trees on the taxa
$\{1, \dots, n\}$ and the tree representations on $\{1, \dots, n\}$. For $n \ge 1$ there are
$(2n - 3)!! = 1 \cdot 3 \cdots (2n - 3)$ tree representations on $\{1, \dots, n\}$ (for $n = 1$
the natural-number subtraction gives $2 - 3 = 0$ and $0!! = 1$, the conventional value
$(-1)!! = 1$), that is $1, 1, 3, 15, 105$ for $n = 1, 2, 3, 4, 5$.

Source: [C. Chauve, C. Colijn and L. Zhang, *A Vector Representation for Phylogenetic Trees*
(Theorem 1, p. 4; appendix, derivation of the counting formula, p. 17)][chauve2024vector]. -/
theorem bijective_treeRepOf_and_nat_card (n : ℕ) :
    Function.Bijective (treeRepOf n) ∧
      (1 ≤ n → Nat.card {v : List ℕ // IsTreeRep n v} = (2 * n - 3)‼) :=
  ⟨treeRepOf_bijective n, nat_card_treeRep n⟩

end Trees

section Hop

/-- **HOP of a taxon.** In a list $v$ of natural numbers, the HOP of $i$ to position $g$ removes
the first occurrence of $i$ from $v$ (if there is one) and inserts $i$ so that it sits at position
$g$, counted from $0$, of the result; when $g$ exceeds the length of the shortened list, the
shortened list is returned unchanged.

Source: introduced here, for the HOP of
[C. Chauve, C. Colijn and L. Zhang, *A Vector Representation for Phylogenetic Trees*
(Definition 3, p. 7)][chauve2024vector], which is defined there for a tree representation and a
taxon $i > 1$, whose first occurrence moves to a new position between the first entry and the
second occurrence of $i - 1$. -/
def hop (v : List ℕ) (i g : ℕ) : List ℕ :=
  (v.eraseIdx (v.idxOf i)).insertIdx g i

/-- **HOP rearrangements.** A list $w$ is obtained from a list $v$ of natural numbers by a HOP on
the taxa $\{1, \dots, n\}$ when, for some taxon $i$ with $2 \le i \le n$, $w$ is the HOP of $i$
in $v$ to a position $g$ with $1 \le g < s$ and $g \ne f$, positions counted from $0$. Here $f$ is
the position of the first occurrence of $i$ in $v$ and $s$ that of the second occurrence of
$i - 1$; $f$ is the length of $v$ when $i$ does not occur in $v$, and so is $s$ when $i - 1$
occurs fewer than twice. When $i$ occurs in $v$, the HOP thus moves the first occurrence of $i$
to a position $g$ other than its own, after the first entry and before position $s$.

Source: introduced here, for the HOP rearrangements of
[C. Chauve, C. Colijn and L. Zhang, *A Vector Representation for Phylogenetic Trees*
(Definition 3, p. 7)][chauve2024vector], which are defined there for tree representations. -/
def IsHop (n : ℕ) (v w : List ℕ) : Prop :=
  ∃ i ∈ Finset.Icc 2 n, ∃ g, 1 ≤ g ∧ g < secondIdx (i - 1) v ∧ g ≠ v.idxOf i ∧ w = hop v i g

/-- **The HOP graph.** The simple graph whose vertices are the tree representations on
$\{1, \dots, n\}$, in which two distinct representations are adjacent when one of them is obtained
from the other by a single HOP.

Source: [C. Chauve, C. Colijn and L. Zhang, *A Vector Representation for Phylogenetic Trees*
(Proposition 1(2), p. 8)][chauve2024vector]. -/
def hopGraph (n : ℕ) : SimpleGraph {v : List ℕ // IsTreeRep n v} :=
  SimpleGraph.fromRel fun v w => IsHop n v.1 w.1

end Hop

section HopGraph

private theorem IsTreeRep.one_le_idxOf {n : ℕ} {v : List ℕ} (hv : IsTreeRep n v) {i : ℕ}
    (hi : i ≠ 1) : 1 ≤ v.idxOf i := by
  obtain ⟨c, l, rfl⟩ := List.exists_cons_of_ne_nil hv.ne_nil
  have hc : c = 1 := by simpa using hv.2.2.1
  simp only [idxOf_cons', show c ≠ i by omega, ↓reduceIte]
  omega

/-- A HOP of a tree representation is undone by a HOP. -/
private theorem IsTreeRep.isHop_symm {n : ℕ} {x y : List ℕ} (hx : IsTreeRep n x)
    (h : IsHop n x y) : IsHop n y x := by
  obtain ⟨i, hi, g, hg1, hgs, hgf, rfl⟩ := h
  have hi' := Finset.mem_Icc.mp hi
  have hlen := hx.length_eq
  have hfs : x.idxOf i < secondIdx (i - 1) x := hx.2.2.2.1 i hi
  have hss : secondIdx (i - 1) x < secondIdx i x := hx.2.2.2.2 i hi
  have hsl : secondIdx i x < x.length := secondIdx_lt_length (by rw [hx.2.1 i (by simp; omega)])
  have hf1 := hx.one_le_idxOf (show i ≠ 1 by omega)
  have hfl : x.idxOf i < x.length := by omega
  have hxz : (x.eraseIdx (x.idxOf i)).insertIdx (x.idxOf i) i = x := by
    have := List.insertIdx_eraseIdx_getElem hfl
    rwa [List.getElem_idxOf hfl] at this
  set f := x.idxOf i with hf
  set z := x.eraseIdx f with hz
  have hzl : z.length = x.length - 1 := List.length_eraseIdx_of_lt hfl
  have hF : f ≤ z.idxOf i := by
    by_contra hlt
    have := idxOf_insertIdx_of_lt (a := i) (u := z) (g := f) (by omega)
    rw [hxz] at this
    omega
  have hsec : secondIdx i x = z.idxOf i + 1 := by
    rw [← hxz]; exact secondIdx_insertIdx_self hF
  have hyi : (z.insertIdx g i).idxOf i = g := idxOf_insertIdx_self (by omega)
  have h1 : secondIdx (i - 1) x = if secondIdx (i - 1) z < f then secondIdx (i - 1) z
      else secondIdx (i - 1) z + 1 := by
    rw [← hxz]; exact secondIdx_insertIdx (by omega) (by omega)
  have h2 := secondIdx_insertIdx (a := i - 1) (b := i) (u := z) (g := g) (by omega) (by omega)
  have hy : hop x i g = z.insertIdx g i := rfl
  refine ⟨i, hi, f, hf1, ?_, ?_, ?_⟩
  · rw [hy, h2]; split_ifs at h1 ⊢ <;> omega
  · rw [hy, hyi]; omega
  · rw [hy, hop, hyi, List.eraseIdx_insertIdx_self, hxz]

/-- Inserting a new largest taxon `k + 1` into both sides of a HOP on `1, …, k`: for every slot
of the first list, some slot of the second list gives a HOP on `1, …, k + 1`. -/
private theorem IsTreeRep.isHop_extend {k : ℕ} {x y : List ℕ} (hx : IsTreeRep k x)
    (h : IsHop k x y) {a : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ 2 * k - 1) :
    ∃ b, 1 ≤ b ∧ b ≤ 2 * k - 1 ∧
      IsHop (k + 1) (x.insertIdx a (k + 1) ++ [k + 1]) (y.insertIdx b (k + 1) ++ [k + 1]) := by
  obtain ⟨i, hi, g, hg1, hgs, hgf, rfl⟩ := h
  have hi' := Finset.mem_Icc.mp hi
  have hlen := hx.length_eq
  have htop := hx.secondIdx_top (by omega)
  have hfs : x.idxOf i < secondIdx (i - 1) x := hx.2.2.2.1 i hi
  have hs2 : secondIdx (i - 1) x < secondIdx i x := hx.2.2.2.2 i hi
  have hsk : secondIdx i x ≤ secondIdx k x := hx.secondIdx_mono (by omega) hi'.2 le_rfl
  have hf1 := hx.one_le_idxOf (show i ≠ 1 by omega)
  have hfl : x.idxOf i < x.length := by omega
  have hxz : (x.eraseIdx (x.idxOf i)).insertIdx (x.idxOf i) i = x := by
    have := List.insertIdx_eraseIdx_getElem hfl
    rwa [List.getElem_idxOf hfl] at this
  have hX := idx_insert_append (b := k + 1) (x := i) (g := a) (w := x) (by omega) (by omega)
    (by rw [hx.2.1 i (by simp; omega)])
  have hX' := idx_insert_append (b := k + 1) (x := i - 1) (g := a) (w := x) (by omega) (by omega)
    (by rw [hx.2.1 (i - 1) (by simp; omega)])
  set f := x.idxOf i with hf
  set s := secondIdx (i - 1) x with hs
  set z := x.eraseIdx f with hz
  have hzl : z.length = 2 * k - 1 := by rw [hz, List.length_eraseIdx_of_lt hfl, hlen]
  -- the list with `k + 1` inserted, written around the list without the first `i`
  obtain ⟨a', f', ha'z, hf', ha', hXQ⟩ : ∃ a' f', a' ≤ z.length ∧
      (f' = if f < a then f else f + 1) ∧ (a' = if f < a then a - 1 else a) ∧
      x.insertIdx a (k + 1) = (z.insertIdx a' (k + 1)).insertIdx f' i := by
    by_cases haf : f < a
    · refine ⟨a - 1, f, by omega, by simp [haf], by simp [haf], ?_⟩
      have := List.insertIdx_comm i (k + 1) (i := f) (j := a - 1) (l := z) (by omega) (by omega)
      rw [Nat.sub_add_cancel ha1, hxz] at this
      exact this
    · refine ⟨a, f + 1, by omega, by simp [haf], by simp [haf], ?_⟩
      have := List.insertIdx_comm (k + 1) i (i := a) (j := f) (l := z) (by omega) (by omega)
      rw [hxz] at this
      exact this.symm
  have hQl : (z.insertIdx a' (k + 1)).length = 2 * k := by
    rw [List.length_insertIdx_of_le_length ha'z, hzl]; omega
  have hXi : (x.insertIdx a (k + 1) ++ [k + 1]).idxOf i = f' := by rw [hX.1, hf']
  have hhop : ∀ g', g' ≤ 2 * k → hop (x.insertIdx a (k + 1) ++ [k + 1]) i g' =
      (z.insertIdx a' (k + 1)).insertIdx g' i ++ [k + 1] := by
    intro g' hg'
    have hf'l : f' < ((z.insertIdx a' (k + 1)).insertIdx f' i).length := by
      rw [List.length_insertIdx_of_le_length (by split_ifs at hf' <;> omega)]
      split_ifs at hf' <;> omega
    rw [hop, hXi, hXQ, List.eraseIdx_append_of_lt_length hf'l, List.eraseIdx_insertIdx_self,
      insertIdx_append_left _ (by omega)]
  have hy : hop x i g = z.insertIdx g i := rfl
  by_cases hga : g ≤ a'
  · refine ⟨a' + 1, by omega, by split_ifs at ha' hf' <;> omega, i, by simp; omega, g, hg1, ?_,
      ?_, ?_⟩
    · rw [hX'.2]; split_ifs <;> omega
    · rw [hXi]; split_ifs at hf' ha' <;> omega
    · rw [hhop g (by omega), hy, List.insertIdx_comm i (k + 1) hga ha'z]
  · refine ⟨a', by split_ifs at ha' hf' <;> omega, by split_ifs at ha' <;> omega, i,
      by simp; omega, g + 1, by omega, ?_, ?_, ?_⟩
    · rw [hX'.2]; split_ifs at ha' ⊢ <;> omega
    · rw [hXi]; split_ifs at hf' ha' <;> omega
    · rw [hhop (g + 1) (by omega), hy,
        List.insertIdx_comm (k + 1) i (by omega : a' ≤ g) (by omega : g ≤ z.length)]

/-- Moving the first copy of `k + 1` to another slot is a HOP. -/
private theorem IsTreeRep.isHop_reslot {k : ℕ} (hk : 1 ≤ k) {w : List ℕ} (hw : IsTreeRep k w)
    {a b : ℕ} (ha2 : a ≤ 2 * k - 1) (hb1 : 1 ≤ b) (hb2 : b ≤ 2 * k - 1)
    (hab : a ≠ b) :
    IsHop (k + 1) (w.insertIdx a (k + 1) ++ [k + 1]) (w.insertIdx b (k + 1) ++ [k + 1]) := by
  have hwlen := hw.length_eq
  have hnotin : k + 1 ∉ w := fun h => by have := hw.1 _ h; simp at this
  have hfirst : (w.insertIdx a (k + 1) ++ [k + 1]).idxOf (k + 1) = a := by
    rw [List.idxOf_append_of_mem ((List.mem_insertIdx (by omega)).mpr (.inl rfl)),
      idxOf_insertIdx_self (by rw [List.idxOf_eq_length hnotin]; omega)]
  have hk2 : secondIdx k (w.insertIdx a (k + 1) ++ [k + 1]) = 2 * k := by
    rw [(idx_insert_append (by omega) (by omega) (by rw [hw.2.1 k (by simp; omega)])).2,
      hw.secondIdx_top hk]
    split_ifs <;> omega
  refine ⟨k + 1, by simp; omega, b, hb1, by rw [Nat.add_sub_cancel, hk2]; omega,
    by rw [hfirst]; exact Ne.symm hab, ?_⟩
  rw [hop, hfirst, List.eraseIdx_append_of_lt_length
    (by rw [List.length_insertIdx_of_le_length (by omega)]; omega), List.eraseIdx_insertIdx_self,
    insertIdx_append_left _ (by omega)]

/-- The tree representation on `1, …, k + 1` obtained by inserting `k + 1` at a slot. -/
private def extendRep {k : ℕ} (hk : 1 ≤ k) (w : {v : List ℕ // IsTreeRep k v}) (a : ℕ)
    (ha : 1 ≤ a ∧ a ≤ 2 * k - 1) : {v : List ℕ // IsTreeRep (k + 1) v} :=
  ⟨w.1.insertIdx a (k + 1) ++ [k + 1], (isTreeRep_succ_iff hk).mpr ⟨w.1, a, w.2, ha.1, ha.2, rfl⟩⟩

private theorem adj_extendRep {k : ℕ} (hk : 1 ≤ k) {x y : {v : List ℕ // IsTreeRep k v}}
    (h : (hopGraph k).Adj x y) {a : ℕ} (ha : 1 ≤ a ∧ a ≤ 2 * k - 1) :
    ∃ b, ∃ hb : 1 ≤ b ∧ b ≤ 2 * k - 1,
      (hopGraph (k + 1)).Adj (extendRep hk x a ha) (extendRep hk y b hb) := by
  rw [hopGraph, SimpleGraph.fromRel_adj] at h
  obtain ⟨hne, h⟩ := h
  obtain ⟨b, hb1, hb2, hhop⟩ := x.2.isHop_extend (h.elim id y.2.isHop_symm) ha.1 ha.2
  refine ⟨b, ⟨hb1, hb2⟩, ?_⟩
  rw [hopGraph, SimpleGraph.fromRel_adj]
  refine ⟨fun he => hne (Subtype.ext ?_), .inl hhop⟩
  have hx := x.2.length_eq
  have hy := y.2.length_eq
  exact (insert_append_inj (fun h => by have := x.2.1 _ h; simp at this)
    (fun h => by have := y.2.1 _ h; simp at this) (by omega) (by omega)
    (congrArg Subtype.val he)).1

private theorem exists_extendRep_edist_le {k : ℕ} (hk : 1 ≤ k)
    {x y : {v : List ℕ // IsTreeRep k v}} (p : (hopGraph k).Walk x y) :
    ∀ {a : ℕ} (ha : 1 ≤ a ∧ a ≤ 2 * k - 1), ∃ b, ∃ hb : 1 ≤ b ∧ b ≤ 2 * k - 1,
      (hopGraph (k + 1)).edist (extendRep hk x a ha) (extendRep hk y b hb) ≤ p.length := by
  induction p with
  | nil => exact fun ha => ⟨_, ha, by simp⟩
  | @cons u z w h p ih =>
    intro a ha
    obtain ⟨c, hc, hadj⟩ := adj_extendRep hk h ha
    obtain ⟨b, hb, hd⟩ := ih hc
    refine ⟨b, hb, (SimpleGraph.edist_triangle (v := extendRep hk z c hc)).trans ?_⟩
    rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj, SimpleGraph.Walk.length_cons, Nat.cast_succ,
      add_comm]
    exact add_le_add hd le_rfl

private theorem isTreeRep_two_iff {v : List ℕ} : IsTreeRep 2 v ↔ v = [1, 2, 1, 2] := by
  rw [isTreeRep_succ_iff le_rfl]
  constructor
  · rintro ⟨w, g, hw, hg1, hg2, rfl⟩
    obtain rfl : g = 1 := by omega
    rw [isTreeRep_one_iff.mp hw]; rfl
  · rintro rfl; exact ⟨[1, 1], 1, isTreeRep_one_iff.mpr rfl, le_rfl, le_rfl, rfl⟩

private theorem edist_hopGraph_le : ∀ (n : ℕ) (v w : {v : List ℕ // IsTreeRep n v}),
    (hopGraph n).edist v w ≤ (n - 2 : ℕ)
  | 0, v, _ => (not_isTreeRep_zero v.2).elim
  | 1, v, w => by
    rw [show v = w from Subtype.ext ((isTreeRep_one_iff.mp v.2).trans
      (isTreeRep_one_iff.mp w.2).symm), SimpleGraph.edist_self]; exact zero_le
  | 2, v, w => by
    rw [show v = w from Subtype.ext ((isTreeRep_two_iff.mp v.2).trans
      (isTreeRep_two_iff.mp w.2).symm), SimpleGraph.edist_self]; exact zero_le
  | k + 3, v, w => by
    obtain ⟨v', a, hv', ha1, ha2, hv⟩ := (isTreeRep_succ_iff (k := k + 2) (by omega)).mp v.2
    obtain ⟨w', b, hw', hb1, hb2, hw⟩ := (isTreeRep_succ_iff (k := k + 2) (by omega)).mp w.2
    have IH := edist_hopGraph_le (k + 2) ⟨v', hv'⟩ ⟨w', hw'⟩
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (by simp) IH)
    obtain ⟨c, hc, hd⟩ := exists_extendRep_edist_le (k := k + 2) (by omega) p ⟨ha1, ha2⟩
    have hre : (hopGraph (k + 3)).edist (extendRep (k := k + 2) (by omega) ⟨w', hw'⟩ c hc)
        (extendRep (k := k + 2) (by omega) ⟨w', hw'⟩ b ⟨hb1, hb2⟩) ≤ 1 := by
      rw [SimpleGraph.edist_le_one_iff_adj_or_eq]
      by_cases hcb : c = b
      · subst hcb; exact .inr rfl
      · refine .inl ?_
        rw [hopGraph, SimpleGraph.fromRel_adj]
        refine ⟨fun he => hcb ?_, .inl (hw'.isHop_reslot (by omega) hc.2 hb1 hb2 hcb)⟩
        have := hw'.length_eq
        exact (insert_append_inj (fun h => by have := hw'.1 _ h; simp at this)
          (fun h => by have := hw'.1 _ h; simp at this) (show c ≤ w'.length by omega)
          (show b ≤ w'.length by omega) (congrArg Subtype.val he)).2
    rw [show v = extendRep (k := k + 2) (by omega) ⟨v', hv'⟩ a ⟨ha1, ha2⟩ from Subtype.ext hv,
      show w = extendRep (k := k + 2) (by omega) ⟨w', hw'⟩ b ⟨hb1, hb2⟩ from Subtype.ext hw]
    refine (SimpleGraph.edist_triangle
      (v := extendRep (k := k + 2) (by omega) ⟨w', hw'⟩ c hc)).trans ((add_le_add hd hre).trans ?_)
    rw [hp]
    have : ((k + 3 - 2 : ℕ) : ℕ∞) = ((k + 2 - 2 : ℕ) : ℕ∞) + 1 := by
      rw [show k + 3 - 2 = (k + 2 - 2) + 1 by omega, Nat.cast_succ]
    rw [this]
    exact add_le_add IH le_rfl

/-- **The HOP graph is connected, with diameter at most $n - 2$.** For $n \ge 1$, the graph on
the tree representations on $\{1, \dots, n\}$ in which two representations are adjacent when a
single HOP turns one into the other is connected, and any two representations are joined by a
path of at most $n - 2$ edges (with natural-number subtraction, no edges for $n \le 2$).

Source: [C. Chauve, C. Colijn and L. Zhang, *A Vector Representation for Phylogenetic Trees*
(Proposition 1(2), p. 8)][chauve2024vector] for connectivity. The bound $n - 2$ is derived here;
the source's Proposition 3(2) (p. 9) states the diameter as $n$. -/
theorem hopGraph_connected_and_ediam_le (n : ℕ) (hn : 1 ≤ n) :
    (hopGraph n).Connected ∧ (hopGraph n).ediam ≤ (n - 2 : ℕ) := by
  have hle : (hopGraph n).ediam ≤ (n - 2 : ℕ) :=
    SimpleGraph.ediam_le_of_edist_le (edist_hopGraph_le n)
  have : Nonempty {v : List ℕ // IsTreeRep n v} :=
    (Nat.card_pos_iff.mp (by rw [nat_card_treeRep n hn]; exact Nat.doubleFactorial_pos _)).1
  exact ⟨SimpleGraph.connected_of_ediam_ne_top (ne_top_of_le_ne_top (by simp) hle), hle⟩

end HopGraph

end Domains.Biology.Phylogenetics.TreeVectorRepresentation
