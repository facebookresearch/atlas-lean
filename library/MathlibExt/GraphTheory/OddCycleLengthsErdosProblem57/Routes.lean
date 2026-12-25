/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.OddCycleLengthsErdosProblem57.PathTriangle
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Route systems with lengths that differ by two

Whether a vertex is *live* when a set of vertices is deleted is given by an arbitrary predicate. A
set of vertices has an accessible triple (`AccessibleTriple`) if it contains three disjoint sets
from which live vertices of a fourth disjoint set can be reached and which can be reached from all
of them (`Accessible`), and if every live vertex is near a set in which every vertex has at least
two neighbours and stays live after the deletion of two sets of vertices on which a distance
function is injective (`HasStableCores`). Here live vertices must be reached after the deletion of
up to `40 * D ^ 3` vertices of the fourth set, and the other conditions must hold after the deletion
of up to `80 * D ^ 3` of them. A finite set with an accessible triple contains a path triangle, if
the graph has a parity colouring and the parameters satisfy `4 ≤ D` and `k < D ^ 2`
(`AccessibleTriple.pathTriangle`).

Here `|s|` stands for `s.ncard`, which is 0 for an infinite set.
-/

@[expose] public section

open Finset SimpleGraph SimpleGraph.Walk

namespace MathlibExt.GraphTheory.OddCycleLengths

variable {V : Type*} {G : SimpleGraph V} {k m n D : ℕ} {s t : Set V} {x y z : V}
  {f : V → ℕ} {A B Z W : Set V} {live : Set V → V → Prop}

/-! ### Paths of a given length -/

/-- A path of length $n$ inside $s$ is one inside every larger set. -/
private lemma PathOfLength.mono (h : PathOfLength G s x y n) (hst : s ⊆ t) :
    PathOfLength G t x y n := by
  obtain ⟨p, hp, hl, hs⟩ := h
  exact ⟨p, hp, hl, fun z hz ↦ hst (hs z hz)⟩

/-- If $y$ is the only vertex that $s$ and $t$ can have in common, a path of length $n$ from $x$ to
$y$ inside $s$ and a path of length $m$ from $y$ to $z$ inside $t$ give a path of length $n + m$
from $x$ to $z$ inside $s \cup t$. -/
private lemma PathOfLength.trans (h : PathOfLength G s x y n) (h' : PathOfLength G t y z m)
    (hd : ∀ w ∈ s, w ∈ t → w = y) : PathOfLength G (s ∪ t) x z (n + m) := by
  obtain ⟨p, hp, rfl, hs⟩ := h
  obtain ⟨q, hq, rfl, ht⟩ := h'
  refine ⟨p.append q, (isPath_append ..).mpr ⟨hp, hq.tail, ?_⟩, length_append ..,
    fun w hw ↦ ((mem_support_append_iff ..).mp hw).imp (hs w) (ht w)⟩
  intro w hw hw'
  have e := hd w (hs w hw) (ht w (List.mem_of_mem_tail hw'))
  have hn := hq.support_nodup
  rw [← cons_tail_support, List.nodup_cons] at hn
  exact hn.1 (e ▸ hw')

/-- If $s$ and $t$ are disjoint, a path of length $n$ from $x$ to $y$ inside $s \cup \{y\}$ and a
path of length $m$ from $y$ to $z$ inside $t$ give a path of length $n + m$ from $x$ to $z$ inside
$s \cup t$. -/
private lemma PathOfLength.trans_of_disjoint (h : PathOfLength G (insert y s) x y n)
    (h' : PathOfLength G t y z m) (hd : Disjoint s t) : PathOfLength G (s ∪ t) x z (n + m) := by
  have hy : y ∈ t := by obtain ⟨p, _, _, hs⟩ := h'; exact hs y p.start_mem_support
  exact (h.trans h' (fun w hw hw' ↦ hw.resolve_right (Set.disjoint_right.mp hd hw'))).mono
    (Set.union_subset (Set.insert_subset (.inr hy) Set.subset_union_left) Set.subset_union_right)

/-! ### Route systems -/

/-- A *route system* in the finite set $T$, with parameter $D \ge 4$, from the set `start` to the
set `finish`. The predicate `live W x` is read: the vertex $x$ is live when the set $W$ is deleted.
For all sets $W \subseteq T$ of bounded size, a path from `start` reaches a live vertex, a live
vertex reaches a live vertex by two paths whose lengths differ by two, and a live vertex reaches all
of `finish`, each time through few vertices of $T$ outside $W$. -/
private structure RouteSystem (G : SimpleGraph V) (T : Set V) (D : ℕ) (start finish : Set V)
    (live : Set V → V → Prop) : Prop where
  /-- The ambient set is finite. -/
  finite : T.Finite
  /-- The parameter is at least 4. -/
  four_le : 4 ≤ D
  /-- If $|W| \le 40D^3$, some vertex of `start` has a neighbour $b$ that is joined to a vertex $y$
  by a path of length at most $D$ inside $U \cup \{y\}$, where $U \subseteq T \setminus W$ has at
  most $D$ vertices and $y \in T \setminus (W \cup U)$ is live when $W \cup U$ is deleted. -/
  launch : ∀ W ⊆ T, W.ncard ≤ 40 * D ^ 3 → ∃ a ∈ start, ∃ b y U n,
    G.Adj a b ∧ U ⊆ T \ W ∧ U.ncard ≤ D ∧ y ∈ T \ (W ∪ U) ∧ live (W ∪ U) y ∧ n ≤ D ∧
    PathOfLength G (insert y U) b y n
  /-- If $|W| \le 80D^3$ and $x \in T \setminus W$ is live when $W$ is deleted, then $x$ is joined
  to a vertex $y$ by paths of lengths $n$ and $n + 2$ inside $U \cup \{y\}$, where $0 < n \le D$,
  the set $U \subseteq T \setminus W$ has at most $2D$ and at most $4n$ vertices, and $y \in T
  \setminus (W \cup U)$ is live when $W \cup U$ is deleted. -/
  step : ∀ W ⊆ T, W.ncard ≤ 80 * D ^ 3 → ∀ x ∈ T \ W, live W x →
    ∃ y U n, U ⊆ T \ W ∧ U.ncard ≤ 2 * D ∧ U.ncard ≤ 4 * n ∧ y ∈ T \ (W ∪ U) ∧ live (W ∪ U) y ∧
      0 < n ∧ n ≤ D ∧ PathOfLength G (insert y U) x y n ∧ PathOfLength G (insert y U) x y (n + 2)
  /-- If $|W| \le 80D^3$ and $x \in T \setminus W$ is live when $W$ is deleted, then for some $U
  \subseteq T \setminus W$ with at most $D$ vertices $x$ is joined to every vertex of `finish` by a
  path of length at most $D$ inside $U$ and `finish`. -/
  exit : ∀ W ⊆ T, W.ncard ≤ 80 * D ^ 3 → ∀ x ∈ T \ W, live W x →
    ∃ U ⊆ T \ W, U.ncard ≤ D ∧ ∀ a ∈ finish, ∃ n ≤ D, PathOfLength G (U ∪ finish) x a n

/-- In a route system in $Z$ with parameter $D$ let $W \subseteq Z$ satisfy $|W| + 2mD \le 80D^3$
and let $x \in Z \setminus W$ be live when $W$ is deleted. Then there are a set $U \subseteq Z
\setminus W$ of at most $2mD$ vertices, a vertex $y \in Z \setminus (W \cup U)$ that is live when $W
\cup U$ is deleted, and $n \le mD$ such that $x$ and $y$ are joined inside $U \cup \{y\}$ by paths
of all the lengths $n, n + 2, \dots, n + 2m$. -/
private lemma RouteSystem.exists_many_lengths (H : RouteSystem G Z D A B live) (hW : W ⊆ Z)
    (hw : W.ncard + m * (2 * D) ≤ 80 * D ^ 3) (hx : x ∈ Z \ W) (hl : live W x) :
    ∃ y U n, U ⊆ Z \ W ∧ U.ncard ≤ m * (2 * D) ∧ y ∈ Z \ (W ∪ U) ∧ live (W ∪ U) y ∧
      n ≤ m * D ∧ ∀ i ≤ m, PathOfLength G (insert y U) x y (n + 2 * i) := by
  induction m generalizing W x with
  | zero =>
    refine ⟨x, ∅, 0, by simp, by simp, by simpa, by simpa, by simp, ?_⟩
    intro i hi; have : i = 0 := by omega
    exact ⟨.nil, by simp, by simp [this], by simp⟩
  | succ m ih =>
    rw [Nat.succ_mul] at hw
    obtain ⟨y, U, n, hU, hu, _, hy, hy', hn, hn', p, p'⟩ := H.step W hW (by omega) x hx hl
    have hWU : W ∪ U ⊆ Z := Set.union_subset hW (hU.trans Set.sdiff_subset)
    obtain ⟨z, V', l, hV, hv, hz, hz', hlen, q⟩ := ih hWU
      (by have := Set.ncard_union_le W U; omega) hy hy'
    refine ⟨z, U ∪ V', n + l, Set.union_subset hU (fun w hw ↦
      ⟨(hV hw).1, fun h ↦ (hV hw).2 (.inl h)⟩), ?_, by rwa [← Set.union_assoc],
      by rwa [← Set.union_assoc], ?_, ?_⟩
    · rw [Nat.succ_mul]; have := Set.ncard_union_le U V'; omega
    · rw [Nat.succ_mul]; omega
    intro i hi
    have hd : ∀ w ∈ insert y U, w ∈ insert z V' → w = y := by
      rintro w (e | hw) hw'
      · exact e
      rcases hw' with rfl | h
      · exact (hz.2 (.inl (.inr hw))).elim
      · exact ((hV h).2 (.inr hw)).elim
    have hsub : insert y U ∪ insert z V' ⊆ insert z (U ∪ V') := by
      have hmem : y ∈ insert z V' := by
        obtain ⟨r, _, _, hr⟩ := q 0 (by omega); exact hr y r.start_mem_support
      simp only [Set.subset_def, Set.mem_union, Set.mem_insert_iff] at *; grind
    by_cases he : i ≤ m
    · rw [show n + l + 2 * i = n + (l + 2 * i) by omega]
      exact (p.trans (q i he) hd).mono hsub
    · rw [show n + l + 2 * i = n + 2 + (l + 2 * m) by omega]
      exact (p'.trans (q m le_rfl) hd).mono hsub

/-- In a route system in $Z$ with parameter $D$ and with a finish $B$ disjoint from $Z$ let $W
\subseteq Z$ satisfy $|W| + 4(m + D) \le 80D^3$ and let $x \in Z \setminus W$ be live when $W$ is
deleted. Then for some set $U \subseteq Z \setminus W$ of at most $4m + 5D$ vertices $x$ is joined
to every vertex of $B$ by a path of length at least $m$ and at most $m + 2D$ inside $U \cup B$. -/
private lemma RouteSystem.exists_long_path (H : RouteSystem G Z D A B live) (hW : W ⊆ Z)
    (hb : Disjoint Z B) (hw : W.ncard + 4 * (m + D) ≤ 80 * D ^ 3) (hx : x ∈ Z \ W) (hl : live W x) :
    ∃ U ⊆ Z \ W, U.ncard ≤ 4 * m + 5 * D ∧ ∀ b ∈ B,
      ∃ n, m ≤ n ∧ n ≤ m + 2 * D ∧ PathOfLength G (U ∪ B) x b n := by
  induction m using Nat.strong_induction_on generalizing W x with
  | ind m ih =>
    by_cases h0 : m = 0
    · subst m
      obtain ⟨U, hU, hcard, H'⟩ := H.exit W hW (by omega) x hx hl
      refine ⟨U, hU, by omega, fun b hb ↦ ?_⟩
      obtain ⟨n, hn, p⟩ := H' b hb
      exact ⟨n, by omega, by omega, p⟩
    obtain ⟨y, U, n, hU, hcard, hu, hy, hy', hn, hn', p, _⟩ := H.step W hW (by omega) x hx hl
    have hWU : W ∪ U ⊆ Z := Set.union_subset hW (hU.trans Set.sdiff_subset)
    have hcard' := Set.ncard_union_le W U
    have cont : ∃ V' ⊆ Z \ (W ∪ U), V'.ncard ≤ 4 * m + 5 * D - U.ncard ∧ ∀ b ∈ B,
        ∃ l, m ≤ n + l ∧ n + l ≤ m + 2 * D ∧ PathOfLength G (V' ∪ B) y b l := by
      by_cases hm : m ≤ n
      · obtain ⟨V', hV, hv, Q⟩ := H.exit _ hWU (by omega) y hy hy'
        refine ⟨V', hV, by omega, fun b h ↦ ?_⟩
        obtain ⟨l, hl, q⟩ := Q b h
        exact ⟨l, by omega, by omega, q⟩
      obtain ⟨V', hV, hv, Q⟩ := ih (m - n) (by omega) hWU (by omega) hy hy'
      refine ⟨V', hV, by omega, fun b h ↦ ?_⟩
      obtain ⟨l, hl, hl', q⟩ := Q b h
      exact ⟨l, by omega, by omega, q⟩
    obtain ⟨V', hV, hv, Q⟩ := cont
    refine ⟨U ∪ V', Set.union_subset hU (fun w hw ↦
      ⟨(hV hw).1, fun h ↦ (hV hw).2 (.inl h)⟩), ?_, fun b h ↦ ?_⟩
    · have := Set.ncard_union_le U V'; omega
    obtain ⟨l, hl, hl', q⟩ := Q b h
    rw [Set.union_assoc]
    exact ⟨n + l, hl, hl', p.trans_of_disjoint q (Disjoint.union_right (Set.disjoint_left.mpr
      (fun w hw hw' ↦ (hV hw').2 (.inr hw))) (hb.mono_left (hU.trans Set.sdiff_subset)))⟩

/-- In a route system in $Z$ with parameter $D$, start $A$ and a finish $B$ disjoint from $Z$ let $W
\subseteq Z$ satisfy $|W| \le 40D^3$, and let $k < D^2$. Then there are an edge from a vertex of $A$
to a vertex $b$ and a set $U \subseteq Z \setminus W$ of at most $20D^3$ vertices such that $b$ is
joined to every vertex of $B$ by many short paths, with parameters $k$ and $16D^2$, inside $U \cup
B$. -/
private lemma RouteSystem.exists_manyShortPaths (H : RouteSystem G Z D A B live) (hW : W ⊆ Z)
    (hb : Disjoint Z B) (hw : W.ncard ≤ 40 * D ^ 3) (hk : k < D ^ 2) :
    ∃ a ∈ A, ∃ b U, U ⊆ Z \ W ∧ U.ncard ≤ 20 * D ^ 3 ∧ G.Adj a b ∧
      ∀ c ∈ B, ManyShortPaths G k (16 * D ^ 2) (U ∪ B) b c := by
  classical
  have hd := H.four_le
  have h1 : 4 * D ≤ D ^ 2 := by nlinarith
  have h2 : 4 * D ^ 2 ≤ D ^ 3 := by nlinarith [Nat.mul_le_mul_right D h1]
  obtain ⟨a, ha, b, x, U, n, hbx, hU, hu, hx, hl, hn, p⟩ := H.launch W hW hw
  have hWU := Set.union_subset hW (hU.trans Set.sdiff_subset)
  have hwU := Set.ncard_union_le W U
  obtain ⟨y, V', m, hV, hv, hy, hl', hm, Q⟩ := H.exists_many_lengths (m := D) hWU
    (by nlinarith) hx hl
  let F := W ∪ U ∪ V'
  have hF : F ⊆ Z := Set.union_subset hWU (hV.trans Set.sdiff_subset)
  have hwF : F.ncard ≤ 42 * D ^ 3 := by
    have : F.ncard ≤ (W ∪ U).ncard + V'.ncard := Set.ncard_union_le _ _
    nlinarith
  have fills (j : Fin D) : ∃ E ⊆ Z \ F, E.ncard ≤ 18 * D ^ 2 ∧ ∀ c ∈ B,
      ∃ l, 4 * D * j.val ≤ l ∧ l ≤ 4 * D * j.val + 2 * D ∧ PathOfLength G (E ∪ B) y c l := by
    have hj := Nat.mul_le_mul_left (4 * D) j.isLt.le
    obtain ⟨E, he, hE, HH⟩ := H.exists_long_path (m := 4 * D * j.val) hF hb (by nlinarith) hy hl'
    exact ⟨E, he, by nlinarith, HH⟩
  choose E he hE HE using fills
  let R := ⋃ j, E j
  have hR : R ⊆ Z \ F := Set.iUnion_subset he
  have hr : R.ncard ≤ 18 * D ^ 3 := calc
    _ ≤ ∑ j, (E j).ncard := Set.ncard_iUnion_le_of_fintype E
    _ ≤ ∑ _j : Fin D, 18 * D ^ 2 := sum_le_sum fun j _ ↦ hE j
    _ = 18 * D ^ 3 := by simp; ring
  refine ⟨a, ha, b, U ∪ V' ∪ R, ?_, ?_, hbx, fun c hc ↦ ?_⟩
  · intro w hw'
    rcases hw' with (h | h) | h
    · exact hU h
    · exact ⟨(hV h).1, fun e ↦ (hV h).2 (.inl e)⟩
    · exact ⟨(hR h).1, fun e ↦ (hR h).2 (.inl (.inl e))⟩
  · have := Set.ncard_union_le U V'; have := Set.ncard_union_le (U ∪ V') R; nlinarith
  choose l lo hi P using fun j ↦ HE j c hc
  let len := fun ij : Fin D × Fin D ↦ n + (m + 2 * ij.1.val + l ij.2)
  have gap : ∀ i j : Fin D × Fin D, i.2 < j.2 → len i < len j := by
    intro i j hij
    have hmul := Nat.mul_le_mul_left (4 * D) (show i.2.val + 1 ≤ j.2.val from hij)
    rw [Nat.mul_add, mul_one] at hmul
    have := hi i.2; have := lo j.2
    unfold len; omega
  have inj : Function.Injective len := by
    intro i j hij
    have he : i.2 = j.2 := le_antisymm (le_of_not_gt (fun h ↦ (gap j i h).ne hij.symm))
      (le_of_not_gt (fun h ↦ (gap i j h).ne hij))
    apply Prod.ext _ he
    unfold len at hij; rw [he] at hij; exact Fin.ext (by omega)
  let I := univ.image len
  have hI : I.card = D ^ 2 := by simp [I, card_image_of_injective _ inj, sq]
  refine ⟨I, by omega, by omega, ?_⟩
  intro i hi'
  obtain ⟨⟨i, j⟩, _, rfl⟩ := mem_image.mp hi'
  refine ⟨?_, ?_⟩
  · have hj := Nat.mul_le_mul_left (4 * D) j.isLt.le
    have := hi j; dsimp [len]; nlinarith [i.isLt]
  have hvR : Disjoint V' (R ∪ B) := Disjoint.union_right
    (Set.disjoint_left.mpr fun _ hw hw' ↦ (hR hw').2 (.inr hw))
      (hb.mono_left (hV.trans Set.sdiff_subset))
  have hUR : Disjoint U (V' ∪ (R ∪ B)) := Disjoint.union_right
    (Set.disjoint_left.mpr fun _ hw hw' ↦ (hV hw').2 (.inr hw)) (Disjoint.union_right
      (Set.disjoint_left.mpr fun _ hw hw' ↦ (hR hw').2 (.inl (.inr hw)))
        (hb.mono_left (hU.trans Set.sdiff_subset)))
  rw [Set.union_assoc, Set.union_assoc]
  exact p.trans_of_disjoint ((Q i i.isLt.le).trans_of_disjoint ((P j).mono
    (Set.union_subset_union (Set.subset_iUnion E j) (Set.Subset.refl _))) hvR) hUR

/-- Let $X$, $Y$, $Z$, $R$ be pairwise disjoint subsets of $s$ with route systems in $R$ from $X$ to
$Y$, from $Y$ to $Z$ and from $Z$ to $X$, with parameter $D$. If $k < D^2$, then $s$ contains a path
triangle with parameters $k$ and $16D^2$. -/
private lemma pathTriangle_of_routeSystems (X Y Z R : Set V) (hd : Disjoint X Y) (he : Disjoint X Z)
    (hf : Disjoint Y Z) (hr : Disjoint R (X ∪ Y ∪ Z)) (sub : R ∪ (X ∪ Y ∪ Z) ⊆ s)
    (P : RouteSystem G R D X Y live) (Q : RouteSystem G R D Y Z live)
    (S : RouteSystem G R D Z X live) (hk : k < D ^ 2) : PathTriangle G k (16 * D ^ 2) s := by
  have rx : Disjoint R X := hr.mono_right (Set.subset_union_left.trans Set.subset_union_left)
  have ry : Disjoint R Y := hr.mono_right (Set.subset_union_right.trans Set.subset_union_left)
  have rz : Disjoint R Z := hr.mono_right Set.subset_union_right
  obtain ⟨x, hx, a, U, hu, hn, hxa, p⟩ := P.exists_manyShortPaths (Set.empty_subset _) ry
    (by simp) hk
  have hU : U ⊆ R := hu.trans Set.sdiff_subset
  obtain ⟨y, hy, b, T, ht, hm, hyb, q⟩ := Q.exists_manyShortPaths hU rz (by omega) hk
  have hT : T ⊆ R := ht.trans Set.sdiff_subset
  obtain ⟨z, hz, c, W, hw, _, hzc, r⟩ := S.exists_manyShortPaths (Set.union_subset hU hT) rx
    (by have := Set.ncard_union_le U T; omega) hk
  have hW : W ⊆ R := hw.trans Set.sdiff_subset
  refine ⟨U ∪ Y, T ∪ Z, W ∪ X, a, y, b, z, c, x, ?_, ?_, ?_, ?_, hyb, hzc, hxa,
    p y hy, q z hz, r x hx⟩
  · exact (Set.union_subset (Set.union_subset
      (Set.union_subset_union hU (Set.subset_union_right.trans Set.subset_union_left))
      (Set.union_subset_union hT Set.subset_union_right))
      (Set.union_subset_union hW (Set.subset_union_left.trans Set.subset_union_left))).trans sub
  · exact Disjoint.union_left (Disjoint.union_right
      (Set.disjoint_left.mpr fun _ h h' ↦ (ht h').2 h) (rz.mono_left hU))
        (Disjoint.union_right (ry.mono_left hT).symm hf)
  · exact Disjoint.union_left (Disjoint.union_right
      (Set.disjoint_left.mpr fun _ h h' ↦ (hw h').2 (.inl h)) (rx.mono_left hU))
        (Disjoint.union_right (ry.mono_left hW).symm hd.symm)
  · exact Disjoint.union_left (Disjoint.union_right
      (Set.disjoint_left.mpr fun _ h h' ↦ (hw h').2 (.inr h)) (rx.mono_left hT))
        (Disjoint.union_right (rz.mono_left hW).symm he.symm)

/-! ### Distance functions and stable cores -/

/-- The function $l$ satisfies $l(u) \le l(v) + 1$ for any two adjacent vertices $u$ and $v$ in $s$.
-/
def EdgeLipschitz (G : SimpleGraph V) (s : Set V) (l : V → ℕ) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, G.Adj u v → l u ≤ l v + 1

/-- For every function $l$ that is edge-Lipschitz on $Z \setminus W$ and all sets $P$ and $Q$ on
which $l$ is injective, the vertex $x$ is live when $W$ and all vertices of $P \cup Q$ other than
$x$ are deleted. -/
def StaysLive (G : SimpleGraph V) (Z W : Set V) (live : Set V → V → Prop) (x : V) : Prop :=
  ∀ (l : V → ℕ), EdgeLipschitz G (Z \ W) l → ∀ P Q : Set V, Set.InjOn l P → Set.InjOn l Q →
    live (W ∪ ((P ∪ Q) \ {x})) x

/-- For every $W \subseteq Z$ with $|W| \le 80D^3$ and every $x \in Z \setminus W$ that is live when
$W$ is deleted there is a nonempty finite set $Y \subseteq Z \setminus W$ such that every vertex of
$Y$ has at least two neighbours in $Y$, stays live in the sense of `StaysLive`, and is joined to $x$
by a path of length at most $D - 1$ inside $Z \setminus W$. -/
def HasStableCores (G : SimpleGraph V) (Z : Set V) (D : ℕ) (live : Set V → V → Prop) : Prop :=
  ∀ W ⊆ Z, W.ncard ≤ 80 * D ^ 3 → ∀ x ∈ Z \ W, live W x →
    ∃ Y ⊆ Z \ W, Y.Finite ∧ Y.Nonempty ∧
    (∀ y ∈ Y, ∃ a ∈ Y, ∃ b ∈ Y, a ≠ b ∧ G.Adj y a ∧ G.Adj y b) ∧
    ∀ y ∈ Y, StaysLive G Z W live y ∧ ShortPath G (Z \ W) (D - 1) x y

/-- There is a function $l$, edge-Lipschitz on $s$, such that every $y$ that is joined to $x$ by a
path of length at most $D$ inside $s$ is joined to $x$ inside $s$ by a path of length exactly $l(y)
\le D$ on whose vertices $l$ is injective. -/
private lemma exists_distance_function (G : SimpleGraph V) (s : Set V) (x : V) (D : ℕ) :
    ∃ l : V → ℕ, EdgeLipschitz G s l ∧ ∀ y, ShortPath G s D x y →
      ∃ p : G.Walk x y, p.IsPath ∧ p.length = l y ∧ l y ≤ D ∧ {v | v ∈ p.support} ⊆ s ∧
        Set.InjOn l {v | v ∈ p.support} := by
  classical
  let R := fun y n ↦ ShortPath G s n x y ∨ D ≤ n
  have hex (y : V) : ∃ n : ℕ, R y n := ⟨D, .inr le_rfl⟩
  let l := fun y ↦ Nat.find (hex y)
  have mn (y : V) (n : ℕ) (h : ShortPath G s n x y) : l y ≤ n := Nat.find_min' (hex y) (.inl h)
  have H (y : V) : ShortPath G s (l y) x y ∨ D ≤ l y := Nat.find_spec (hex y)
  have hl (y : V) : l y ≤ D := Nat.find_min' (hex y) (.inr le_rfl)
  have lips : EdgeLipschitz G s l := by
    intro u hu v _ huv
    rcases H v with ⟨p, hp, hm, hs⟩ | h
    · by_cases e : u ∈ p.support
      · exact mn u _ ⟨p.takeUntil u e, hp.takeUntil e,
          (p.length_takeUntil_le_length e).trans (by omega),
          fun z hz ↦ hs z (p.support_takeUntil_subset_support e hz)⟩
      apply mn u
      refine ⟨p.concat huv.symm, hp.concat e _, by simpa, ?_⟩
      intro z hz
      rw [support_concat, List.mem_append, List.mem_singleton] at hz
      exact hz.elim (hs z) fun he ↦ he ▸ hu
    exact (hl u).trans (by omega)
  refine ⟨l, lips, ?_⟩
  intro y hy
  have h : ShortPath G s (l y) x y := (H y).elim id fun h ↦ by rwa [le_antisymm (hl y) h]
  obtain ⟨p, hp, hm, hs⟩ := h
  have eq := le_antisymm hm (mn _ _ ⟨p, hp, le_rfl, hs⟩)
  refine ⟨p, hp, eq, hl y, fun z hz ↦ hs z hz, ?_⟩
  have bound : ∀ {u v : V} (q : G.Walk u v), (∀ z ∈ q.support, z ∈ s) →
      l v ≤ l u + q.length := by
    intro u v q
    induction q with
    | nil => simp
    | @cons u v w e q ih =>
      intro hq
      rw [support_cons, List.forall_mem_cons] at hq
      have := ih hq.2
      have := lips v (hq.2 _ q.start_mem_support) u hq.1 e.symm
      rw [length_cons]; omega
  have val (z : V) (hz : z ∈ p.support) : l z = (p.takeUntil z hz).length := by
    have h₁ := mn z _ ⟨p.takeUntil z hz, hp.takeUntil hz, le_rfl,
      fun w hw ↦ hs w (p.support_takeUntil_subset_support hz hw)⟩
    have h₂ := bound (p.dropUntil z hz) (fun w hw ↦ hs w (p.support_dropUntil_subset_support hz hw))
    have ht := congrArg Walk.length (take_spec p hz)
    rw [length_append] at ht; omega
  intro z hz w hw he
  have hv (r : V) (hr : r ∈ p.support) : p.getVert (l r) = r := by
    rw [val r hr, ← getVert_takeUntil hr le_rfl, getVert_length]
  exact (hv z hz).symm.trans ((congrArg p.getVert he).trans (hv w hw))

/-- Let $G$ have a parity colouring and $Z$ stable cores. If $W \subseteq Z$, $|W| \le 80D^3$ and $x
\in Z \setminus W$ is live when $W$ is deleted, then there are $0 < n \le D$, a set $U \subseteq Z
\setminus W$ of at most $2D$ and at most $4n$ vertices, and a vertex $y \in Z \setminus (W \cup U)$
that is live when $W \cup U$ is deleted, such that $x$ and $y$ are joined inside $U \cup \{y\}$ by a
path of length $n$ and by one of length $n + 2$. -/
private lemma HasStableCores.double_step (H : HasStableCores G Z D live) (hf : IsParityColoring G f)
    (hW : W ⊆ Z) (hw : W.ncard ≤ 80 * D ^ 3) (hx : x ∈ Z \ W) (hl : live W x) :
    ∃ y U n, U ⊆ Z \ W ∧ U.ncard ≤ 2 * D ∧ U.ncard ≤ 4 * n ∧ y ∈ Z \ (W ∪ U) ∧ live (W ∪ U) y ∧
      0 < n ∧ n ≤ D ∧ PathOfLength G (insert y U) x y n ∧
        PathOfLength G (insert y U) x y (n + 2) := by
  classical
  obtain ⟨Y, hY, hfin, hne, deg, good⟩ := H W hW hw x hx hl
  obtain ⟨l, lips, lev⟩ := exists_distance_function G (Z \ W) x (D - 1)
  obtain ⟨v, hv, hmax⟩ := hfin.exists_maximalFor l Y hne
  obtain ⟨p, hp, ep, lp, sp, ip⟩ := lev v (good v hv).2
  have down : ∀ u ∈ Y, G.Adj v u → l v = l u + 1 := by
    intro u hu e
    obtain ⟨q, _, eq, _, _, _⟩ := lev u (good u hu).2
    have hle : l u ≤ l v := le_of_not_gt fun h ↦ h.not_ge (hmax hu h.le)
    have := lips v (hY hv) u (hY hu) e
    have := hf.length_mod_two p; have := hf.length_mod_two q; have := hf e
    omega
  obtain ⟨a, ha, b, hb, hn, ea, eb⟩ := deg v hv
  have choice : ∃ y ∈ Y, G.Adj v y ∧ y ∉ p.support := by
    by_cases h : a ∈ p.support
    · exact ⟨b, hb, eb, fun h' ↦ hn
        (ip h h' (by have := down a ha ea; have := down b hb eb; omega))⟩
    exact ⟨a, ha, ea, h⟩
  obtain ⟨y, hy, e, hny⟩ := choice
  obtain ⟨q, hq, eq, lq, sq, iq⟩ := lev y (good y hy).2
  have hvy := down y hy e
  have hl0 : 0 < l y := by
    by_contra! hz
    have e' : x = y := q.eq_of_length_eq_zero (by omega)
    subst y; exact hny p.start_mem_support
  let U := ({v | v ∈ p.support} ∪ {v | v ∈ q.support}) \ {y}
  have card : U.ncard ≤ 2 * l y + 2 := by
    have h₀ : y ∈ {v | v ∈ p.support} ∪ {v | v ∈ q.support} := .inr q.end_mem_support
    have h₁ := Set.ncard_sdiff_singleton_of_mem h₀
    have h₂ := Set.ncard_union_le {v | v ∈ p.support} {v | v ∈ q.support}
    rw [ncard_support_of_isPath p hp, ncard_support_of_isPath q hq] at h₂
    unfold U; omega
  have hh : insert y U = {v | v ∈ p.support} ∪ {v | v ∈ q.support} := by
    unfold U
    rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem
      (show y ∈ {v | v ∈ p.support} ∪ {v | v ∈ q.support} from .inr q.end_mem_support)]
  refine ⟨y, U, l y, Set.sdiff_subset.trans (Set.union_subset sp sq), by omega, by omega,
    ⟨(hY hy).1, fun h ↦ h.elim (hY hy).2 fun h' ↦ h'.2 rfl⟩,
    (good y hy).1 l lips _ _ ip iq, hl0, by omega, ?_, ?_⟩
  · rw [hh]; exact ⟨q, hq, eq, fun _ h ↦ .inr h⟩
  · rw [hh]
    refine ⟨p.concat e, hp.concat hny e, by rw [length_concat]; omega, ?_⟩
    intro u hu
    rw [support_concat, List.mem_append, List.mem_singleton] at hu
    exact hu.elim Or.inl (fun e ↦ .inr (e ▸ q.end_mem_support))

/-! ### Accessible triples -/

/-- For every $W \subseteq Z$ with $|W| \le 40D^3$ some vertex of $A$ has a neighbour $b$ that is
joined to a vertex $y$ by a path of length at most $D$ inside $U \cup \{y\}$, where $U \subseteq Z
\setminus W$ has at most $D$ vertices and $y \in Z \setminus (W \cup U)$ is live when $W \cup U$ is
deleted. For every $W \subseteq Z$ with $|W| \le 80D^3$ and every $x \in Z \setminus W$ that is live
when $W$ is deleted there is a set $U \subseteq Z \setminus W$ of at most $D$ vertices such that $x$
is joined to every vertex of $A$ by a path of length at most $D$ inside $U \cup A$. -/
def Accessible (G : SimpleGraph V) (Z : Set V) (D : ℕ) (live : Set V → V → Prop)
    (A : Set V) : Prop :=
  (∀ W ⊆ Z, W.ncard ≤ 40 * D ^ 3 → ∃ a ∈ A, ∃ b y U n,
    G.Adj a b ∧ U ⊆ Z \ W ∧ U.ncard ≤ D ∧ y ∈ Z \ (W ∪ U) ∧ live (W ∪ U) y ∧ n ≤ D ∧
    PathOfLength G (insert y U) b y n) ∧
  (∀ W ⊆ Z, W.ncard ≤ 80 * D ^ 3 → ∀ x ∈ Z \ W, live W x →
    ∃ U ⊆ Z \ W, U.ncard ≤ D ∧ ∀ a ∈ A, ∃ n ≤ D, PathOfLength G (U ∪ A) x a n)

/-- The set $s$ contains pairwise disjoint sets $X$, $Y$, $Z$, $R$ such that, for some predicate
`live`, the set $R$ has stable cores and $X$, $Y$ and $Z$ are accessible in $R$, with parameter $D$.
-/
def AccessibleTriple (G : SimpleGraph V) (s : Set V) (D : ℕ) : Prop :=
  ∃ (X Y Z R : Set V) (live : Set V → V → Prop), Disjoint X Y ∧ Disjoint X Z ∧
    Disjoint Y Z ∧ Disjoint R (X ∪ Y ∪ Z) ∧ R ∪ (X ∪ Y ∪ Z) ⊆ s ∧
    HasStableCores G R D live ∧ Accessible G R D live X ∧ Accessible G R D live Y ∧
      Accessible G R D live Z

/-- If $G$ has a parity colouring, $D \ge 4$ and $k < D^2$, then a finite set with an accessible
triple contains a path triangle with parameters $k$ and $16D^2$. -/
lemma AccessibleTriple.pathTriangle (h : AccessibleTriple G s D) (hf : IsParityColoring G f)
    (hs : s.Finite) (hd : 4 ≤ D) (hk : k < D ^ 2) : PathTriangle G k (16 * D ^ 2) s := by
  obtain ⟨X, Y, Z, R, live, xy, xz, yz, hr, sub, wv, dx, dy, dz⟩ := h
  have fin := hs.subset (Set.subset_union_left.trans sub)
  exact pathTriangle_of_routeSystems X Y Z R xy xz yz hr sub
    ⟨fin, hd, dx.1, fun _ hW hw _ hx ↦ wv.double_step hf hW hw hx, dy.2⟩
    ⟨fin, hd, dy.1, fun _ hW hw _ hx ↦ wv.double_step hf hW hw hx, dz.2⟩
      ⟨fin, hd, dz.1, fun _ hW hw _ hx ↦ wv.double_step hf hW hw hx, dx.2⟩ hk

end MathlibExt.GraphTheory.OddCycleLengths
