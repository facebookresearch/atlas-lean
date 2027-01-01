/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Circumference
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Sets of path lengths between two vertices of a graph

A set of path lengths between two vertices is measured by its parity and by a *surplus*, an integer
that compares the number of its elements with the largest one (`PathLengths`). Path lengths can be
composed at a common vertex (`PathLengths.trans`), where their surpluses add up, and along an edge
(`PathLengths.trans_adj`), where the sum is reduced by 1. If every large finite set of odd cycle
lengths has a large element (`SparseOddCycles`), then two adjacent vertices only have path lengths
of positive surplus with odd parity, for the same threshold (`SparseOddCycles.odd_of_adj`).
-/

@[expose] public section

open Finset SimpleGraph SimpleGraph.Walk

namespace MathlibExt.GraphTheory.OddCycleLengths

open scoped Pointwise

variable {V : Type*} {G : SimpleGraph V} {k p q L : ℕ} {d e : ℤ} {s t : Set V} {a b x y : V}
  {f : V → ℕ}

/-! ### Sparse sets of odd cycle lengths and sets of path lengths -/

/-- The odd cycle lengths of $G$ are *sparse* with threshold $k$ if every finite set $s$ of at least
$k$ of them has an element larger than $1001\,|s|$. -/
def SparseOddCycles (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ s : Finset ℕ, ↑s ⊆ G.oddCycleLengths → k ≤ s.card →
    ∃ a ∈ s, 1001 * s.card < a

/-- There is a path from $x$ to $y$ of length exactly $n$ with all vertices in $s$. -/
def PathOfLength (G : SimpleGraph V) (s : Set V) (x y : V) (n : ℕ) : Prop :=
  ∃ w : G.Walk x y, w.IsPath ∧ w.length = n ∧ ∀ z ∈ w.support, z ∈ s

/-- There is a nonempty finite set $t$ of lengths of paths from $x$ to $y$ with all vertices in $s$
such that every $a \in t$ has the parity of $p$ and satisfies $a + d + 1000 \le 1000\,|t|$, and such
that $|t| > k$ if $d > 0$. We then say that $x$ and $y$ have *path lengths* inside $s$ with parity
$p$, threshold $k$ and *surplus* $d$, an integer. -/
def PathLengths (G : SimpleGraph V) (s : Set V) (x y : V) (p k : ℕ) (d : ℤ) : Prop :=
  ∃ t : Finset ℕ, t.Nonempty ∧ (0 < d → k < t.card) ∧ ∀ a ∈ t,
    (a : ℤ) + d + 1000 ≤ 1000 * t.card ∧ a % 2 = p % 2 ∧ PathOfLength G s x y a

/-- A set $s$ of vertices is *richly linked*, with threshold $k$, if there is a function $f$ from
the vertices to the natural numbers such that any two distinct $x, y \in s$ have path lengths inside
$s$ with the parity of $f(x) + f(y)$, threshold $k$ and surplus 10, that is `PathLengths G s x y (f
x + f y) k 10`. -/
def RichlyLinked (G : SimpleGraph V) (k : ℕ) (s : Set V) : Prop :=
  ∃ f : V → ℕ, ∀ x ∈ s, ∀ y ∈ s, x ≠ y → PathLengths G s x y (f x + f y) k 10

/-- There are disjoint subsets $u$ and $v$ of $s$ with $a \in u$ and $b \in v$, path lengths from
$x$ to $a$ inside $u$ with parity $p$ and surplus $i$, and path lengths from $y$ to $b$ inside $v$
with parity $q$ and surplus $j$, both with threshold $k$, where $i + j \ge d - 30$. We then say that
$x$ and $y$ are *separately linked* to $a$ and $b$ inside $s$ with parameter $d$. -/
def SeparatedLinks (G : SimpleGraph V) (k : ℕ) (s : Set V) (a b x y : V) (p q : ℕ) (d : ℤ) : Prop :=
  ∃ u ⊆ s, ∃ v ⊆ s, Disjoint u v ∧ b ∈ v ∧ a ∈ u ∧
    ∃ i j : ℤ, d - 30 ≤ i + j ∧ PathLengths G u x a p k i ∧ PathLengths G v y b q k j

/-- Path lengths inside $s$ with surplus $d$ are path lengths inside every larger set, with every
surplus $e \le d$ and every $q$ of the parity of $p$. -/
lemma PathLengths.weaken (h : PathLengths G s x y p k d) (hst : s ⊆ t) (hp : p % 2 = q % 2)
    (hd : e ≤ d) : PathLengths G t x y q k e := by
  obtain ⟨u, hu, hk, H⟩ := h
  refine ⟨u, hu, fun he ↦ hk (by omega), fun i hi ↦ ?_⟩
  obtain ⟨hb, he, w, hw, hl, hs⟩ := H i hi
  exact ⟨by omega, he.trans hp, w, hw, hl, fun z hz ↦ hst (hs z hz)⟩

/-- Path lengths from $x$ to $y$ are path lengths from $y$ to $x$. -/
lemma PathLengths.symm (h : PathLengths G s x y p k d) : PathLengths G s y x p k d := by
  obtain ⟨u, hu, hk, H⟩ := h
  refine ⟨u, hu, hk, fun i hi ↦ ?_⟩
  obtain ⟨hb, he, w, hw, hl, hs⟩ := H i hi
  exact ⟨hb, he, w.reverse, hw.reverse, by simpa, by simpa using hs⟩

/-- If $a$ is the only vertex that $s$ and $t$ can have in common, then path lengths from $x$ to $a$
inside $s$ and from $a$ to $y$ inside $t$ give path lengths from $x$ to $y$ inside $s \cup t$;
parities and surpluses are added. -/
lemma PathLengths.trans (h : PathLengths G s x a p k d) (h' : PathLengths G t a y q k e)
    (hd : ∀ z ∈ s, z ∈ t → z = a) : PathLengths G (s ∪ t) x y (p + q) k (d + e) := by
  obtain ⟨u, hu, hk, H⟩ := h
  obtain ⟨v, hv, hk', H'⟩ := h'
  have hc := cauchy_davenport_add_of_linearOrder_isCancelAdd hu hv
  have := card_pos.mpr hu
  have := card_pos.mpr hv
  refine ⟨u + v, card_pos.mp (by omega), fun hh ↦ ?_, fun i hi ↦ ?_⟩
  · by_cases hpos : 0 < d
    · have := hk hpos; omega
    · have := hk' (by omega); omega
  obtain ⟨l, hl, m, hm, rfl⟩ := mem_add.mp hi
  obtain ⟨hb, he, w, hw, hwl, hs⟩ := H l hl
  obtain ⟨hb', he', r, hr, hrl, ht⟩ := H' m hm
  refine ⟨by omega, by omega, w.append r, (isPath_append ..).mpr ⟨hw, hr.tail, ?_⟩,
    by simp [hwl, hrl], fun z hz ↦ ((mem_support_append_iff ..).mp hz).imp (hs z) (ht z)⟩
  intro z hz hz'
  have hza := hd z (hs z hz) (ht z (List.mem_of_mem_tail hz'))
  have hn := hr.support_nodup
  rw [← cons_tail_support, List.nodup_cons] at hn
  exact hn.1 (hza ▸ hz')

/-- If $s$ and $t$ are disjoint, $a \in s$ and $ab$ is an edge, then path lengths from $x$ to $a$
inside $s$ with parity $p$ and surplus $d$ and from $b$ to $y$ inside $t$ with parity $q$ and
surplus $e$ give path lengths from $x$ to $y$ inside $s \cup t$ with parity $p + q + 1$ and surplus
$d + e - 1$. -/
lemma PathLengths.trans_adj (h : PathLengths G s x a p k d) (h' : PathLengths G t b y q k e)
    (ha : a ∈ s) (hd : Disjoint s t) (hab : G.Adj a b) :
    PathLengths G (s ∪ t) x y (p + (q + 1)) k (d + (e - 1)) := by
  have aux : PathLengths G (insert a t) a y (q + 1) k (e - 1) := by
    obtain ⟨v, hv, hk, H⟩ := h'
    refine ⟨v.image (· + 1), hv.image _, ?_, ?_⟩
    · rw [card_image_of_injective _ (add_left_injective 1)]
      exact fun he ↦ hk (by omega)
    intro i hi
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hi
    obtain ⟨hb, he, w, hw, hwl, hs⟩ := H l hl
    rw [card_image_of_injective _ (add_left_injective 1)]
    refine ⟨by omega, by omega, .cons hab w, (cons_isPath_iff ..).mpr ⟨hw, ?_⟩,
      by simp [hwl], ?_⟩
    · exact fun hx ↦ Set.disjoint_left.mp hd ha (hs a hx)
    · intro z hz
      rw [support_cons, List.mem_cons] at hz
      exact hz.imp_right (hs z)
  exact (h.trans aux (fun z hz hz' ↦ hz'.resolve_right (Set.disjoint_left.mp hd hz))).weaken
    (by intro z hz; exact hz.elim Or.inl fun h ↦ h.elim (fun h' ↦ Or.inl (h' ▸ ha)) Or.inr)
    rfl le_rfl

/-- If the odd cycle lengths of $G$ are sparse with threshold $k$ and two adjacent vertices have
path lengths with parity $p$, threshold $k$ and positive surplus, then $p$ is odd. -/
lemma SparseOddCycles.odd_of_adj (hs : SparseOddCycles G k) (h : PathLengths G s x y p k d)
    (hd : 0 < d) (hxy : G.Adj x y) : p % 2 = 1 := by
  by_contra hn
  obtain ⟨t, _, hk, H⟩ := h
  have hsub : ↑(t.image (· + 1)) ⊆ G.oddCycleLengths := by
    intro i hi
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hi
    obtain ⟨-, he, w, hw, hwl, -⟩ := H l hl
    refine ⟨⟨y, .cons hxy.symm w, (cons_isCycle_iff ..).mpr ⟨hw, ?_⟩, by simp [hwl]⟩,
      ⟨l / 2, by omega⟩⟩
    intro hmem
    rw [Sym2.eq_swap] at hmem
    have := hw.length_eq_one_of_mem_edges hmem
    omega
  have hcard : (t.image (· + 1)).card = t.card := card_image_of_injective _ (add_left_injective 1)
  obtain ⟨m, hm, hlt⟩ := hs _ hsub (hcard ▸ (hk hd).le)
  obtain ⟨l, hl, rfl⟩ := mem_image.mp hm
  have := (H l hl).1
  omega

/-! ### Short paths inside a set -/

/-- A path of length $n$ has $n + 1$ vertices. -/
lemma ncard_support_of_isPath (p : G.Walk x y) (hp : p.IsPath) :
    {v | v ∈ p.support}.ncard = p.length + 1 := by
  classical
  rw [← List.coe_toFinset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hp.support_nodup,
    length_support]

/-- There is a path from $a$ to $b$ of length at most $L$ with all vertices in $s$. -/
def ShortPath (G : SimpleGraph V) (s : Set V) (L : ℕ) (a b : V) : Prop :=
  ∃ p : G.Walk a b, p.IsPath ∧ p.length ≤ L ∧ ∀ x ∈ p.support, x ∈ s

/-- Being joined inside $s$ by a path of length at most $L$ is symmetric. -/
lemma ShortPath.symm (h : ShortPath G s L a b) : ShortPath G s L b a := by
  obtain ⟨p, hp, hl, hs⟩ := h
  exact ⟨p.reverse, hp.reverse, by simpa, by simpa using hs⟩

/-- For every path $p$ from $x$ to a vertex of $s$ there is a path from $x$ to some $z \in s$ that
is not longer than $p$, uses only vertices of $p$ and has no vertex other than $z$ in $s$. -/
lemma exists_path_to_first_mem (p : G.Walk x a) (hp : p.IsPath) (ha : a ∈ s) :
    ∃ z ∈ s, ∃ q : G.Walk x z, q.IsPath ∧ q.length ≤ p.length ∧ q.support ⊆ p.support ∧
      ∀ w ∈ q.support, w ∈ s → w = z := by
  classical
  obtain ⟨z, hz, hzp, h⟩ := p.exists_mem_support_forall_mem_support_imp_eq
    (p.support.toFinset.filter (· ∈ s)) ⟨a, by simp [ha]⟩
  exact ⟨z, (mem_filter.mp hz).2, p.takeUntil z hzp, hp.takeUntil hzp,
    p.length_takeUntil_le_length hzp, p.support_takeUntil_subset_support hzp, fun w hw hws ↦
      h w (by simp [hws, p.support_takeUntil_subset_support hzp hw]) hw⟩

/-! ### Parity colourings -/

/-- The number $f(x) + f(y)$ is odd for every edge $xy$ of $G$; so the parity of $f$ is a proper
colouring of $G$ with two colours. -/
def IsParityColoring (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  ∀ ⦃x y⦄, G.Adj x y → (f x + f y) % 2 = 1

/-- If $f$ is a parity colouring of $G$, then the length of a walk from $a$ to $b$ has the parity of
$f(a) + f(b)$. -/
lemma IsParityColoring.length_mod_two (hf : IsParityColoring G f) (p : G.Walk a b) :
    p.length % 2 = (f a + f b) % 2 := by
  induction p with
  | nil => simp only [length_nil]; omega
  | cons h p ih => rw [length_cons]; have := hf h; omega

end MathlibExt.GraphTheory.OddCycleLengths
