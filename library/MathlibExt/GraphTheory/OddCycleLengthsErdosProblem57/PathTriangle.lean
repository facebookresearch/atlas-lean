/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.OddCycleLengthsErdosProblem57.PathLengths

/-!
# Richly linked sets from three families of paths in a ring

Two vertices are joined by many short paths if there are many different lengths of paths between
them, all bounded by a multiple of their number (`ManyShortPaths`). Three pairwise disjoint sets,
each with such a pair of ends, that are joined in a ring by three edges form a path triangle
(`PathTriangle`). In a graph with a parity colouring every set that contains a path triangle has a
richly linked subset with at least two vertices (`PathTriangle.exists_richlyLinked`).
-/

@[expose] public section

open Finset SimpleGraph SimpleGraph.Walk

namespace MathlibExt.GraphTheory.OddCycleLengths

variable {V : Type*} {G : SimpleGraph V} {k L : ℕ} {d e : ℤ} {s t u : Set V}
  {a b c r x y z w : V} {f : V → ℕ}

/-! ### Linked segments -/

/-- A set $s$ of vertices is a *linked segment* between two of its vertices $a$ and $b$, with
parameter $L$ and parity function $f$, if $a$ and $b$ have path lengths with surplus $4L + 12$
inside $s$, every vertex of $s$ has path lengths with surplus $-L$ to $a$ and to $b$ inside $s$, and
any two distinct vertices of $s$ are, in one of the two orders, separately linked to $a$ and $b$
inside $s$ with parameter $30 - 3L$. All thresholds are $k$, and all parities are sums of the values
of $f$ at the two ends. -/
private structure LinkedSegment (G : SimpleGraph V) (k L : ℕ) (f : V → ℕ) (s : Set V)
    (a b : V) : Prop where
  /-- The first end lies in the set. -/
  left_mem : a ∈ s
  /-- The second end lies in the set. -/
  right_mem : b ∈ s
  /-- The two ends have path lengths with surplus `4 * L + 12`. -/
  ends : PathLengths G s a b (f a + f b) k (4 * L + 12)
  /-- Every vertex has path lengths with surplus `-L` to both ends. -/
  access : ∀ x ∈ s, PathLengths G s x a (f x + f a) k (-(L : ℤ)) ∧
    PathLengths G s x b (f x + f b) k (-(L : ℤ))
  /-- Two distinct vertices are separately linked to the ends, in one of the two orders. -/
  split : ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
    SeparatedLinks G k s a b x y (f x + f a) (f y + f b) (30 - 3 * L) ∨
    SeparatedLinks G k s a b y x (f y + f a) (f x + f b) (30 - 3 * L)

/-- Let $f$ be a parity colouring. Path lengths from $x$ to $a$, from $b$ to $c$ and from $y$ to $r$
inside three pairwise disjoint sets, where $ab$ and $cr$ are edges and the three surpluses add up to
at least 12, give path lengths from $x$ to $y$ with surplus 10 inside the union. All parities are
sums of the values of $f$ at the two ends. -/
private lemma pathLengths_of_three (hf : IsParityColoring G f)
    (A : PathLengths G s x a (f x + f a) k d) (B : PathLengths G t b c (f b + f c) k e) {l : ℤ}
    (C : PathLengths G u y r (f y + f r) k l) (ha : a ∈ s) (hc : c ∈ t) (hab : G.Adj a b)
    (hcr : G.Adj c r) (hst : Disjoint s t) (hsu : Disjoint s u) (htu : Disjoint t u)
    (he : 12 ≤ d + e + l) : PathLengths G (s ∪ t ∪ u) x y (f x + f y) k 10 := by
  have := hf hab; have := hf hcr
  exact ((A.trans_adj B ha hst hab).trans_adj C.symm (.inr hc)
    (Disjoint.union_left hsu htu) hcr).weaken
    (Set.Subset.refl _) (by omega) (by omega)

/-- Let $f$ be a parity colouring, let $s$, $t$, $u$ be pairwise disjoint, $t$ a linked segment
between $c$ and $r$, $u$ a linked segment between $z$ and $w$, both with parameter $L$ and parity
function $f$, and let $bc$, $rz$, $wa$ be edges. If $x$ and $y$ are separately linked to $a$ and $b$
inside $s$ with parameter $30 - 3L$, then they have path lengths with surplus 10 inside $s \cup t
\cup u$. All parities are sums of the values of $f$ at the two ends. -/
private lemma SeparatedLinks.around (hf : IsParityColoring G f)
    (h : SeparatedLinks G k s a b x y (f x + f a) (f y + f b) (30 - 3 * L))
    (T : LinkedSegment G k L f t c r) (U : LinkedSegment G k L f u z w) (hbc : G.Adj b c)
    (hrz : G.Adj r z) (hwa : G.Adj w a) (hst : Disjoint s t) (hsu : Disjoint s u)
    (htu : Disjoint t u) : PathLengths G (s ∪ t ∪ u) x y (f x + f y) k 10 := by
  obtain ⟨v, hv, v', hv', hvv, hb, ha, i, j, he, A, B⟩ := h
  have := hf hrz
  have H : PathLengths G (t ∪ u) c w (f c + f w) k (8 * L + 23) :=
    (T.ends.trans_adj U.ends T.right_mem htu hrz).weaken (Set.Subset.refl _) (by omega) (by omega)
  have D := Disjoint.union_right hst hsu
  exact (pathLengths_of_three hf B H A hb (.inr U.right_mem) hbc hwa (D.mono_left hv') hvv.symm
    (D.mono_left hv).symm (by omega)).symm.weaken (by
      intro p hp
      rcases hp with ((h | h | h) | h)
      · exact .inl (.inl (hv' h))
      · exact .inl (.inr h)
      · exact .inr h
      · exact .inl (.inl (hv h))) (by omega) le_rfl

/-- Let $f$ be a parity colouring, and let three pairwise disjoint linked segments with parameter
$L$ and parity function $f$, $s$ between $a$ and $b$, $t$ between $c$ and $r$, $u$ between $z$ and
$w$, be joined in a ring by edges $bc$, $rz$, $wa$. A vertex $x$ of $s$ and a different vertex $y$
of $s \cup t$ have path lengths with parity $f(x) + f(y)$ and surplus 10 inside the union. -/
private lemma pathLengths_of_ring (hf : IsParityColoring G f) (S : LinkedSegment G k L f s a b)
    (T : LinkedSegment G k L f t c r) (U : LinkedSegment G k L f u z w) (hbc : G.Adj b c)
    (hrz : G.Adj r z) (hwa : G.Adj w a) (hst : Disjoint s t) (hsu : Disjoint s u)
    (htu : Disjoint t u) (hx : x ∈ s) (hy : y ∈ s ∪ t) (hn : x ≠ y) :
    PathLengths G (s ∪ t ∪ u) x y (f x + f y) k 10 := by
  rcases hy with hy | hy
  · rcases S.split x hx y hy hn with H | H
    · exact H.around hf T U hbc hrz hwa hst hsu htu
    · exact (H.around hf T U hbc hrz hwa hst hsu htu).symm.weaken
        (Set.Subset.refl _) (by omega) le_rfl
  exact (pathLengths_of_three hf (T.access y hy).2 U.ends
    (S.access x hx).1 T.right_mem U.right_mem hrz hwa htu
    hst.symm hsu.symm (by omega)).symm.weaken (by simp only [Set.subset_def, Set.mem_union]; tauto)
      (by omega) le_rfl

/-- If $G$ has a parity colouring $f$, then the union of three pairwise disjoint linked segments
with the same parameter $L$ and with parity function $f$, between $a$ and $b$, $c$ and $r$, $z$ and
$w$, that are joined in a ring by edges $bc$, $rz$, $wa$ is richly linked. -/
private lemma richlyLinked_of_ring (hf : IsParityColoring G f) (S : LinkedSegment G k L f s a b)
    (T : LinkedSegment G k L f t c r) (U : LinkedSegment G k L f u z w) (hbc : G.Adj b c)
    (hrz : G.Adj r z) (hwa : G.Adj w a) (hst : Disjoint s t) (hsu : Disjoint s u)
    (htu : Disjoint t u) : RichlyLinked G k (s ∪ t ∪ u) := by
  have st := fun {x y} ↦ pathLengths_of_ring (x := x) (y := y) hf S T U hbc hrz hwa hst hsu htu
  have tu := fun {x y} ↦
    pathLengths_of_ring (x := x) (y := y) hf T U S hrz hwa hbc htu hst.symm hsu.symm
  have us := fun {x y} ↦
    pathLengths_of_ring (x := x) (y := y) hf U S T hwa hbc hrz hsu.symm htu.symm hst
  have h1 : t ∪ u ∪ s ⊆ s ∪ t ∪ u := by simp only [Set.subset_def, Set.mem_union]; tauto
  have h2 : u ∪ s ∪ t ⊆ s ∪ t ∪ u := by simp only [Set.subset_def, Set.mem_union]; tauto
  refine ⟨f, ?_⟩
  rintro x ((hx | hx) | hx) y ((hy | hy) | hy) hn
  · exact st hx (.inl hy) hn
  · exact st hx (.inr hy) hn
  · exact (us hy (.inr hx) hn.symm).symm.weaken h2 (by omega) le_rfl
  · exact (st hy (.inr hx) hn.symm).symm.weaken (Set.Subset.refl _) (by omega) le_rfl
  · exact (tu hx (.inl hy) hn).weaken h1 rfl le_rfl
  · exact (tu hx (.inr hy) hn).weaken h1 rfl le_rfl
  · exact (us hx (.inr hy) hn).weaken h2 rfl le_rfl
  · exact (tu hy (.inr hx) hn.symm).symm.weaken h1 (by omega) le_rfl
  · exact (us hx (.inl hy) hn).weaken h2 rfl le_rfl

/-! ### Vertices on short paths between two ends -/

/-- The vertex $x$ lies on a path from $a$ to $b$ of length at most $L$ with all vertices in $s$. -/
private def OnShortPath (G : SimpleGraph V) (s : Set V) (L : ℕ) (a b x : V) : Prop :=
  ∃ p : G.Walk a b, p.IsPath ∧ p.length ≤ L ∧ (∀ z ∈ p.support, z ∈ s) ∧ x ∈ p.support

/-- If $f$ is a parity colouring, then a path from $a$ to $b$ of length at most $L$ inside $s$ gives
path lengths from $a$ to $b$ inside $s$ with parity $f(a) + f(b)$ and surplus $-L$. -/
private lemma ShortPath.pathLengths (h : ShortPath G s L a b) (hf : IsParityColoring G f) :
    PathLengths G s a b (f a + f b) k (-(L : ℤ)) := by
  obtain ⟨p, hp, hl, hs⟩ := h
  refine ⟨{p.length}, by simp, fun he ↦ by omega, ?_⟩
  simp only [mem_singleton, forall_eq, card_singleton]
  exact ⟨by omega, hf.length_mod_two p, p, hp, rfl, hs⟩

/-- A vertex $x$ of a path from $a$ to $b$ of length at most $L$ inside $s$ is joined to $a$ and to
$b$ by two paths of length at most $L$ inside $s$ that have only $x$ in common. -/
private lemma OnShortPath.exists_two_paths (h : OnShortPath G s L a b x) :
    ∃ (p : G.Walk a x) (q : G.Walk b x), p.IsPath ∧ q.IsPath ∧ p.length ≤ L ∧ q.length ≤ L ∧
      (∀ z ∈ p.support, z ∈ s) ∧ (∀ z ∈ q.support, z ∈ s) ∧
      ∀ z ∈ p.support, z ∈ q.support → z = x := by
  classical
  obtain ⟨w, hw, hl, hs, hx⟩ := h
  refine ⟨w.takeUntil x hx, (w.dropUntil x hx).reverse, hw.takeUntil hx, (hw.dropUntil hx).reverse,
    (w.length_takeUntil_le_length hx).trans hl, by
      simpa using (w.length_dropUntil_le_length hx).trans hl,
    fun z hz ↦ hs z (w.support_takeUntil_subset_support hx hz), ?_, ?_⟩
  · simpa using (show ∀ z ∈ (w.dropUntil x hx).support, z ∈ s from
      fun z hz ↦ hs z (w.support_dropUntil_subset_support hx hz))
  intro z hz hz'
  have hd := ((isPath_append ..).mp (show ((w.takeUntil x hx).append (w.dropUntil x hx)).IsPath by
    rwa [take_spec])).2.2
  rw [support_reverse, List.mem_reverse, ← cons_tail_support, List.mem_cons] at hz'
  exact hz'.resolve_right (hd hz)

/-- Let $f$ be a parity colouring, let $p$ and $q$ be paths from $a$ and from $b$ to $y$ with only
$y$ in common, and $v$ a path from $x$ to a vertex $z \ne y$ of $p$ with no other vertex on $p$ or
$q$, all three of length at most $L$ inside $s$. Then $s$ has disjoint subsets $A$ and $B$ with $a
\in A$ and $b \in B$, path lengths from $x$ to $a$ inside $A$ with surplus $-2L$, and path lengths
from $y$ to $b$ inside $B$ with surplus $-L$. All parities are sums of the values of $f$ at the two
ends. -/
private lemma exists_disjoint_pathLengths (hf : IsParityColoring G f) (p : G.Walk a y)
    (q : G.Walk b y) (v : G.Walk x z) (hp : p.IsPath) (hq : q.IsPath) (hv : v.IsPath)
    (hl : p.length ≤ L) (hl' : q.length ≤ L) (hlv : v.length ≤ L) (hs : ∀ w ∈ p.support, w ∈ s)
    (hs' : ∀ w ∈ q.support, w ∈ s) (hsv : ∀ w ∈ v.support, w ∈ s)
    (hd : ∀ w ∈ p.support, w ∈ q.support → w = y) (hz : z ∈ p.support) (hne : y ≠ z)
    (hh : ∀ w ∈ v.support, w ∈ p.support ∨ w ∈ q.support → w = z) :
    ∃ A ⊆ s, ∃ B ⊆ s, Disjoint A B ∧ b ∈ B ∧ a ∈ A ∧
      PathLengths G A x a (f x + f a) k (-2 * L) ∧
        PathLengths G B y b (f y + f b) k (-(L : ℤ)) := by
  classical
  let r := p.takeUntil z hz
  let U := {w | w ∈ v.support}
  let T := {w | w ∈ r.support}
  let W := {w | w ∈ q.support}
  have hsub : ∀ w ∈ T, w ∈ p.support := fun _ h ↦ p.support_takeUntil_subset_support hz h
  have hA : ShortPath G U L x z := ⟨v, hv, hlv, fun _ h ↦ h⟩
  have hB : ShortPath G T L a z := ⟨r, hp.takeUntil hz, (p.length_takeUntil_le_length hz).trans hl,
    fun _ h ↦ h⟩
  have hC : ShortPath G W L b y := ⟨q, hq, hl', fun _ h ↦ h⟩
  refine ⟨U ∪ T, Set.union_subset (fun w hw ↦ hsv w hw) (fun w hw ↦ hs w (hsub w hw)),
    W, (fun w hw ↦ hs' w hw), ?_, q.start_mem_support, .inr r.start_mem_support, ?_,
      hC.symm.pathLengths hf⟩
  · apply Set.disjoint_left.mpr
    rintro w (hw | hw) hw'
    · have eq := hh w hw (.inr hw')
      subst w; exact hne (hd z hz hw').symm
    · have eq := hd w (hsub w hw) hw'
      subst w; exact endpoint_notMem_support_takeUntil hp hz hne hw
  exact ((hA.pathLengths hf).trans (hB.symm.pathLengths hf) (fun w hw hw' ↦ hh w hw
    (.inl (hsub w hw')))).weaken
    (Set.Subset.refl _) (by omega) (by omega)

/-- If $f$ is a parity colouring, then two different vertices that lie on paths from $a$ to $b$ of
length at most $L$ inside $s$ are, in one of the two orders, separately linked to $a$ and $b$ inside
$s$ with parameter $30 - 3L$. All parities are sums of the values of $f$ at the two ends. -/
private lemma separatedLinks_of_onShortPath (hf : IsParityColoring G f)
    (hx : OnShortPath G s L a b x) (hy : OnShortPath G s L a b y) (hne : x ≠ y) :
    SeparatedLinks G k s a b x y (f x + f a) (f y + f b) (30 - 3 * L) ∨
      SeparatedLinks G k s a b y x (f y + f a) (f x + f b) (30 - 3 * L) := by
  obtain ⟨p, q, hp, hq, hl, hl', hs, hs', hd⟩ := hy.exists_two_paths
  let D := {z | z ∈ p.support ∨ z ∈ q.support}
  have hget : ∃ z ∈ D, ∃ v : G.Walk x z, v.IsPath ∧ v.length ≤ L ∧ (∀ w ∈ v.support, w ∈ s) ∧
      y ≠ z ∧ ∀ w ∈ v.support, w ∈ D → w = z := by
    obtain ⟨l, r, hl, hr, ll, lr, sl, sr, hdis⟩ := hx.exists_two_paths
    have H : ∃ c ∈ D, ShortPath G (s \ {y}) L x c := by
      by_cases he : y ∈ l.support
      · exact ⟨b, .inr q.start_mem_support, ShortPath.symm ⟨r, hr, lr, fun w hw ↦ ⟨sr w hw,
          fun eq ↦ hne (hdis y he (eq ▸ hw)).symm⟩⟩⟩
      exact ⟨a, .inl p.start_mem_support, ShortPath.symm ⟨l, hl, ll, fun w hw ↦ ⟨sl w hw,
        fun eq ↦ he (eq ▸ hw)⟩⟩⟩
    obtain ⟨c, hc, v, hv, lv, sv⟩ := H
    obtain ⟨z, hz, w, hw, lw, sub, hh⟩ := exists_path_to_first_mem v hv hc
    exact ⟨z, hz, w, hw, lw.trans lv, fun u hu ↦ (sv u (sub hu)).1,
      fun e ↦ (sv z (sub w.end_mem_support)).2 e.symm, hh⟩
  obtain ⟨z, hz, v, hv, lv, sv, hn, hh⟩ := hget
  rcases hz with hz | hz
  · obtain ⟨A, hA, B, hB, hAB, hb, ha, h₁, h₂⟩ :=
      exists_disjoint_pathLengths (k := k) hf p q v hp hq hv hl hl' lv hs hs' sv hd hz hn hh
    exact .inl ⟨A, hA, B, hB, hAB, hb, ha, _, _, by omega, h₁, h₂⟩
  · obtain ⟨A, hA, B, hB, hAB, hb, ha, h₁, h₂⟩ :=
      exists_disjoint_pathLengths (k := k) hf q p v hq hp hv hl' hl lv hs' hs sv
        (fun w h g ↦ hd w g h) hz hn
        (fun w hw h ↦ hh w hw h.symm)
    exact .inr ⟨B, hB, A, hA, hAB.symm, ha, hb, _, _, by omega, h₂, h₁⟩

/-! ### Path triangles -/

/-- There is a finite set $I$ with $|I| > k$ and $1000\,|I| \ge 5L + 1012$ such that every $i \in I$
is at most $L$ and is the length of a path from $a$ to $b$ with all vertices in $s$. -/
def ManyShortPaths (G : SimpleGraph V) (k L : ℕ) (s : Set V) (a b : V) : Prop :=
  ∃ I : Finset ℕ, k < I.card ∧ 5 * L + 1012 ≤ 1000 * I.card ∧
    ∀ i ∈ I, i ≤ L ∧ PathOfLength G s a b i

/-- If $G$ has a parity colouring $f$ and $a$ and $b$ are joined by many short paths inside $s$,
with parameters $k$ and $L$, then some subset of $s$ is a linked segment between $a$ and $b$ with
parameter $L$ and parity function $f$. -/
private lemma ManyShortPaths.exists_linkedSegment (h : ManyShortPaths G k L s a b)
    (hf : IsParityColoring G f) : ∃ t ⊆ s, LinkedSegment G k L f t a b := by
  obtain ⟨I, hk, hc, H⟩ := h
  let t := {x | OnShortPath G s L a b x}
  have ht : t ⊆ s := by
    rintro x ⟨p, _, _, h, hx⟩
    exact h _ hx
  have hv : ∀ x ∈ t, OnShortPath G t L a b x := by
    rintro x ⟨p, hp, hl, hs, hx⟩
    exact ⟨p, hp, hl, fun z hz ↦ ⟨p, hp, hl, hs, hz⟩, hx⟩
  obtain ⟨m, hm⟩ := card_pos.mp (show 0 < I.card by omega)
  obtain ⟨hl, p, hp, rfl, hs⟩ := H m hm
  refine ⟨t, ht, ⟨p, hp, hl, hs, p.start_mem_support⟩, ⟨p, hp, hl, hs, p.end_mem_support⟩,
    ⟨I, ⟨_, hm⟩, fun _ ↦ hk, ?_⟩, ?_, fun x hx y hy hn ↦ separatedLinks_of_onShortPath hf (hv x hx)
      (hv y hy) hn⟩
  · intro i hi
    obtain ⟨hli, w, hw, rfl, hws⟩ := H i hi
    exact ⟨by omega, hf.length_mod_two w, w, hw, rfl, fun _ hz ↦ ⟨w, hw, hli, hws, hz⟩⟩
  · intro x hx
    obtain ⟨l, r, pl, pr, ll, lr, sl, sr, _⟩ := (hv x hx).exists_two_paths
    exact ⟨(ShortPath.symm (show ShortPath G t L a x from ⟨l, pl, ll, sl⟩)).pathLengths hf,
      (ShortPath.symm (show ShortPath G t L b x from ⟨r, pr, lr, sr⟩)).pathLengths hf⟩

/-- The set $s$ contains three pairwise disjoint sets $A$, $B$, $C$ and vertices $a, b, c, r, z, w$
such that $bc$, $rz$ and $wa$ are edges and there are many short paths (`ManyShortPaths`, with
parameters $k$ and $L$) from $a$ to $b$ inside $A$, from $c$ to $r$ inside $B$ and from $z$ to $w$
inside $C$. -/
def PathTriangle (G : SimpleGraph V) (k L : ℕ) (s : Set V) : Prop :=
  ∃ (A B C : Set V) (a b c r z w : V), A ∪ B ∪ C ⊆ s ∧
    Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
    G.Adj b c ∧ G.Adj r z ∧ G.Adj w a ∧ ManyShortPaths G k L A a b ∧ ManyShortPaths G k L B c r ∧
      ManyShortPaths G k L C z w

/-- If $G$ has a parity colouring, then a set that contains a path triangle with parameters $k$ and
$L$ has a subset with at least two vertices that is richly linked with threshold $k$. -/
lemma PathTriangle.exists_richlyLinked (h : PathTriangle G k L s) (hf : IsParityColoring G f) :
    ∃ t ⊆ s, t.Nontrivial ∧ RichlyLinked G k t := by
  obtain ⟨A, B, C, a, b, c, r, z, w, sub, hAB, hAC, hBC, hbc, hrz, hwa, hA, hB, hC⟩ := h
  obtain ⟨A', ha, S⟩ := hA.exists_linkedSegment hf
  obtain ⟨B', hb, T⟩ := hB.exists_linkedSegment hf
  obtain ⟨C', hc, U⟩ := hC.exists_linkedSegment hf
  exact ⟨A' ∪ B' ∪ C', (Set.union_subset_union (Set.union_subset_union ha hb) hc).trans sub,
    ⟨b, .inl (.inl S.right_mem), c, .inl (.inr T.left_mem), hbc.ne⟩,
    richlyLinked_of_ring hf S T U hbc hrz hwa (hAB.mono ha hb) (hAC.mono ha hc) (hBC.mono hb hc)⟩

end MathlibExt.GraphTheory.OddCycleLengths
