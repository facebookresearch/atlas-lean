/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic

/-!
# Connected subtraction from a graph with a pendant path

Core vertices and path vertices have disjoint labels. A legal cut keeps one part and removes
its complement; connectivity is required on both sides. Preconnectedness deliberately allows
the empty remainder. Figure 1 of the source ends by removing the entire last edge.

Source: Antoine Dailly, Julien Moncel and Aline Parreau, [*Connected Subtraction Games on Subdivided Stars*](https://arxiv.org/abs/1807.10468v1), July 27, 2018, §§1–2, Theorem 1; [published version](https://math.colgate.edu/~integers/tg3/tg3.pdf), INTEGERS 19 (2019), G03.
-/

@[expose] public section

namespace MathlibExt.GameTheory.ConnectedSubtractionTail

open Finset SimpleGraph

variable {V : Type*}

/-- **Attach a ray at a specified vertex.**
For an undirected simple graph $G$ and a vertex $u$, keep the old edges, join $u$ to new label
zero, and join consecutive natural-number labels. Restricting to labels below $n$ appends exactly
$n$ new vertices, not counting $u$.

Source: Dailly, Moncel and Parreau, [*Connected Subtraction Games on Subdivided Stars*](https://arxiv.org/abs/1807.10468v1), July 27, 2018, §1.4 (attached path); a common ambient ray is used here. -/
def graft (G : SimpleGraph V) (u : V) : SimpleGraph (V ⊕ ℕ) where
  Adj
    | .inl x, .inl y => G.Adj x y
    | .inl x, .inr j | .inr j, .inl x => x = u ∧ j = 0
    | .inr i, .inr j => i + 1 = j ∨ j + 1 = i
  symm := ⟨by
    rintro (x | i) (y | j) h
    · exact G.adj_symm h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by rintro (x | i) <;> first | exact G.loopless.irrefl x | dsimp; omega⟩

/-- **Live vertices of the core and tail.**
For finite subsets $S$ of the original labels and $T$ of the natural-number labels, this is
the union of their disjoint copies; it includes isolated vertices.

Source: Dailly, Moncel and Parreau, [*Connected Subtraction Games on Subdivided Stars*](https://arxiv.org/abs/1807.10468v1), July 27, 2018, §2, Theorem 1; the labelled-set encoding is used here. -/
def live (s : Finset V) (t : Finset ℕ) : Set (V ⊕ ℕ) := {v | v.elim (· ∈ s) (· ∈ t)}

private abbrev Core (G : SimpleGraph V) (u : V) (s : Finset V) (n : ℕ) :=
  (G.induce (↑s : Set V)).Preconnected ∧ (s.Nonempty → 0 < n → u ∈ s)

-- A two-colour test for connectivity, including the empty induced graph.
private lemma colour_test {W : Type*} (G : SimpleGraph W) (A : Set W) :
    (G.induce A).Preconnected ↔ ∀ f : W → Prop,
      (∀ x ∈ A, ∀ y ∈ A, G.Adj x y → (f x ↔ f y)) → ∀ x ∈ A, ∀ y ∈ A, f x ↔ f y := by
  constructor
  · intro h f he x hx y hy
    obtain ⟨p⟩ := h ⟨x, hx⟩ ⟨y, hy⟩
    have aux {a b : A} (w : (G.induce A).Walk a b) : f a.val ↔ f b.val := by
      induction w with
      | nil => rfl
      | @cons a b c adj _ ih => exact (he a a.2 b b.2 adj).trans ih
    exact aux p
  · intro h x y
    let f (z : W) := ∃ hz : z ∈ A, (G.induce A).Reachable x ⟨z, hz⟩
    have he (a) (ha : a ∈ A) (b) (hb : b ∈ A) (adj : G.Adj a b) : f a ↔ f b := by
      have r : (G.induce A).Reachable ⟨a, ha⟩ ⟨b, hb⟩ :=
        (show (G.induce A).Adj ⟨a, ha⟩ ⟨b, hb⟩ from adj).reachable
      exact ⟨fun ⟨_, p⟩ => ⟨hb, p.trans r⟩, fun ⟨_, p⟩ => ⟨ha, p.trans r.symm⟩⟩
    exact ((h f he x x.2 y y.2).mp ⟨x.2, Reachable.refl _⟩).choose_spec

private lemma core_of_connected (G : SimpleGraph V) (u : V) {s : Finset V} {t : Finset ℕ}
    (h : ((graft G u).induce (live s t)).Preconnected) : Core G u s t.card := by
  have H := (colour_test _ _).mp h
  constructor
  · apply (colour_test _ _).mpr
    intro f he x hx y hy
    let g : V ⊕ ℕ → Prop := Sum.elim f (fun _ => f u)
    apply H g _ (.inl x) hx (.inl y) hy
    rintro (a | i) ha (b | j) hb hadj
    · exact he _ ha _ hb hadj
    · exact (show a = u from hadj.1) ▸ Iff.rfl
    · exact (show b = u from hadj.1) ▸ Iff.rfl
    · rfl
  · rintro ⟨x, hx⟩ ht
    obtain ⟨i, hi⟩ := card_pos.mp ht
    by_contra hn
    apply (H (Sum.elim (fun _ => True) (fun _ => False)) _ (.inl x) hx (.inr i) hi).mp trivial
    rintro (a | k) ha (b | j) hb hadj
    · rfl
    · exact (hn (hadj.1 ▸ ha)).elim
    · exact (hn (hadj.1 ▸ hb)).elim
    · rfl

private lemma interval_connected (G : SimpleGraph V) (u : V) (s : Finset V) (b n : ℕ)
    (hc : Core G u s n) (hb : s.Nonempty → n > 0 → b = 0) :
    ((graft G u).induce (live s (Ico b (b + n)))).Preconnected := by
  apply (colour_test _ _).mpr
  intro f he
  have left := (colour_test _ _).mp hc.1 (fun x => f (.inl x)) (fun x hx y hy h =>
    he (.inl x) hx (.inl y) hy h)
  have path (i : ℕ) (hi : i ∈ Ico b (b + n)) : f (.inr b) ↔ f (.inr i) := by
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp hi
    clear hi
    induction i, hlo using Nat.le_induction with
    | base => rfl
    | succ i hi ih =>
      exact (ih (by omega)).trans (he (.inr i) (mem_Ico.mpr ⟨hi, by omega⟩ : i ∈ Ico b (b + n))
        (.inr (i + 1)) (mem_Ico.mpr ⟨by omega, hhi⟩ : i + 1 ∈ Ico b (b + n)) (Or.inl rfl))
  have cross (x : V) (hx : x ∈ s) (i : ℕ) (hi : i ∈ Ico b (b + n)) : f (.inl x) ↔ f (.inr i) := by
    have hn : 0 < n := by have := mem_Ico.mp hi; omega
    have hu := hc.2 ⟨x, hx⟩ hn
    exact (left x hx u hu).trans ((he (.inl u) hu (.inr b)
      (mem_Ico.mpr ⟨le_rfl, by omega⟩ : b ∈ Ico b (b + n)) ⟨rfl, hb ⟨x, hx⟩ hn⟩).trans (path i hi))
  rintro (x | i) hx (y | j) hy
  · exact left x hx y hy
  · exact cross x hx j hy
  · exact (cross y hy i hx).symm
  · exact (path _ hx).symm.trans (path _ hy)

-- A finite cut has no hidden geometry: the retained and removed parts must each be connected.
variable [DecidableEq V]

/-- **A legal connected deletion, specified by its surviving labels.**
For a finite core board $S$ in a simple graph $G$ rooted at $u$, append $n$ consecutive path
vertices. Keep $R\subseteq S$ and $T\subseteq\{0,\ldots,n-1\}$. The removed positive vertex
count must belong to the finite subtraction set $L$, and both induced parts must be
preconnected. Thus deleting the whole connected board to the empty terminal board is allowed.

Source: Dailly, Moncel and Parreau, [*Connected Subtraction Games on Subdivided Stars*](https://arxiv.org/abs/1807.10468v1), July 27, 2018, §§1.1, 1.4 and Figure 1 (legal moves and empty remainder). -/
def Cut (G : SimpleGraph V) (u : V) (L : Finset ℕ) (s : Finset V) (n : ℕ)
    (r : Finset V) (t : Finset ℕ) : Prop :=
  r ⊆ s ∧ t ⊆ range n ∧ 0 < (s \ r).card + (n - t.card) ∧ (s \ r).card + (n - t.card) ∈ L ∧
    ((graft G u).induce (live r t)).Preconnected ∧
    ((graft G u).induce (live (s \ r) (range n \ t))).Preconnected

private def allowed (G : SimpleGraph V) (u : V) (L : Finset ℕ) (s : Finset V) (n : ℕ)
    (r : Finset V) (d : ℕ) : Prop :=
  r ⊆ s ∧ d ≤ n ∧ 0 < (s \ r).card + d ∧ (s \ r).card + d ∈ L ∧
    Core G u r (n - d) ∧ Core G u (s \ r) d

private lemma cut_iff (G : SimpleGraph V) (u : V) (L : Finset ℕ) (s : Finset V) (n : ℕ)
    (r : Finset V) (d : ℕ) : (∃ t, Cut G u L s n r t ∧ t.card + d = n) ↔
      allowed G u L s n r d := by
  constructor
  · rintro ⟨t, ⟨hrs, ht, hp, hL, h1, h2⟩, he⟩
    have hcard : (range n \ t).card = d := by rw [card_sdiff_of_subset ht, card_range]; omega
    refine ⟨hrs, by omega, by simpa [show n - t.card = d by omega] using hp,
      by simpa [show n - t.card = d by omega] using hL, ?_, ?_⟩
    · simpa [show n - d = t.card by omega] using core_of_connected G u h1
    · exact hcard ▸ core_of_connected G u h2
  · rintro ⟨hrs, hd, hp, hL, h1, h2⟩
    let k := n - d
    have nk : n = k + d := by dsimp [k]; omega
    have make (a b : ℕ) (ha : a + k ≤ n) (hb : b + d ≤ n)
        (hcomp : range n \ Ico a (a + k) = Ico b (b + d))
        (hA : r.Nonempty → k > 0 → a = 0) (hB : (s \ r).Nonempty → d > 0 → b = 0) :
        ∃ t, Cut G u L s n r t ∧ t.card + d = n := by
      refine ⟨Ico a (a + k), ⟨hrs, fun i hi => mem_range.mpr ((mem_Ico.mp hi).2.trans_le ha),
        ?_, ?_, interval_connected G u r a k h1 hA, ?_⟩, by simp [nk]⟩
      · simpa [Nat.card_Ico, nk] using hp
      · simpa [Nat.card_Ico, nk] using hL
      · rw [hcomp]; exact interval_connected G u _ b d h2 hB
    by_cases hu : u ∈ r
    · apply make 0 k (by omega) (by omega) _ (by simp) (fun hn hpos => ?_)
      · ext i; simp; omega
      · exact ((mem_sdiff.mp (h2.2 hn hpos)).2 hu).elim
    · apply make d 0 (by omega) (by omega) _ (fun hn hpos => (hu (h1.2 hn hpos)).elim) (by simp)
      ext i; simp; omega

omit [DecidableEq V] in
/-- **Every connected survivor has a single interval of path labels.**
Let $S$ and $T$ be finite sets of core and path labels on the ray attached to $u$ in an undirected
simple graph $G$. If their induced graph is preconnected, $T$ is an interval of length $|T|$.
If any core vertices remain, that interval can be taken to start at zero. Otherwise translating
the interval yields an ordinary path with $|T|$ vertices, including the empty path.

Source: Dailly, Moncel and Parreau, [*Connected Subtraction Games on Subdivided Stars*](https://arxiv.org/abs/1807.10468v1), July 27, 2018, §2, proof of Theorem 1 (shape of followers); the interval assertion is proved here. -/
theorem interval_of_preconnected (G : SimpleGraph V) (u : V) (s : Finset V) (t : Finset ℕ)
    (h : ((graft G u).induce (live s t)).Preconnected) :
    ∃ b, t = Ico b (b + t.card) ∧ (s.Nonempty → b = 0) := by
  classical
  by_cases ht : t.Nonempty
  · let b := t.min' ht
    let e := t.max' ht
    have hb : b ∈ t := min'_mem ..
    have he : e ∈ t := max'_mem ..
    have cut (k : ℕ) (hk : k ∉ t) := (colour_test _ _).mp h
      (Sum.elim (fun _ => True) (fun j => j < k))
      (by
        rintro (x | i) hx (y | j) hy adj
        · rfl
        · obtain ⟨_, rfl⟩ := adj; change 0 ∈ t at hy; change True ↔ 0 < k
          have : k ≠ 0 := fun eq => hk (eq ▸ hy)
          exact iff_of_true trivial (by omega)
        · obtain ⟨_, rfl⟩ := adj; change 0 ∈ t at hx; change 0 < k ↔ True
          have : k ≠ 0 := fun eq => hk (eq ▸ hx)
          exact iff_of_true (by omega) trivial
        · change i ∈ t at hx; change j ∈ t at hy; change i < k ↔ j < k
          have hi : i ≠ k := fun eq => hk (eq ▸ hx)
          have hj : j ≠ k := fun eq => hk (eq ▸ hy)
          change i + 1 = j ∨ j + 1 = i at adj; omega)
    have eq : t = Ico b (e + 1) := by
      ext k; constructor
      · intro hk; exact mem_Ico.mpr ⟨min'_le t k hk, Nat.lt_succ_of_le (le_max' _ _ hk)⟩
      · intro hk; by_contra hn
        obtain ⟨hl, hh⟩ := mem_Ico.mp hk
        have hbe := cut k hn (.inr b) hb (.inr e) he
        change b < k ↔ e < k at hbe
        have := ne_of_mem_of_not_mem hb hn; omega
    have hcard := congrArg Finset.card eq
    rw [Nat.card_Ico] at hcard
    have hle := min'_le t e he
    refine ⟨b, by rwa [show b + t.card = e + 1 by omega], ?_⟩
    rintro ⟨x, hx⟩
    by_contra hn
    have hz : 0 ∉ t := fun hz => hn (Nat.eq_zero_of_le_zero (min'_le t 0 hz))
    exact (Nat.not_lt_zero b) ((cut 0 hz (.inl x) hx (.inr b) hb).mp trivial)
  · have eq := not_nonempty_iff_eq_empty.mp ht
    subst t; exact ⟨0, by simp, fun _ => rfl⟩

omit [DecidableEq V] in
private lemma bare_iso (G : SimpleGraph V) (u : V) (b n : ℕ) :
    Nonempty (pathGraph n ≃g (graft G u).induce (live ∅ (Ico b (b + n)))) := by
  let f (i : Fin n) : live (∅ : Finset V) (Ico b (b + n)) :=
    ⟨.inr (b + i.val), (show b + i.val ∈ Ico b (b + n) from
      mem_Ico.mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left i.isLt b⟩)⟩
  have bij : Function.Bijective f := by
    constructor
    · intro i j eq
      have e := congrArg Subtype.val eq
      change Sum.inr (b + i.val) = (Sum.inr (b + j.val) : V ⊕ ℕ) at e
      exact Fin.ext (Nat.add_left_cancel (Sum.inr.inj e))
    · rintro ⟨x | i, h⟩
      · exact (notMem_empty x h).elim
      · obtain ⟨lo, hi⟩ := mem_Ico.mp (show i ∈ Ico b (b + n) from h)
        exact ⟨⟨i - b, by omega⟩, Subtype.ext (congrArg Sum.inr (by omega : b + (i - b) = i))⟩
  refine ⟨{ toEquiv := Equiv.ofBijective f bij, map_rel_iff' := ?_ }⟩
  intro i j
  rw [pathGraph_adj]
  change (b + i.val + 1 = b + j.val ∨ b + j.val + 1 = b + i.val) ↔ _
  omega

omit [DecidableEq V] in
/-- **Reindexing the surviving path preserves the entire follower graph.**
For finite core and tail sets $S,T$ of a ray attached at a chosen vertex of a simple graph,
if the induced graph is preconnected, it is isomorphic to the board with the same core $S$ and
path labels starting at zero of length $|T|$. This includes an entirely detached path.

Source: Dailly, Moncel and Parreau, [*Connected Subtraction Games on Subdivided Stars*](https://arxiv.org/abs/1807.10468v1), July 27, 2018, §2, proof of Theorem 1; the follower isomorphism is proved here. -/
theorem follower_iso (G : SimpleGraph V) (u : V) (s : Finset V) (t : Finset ℕ)
    (h : ((graft G u).induce (live s t)).Preconnected) :
    Nonempty ((graft G u).induce (live s t) ≃g (graft G u).induce (live s (range t.card))) := by
  obtain ⟨b, ht, hb⟩ := interval_of_preconnected G u s t h
  by_cases hs : s.Nonempty
  · have eq : t = range t.card := by simpa [hb hs] using ht
    generalize t.card = k at eq ⊢
    rw [eq]; exact ⟨Iso.refl⟩
  · obtain rfl := not_nonempty_iff_eq_empty.mp hs
    have h0 : Ico 0 (0 + t.card) = range t.card := by simp
    obtain ⟨left⟩ := bare_iso G u b t.card
    obtain ⟨right⟩ := bare_iso G u 0 t.card
    exact ⟨(h0 ▸ right).comp (ht.symm ▸ left).symm⟩

/-- **Legal subtraction choices on the graph with a finite tail.**
For a finite core set $S$ in a simple graph $G$ with attachment vertex $u$, tail length $n$,
and finite set $L$ of natural sizes, record each legal cut by the surviving core set and the
number of tail vertices removed. Zero-size deletions are excluded even if zero belongs to $L$.

Source: Dailly, Moncel and Parreau, [*Connected Subtraction Games on Subdivided Stars*](https://arxiv.org/abs/1807.10468v1), July 27, 2018, §§1–2, Theorem 1; this finite move encoding is proved exact here. -/
noncomputable def choices (G : SimpleGraph V) (u : V) (L : Finset ℕ) (s : Finset V) (n : ℕ) :
    Finset (Finset V × ℕ) := by
  classical
  exact (s.powerset ×ˢ range (L.sup id + 1)).filter fun q =>
    ∃ t, Cut G u L s n q.1 t ∧ t.card + q.2 = n

private lemma choice_iff {G : SimpleGraph V} {u : V} {L : Finset ℕ} {s : Finset V} {n : ℕ}
    {q : Finset V × ℕ} : q ∈ choices G u L s n ↔ allowed G u L s n q.1 q.2 := by
  classical
  simp only [choices, mem_filter, mem_product, mem_powerset, mem_range, cut_iff]
  refine ⟨And.right, fun h => ⟨⟨h.1, ?_⟩, h⟩⟩
  have hb : (s \ q.1).card + q.2 ≤ L.sup id := le_sup (f := id) h.2.2.2.1
  omega

/-- **A follower key exists exactly when an actual connected cut realizes it.**
For finite core set $S$ with tail length $n$ at vertex $u$ of a simple graph, finite subtraction
set $L$ of natural sizes, surviving core $R$ and natural tail deletion count $d$, membership is
equivalent to existence of surviving tail labels $T$ realizing a legal cut with $|T|+d=n$.

Source: Dailly, Moncel and Parreau, [*Connected Subtraction Games on Subdivided Stars*](https://arxiv.org/abs/1807.10468v1), July 27, 2018, §2, Theorem 1; the finite key characterization is proved here. -/
theorem mem_choices {G : SimpleGraph V} {u : V} {L : Finset ℕ} {s r : Finset V} {n d : ℕ} :
    (r, d) ∈ choices G u L s n ↔ ∃ t, Cut G u L s n r t ∧ t.card + d = n :=
  choice_iff.trans (cut_iff ..).symm

/-- **Core connectivity and the attachment vertex characterize the legal keys.**
For a finite core $S$ with an $n$-vertex path at $u$ in a simple graph $G$ and a finite set
$L$ of allowed sizes, keep core $R$ and remove $d$ path vertices. This is possible precisely
when the sizes fit the board, the total deletion is positive and in $L$, both core parts are
preconnected, and each part using both core and path contains $u$.

Source: Dailly, Moncel and Parreau, [*Connected Subtraction Games on Subdivided Stars*](https://arxiv.org/abs/1807.10468v1), July 27, 2018, §2, proof of Theorem 1; the explicit cut test is proved here. -/
theorem choice_conditions {G : SimpleGraph V} {u : V} {L : Finset ℕ} {s r : Finset V} {n d : ℕ} :
    (r, d) ∈ choices G u L s n ↔ r ⊆ s ∧ d ≤ n ∧ 0 < (s \ r).card + d ∧ (s \ r).card + d ∈ L ∧
      ((G.induce (↑r : Set V)).Preconnected ∧ (r.Nonempty → 0 < n - d → u ∈ r)) ∧
      ((G.induce (↑(s \ r) : Set V)).Preconnected ∧ ((s \ r).Nonempty → 0 < d → u ∈ s \ r)) :=
  choice_iff

private lemma decreases {G : SimpleGraph V} {u : V} {L : Finset ℕ} {s : Finset V} {n : ℕ}
    {q : Finset V × ℕ} (h : q ∈ choices G u L s n) : q.1.card + (n - q.2) < s.card + n := by
  obtain ⟨hr, hd, hp, _⟩ := choice_iff.mp h
  rw [card_sdiff_of_subset hr] at hp
  have := card_le_card hr; omega

/-- **Grundy value from connected deletions.**
Given a finite allowed size set $L\subseteq\mathbb N$, a finite core vertex set $S$ in an
undirected graph $G$ rooted at $u$, and a tail of $n$ vertices, take the least excluded option
value for normal play. A follower keeps its actual core and its surviving path length; a detached
path has empty core. A position without legal positive deletions has value zero.

Source: Dailly, Moncel and Parreau, [*Connected Subtraction Games on Subdivided Stars*](https://arxiv.org/abs/1807.10468v1), July 27, 2018, §§1.1–1.2 and 2 (move rule and mex). -/
noncomputable def nimber (G : SimpleGraph V) (u : V) (L : Finset ℕ) (s : Finset V) (n : ℕ) : ℕ :=
  sInf {m | ∀ q (_hq : q ∈ choices G u L s n), nimber G u L q.1 (n - q.2) ≠ m}
termination_by s.card + n
decreasing_by exact decreases _hq

/-- **The mex ranges over actual connected cuts.**
For finite core set $S$ in a simple graph $G$ with a path of natural length $n$ at $u$, and a
finite set $L$ of natural subtraction sizes, the normal-play value is the least natural number
unequal to every legal follower value. A cut keeping core labels $R$ and tail labels $T$ gives
the follower with core $R$ and path length $|T|$, including a possible empty position.

Source: Dailly, Moncel and Parreau, [*Connected Subtraction Games on Subdivided Stars*](https://arxiv.org/abs/1807.10468v1), July 27, 2018, §§1.1–1.2, §2, Theorem 1 (mex on graph followers); the labelled-cut equation is proved here. -/
theorem nimber_eq_mex_cuts (G : SimpleGraph V) (u : V) (L : Finset ℕ) (s : Finset V) (n : ℕ) :
    nimber G u L s n = sInf {m | ∀ r t, Cut G u L s n r t → nimber G u L r t.card ≠ m} := by
  rw [nimber.eq_def]; congr 1; ext m
  constructor
  · intro H r t ht
    have hle : t.card ≤ n := (card_le_card ht.2.1).trans_eq (card_range n)
    have h := H (r, n - t.card) (mem_choices.mpr ⟨t, ht, by omega⟩)
    simpa only [show n - (n - t.card) = t.card by omega] using h
  · rintro H ⟨r, d⟩ hq
    obtain ⟨t, ht, he⟩ := mem_choices.mp hq
    simpa only [show n - d = t.card by omega] using H r t ht

private lemma bound (G : SimpleGraph V) (u : V) (L : Finset ℕ) (s : Finset V) (n : ℕ) :
    nimber G u L s n ≤ s.powerset.card * (L.sup id + 1) := by
  classical
  let opts := choices G u L s n
  let vals := opts.image (fun q => nimber G u L q.1 (n - q.2))
  obtain ⟨m, hm, hn⟩ := exists_mem_notMem_of_card_lt_card
    (show vals.card < (range (vals.card + 1)).card by simp)
  have hb : vals.card ≤ opts.card := card_image_le
  have hc : opts.card ≤ s.powerset.card * (L.sup id + 1) := by
    rw [← card_range (L.sup id + 1), ← card_product]
    exact card_le_card (filter_subset ..)
  have hlt := mem_range.mp hm
  apply le_trans _ (show m ≤ s.powerset.card * (L.sup id + 1) by omega)
  rw [nimber]; exact Nat.sInf_le (fun q hq eq => hn (mem_image.mpr ⟨q, hq, eq⟩))

private lemma same_choices (G : SimpleGraph V) (u : V) (L : Finset ℕ) (s : Finset V)
    {a b : ℕ} (ha : L.sup id < a) (hb : L.sup id < b) : choices G u L s a = choices G u L s b := by
  ext q
  simp only [choice_iff, allowed, Core]
  by_cases h : (s \ q.1).card + q.2 ∈ L
  · have hl : (s \ q.1).card + q.2 ≤ L.sup id := le_sup (f := id) h
    simp [h, show q.2 ≤ a by omega, show q.2 ≤ b by omega, show 0 < a - q.2 by omega,
      show 0 < b - q.2 by omega]
  · simp [h]

/-- **Appending a path yields ultimately periodic nimbers.**
Let $G$ be a finite connected undirected simple graph, $u$ a chosen vertex, and $L$ a finite
set of positive integers. Append $n$ new vertices in a path starting next to $u$. Each move
removes a connected induced set with cardinality in $L$ and leaves a connected graph or the
empty graph; inability to move loses. Every initial board is connected, and there exist
a threshold $N$ and period $p>0$ such that for every $n\ge N$ the Grundy values at lengths
$n$ and $n+p$ coincide.

Source: Antoine Dailly, Julien Moncel and Aline Parreau, [*Connected Subtraction Games on Subdivided Stars*](https://arxiv.org/abs/1807.10468v1), v1, July 27, 2018, §2, Theorem 1; [INTEGERS 19 (2019), G03](https://math.colgate.edu/~integers/tg3/tg3.pdf), §2, Theorem 1. -/
theorem ultimately_periodic [Fintype V] (G : SimpleGraph V) (u : V) (hG : G.Connected)
    (L : Finset ℕ) (hL : ∀ l ∈ L, 0 < l) :
    (∀ n, ((graft G u).induce (live univ (range n))).Connected) ∧
    ∃ N p : ℕ, 0 < p ∧ ∀ n ≥ N, nimber G u L univ (n + p) = nimber G u L univ n := by
  constructor
  · intro n
    let _ : Nonempty (live (univ : Finset V) (range n)) := ⟨⟨.inl u, mem_univ u⟩⟩
    refine ⟨?_⟩
    suffices hc : Core G u univ n by
      have eq : Ico 0 (0 + n) = range n := by simp
      exact eq ▸ interval_connected G u univ 0 n hc (by simp)
    refine ⟨?_, fun _ _ => mem_univ _⟩
    apply (colour_test _ _).mpr
    intro f he x _ y _
    have hp : (G.induce (Set.univ : Set V)).Preconnected := by
      exact (G.induceUnivIso.preconnected_iff).mpr hG.preconnected
    exact (colour_test _ _).mp hp f (fun a _ b _ ab => he a (mem_univ _) b (mem_univ _) ab)
      x trivial y trivial
  · classical
    -- Track every surviving core simultaneously: a core-only deletion keeps the same
    -- tail length, but goes to a strict subset. The window must cover the largest size.
    let M := L.sup id
    let B := 2 ^ Fintype.card V * (M + 1)
    let W (n : ℕ) (i : Fin (M + 1)) (s : Finset V) : Fin (B + 1) :=
      ⟨nimber G u L s (n + i.val), by
        have h := bound G u L s (n + i.val)
        rw [card_powerset] at h
        have hp : 2 ^ s.card ≤ 2 ^ Fintype.card V :=
          Nat.pow_le_pow_right (by decide) (card_le_univ s)
        exact Nat.lt_succ_of_le (h.trans (Nat.mul_le_mul_right _ hp))⟩
    obtain ⟨a, b, hab, hw⟩ : ∃ a b : ℕ, a < b ∧ W a = W b := by
      obtain ⟨a, b, h, e⟩ := Finite.exists_ne_map_eq_of_infinite W
      rcases lt_or_gt_of_ne h with h | h
      · exact ⟨a, b, h, e⟩
      · exact ⟨b, a, h, e.symm⟩
    have forward (j : ℕ) (s : Finset V) : nimber G u L s (a + j) = nimber G u L s (b + j) := by
      induction j using Nat.strong_induction_on generalizing s with
      | ind j ih =>
        by_cases hj : j < M + 1
        · exact congrArg Fin.val (congrFun (congrFun hw (⟨j, hj⟩ : Fin (M + 1))) s)
        induction s using Finset.strongInductionOn with
        | _ s inner =>
          rw [nimber.eq_def G u L s (a + j), nimber.eq_def G u L s (b + j)]
          congr 1; ext m
          have he := same_choices G u L s (a := a + j) (b := b + j) (by change M < _; omega)
            (by change M < _; omega)
          simp only [Set.mem_ofPred_eq, ← he]
          apply forall_congr'; intro q
          apply forall_congr'; intro hq
          obtain ⟨hr, _, _, hmem, _⟩ := choice_iff.mp hq
          have hp := hL _ hmem
          have hl : (s \ q.1).card + q.2 ≤ M := le_sup (f := id) hmem
          by_cases hd : q.2 = 0
          · rw [hd, Nat.sub_zero, Nat.sub_zero]
            have hlt : q.1 ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨hr, by
              intro eq; simp [eq, hd] at hp⟩
            rw [inner _ hlt]
          · rw [show a + j - q.2 = a + (j - q.2) by omega,
              show b + j - q.2 = b + (j - q.2) by omega,
              ih (j - q.2) (by omega) q.1]
    refine ⟨a, b - a, by omega, fun n hn => ?_⟩
    have h := forward (n - a) univ
    simpa [show a + (n - a) = n by omega, show b + (n - a) = n + (b - a) by omega] using h.symm

end MathlibExt.GameTheory.ConnectedSubtractionTail
