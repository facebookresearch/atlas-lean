/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Even kernels in the feedback game

A finite set of edge labels carries unordered endpoints. Deletion removes the traversed label,
not every edge with the same endpoints. This matters for a cycle of length two in a toroidal
grid. The start vertex remains distinguished even after the token has left it.

Source: Naoki Matsumoto and Atsuki Nagao, [*Feedback game on Eulerian graphs*](https://arxiv.org/abs/2002.09570v1), arXiv v1, February 21, 2020, Definition 1, §3, Definition 5 and Lemma 7, and §5, Definition 14 and Theorem 15; *Thai Journal of Mathematics* 21 (2023), 751–768. Lemma 7 is attributed there to Fraenkel, Scheinerman and Ullman.
-/

@[expose] public section

namespace MathlibExt.GameTheory.FeedbackEvenKernel

open Finset SimpleGraph
open scoped Sym2

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-- **Return or isolation ends a traversal immediately.**
On a finite set of surviving undirected edge labels with endpoint map $p$, a move landing at
$v$ ends the game if $v$ is the distinguished start $s$ or no remaining edge leaves $v$.
This test is for a landing, not for the initial placement.

Source: Matsumoto and Nagao, [*Feedback game on Eulerian graphs*](https://arxiv.org/abs/2002.09570v1), February 21, 2020, §1, Definition 1 (both winning conditions). -/
def Finishes (p : E → Sym2 V) (s : V) (F : Finset E) (v : V) : Prop :=
  v = s ∨ ¬ ∃ f ∈ F, ∃ w, p f = s(v, w)

/-- **The next player can win an active feedback position.**
Given finitely many remaining undirected edge labels $F$, their endpoints $p$, start $s$ and
token $v$, choose a surviving incident edge, cross to its other endpoint, and erase that edge.
The mover wins on return or isolation, or by leaving a nonwinning active position. No legal
move loses. In particular the initial token at $s$ has not yet made a winning return.

Source: Matsumoto and Nagao, [*Feedback game on Eulerian graphs*](https://arxiv.org/abs/2002.09570v1), February 21, 2020, §1, Definition 1; finite winning recursion and no-move convention used here. -/
def Wins (p : E → Sym2 V) (s : V) (F : Finset E) (v : V) : Prop :=
  ∃ e, ∃ _he : e ∈ F, ∃ w, p e = s(v, w) ∧
    (Finishes p s (F.erase e) w ∨ ¬ Wins p s (F.erase e) w)
termination_by F.card
decreasing_by exact card_erase_lt_of_mem _he

/-- **Kernel edges at a vertex.**
For a finite set $F$ of undirected edge labels with endpoints $p$, vertex $w$, and finite
vertex set $K$, keep each label joining $w$ to a vertex of $K$. Parallel labels count separately.

Source: Matsumoto and Nagao, [*Feedback game on Eulerian graphs*](https://arxiv.org/abs/2002.09570v1), February 21, 2020, §3, Definitions 5–6 (incidence with the kernel); labelled counts are used here. -/
def intoKernel (p : E → Sym2 V) (F : Finset E) (w : V) (K : Finset V) : Finset E :=
  F.filter fun e => ∃ x ∈ K, p e = s(w, x)

/-- **An independent kernel with even incident multiplicities.**
For a finite undirected edge board $F$ with endpoints $p$ and start $s$, the finite set $K$
contains $s$, has no internal edge, and every outside vertex has an even number of incident
edges into $K$, possibly zero. On simple graphs this counts distinct neighbors.

Source: Matsumoto and Nagao, [*Feedback game on Eulerian graphs*](https://arxiv.org/abs/2002.09570v1), February 21, 2020, §3, Definition 5 (simple-graph neighbor criterion); the edge-multiplicity version is used here for parallel edges. -/
def Kernel (p : E → Sym2 V) (s : V) (F : Finset E) (K : Finset V) : Prop :=
  s ∈ K ∧ (∀ e ∈ F, ∀ x ∈ K, ∀ y ∈ K, p e ≠ s(x, y)) ∧
    ∀ w ∉ K, Even (intoKernel p F w K).card

omit [DecidableEq E] [DecidableEq V] in
private lemma affected {p : E → Sym2 V} {K : Finset V} {e : E} {w x q : V}
    (hx : x ∈ K) (hq : q ∉ K) (he : p e = s(w, x)) :
    (∃ z ∈ K, p e = s(q, z)) ↔ q = w := by
  rw [he]
  constructor
  · rintro ⟨z, _, h⟩
    rcases Sym2.eq_iff.mp h with h | h
    · exact h.1.symm
    · exact (hq (h.2 ▸ hx)).elim
  · rintro rfl; exact ⟨_, hx, rfl⟩

/-- **Every move out of the kernel admits a legal return to the kernel.**
Let $K$ be an edge-count even kernel containing the start $s$ on a finite undirected labelled
board $F$. For any active token $x\in K$ and any traversal $e$ from $x$ to $w$, that move
cannot finish the game. There is a distinct surviving edge from $w$ to some $y\in K$; deleting
both used edges leaves $K$ an even kernel. The reply may itself win immediately.

Source: Matsumoto and Nagao, [*Feedback game on Eulerian graphs*](https://arxiv.org/abs/2002.09570v1), February 21, 2020, §3, Lemma 7; explicit reply and residual invariant proved here. -/
theorem kernel_reply {p : E → Sym2 V} {s x w : V} {F : Finset E} {K : Finset V}
    (h : Kernel p s F K) (hx : x ∈ K) {e : E} (he : e ∈ F) (step : p e = s(x, w)) :
    ¬ Finishes p s (F.erase e) w ∧ ∃ f ∈ F.erase e, ∃ y ∈ K, p f = s(w, y) ∧
      Kernel p s ((F.erase e).erase f) K := by
  have hw : w ∉ K := fun h' => h.2.1 e he x hx w h' step
  have rev : p e = s(w, x) := step.trans Sym2.eq_swap
  have a : e ∈ intoKernel p F w K := mem_filter.mpr ⟨he, x, hx, rev⟩
  have ev := Nat.even_iff.mp (h.2.2 w hw)
  obtain ⟨f, hf, hne⟩ := (intoKernel p F w K).exists_mem_ne (by
    have := card_pos.mpr ⟨e, a⟩; omega) e
  obtain ⟨hfF, y, hy, hfstep⟩ := mem_filter.mp hf
  have legal := mem_erase.mpr ⟨hne, hfF⟩
  refine ⟨fun hfin => hfin.elim (fun eq => hw (eq ▸ h.1)) (fun hi => hi ⟨f, legal, y, hfstep⟩),
    f, legal, y, hy, hfstep, h.1, fun g hg => h.2.1 g ((mem_erase.mp (mem_erase.mp hg).2).2), ?_⟩
  intro q hq
  simp only [intoKernel, filter_erase]
  change Even (((intoKernel p F q K).erase e).erase f).card
  by_cases eq : q = w
  · subst q
    have ha := card_erase_add_one a
    have hb := card_erase_add_one (mem_erase.mpr ⟨hne, hf⟩)
    rw [Nat.even_iff]; omega
  · have ha : e ∉ intoKernel p F q K := fun hm =>
      eq ((affected hx hq rev).mp (mem_filter.mp hm).2)
    have hb : f ∉ intoKernel p F q K := fun hm =>
      eq ((affected hy hq hfstep).mp (mem_filter.mp hm).2)
    rw [erase_eq_of_notMem ha, erase_eq_of_notMem hb]; exact h.2.2 q hq

/-- **Starting an active turn inside an even kernel is losing.**
For a finite board of undirected edge labels with endpoint map $p$ and fixed start $s$, let
$K$ contain $s$, be independent, and have even incidence from every outside vertex (counting
labels). If the current token is any $x$ in $K$ and play is active, its next player cannot win.
This applies at initial placement and to residual boards; no move at all is a loss.

Source: Matsumoto and Nagao, [*Feedback game on Eulerian graphs*](https://arxiv.org/abs/2002.09570v1), February 21, 2020, §3, Lemma 7 (initial simple-graph position); the residual labelled version is proved here. -/
theorem losing_on_kernel {p : E → Sym2 V} {s : V} {K : Finset V} (F : Finset E)
    (h : Kernel p s F K) (x : V) (hx : x ∈ K) : ¬ Wins p s F x := by
  rw [Wins.eq_def]
  rintro ⟨e, he, w, step, finish | next⟩
  · exact (kernel_reply h hx he step).1 finish
  · obtain ⟨f, hf, y, hy, hfy, h'⟩ := (kernel_reply h hx he step).2
    apply next
    rw [Wins.eq_def]
    exact ⟨f, hf, y, hfy, Or.inr (losing_on_kernel _ h' y hy)⟩
termination_by F.card
decreasing_by exact (card_erase_lt_of_mem hf).trans (card_erase_lt_of_mem he)

/-- **An even kernel gives the second player the feedback game.**
Let $G$ be a finite undirected simple graph, $s$ the starting token, and $K$ a finite independent
vertex set containing $s$. Suppose each vertex outside $K$ has evenly many neighbors in $K$.
Then the first player cannot win: the second player can answer back into $K$. No Eulerian
hypothesis is required; disconnected components not containing $s$ are immaterial. At an
isolated initial vertex the player to move loses without any traversal.

Source: Naoki Matsumoto and Atsuki Nagao, [*Feedback game on Eulerian graphs*](https://arxiv.org/abs/2002.09570v1), v1, February 21, 2020, §3, Lemma 7 and Definition 5 (connected graph); disconnected boards are included here. -/
theorem even_kernel_second [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : V) (K : Finset V) (hs : s ∈ K) (hind : ∀ x ∈ K, ∀ y ∈ K, ¬ G.Adj x y)
    (hev : ∀ w ∉ K, Even (K.filter (G.Adj w)).card) : ¬ Wins id s G.edgeFinset s := by
  apply losing_on_kernel _ _ s hs
  refine ⟨hs, ?_, ?_⟩
  · rintro e he x hx y hy eq; change e = s(x, y) at eq; subst e
    exact hind x hx y hy (G.mem_edgeSet.mp (mem_edgeFinset.mp he))
  · intro w hw
    have eq : intoKernel id G.edgeFinset w K = (K.filter (G.Adj w)).image (fun x => s(w, x)) := by
      ext e
      constructor
      · rintro hm; obtain ⟨he, x, hx, rfl⟩ := mem_filter.mp hm
        exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, G.mem_edgeSet.mp (mem_edgeFinset.mp he)⟩, rfl⟩
      · intro hm; obtain ⟨x, hh, rfl⟩ := mem_image.mp hm
        obtain ⟨hx, hadj⟩ := mem_filter.mp hh
        exact mem_filter.mpr ⟨mem_edgeFinset.mpr (G.mem_edgeSet.mpr hadj), x, hx, rfl⟩
    rw [eq, card_image_of_injective _ (fun _ _ h => Sym2.congr_right.mp h)]
    exact hev w hw

private abbrev axis {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (a w : A) (K : Finset A) := univ.filter fun z => ∃ v ∈ K, s(z, z + a) = s(w, v)

-- For a fixed axis, the two potential labels are based at the token and at its predecessor.
-- They remain distinct when the step has order two, even though the destinations coincide.
private lemma axis_count {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (a w : A) (ha : a ≠ 0) (K : Finset A) : (axis a w K).card =
    (if w + a ∈ K then 1 else 0) + (if w - a ∈ K then 1 else 0) := by
  let P := ({w} : Finset A).filter fun _ => w + a ∈ K
  let N := ({w - a} : Finset A).filter fun _ => w - a ∈ K
  have eq : axis a w K = P ∪ N := by
    ext z
    simp only [axis, P, N, mem_filter, mem_univ, true_and, mem_union, mem_singleton]
    constructor
    · rintro ⟨v, hv, h⟩
      rcases Sym2.eq_iff.mp h with hz | hz
      · exact Or.inl ⟨hz.1, by rwa [← hz.1, hz.2]⟩
      · have e : z = w - a := eq_sub_iff_add_eq.mpr hz.2
        exact Or.inr ⟨e, by rwa [← e, hz.1]⟩
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
      · exact ⟨_, h, rfl⟩
      · exact ⟨_, h, Sym2.eq_iff.mpr (Or.inr ⟨rfl, sub_add_cancel ..⟩)⟩
  have dis : Disjoint P N := by
    apply Finset.disjoint_left.mpr
    intro z h₁ h₂
    obtain rfl := mem_singleton.mp (mem_filter.mp h₁).1
    exact ha (sub_eq_self.mp (mem_singleton.mp (mem_filter.mp h₂).1).symm)
  rw [eq, card_union_of_disjoint dis]
  by_cases hp : w + a ∈ K <;> by_cases hn : w - a ∈ K <;> simp [P, N, hp, hn]

/-- **Undirected edge labels of the Cartesian product of two cycles.**
For cyclic coordinates modulo $m, n$ (cycle lengths at least two in the torus theorem), a
horizontal label at $z$ joins it to $z+(1, 0)$, and a vertical label joins it to $z+(0, 1)$.
Every label is playable in either direction. A length-two factor contributes two parallel
edges, so a torus vertex has four incident labels also in this boundary case.

Source: Matsumoto and Nagao, [*Feedback game on Eulerian graphs*](https://arxiv.org/abs/2002.09570v1), February 21, 2020, §5, Definition 14 (cyclic Cartesian grid and four-regular convention). -/
def torusEnds (m n : ℕ) : (ZMod m × ZMod n) ⊕ (ZMod m × ZMod n) → Sym2 (ZMod m × ZMod n)
  | .inl z => s(z, z + (1, 0))
  | .inr z => s(z, z + (0, 1))

/-- **A residue class supplies an even kernel through every prescribed torus vertex.**
For cycle lengths $m, n\ge2$ with $\gcd(m, n)>1$, and any start $s$ in their finite Cartesian
product, an independent set containing $s$ receives even edge incidence from each outside
vertex. Distinct parallel labels are counted when a factor has length two.

Source: Matsumoto and Nagao, [*Feedback game on Eulerian graphs*](https://arxiv.org/abs/2002.09570v1), February 21, 2020, §5, proof of Theorem 15 (diagonal kernel); modular construction for an arbitrary start proved here. -/
theorem torus_has_kernel {m n : ℕ} [NeZero m] [NeZero n] (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hg : 1 < m.gcd n) (s : ZMod m × ZMod n) : ∃ K, Kernel (torusEnds m n) s univ K := by
  let c := m.gcd n
  let _ : Nontrivial (ZMod c) := ZMod.nontrivial_iff.mpr (by dsimp [c]; omega)
  let _ : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr (by omega)
  let _ : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  let X := ZMod.castHom (Nat.gcd_dvd_left m n) (ZMod c)
  let Y := ZMod.castHom (Nat.gcd_dvd_right m n) (ZMod c)
  let level (z : ZMod m × ZMod n) := X z.1 + Y z.2
  let K := univ.filter fun z => level z = level s
  let h : ZMod m × ZMod n := (1, 0)
  let v : ZMod m × ZMod n := (0, 1)
  have hne : h ≠ 0 := fun eq => one_ne_zero (congrArg Prod.fst eq : (1 : ZMod m) = 0)
  have vne : v ≠ 0 := fun eq => one_ne_zero (congrArg Prod.snd eq : (1 : ZMod n) = 0)
  have east (z) : level (z + h) = level z + 1 := by simp [level, h]; abel
  have north (z) : level (z + v) = level z + 1 := by simp [level, v, add_assoc]
  have west (z) : level (z - h) = level z - 1 := by simp [level, h]; abel
  have south (z) : level (z - v) = level z - 1 := by simp [level, v]; abel
  have hK : s ∈ K := mem_filter.mpr ⟨mem_univ _, rfl⟩
  refine ⟨K, hK, ?_, ?_⟩
  · have sep {z z' : ZMod m × ZMod n} (he : level z' = level z + 1)
        (hz : z ∈ K) (hz' : z' ∈ K) : False := by
      have h1 := (mem_filter.mp hz).2
      have h2 := (mem_filter.mp hz').2
      have hh : level s + 1 = level s + 0 := by rw [add_zero, ← h1, ← he, h2, h1]
      exact one_ne_zero (add_left_cancel hh)
    rintro (z | z) _ x hx y hy eq
    · rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact sep (east _) hx hy
      · exact sep (east _) hy hx
    · rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact sep (north _) hx hy
      · exact sep (north _) hy hx
  · intro w _
    have eq : intoKernel (torusEnds m n) univ w K = (axis h w K).disjSum (axis v w K) := by
      ext e; cases e <;> simp [intoKernel, axis, torusEnds, h, v]
    rw [eq, card_disjSum]
    have same : (axis h w K).card = (axis v w K).card := by
      rw [axis_count h w hne, axis_count v w vne]
      simp only [K, mem_filter, mem_univ, true_and, east, north, west, south]
    rw [same]; exact Even.add_self _
/-- **A common cycle divisor gives a second-player win on the torus.**
Let $m, n\ge2$ be integers with $\gcd(m, n)>1$. On the finite product of undirected cycles of
these lengths, from any specified starting vertex $s$, the first player has no winning feedback
strategy. All edge labels are initially available, including both edges of a length-two cycle.

Source: Naoki Matsumoto and Atsuki Nagao, [*Feedback game on Eulerian graphs*](https://arxiv.org/abs/2002.09570v1), v1, February 21, 2020, §5, Definition 14 and Theorem 15; the translated modular kernel is constructed here. -/
theorem torus_second {m n : ℕ} [NeZero m] [NeZero n] (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hg : 1 < m.gcd n) (s : ZMod m × ZMod n) : ¬ Wins (torusEnds m n) s univ s := by
  obtain ⟨K, h⟩ := torus_has_kernel hm hn hg s
  exact losing_on_kernel _ h s h.1

end MathlibExt.GameTheory.FeedbackEvenKernel
