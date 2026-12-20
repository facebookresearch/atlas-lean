/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Alternating vertex naming with a free left opening

**Perfect matching characterizes a second-player win.**
Players extend a path through a finite bipartite graph, naming fresh left and right
vertices alternately. The first name is any left vertex; afterwards each name must be
adjacent to the preceding one. With equally large sides, a perfect matching lets the
second player force a win. Otherwise the first player can start at an unmatched left
vertex of a maximum matching and reply along its edges.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 3.5, p. 71, asks for the winner and hints at
an unmatched left opening in a maximum matching. The residual-matching strategy invariant,
finite forcing predicates and boundary statements are proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.VertexNaming

open Finset

variable {L R : Type*} [DecidableEq L] [DecidableEq R]

/-- **Matching on the available vertices.**
Let $A,B$ be finite sets of left and right labels with decidable equality and $E$ a
bipartite adjacency relation. A finite set $M$ of ordered pairs is a matching when its
members are edges between $A$ and $B$ and no two different members share either endpoint.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 3.5, p. 71, uses a matching in a bipartite
graph; its finite-edge representation on the remaining sets is defined here. -/
structure Matching (E : L → R → Prop) (A : Finset L) (B : Finset R)
    (M : Finset (L × R)) : Prop where
  valid : ∀ p ∈ M, p.1 ∈ A ∧ p.2 ∈ B ∧ E p.1 p.2
  left : Set.InjOn (Prod.fst : L × R → L) (M : Set (L × R))
  right : Set.InjOn (Prod.snd : L × R → R) (M : Set (L × R))

/-- **Maximum matching on a finite bipartite board.**
For finite left and right label sets $A,B$ with decidable equality and adjacency $E$, the
edge set $M$ is maximum if it is a matching and no other matching on these sets has more
edges. This is a cardinality condition, not just maximality under adding an edge.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 3.5, p. 71, suggests a maximum matching; this
cardinality predicate is used here. -/
abbrev Maximum (E : L → R → Prop) (A : Finset L) (B : Finset R) (M : Finset (L × R)) : Prop :=
  Matching E A B M ∧ ∀ N, Matching E A B N → N.card ≤ M.card

/-- **A perfect matching covers both sides.**
Given finite sets $A,B$ of left and right vertices with decidable equality and adjacency
$E$, a perfect matching exists if some matching has endpoint sets exactly $A$ and $B$.
For two empty sets the empty matching satisfies this definition.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 3.5, p. 71, asks about perfect matching. This
endpoint-image formulation and the empty case are included here. -/
def Perfect (E : L → R → Prop) (A : Finset L) (B : Finset R) : Prop :=
  ∃ M, Matching E A B M ∧ M.image Prod.fst = A ∧ M.image Prod.snd = B

/-- **First-player forcing play.**
With finite unused vertex sets $A,B$, decidable equality on their labels and adjacency $E$,
the first player can force a finite win if some allowed $x\in A$ leaves a winning first
turn after every fresh adjacent reply $y\in B$. Both named vertices are then unavailable,
and the next left name must be adjacent to $y$. With no right reply the chosen $x$ wins
immediately. For the initial move every left vertex is allowed.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 3.5, p. 71, specifies the alternating path rules.
The finite strategy tree with a restriction on the next name is defined here. -/
inductive FirstForces (E : L → R → Prop) : Finset L → Finset R → (L → Prop) → Prop
  | name {A B allow} (x : L) (fresh : x ∈ A) (ok : allow x)
      (reply : ∀ y ∈ B, E x y → FirstForces E (A.erase x) (B.erase y) (fun z => E z y)) :
      FirstForces E A B allow

/-- **Second-player forcing play.**
On finite unused sets $A,B$ with decidable label equality and adjacency $E$, for each
allowed left name $x\in A$ the second player must choose an adjacent unused $y\in B$.
The second player must again be able to force a finite win after deleting both names,
with the next left name restricted to neighbors of $y$. A stuck first player loses,
including when there is no initial left vertex. The two vertex types represent separate sides.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 3.5, p. 71, gives the move and loss rules.
The finite strategy tree and its vacuous case with no legal left move are defined here. -/
def SecondForces (E : L → R → Prop) (A : Finset L) (B : Finset R) (allow : L → Prop) : Prop :=
  ∀ x, (hx : x ∈ A) → allow x → ∃ y ∈ B, E x y ∧
    SecondForces E (A.erase x) (B.erase y) (fun z => E z y)
termination_by A.card
decreasing_by exact card_erase_lt_of_mem hx

variable {E : L → R → Prop} {A : Finset L} {B : Finset R} {M : Finset (L × R)}

private theorem incompatible {allow : L → Prop} (w : FirstForces E A B allow) :
    ¬ SecondForces E A B allow := by
  induction w with
  | name x fresh ok reply ih =>
    rw [SecondForces]; intro answer
    obtain ⟨y, hy, edge, next⟩ := answer x fresh ok
    exact ih y hy edge next

omit [DecidableEq L] [DecidableEq R] in
private theorem max_exists (E : L → R → Prop) (A : Finset L) (B : Finset R) :
    ∃ M, Maximum E A B M := by
  classical
  let space := (A ×ˢ B).powerset.filter (Matching E A B)
  have mem {N : Finset (L × R)} : N ∈ space ↔ Matching E A B N := by
    refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_powerset.mpr ?_, h⟩⟩
    intro p hp; exact mem_product.mpr ⟨(h.valid p hp).1,(h.valid p hp).2.1⟩
  have empty : Matching E A B ∅ := ⟨by simp, by simp, by simp⟩
  obtain ⟨M, hm, best⟩ := exists_max_image space Finset.card ⟨∅, mem.mpr empty⟩
  exact ⟨M, mem.mp hm, fun N hN => best N (mem.mpr hN)⟩

private theorem insert_inj {X Y : Type*} [DecidableEq X] (f : X → Y) {S : Finset X} {a : X}
    (inj : Set.InjOn f ↑S) (apart : ∀ b ∈ S, f b ≠ f a) : Set.InjOn f ↑(insert a S) := by
  intro p hp q hq eq
  rcases mem_insert.mp hp with rfl | h <;> rcases mem_insert.mp hq with rfl | h'
  · rfl
  · exact (apart _ h' eq.symm).elim
  · exact (apart _ h eq).elim
  · exact inj h h' eq

private theorem augment (h : Matching E A B M) {x : L} {y : R} (hx : x ∈ A) (hy : y ∈ B)
    (adj : E x y) (left : ∀ p ∈ M, p.1 ≠ x) (right : ∀ p ∈ M, p.2 ≠ y) :
    Matching E A B (insert (x, y) M) ∧ (insert (x, y) M).card = M.card + 1 := by
  refine ⟨⟨?_, insert_inj _ h.left left, insert_inj _ h.right right⟩, card_insert_of_notMem ?_⟩
  · intro p hp; rcases mem_insert.mp hp with rfl | old
    · exact ⟨hx, hy, adj⟩
    · exact h.valid _ old
  · exact fun hp => left (x, y) hp rfl

private theorem remove_edge (h : Matching E A B M) {x : L} {y : R} (e : (x, y) ∈ M) :
    Matching E (A.erase x) (B.erase y) (M.erase (x, y)) := by
  have sub := erase_subset (x, y) M
  refine ⟨?_, h.left.mono sub, h.right.mono sub⟩
  intro p hp
  have old := h.valid p (sub hp)
  exact ⟨mem_erase.mpr ⟨fun eq => (mem_erase.mp hp).1 (h.left (sub hp) e eq), old.1⟩,
    mem_erase.mpr ⟨fun eq => (mem_erase.mp hp).1 (h.right (sub hp) e eq), old.2.1⟩, old.2.2⟩

private theorem residual_cover (hm : Matching E A B M) (cover : M.image Prod.fst = A)
    {x : L} {y : R} (edge : (x, y) ∈ M) : (M.erase (x, y)).image Prod.fst = A.erase x := by
  have hx := (hm.valid _ edge).1
  apply eq_of_subset_of_card_le
  · intro z hz; obtain ⟨p, hp, rfl⟩ := mem_image.mp hz; exact ((remove_edge hm edge).valid p hp).1
  · rw [card_erase_of_mem hx, card_image_of_injOn (remove_edge hm edge).left,
      card_erase_of_mem edge, ← cover, card_image_of_injOn hm.left]

private theorem matched_response (h : Matching E A B M) (cover : M.image Prod.fst = A)
    (allow : L → Prop) : SecondForces E A B allow := by
  induction A using (measure (fun s : Finset L => s.card)).wf.induction generalizing B M allow with
  | h A ih =>
    rw [SecondForces]; intro x hx _
    obtain ⟨⟨_, y⟩, edge, rfl⟩ := mem_image.mp (cover ▸ hx)
    have valid := h.valid _ edge
    refine ⟨y, valid.2.1, valid.2.2, ih _ (card_erase_lt_of_mem hx) (remove_edge h edge) ?_ _⟩
    exact residual_cover h cover edge

-- If the new right vertex were exposed as well, the edge from the exposed left vertex
-- would increase the matching. Its mate is therefore the first player's next legal name.
private theorem exchange (max : Maximum E A B M) {x : L} (hx : x ∈ A)
    (free : x ∉ M.image Prod.fst) {y : R} (hy : y ∈ B) (adj : E x y) :
    ∃ a, (a, y) ∈ M ∧ a ∈ A.erase x ∧ E a y ∧
      Maximum E (A.erase x) (B.erase y) (M.erase (a, y)) ∧ a ∉ (M.erase (a, y)).image Prod.fst := by
  have lx (p : L × R) (hp : p ∈ M) : p.1 ≠ x := fun eq => free (mem_image.mpr ⟨p, hp, eq⟩)
  have mate : ∃ a, (a, y) ∈ M := by
    by_contra! no
    have ry (p : L × R) (hp : p ∈ M) : p.2 ≠ y := by
      rcases p with ⟨a, b⟩; rintro rfl; exact no a hp
    obtain ⟨extM, card⟩ := augment max.1 hx hy adj lx ry
    have := max.2 _ extM; omega
  obtain ⟨a, e⟩ := mate
  have he := max.1.valid _ e
  have sub := erase_subset (a, y) M
  have rm := remove_edge max.1 e
  refine ⟨a, e, mem_erase.mpr ⟨lx _ e, he.1⟩, he.2.2, ⟨?_, ?_⟩, ?_⟩
  · refine ⟨?_, rm.left, rm.right⟩; intro p hp
    have v := rm.valid p hp
    exact ⟨mem_erase.mpr ⟨lx p (sub hp), mem_of_mem_erase v.1⟩, v.2⟩
  · intro N hN
    -- Any larger residual matching would extend to a larger original one using (x,y).
    have whole : Matching E A B N := ⟨fun p hp => ⟨mem_of_mem_erase (hN.valid p hp).1,
      mem_of_mem_erase (hN.valid p hp).2.1,(hN.valid p hp).2.2⟩, hN.left, hN.right⟩
    obtain ⟨full, size⟩ := augment whole hx hy adj (fun p hp => (mem_erase.mp (hN.valid p hp).1).1)
      (fun p hp => (mem_erase.mp (hN.valid p hp).2.1).1)
    have upper := max.2 _ full
    have lower := card_erase_add_one e
    omega
  · rintro ha; obtain ⟨p, hp, eq⟩ := mem_image.mp ha
    exact (mem_erase.mp hp).1 (max.1.left (sub hp) e eq)

private theorem force_free (max : Maximum E A B M) {x : L} (hx : x ∈ A)
    (free : x ∉ M.image Prod.fst) (allow : L → Prop) (ok : allow x) : FirstForces E A B allow := by
  induction A using (measure (fun s : Finset L => s.card)).wf.induction
      generalizing B M x allow with
  | h A ih =>
    apply FirstForces.name x hx ok; intro y hy adj
    obtain ⟨a, _, ha, legal, smaller, exposed⟩ := exchange max hx free hy adj
    exact ih _ (card_erase_lt_of_mem hx) smaller ha exposed _ legal

/-- **Opening at a vertex exposed by a maximum matching wins.**
Let $M$ be a maximum matching on finite left and right sets $A,B$ with decidable label
equality. If $x\in A$ is unmatched, the first player can force a win even when required to
open at $x$. After any adjacent fresh right reply $y$, there is a matched partner $a$ of
$y$ at which the first player can continue and force a win. Thus alternate edges of the
resulting path are matching edges; the named $x,y$ cannot be reused. Isolated openings
win without a reply. The two sides need not have equal size for this statement.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 3.5, p. 71, hints at a maximum matching and
unmatched opening on the balanced graph. The mate replies, residual maximal cardinality
and finite win for these arbitrary remaining sets are proved here. -/
theorem exposed_opening (max : Maximum E A B M) {x : L} (hx : x ∈ A)
    (free : x ∉ M.image Prod.fst) : FirstForces E A B (· = x) ∧
    ∀ y ∈ B, E x y → ∃ a, (a, y) ∈ M ∧
      FirstForces E (A.erase x) (B.erase y) (fun z => E z y ∧ z = a) := by
  refine ⟨force_free max hx free _ rfl, ?_⟩
  intro y hy adj
  obtain ⟨a, edge, ha, legal, smaller, exposed⟩ := exchange max hx free hy adj
  exact ⟨a, edge, force_free smaller ha exposed _ ⟨legal, rfl⟩⟩

/-- **A matching covering the left side supplies a winning reply on every turn.**
Let $M$ be a matching in a bipartite graph with finite remaining sets $A,B$ and decidable
label equality. If every left vertex of $A$ occurs in $M$, then for any legal left name
$x$ its partner $y$ is available on the right. After naming $y$ the second player can force
a win against any subsequent path of fresh adjacent names. More generally, second wins
from these sets for any restriction on the next left name, even when the sizes differ.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 3.5, p. 71, asks for a second-player strategy
on a balanced graph with a perfect matching. The finite reply strategy under left-side
coverage alone and its arbitrary-continuation form are proved here. -/
theorem covered_replies (hm : Matching E A B M) (cover : M.image Prod.fst = A) (allow : L → Prop) :
    SecondForces E A B allow ∧ ∀ x ∈ A, ∃ y ∈ B, (x, y) ∈ M ∧ E x y ∧
      SecondForces E (A.erase x) (B.erase y) (fun z => E z y) := by
  refine ⟨matched_response hm cover allow, ?_⟩
  intro x hx
  obtain ⟨⟨_, y⟩, edge, rfl⟩ := mem_image.mp (cover ▸ hx)
  have v := hm.valid _ edge
  refine ⟨y, v.2.1, edge, v.2.2, matched_response (remove_edge hm edge) ?_ _⟩
  exact residual_cover hm cover edge

private theorem misses_left (h : Matching E A B M) (sizes : A.card = B.card)
    (no : ¬ Perfect E A B) :
    ∃ x ∈ A, x ∉ M.image Prod.fst := by
  apply Finset.not_subset.mp; intro cover
  have left : M.image Prod.fst = A := Subset.antisymm (fun x hx => by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx; exact (h.valid _ hp).1) cover
  have right : M.image Prod.snd ⊆ B := fun y hy => by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hy; exact (h.valid _ hp).2.1
  apply no; refine ⟨M, h, left, eq_of_subset_of_card_le right ?_⟩
  rw [← sizes, ← left, card_image_of_injOn h.left, card_image_of_injOn h.right]

/-- **A free winning opening exists on a balanced graph without a perfect matching.**
Suppose the finite left and right sets $A,B$ have the same size, their label types have
decidable equality, and the edge relation $E$ admits no matching covering both sides.
There exists a maximum matching $M$ and a left vertex $x\in A$ outside its endpoints such
that the first player wins even with $x$ prescribed as the initial name.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 3.5, p. 71, suggests this opening. The existence
of the exposed vertex and its forcing guarantee are proved here. -/
theorem exists_winning_opening (sizes : A.card = B.card) (no : ¬ Perfect E A B) :
    ∃ M, Maximum E A B M ∧ ∃ x ∈ A, x ∉ M.image Prod.fst ∧ FirstForces E A B (· = x) := by
  obtain ⟨M, hm⟩ := max_exists E A B
  obtain ⟨x, hx, free⟩ := misses_left hm.1 sizes no
  exact ⟨M, hm, x, hx, free,(exposed_opening hm hx free).1⟩

/-- **Winner of balanced bipartite vertex naming.**
For a bipartite graph $E$ on two finite sides with equal cardinality $n$ and decidable
equality of labels, the second player can force a win exactly when a perfect matching
exists. The first player, who may name any left vertex initially, can force a win exactly
when no such matching exists. The players alternate adjacent fresh names; inability to
name a vertex loses. For $n=0$ the first player is stuck and the empty matching is perfect.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 3.5, p. 71, asks for the two winning directions.
The equivalences for these strategy predicates and the empty-board case are proved here. -/
theorem winner_iff (sizes : A.card = B.card) :
    (SecondForces E A B (fun _ => True) ↔ Perfect E A B) ∧
    (FirstForces E A B (fun _ => True) ↔ ¬ Perfect E A B) := by
  have yes : Perfect E A B → SecondForces E A B (fun _ => True) := by
    rintro ⟨M, hm, left, _⟩; exact matched_response hm left _
  have no : ¬ Perfect E A B → FirstForces E A B (fun _ => True) := by
    intro no
    obtain ⟨M, hm⟩ := max_exists E A B
    obtain ⟨x, hx, free⟩ := misses_left hm.1 sizes no
    exact force_free hm hx free _ trivial
  exact ⟨⟨fun w => by_contra fun h => incompatible (no h) w, yes⟩,
    ⟨fun w h => incompatible w (yes h), no⟩⟩

end MathlibExt.GameTheory.VertexNaming
