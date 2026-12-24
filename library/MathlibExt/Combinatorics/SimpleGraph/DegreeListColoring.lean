/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.ListColoring
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import MathlibExt.Combinatorics.SimpleGraph.Brooks
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic.NormNum

/-!
# Degree-list coloring and Gallai trees

Degree lists need not all have the same size or use the same colors. A good block can be
colored last, after greedily coloring the vertices outside it. Conversely, at a separating
vertex, disjoint obstruction palettes can be joined while adding their degrees there.
-/
namespace SimpleGraph.DegreeList
open Finset
variable {V C : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Degree-list choosability.** For every assignment of finite lists to vertices, with
at least as many colors at a vertex as it has neighbors, there is a proper coloring using
one of its offered colors at each vertex. The size bound is local, not a uniform maximum.

Source: Cranston and Rabern, [*Beyond Degree Choosability*, Theorem A, pp. 1–2](https://arxiv.org/pdf/1511.00350v1#page=2), degree choosability. -/
@[expose] public def Choosable (G : SimpleGraph V) [DecidableRel G.Adj] := ∀ (C :
    Type) [DecidableEq C] (L : V → Finset C), (∀ v, G.degree v ≤ (L v).card) →
      ∃ f : G.Coloring C, ∀ v, f v ∈ L v

-- Every edge with its two ends and every singleton satisfies this condition; on a finite
-- graph the blocks are the inclusion-maximal such sets.
/-- **Nonseparable piece of the graph.** A finite set $S$ of vertices of a simple graph $G$
is a piece when $S$ is nonempty, any two vertices of $S$ are joined by a walk in the induced
subgraph $G[S]$, and for every $v \in S$ any two vertices of $S \setminus \{v\}$ are joined by a
walk in $G[S \setminus \{v\}]$.

Source: Cranston and Rabern, [§1, pp. 1–2](https://arxiv.org/pdf/1511.00350v1#page=1), blocks in the Gallai tree obstruction. -/
@[expose] public def Piece (G : SimpleGraph V) (S : Finset V) := S.Nonempty ∧ (G.induce (S :
    Set V)).Preconnected ∧ ∀ v ∈ S, (G.induce (↑(S.erase v) : Set V)).Preconnected

/-- **Exceptional block types.** A complete induced subgraph or an induced graph isomorphic
to a simple odd cycle. The singleton and two-vertex bridge are covered by the complete case.

Source: Cranston and Rabern, [Theorem A, pp. 1–2](https://arxiv.org/pdf/1511.00350v1#page=2), the two possible block types. -/
@[expose] public def Brick (G : SimpleGraph V) (S : Finset V) := (G.induce (S :
    Set V)) = ⊤ ∨ ∃ n : ℕ, Odd n ∧ Nonempty ((G.induce (S : Set V)) ≃g cycleGraph n)

/-- **Gallai tree block condition.** Call a finite set $S$ of vertices of a simple graph $G$
nonseparable when $S$ is nonempty, any two vertices of $S$ are joined by a walk in the induced
subgraph $G[S]$, and for every $v \in S$ any two vertices of $S \setminus \{v\}$ are joined by
a walk in $G[S \setminus \{v\}]$. The condition holds when every finite nonseparable vertex set
that lies in no strictly larger finite nonseparable vertex set induces a complete graph or an odd
cycle.

Source: Cranston and Rabern, [§1, pp. 1–2](https://arxiv.org/pdf/1511.00350v1#page=1), definition of a Gallai tree. -/
@[expose] public def Gallai (G : SimpleGraph V) := ∀ S : Finset V, Maximal (Piece G) S → Brick G S

private abbrev Linked (G : SimpleGraph V) (S : Finset V) := (G.induce (S : Set V)).Preconnected

private def nb (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) :=
    (G.neighborFinset x) ∩ S

private lemma nb_mem {S : Finset V} {x y : V} : y ∈ nb G S x ↔ G.Adj x y ∧ y ∈ S := by simp [nb]

private lemma deg_eq (S : Finset V) (x : ↥S) : (G.induce (S : Set V)).degree x =
    (nb G S x.val).card := by
  classical
  have eq := congrArg Finset.card (G.map_neighborFinset_induce (s := (S : Set V)) x)
  simp only [Finset.card_map, card_neighborFinset_eq_degree, Finset.toFinset_coe] at eq
  unfold nb; convert! eq using 1; unfold SimpleGraph.degree; congr 1; ext y; simp

private def On (G : SimpleGraph V) (S : Finset V) (L : V → Finset C) (f : V → C) :=
    (∀ v ∈ S, f v ∈ L v) ∧ ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f x ≠ f y

private def Enough (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (L : V → Finset C) :=
    ∀ v ∈ S, (nb G S v).card ≤ (L v).card

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma cross {S X : Finset V} (conn : Linked G S) (sub : X ⊆ S) (pos : X.Nonempty) (miss :
    ∃ v ∈ S, v ∉ X) : ∃ a ∈ X, ∃ b ∈ S, b ∉ X ∧ G.Adj a b := by
  classical
  by_contra! none; obtain ⟨u, hu⟩ := pos; obtain ⟨v, hv, out⟩ := miss
  have walk {a b : ↥S} (p : (G.induce (S : Set V)).Walk a b) (m : a.val ∈ X) : b.val ∈ X := by
    induction p with
    | nil => exact m
    | @cons a b c e _ ih =>
      apply ih; by_contra bad; exact none a.val m b.val b.property bad e
  exact out (walk (conn ⟨u, sub hu⟩ ⟨v, hv⟩).some hu)

private lemma greedy [Nonempty C] (S : Finset V) (L : V → Finset C) (room :
    ∀ T ⊆ S, T.Nonempty → ∃ v ∈ T, (nb G T v).card < (L v).card) : ∃ f, On G S L f := by
  classical
  by_cases non : S.Nonempty
  · obtain ⟨v, m, lt⟩ := room S Subset.rfl non
    obtain ⟨f, used, ok⟩ := greedy (S.erase v) L (fun T sub => room T (sub.trans (erase_subset ..)))
    have small := (card_image_le (s := nb G S v) (f := f)).trans_lt lt
    obtain ⟨c, lc, fresh⟩ := exists_mem_notMem_of_card_lt_card small
    let g (u : V) := if u = v then c else f u
    refine ⟨g, ?_, ?_⟩
    · intro x hx; by_cases eq : x = v; · subst x; simpa [g] using lc
      simpa [g, eq] using used x (mem_erase.mpr ⟨eq, hx⟩)
    · intro x hx y hy e; by_cases xv : x = v <;> by_cases yv : y = v
      · exact (e.ne (xv.trans yv.symm)).elim
      · subst x
        simp only [g, ite_true, ite_eq_right yv]
        intro eq; exact fresh (eq ▸ mem_image_of_mem f (nb_mem.mpr ⟨e, hy⟩))
      · subst y
        simp only [g, ite_true, ite_eq_right xv]
        intro eq; exact fresh (eq ▸ mem_image_of_mem f (nb_mem.mpr ⟨e.symm, hx⟩))
      · simpa [g, xv, yv] using ok x (mem_erase.mpr ⟨xv, hx⟩) y (mem_erase.mpr ⟨yv, hy⟩) e
  · refine ⟨fun _ => Classical.arbitrary C, ?_,
      ?_⟩ <;> simp [Finset.not_nonempty_iff_eq_empty.mp non]
termination_by S.card
decreasing_by exact card_erase_lt_of_mem m

private lemma strict_nb {S T : Finset V} (sub : T ⊆ S) {v w : V} (e : G.Adj v w) (m : w ∈ S)
    (out : w ∉ T) : (nb G T v).card < (nb G S v).card := by
  apply card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨fun x h => nb_mem.mpr ⟨(nb_mem.mp h).1, sub (nb_mem.mp h).2⟩, ?_⟩
  intro eq
  have inS : w ∈ nb G S v := nb_mem.mpr ⟨e, m⟩
  exact out (nb_mem.mp (eq.symm ▸ inS : w ∈ nb G T v)).2

private lemma slack [Nonempty C] (S : Finset V) (L : V → Finset C) (pre : Linked G S) (size :
    Enough G S L) {w : V} (hw : w ∈ S) (extra : (nb G S w).card < (L w).card) : ∃ f, On G S L f :=
      by
  classical
  apply greedy; intro T sub non; by_cases eq : T = S; · exact eq ▸ ⟨w, hw, extra⟩
  obtain ⟨a, ma, b, bs, out, e⟩ := cross pre sub non (by by_contra! h; exact eq (sub.antisymm h))
  exact ⟨a, ma, (strict_nb sub e bs out).trans_le (size a (sub ma))⟩

private lemma part_deg (S B : Finset V) (sub : B ⊆ S) (v : V) : (nb G (S \ B) v).card +
    (nb G B v).card = (nb G S v).card := by
  have eq : nb G (S \ B) v ∪ nb G B v = nb G S v := by
    ext x; simp only [mem_union, nb_mem, mem_sdiff]; have p : x ∈ B → x ∈ S := @sub x; tauto
  have dis : Disjoint (nb G (S \ B) v) (nb G B v) :=
    Finset.disjoint_left.mpr (fun _ m n => (mem_sdiff.mp (nb_mem.mp m).2).2 (nb_mem.mp n).2)
  rw [← eq, card_union_of_disjoint dis]

private def trim [DecidableEq C] (D : Finset V) (L : V → Finset C) (f : V → C) (v : V) := L v \
    (nb G D v).image f

private lemma trim_enough [DecidableEq C] {S B : Finset V} (sub : B ⊆ S) {L : V → Finset C}
    (size : Enough G S L) (f : V → C) : Enough G B (trim (G := G) (S \ B) L f) := by
  intro v m
  have big := size v (sub m)
  have sum := part_deg (G := G) S B sub v
  let F := (nb G (S \ B) v).image f
  have used : (L v ∩ F).card ≤ (nb G (S \ B) v).card :=
    (card_le_card inter_subset_right).trans card_image_le
  have split := card_sdiff_add_card_inter (L v) F; change _ ≤ (L v \ F).card; omega

private lemma merge_on [DecidableEq C] {S B : Finset V} {f g : V → C} {L : V → Finset C} (out :
    On G (S \ B) L f) (rest : On G B (trim (G := G) (S \ B) L f) g) : ∃ h, On G S L h := by
  let h (v : V) := if v ∈ B then g v else f v; refine ⟨h, ?_, ?_⟩
  · intro x mx; by_cases m : x ∈ B; · simpa [h, m] using (mem_sdiff.mp (rest.1 x m)).1
    simpa [h, m] using out.1 x (mem_sdiff.mpr ⟨mx, m⟩)
  · intro x hx y hy e
    have no {a b} (ab : G.Adj a b) (ma : a ∈ B) (mb : b ∈ S \ B) : g a ≠ f b :=
      fun eq => (mem_sdiff.mp (rest.1 a ma)).2 (eq ▸ mem_image_of_mem f (nb_mem.mpr ⟨ab, mb⟩))
    by_cases a : x ∈ B <;> by_cases b : y ∈ B <;> simp only [h, a, b, ite_true, ite_false]
    · exact rest.2 _ a _ b e
    · exact no e a (mem_sdiff.mpr ⟨hy, b⟩)
    · exact (no e.symm b (mem_sdiff.mpr ⟨hx, a⟩)).symm
    · exact out.2 _ (mem_sdiff.mpr ⟨hx, a⟩) _ (mem_sdiff.mpr ⟨hy, b⟩) e

private lemma unequal [Nonempty C] (S : Finset V) (piece : Piece G S) (L : V → Finset C) (size :
    Enough G S L) {u v : V} (mu : u ∈ S) (mv : v ∈ S) (uv : G.Adj u v) {c : C} (cu : c ∈ L u)
      (cv : c ∉ L v) : ∃ f, On G S L f := by
  classical
  let B := S.erase u; let f := fun _ : V => c; have D : S \ B = {u} := by ext x; simp [B]; grind
  have out : On G (S \ B) L f := by rw [D]; simp [On, f, cu]
  let K := trim (G := G) (S \ B) L f
  have size' := trim_enough (G := G) (B := B) (erase_subset ..) size f; have kept : K v = L v := by
    unfold K trim
    apply sdiff_eq_self_of_disjoint
    apply Finset.disjoint_left.mpr
    intro x good hit; obtain ⟨_, _, rfl⟩ := mem_image.mp hit; exact cv good
  have less := strict_nb (G := G) (S := S) (T := B) (erase_subset ..) uv.symm mu (notMem_erase u S)
  have extra : (nb G B v).card < (K v).card := kept ▸ less.trans_le (size v mv)
  obtain ⟨g, hg⟩ := slack B K (piece.2.2 u mu) size' (mem_erase.mpr ⟨uv.ne.symm, mv⟩) extra
  exact merge_on out hg

private lemma color_piece [Nonempty C] (S : Finset V) (piece : Piece G S) (good : ¬Brick G S)
    (L : V → Finset C) (size : Enough G S L) : ∃ f, On G S L f := by
  classical
  by_cases slackV : ∃ v ∈ S, (nb G S v).card < (L v).card
  · obtain ⟨v, m, lt⟩ := slackV; exact slack S L piece.2.1 size m lt
  -- Differing lists give a precolored vertex whose color is absent across an edge.
  by_cases diff : ∃ u ∈ S, ∃ v ∈ S, G.Adj u v ∧ ∃ c ∈ L u, c ∉ L v
  · obtain ⟨u, mu, v, mv, uv, c, cu, cv⟩ := diff; exact unequal S piece L size mu mv uv cu cv
  obtain ⟨r, mr⟩ := piece.1
  let J := G.induce (S : Set V)
  let K := L r; have step {a b : ↥S} (e : J.Adj a b) : L a = L b := by
    apply Finset.Subset.antisymm <;> intro c m <;> by_contra out
    · exact diff ⟨a, a.property, b, b.property, e, c, m, out⟩
    · exact diff ⟨b, b.property, a, a.property, e.symm, c, m, out⟩
  have fixed (x : ↥S) : L x = K := by
    obtain ⟨p⟩ := piece.2.1 x ⟨r, mr⟩; have go {i j : ↥S} (w : J.Walk i j) : L i = L j := by
      induction w with
      | nil => rfl
      | cons e _ ih => exact (step e).trans ih
    exact go p
  have val (x : ↥S) : J.degree x = K.card := by
    rw [deg_eq, ← fixed x]
    exact (size _ x.property).antisymm (le_of_not_gt (fun h => slackV ⟨x, x.property, h⟩))
  let _ : Nonempty ↥(S : Set V) := ⟨⟨r, mr⟩⟩
  have conn : J.Connected := ⟨piece.2.1⟩
  have notTop : ¬Nonempty (J ≃g (⊤ : SimpleGraph ↥S)) := by
    rintro ⟨e⟩
    apply good
    left
    ext a b
    exact ⟨fun h => h.ne, fun ne => e.map_rel_iff.mp (show e a ≠ e b from
      fun eq => ne (e.injective eq))⟩
  obtain ⟨f, hf⟩ := MathlibExt.Combinatorics.SimpleGraph.BrooksWanted.brooks J K.card conn
    (fun x => (val x).le) ⟨⟨r, mr⟩, val _⟩ notTop (fun n odd eq => good (.inr ⟨n, odd, eq⟩))
  let code := K.equivFin.symm
  let h (x : V) := if m : x ∈ S then (code (f ⟨x, m⟩)).val else Classical.arbitrary C
  refine ⟨h, ?_, ?_⟩
  · intro x m; rw [show L x = K from fixed ⟨x, m⟩]; simp [h, m]
  · intro x mx y my e
    simp only [h, dite_eq_left mx, dite_eq_left my]
    intro eq; exact hf (show J.Adj ⟨x, mx⟩ ⟨y, my⟩ from e) (code.injective (Subtype.ext eq))

private lemma extend_good [Nonempty C] {S B : Finset V} (pre : Linked G S) (sub : B ⊆ S) (piece :
    Piece G B) (good : ¬Brick G B) (L : V → Finset C) (size : Enough G S L) : ∃ f, On G S L f := by
  classical
  obtain ⟨r, mr⟩ := piece.1; obtain ⟨f, out⟩ := greedy (G := G) (S \ B) L (by
    intro T inc non
    have sub' : T ⊆ S := inc.trans sdiff_subset
    obtain ⟨a, ma, b, mb, eout, edge⟩ := cross pre sub' non ⟨r, sub mr, fun m => (mem_sdiff.mp
      (inc m)).2 mr⟩
    exact ⟨a, ma, (strict_nb sub' edge mb eout).trans_le (size a (sub' ma))⟩)
  obtain ⟨g, rest⟩ := color_piece B piece good _ (trim_enough sub size f); exact merge_on out rest

private def Across (G : SimpleGraph V) (S : Finset V) := ∀ X ⊆ S, X.Nonempty →
    (∃ y ∈ S, y ∉ X) → ∃ a ∈ X, ∃ b ∈ S, b ∉ X ∧ G.Adj a b

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma linked_of_cross {S : Finset V} (h : Across G S) : Linked G S := by
  classical
  intro a b
  by_contra no
  let J := G.induce (S : Set V); let X := S.filter (fun y => ∃ m : y ∈ S, J.Reachable a ⟨y, m⟩)
  have start : a.val ∈ X := mem_filter.mpr ⟨a.property, a.property, Reachable.rfl⟩
  have out : b.val ∉ X := fun m => by obtain ⟨_, p⟩ := (mem_filter.mp m).2; exact no p
  obtain ⟨u, um, v, vm, miss, e⟩ := h X (filter_subset ..) ⟨a, start⟩ ⟨b, b.property, out⟩
  obtain ⟨mu, p⟩ := (mem_filter.mp um).2
  exact miss (mem_filter.mpr ⟨vm, vm, p.trans (show J.Adj ⟨u, mu⟩ ⟨v, vm⟩ from e).reachable⟩)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma rooted_link {z : V} {S : Finset V} (h :
    ∀ X ⊆ S, X.Nonempty → z ∉ X → ∃ a ∈ X, ∃ b ∈ S, b ∉ X ∧ G.Adj a b) : Linked G S := by
  classical
  apply linked_of_cross; intro X sub ne miss; by_cases mem : z ∈ X
  · obtain ⟨a, ma, na⟩ := miss
    obtain ⟨u, m, v, mv, nv, e⟩ := h (S \ X) sdiff_subset ⟨a, mem_sdiff.mpr ⟨ma, na⟩⟩
      (fun v => (mem_sdiff.mp v).2 mem)
    refine ⟨v, ?_, u, (mem_sdiff.mp m).1, (mem_sdiff.mp m).2, e.symm⟩
    by_contra no; exact nv (mem_sdiff.mpr ⟨mv, no⟩)
  · exact h X sub ne mem

omit [Fintype V] [DecidableRel G.Adj] in
private lemma split_at {S : Finset V} (pre : Linked G S) {z : V} (mz : z ∈ S) (cut : ¬Linked G
    (S.erase z)) : ∃ A B : Finset V, A ∪ B = S ∧ A ∩ B = {z} ∧ A.card < S.card ∧ B.card < S.card ∧
      Linked G A ∧ Linked G B ∧ (∀ x ∈ A, x ≠ z → ∀ y ∈ B, y ≠ z → ¬G.Adj x y) := by
  classical
  have nope : ¬Across G (S.erase z) := fun h => cut (linked_of_cross h)
  unfold Across at nope; push Not at nope; obtain ⟨X, inc, ne, ⟨v, mv, out⟩, no⟩ := nope
  let A := insert z X
  let B := S \ X
  have noZ : z ∉ X := fun m => notMem_erase z S (inc m)
  have subX : X ⊆ S := inc.trans (erase_subset ..)
  have subA : A ⊆ S := insert_subset mz subX
  have za : z ∈ A := mem_insert_self ..; have zb : z ∈ B := mem_sdiff.mpr ⟨mz, noZ⟩
  have union : A ∪ B = S := by
    ext x; simp only [A, B, mem_union, mem_insert, mem_sdiff]; have hi := @subX x; grind
  have both {x} : x ∈ A → x ∈ B → x = z := fun m n => (mem_insert.mp m).resolve_right
    (mem_sdiff.mp n).2
  have sep (x : V) (hx : x ∈ A) (xz : x ≠ z) (y : V) (hy : y ∈ B) (yz : y ≠ z) : ¬G.Adj x y :=
    no x ((mem_insert.mp hx).resolve_left xz) y (mem_erase.mpr ⟨yz, (mem_sdiff.mp hy).1⟩)
      (mem_sdiff.mp hy).2
  have half (U T : Finset V) (hu : z ∈ U) (ht : U ∪ T = S) (closed : ∀ x ∈ U, x ≠ z →
    ∀ y ∈ T, y ≠ z → ¬G.Adj x y) : Linked G U := by
    apply rooted_link (z := z)
    intro D sub non miss
    obtain ⟨a, ma, b, mb, nb, e⟩ := cross pre (sub.trans (ht ▸ subset_union_left)) non ⟨z, mz, miss⟩
    refine ⟨a, ma, b, ?_, nb, e⟩
    by_contra bad
    exact closed a (sub ma) (fun eq => miss (eq ▸ ma)) b ((mem_union.mp
      (ht.symm ▸ mb)).resolve_left bad) (fun eq => bad (eq ▸ hu)) e
  refine ⟨A, B, union, ?_, ?_, ?_, half A B za union sep, half B A zb
    ((union_comm ..).trans union) (fun x hx xz y hy yz e => sep y hy yz x hx xz e.symm), sep⟩
  · ext x
    simp only [mem_inter, mem_singleton]; exact ⟨fun m => both m.1 m.2, fun eq => eq ▸ ⟨za, zb⟩⟩
  · apply card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨subA, ?_⟩
    intro eq
    have va : v ∈ A := eq.symm ▸ mem_of_mem_erase mv
    exact (mem_insert.mp va).elim (ne_of_mem_erase mv) out
  · apply card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨sdiff_subset, ?_⟩
    intro eq
    obtain ⟨x, m⟩ := ne; have inside : x ∈ B := eq.symm ▸ subX m; exact (mem_sdiff.mp inside).2 m

omit [Fintype V] [DecidableRel G.Adj] in
private lemma side_of_piece {S A B : Finset V} {z : V} (union : A ∪ B = S) (sep :
    ∀ x ∈ A, x ≠ z → ∀ y ∈ B, y ≠ z → ¬G.Adj x y) (za : z ∈ A) (zb : z ∈ B) {U : Finset V}
      (s : U ⊆ S) (p : Piece G U) : U ⊆ A ∨ U ⊆ B := by
  classical
  by_contra! bad
  obtain ⟨v, mv, va⟩ := Finset.not_subset.mp bad.1; obtain ⟨u, mu, ub⟩ := Finset.not_subset.mp bad.2
  have cover {x} (m : x ∈ U) := mem_union.mp (union.symm ▸ s m)
  let D := U.erase z; have pre : Linked G D := by
    by_cases m : z ∈ U
    · exact p.2.2 _ m
    · simpa [D, erase_eq_of_notMem m] using p.2.1
  have um : u ∈ D := mem_erase.mpr ⟨fun e => ub (e ▸ zb), mu⟩
  have vm : v ∈ D := mem_erase.mpr ⟨fun e => va (e ▸ za), mv⟩
  obtain ⟨a, ma, b, mb, nb, e⟩ := cross pre (inter_subset_left (s₂ :=
    A)) ⟨u, mem_inter.mpr ⟨um, (cover mu).resolve_right ub⟩⟩ ⟨v, vm, fun m => va (mem_inter.mp m).2⟩
  obtain ⟨da, aa⟩ := mem_inter.mp ma
  exact sep a aa (ne_of_mem_erase da) b ((cover (mem_of_mem_erase mb)).resolve_left (fun h => nb
    (mem_inter.mpr ⟨mb, h⟩))) (ne_of_mem_erase mb) e

private def Bad (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) := ∃ L : V → Finset ℕ,
    (∀ v ∈ S, (L v).card = (nb G S v).card) ∧ ¬∃ f, On G S L f

private lemma uniform_bad (S : Finset V) (k : ℕ) (reg : ∀ x : ↥S, (G.induce (S :
    Set V)).degree x = k) (no : ¬(G.induce (S : Set V)).Colorable k) : Bad G S := by
  refine ⟨fun _ => range k, ?_, ?_⟩
  · intro v h; rw [card_range, ← deg_eq S ⟨v, h⟩, reg]
  · rintro ⟨f, used, ok⟩
    apply no
    exact ⟨Coloring.mk (fun x => ⟨f x, mem_range.mp (used _ x.property)⟩) (fun
      {x y} e eq => ok x x.property y y.property e (congrArg Fin.val eq))⟩

private lemma brick_bad (S : Finset V) (non : S.Nonempty) (brick : Brick G S) : Bad G S := by
  classical
  let J := G.induce (S : Set V)
  have n : 0 < S.card := card_pos.mpr non
  have card : Fintype.card ↥(S : Set V) = S.card := Fintype.card_coe S
  have complete (eq : J = ⊤) : Bad G S := by
    apply uniform_bad S (S.card - 1)
    · intro x
      change J.degree x = _
      have h := J.degree_eq_card_sub_one x
      rw [card] at h; apply h.mpr; intro y ne; rw [eq]; exact ne
    · intro col
      have inequality := col.chromaticNumber_le
      change J.chromaticNumber ≤ _ at inequality
      rw [eq, chromaticNumber_top, card] at inequality; have : S.card ≤ S.card - 1 := by
        exact_mod_cast inequality
      omega
  rcases brick with eq | ⟨k, odd, ⟨e⟩⟩; · exact complete eq
  by_cases small : k < 3
  · have one : k = 1 := by rcases odd with ⟨j, h⟩; omega
    have eqCard := Fintype.card_congr e.toEquiv
    rw [Fintype.card_fin, one] at eqCard
    have _ : Subsingleton ↥(S : Set V) := Fintype.card_le_one_iff_subsingleton.mp eqCard.le
    apply complete; ext x y; simp [Subsingleton.elim x y]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩; apply uniform_bad S 2
    · intro x; rw [← e.degree_eq x, cycleGraph_degree_three_le]
    · intro h
      have t := ((colorable_congr e).mp h).chromaticNumber_le
      rw [chromaticNumber_cycleGraph_of_odd _ (by omega) odd] at t; norm_num at t

private lemma join_bad {S A B : Finset V} {z : V} (union : A ∪ B = S) (both : A ∩ B = {z}) (sep :
    ∀ x ∈ A, x ≠ z → ∀ y ∈ B, y ≠ z → ¬G.Adj x y) (ba : Bad G A) (bb : Bad G B) : Bad G S := by
  classical
  obtain ⟨L, sizeL, noL⟩ := ba
  obtain ⟨R, sizeR, noR⟩ := bb
  have meet {v : V} (ma : v ∈ A) (mb : v ∈ B) : v = z :=
    mem_singleton.mp (both ▸ mem_inter.mpr ⟨ma, mb⟩ : v ∈ {z})
  have zm : z ∈ A ∩ B := both.symm ▸ mem_singleton_self z; obtain ⟨za, zb⟩ := mem_inter.mp zm
  -- Even and odd tags keep all obstruction palettes disjoint across the split.
  let P (v : V) := (L v).image (fun c => 2 * c)
  let Q (v : V) := (R v).image (fun c => 2 * c + 1)
  let K (v : V) := (if v ∈ A then P v else ∅) ∪ (if v ∈ B then Q v else ∅)
  have pc (v : V) : (P v).card = (L v).card := card_image_of_injective _ (fun a b h =>
    by change 2 * a = 2 * b at h; omega)
  have qc (v : V) : (Q v).card = (R v).card := card_image_of_injective _ (fun a b h =>
    by change 2 * a + 1 = 2 * b + 1 at h; omega)
  have dis (v : V) : Disjoint (P v) (Q v) := by
    apply Finset.disjoint_left.mpr; rintro _ a b
    obtain ⟨i, _, hi⟩ := mem_image.mp a; obtain ⟨j, _, hj⟩ := mem_image.mp b; omega
  have combine (v : V) : nb G S v = nb G A v ∪ nb G B v := by
    ext x; simp only [nb_mem, mem_union, ← union]; tauto
  have opp {v : V} (m : v ∈ A) (n : v ∉ B) : nb G B v ⊆ nb G A v := by
    intro x hx; obtain ⟨e, xb⟩ := nb_mem.mp hx; by_cases eq : x = z
    · exact nb_mem.mpr ⟨e, eq ▸ za⟩
    · exact (sep v m (fun t => n (t ▸ zb)) x xb eq e).elim
  have opp' {v : V} (m : v ∈ B) (n : v ∉ A) : nb G A v ⊆ nb G B v := by
    intro x hx; obtain ⟨e, xa⟩ := nb_mem.mp hx; by_cases eq : x = z
    · exact nb_mem.mpr ⟨e, eq ▸ zb⟩
    · exact (sep x xa eq v m (fun t => n (t ▸ za)) e.symm).elim
  refine ⟨K, ?_, ?_⟩
  · intro v m; rw [combine]; by_cases a : v ∈ A <;> by_cases b : v ∈ B
    · have nd : Disjoint (nb G A v) (nb G B v) := Finset.disjoint_left.mpr (fun x ma mb =>
        (nb_mem.mp ma).1.ne ((meet a b).trans (meet (nb_mem.mp ma).2 (nb_mem.mp mb).2).symm))
      simp only [K, ite_eq_left a, ite_eq_left b, card_union_of_disjoint (dis v), pc, qc,
        sizeL _ a, sizeR _ b, card_union_of_disjoint nd]
    · simp [K, a, b, union_eq_left.mpr (opp a b), pc, sizeL _ a]
    · simp [K, a, b, union_eq_right.mpr (opp' b a), qc, sizeR _ b]
    · exact ((mem_union.mp (union.symm ▸ m)).elim a b).elim
  · rintro ⟨f, used, ok⟩
    have inK {v} (m : v ∈ A ∪ B) := used v (union ▸ m)
    have zv := inK (mem_union_left B za)
    simp only [K, ite_eq_left za, ite_eq_left zb, mem_union] at zv
    rcases zv with inP | inQ
    · have lift (v : V) (m : v ∈ A) : f v ∈ P v := by
        by_cases eq : v = z
        · subst v; exact inP
        · have out : v ∉ B := fun b => eq (meet m b)
          simpa [K, m, out] using inK (mem_union_left B m)
      apply noL; refine ⟨fun v => f v/2, ?_, ?_⟩
      · intro v m; obtain ⟨c, mem, eq⟩ := mem_image.mp (lift v m); simpa [← eq] using mem
      · intro x mx y my e eq
        obtain ⟨i, _, hi⟩ := mem_image.mp (lift x mx)
        obtain ⟨j, _, hj⟩ := mem_image.mp (lift y my)
        apply ok x (union ▸ mem_union_left B mx) y (union ▸ mem_union_left B my) e
        change f x/2 = f y/2 at eq; omega
    · have lift (v : V) (m : v ∈ B) : f v ∈ Q v := by
        by_cases eq : v = z
        · subst v; exact inQ
        · have out : v ∉ A := fun a => eq (meet a m)
          simpa [K, m, out] using inK (mem_union_right A m)
      apply noR; refine ⟨fun v => f v/2, ?_, ?_⟩
      · intro v m; obtain ⟨c, mem, eq⟩ := mem_image.mp (lift v m); have he : f v/2 = c := by omega
        change f v/2 ∈ R v; rw [he]; exact mem
      · intro x mx y my e eq
        obtain ⟨i, _, hi⟩ := mem_image.mp (lift x mx)
        obtain ⟨j, _, hj⟩ := mem_image.mp (lift y my)
        apply ok x (union ▸ mem_union_right A mx) y (union ▸ mem_union_right A my) e
        change f x/2 = f y/2 at eq; omega

private def AllBricks (G : SimpleGraph V) (S : Finset V) := ∀ U, Maximal
    (fun T => Piece G T ∧ T ⊆ S) U → Brick G U

omit [Fintype V] [DecidableRel G.Adj] in
private lemma inherited {A B S : Finset V} {z : V} (union : A ∪ B = S) (both : A ∩ B = {z})
    (sep : ∀ x ∈ A, x ≠ z → ∀ y ∈ B, y ≠ z → ¬G.Adj x y) (all : AllBricks G S) : AllBricks G A := by
  have mz : z ∈ A ∩ B := both.symm ▸ mem_singleton_self z; obtain ⟨za, zb⟩ := mem_inter.mp mz
  intro U hu; by_cases only : U ⊆ {z}
  · left
    have single (x : ↥(U : Set V)) : x.val = z := mem_singleton.mp (only x.property)
    ext x y; have eq : x = y := Subtype.ext ((single x).trans (single y).symm); subst y; simp
  · apply all U
    refine ⟨⟨hu.1.1, hu.1.2.trans (union ▸ subset_union_left)⟩, ?_⟩
    intro T prop inc; rcases side_of_piece union sep za zb prop.2 prop.1 with left | right
    · exact hu.2 ⟨prop.1, left⟩ inc
    · exfalso; apply only; intro x mx; rw [← both]; exact mem_inter.mpr ⟨hu.1.2 mx, right (inc mx)⟩

private lemma obstruction (S : Finset V) (non : S.Nonempty) (pre : Linked G S) (all :
    AllBricks G S) : Bad G S := by
  classical
  by_cases piece : Piece G S
  · apply brick_bad S non (all S ⟨⟨piece, Subset.rfl⟩, fun T h _ => h.2⟩)
  have split : ∃ z ∈ S, ¬Linked G (S.erase z) := by by_contra! no; exact piece ⟨non, pre, no⟩
  obtain ⟨z, member, cut⟩ := split
  obtain ⟨A, B, union, both, ltA, ltB, pa, pb, sep⟩ := split_at pre member cut
  have mz : z ∈ A ∩ B := both.symm ▸ mem_singleton_self z; obtain ⟨za, zb⟩ := mem_inter.mp mz
  have ba := obstruction A ⟨z, za⟩ pa (inherited union both sep all)
  have bb := obstruction B ⟨z, zb⟩ pb (inherited ((union_comm ..).trans union)
    ((inter_comm ..).trans both) (fun x hx xz y hy yz e => sep y hy yz x hx xz e.symm) all)
  exact join_bad union both sep ba bb
termination_by S.card

omit [DecidableRel G.Adj] in
private lemma all_univ : AllBricks G univ ↔ Gallai G := by simp [AllBricks, Gallai]

omit [DecidableEq V] [DecidableRel G.Adj] in
private lemma univ_pre (conn : G.Connected) : Linked G univ := by
  intro a b
  obtain ⟨p⟩ := conn a.val b.val
  exact (p.induce (↑(univ : Finset V) : Set V) (fun _ _ => mem_univ _)).reachable

-- At a cut vertex the two obstructing palettes are tagged disjointly and united; for an
-- isolated vertex the obstruction is the empty list.
/-- **Gallai trees are not degree-choosable.** Let $G$ be a finite connected simple graph in
which every block (inclusion-maximal nonseparable vertex set) induces a complete graph or an
odd cycle. Then there are lists $L(v)$ of natural numbers with $|L(v)| = \deg_G(v)$ for every
vertex $v$ such that $G$ has no proper coloring $f$ with $f(v) \in L(v)$ for all $v$.

Source: Cranston and Rabern, [discussion following Theorem A, p. 2](https://arxiv.org/pdf/1511.00350v1#page=2), the Gallai-tree obstruction. -/
public theorem bad_lists (conn : G.Connected) (blocks : Gallai G) : ∃ L : V → Finset ℕ, (∀ v,
    (L v).card = G.degree v) ∧ ¬∃ f : G.Coloring ℕ, ∀ v, f v ∈ L v := by
  classical
  let _ := conn.nonempty
  obtain ⟨L, size, no⟩ := obstruction univ univ_nonempty (univ_pre conn) (all_univ.mpr blocks)
  refine ⟨L, fun v => ?_, ?_⟩
  · simpa [nb] using size v (mem_univ _)
  · rintro ⟨f, used⟩; exact no ⟨f, fun v _ => used v, fun x _ y _ e => f.valid e⟩

/-- **Coloring from degree lists when an ordinary block is nonexceptional.** In a finite
connected graph, a block other than a clique or odd cycle suffices. The conclusion gives
a proper coloring from the original lists, not a coloring with one extra color or a single
shared palette. In fact the proof needs only a nonseparable induced piece of that type.

Source: Cranston and Rabern, [Theorem A, pp. 1–2](https://arxiv.org/pdf/1511.00350v1#page=2), the degree-choosability theorem of Erdős–Rubin–Taylor and Borodin. -/
public theorem color_of_piece {B : Finset V} (conn : G.Connected) (block : Piece G B) (good :
    ¬Brick G B) (L : V → Finset C) (size : ∀ v, G.degree v ≤
      (L v).card) : ∃ f : G.Coloring C, ∀ v, f v ∈ L v := by
  classical
  have hasEdge : ∃ x y : ↥(B : Set V), (G.induce (B : Set V)).Adj x y := by
    by_contra! no; apply good; left; ext x y; constructor
    · intro h; exact h.ne
    · intro ne; obtain ⟨p⟩ := block.2.1 x y; cases p with
      | nil => exact (ne rfl).elim
      | cons e _ => exact (no _ _ e).elim
  obtain ⟨x, y, e⟩ := hasEdge
  have pos := (degree_pos_iff_exists_adj (G := G) (v := x.val)).mpr ⟨y.val, e⟩
  obtain ⟨c, _⟩ := card_pos.mp (pos.trans_le (size x.val)); let _ : Nonempty C := ⟨c⟩
  have adequate : Enough G univ L := by intro v _; simpa [nb] using size v
  obtain ⟨f, used, ok⟩ := extend_good (univ_pre conn) (subset_univ _) block good L adequate
  exact ⟨Coloring.mk f (fun {x y} => ok x (mem_univ _) y (mem_univ _)), fun v => used _
    (mem_univ _)⟩

/-- **Erdős–Rubin–Taylor–Borodin degree-choosability criterion.** A finite connected
simple graph is colorable from every assignment of degree-sized (or larger) lists exactly
when not all of its blocks are complete graphs or odd cycles. Blocks refer to inclusion-
maximal connected induced sets that remain preconnected on each single-vertex deletion.

Source: Cranston and Rabern, [Theorem A and the following discussion, pp. 1–2](https://arxiv.org/pdf/1511.00350v1#page=2), both directions for ordinary list coloring. -/
public theorem choosable_iff (conn : G.Connected) : Choosable G ↔ ¬Gallai G := by
  classical
  constructor
  · intro possible bad
    obtain ⟨L, size, no⟩ := bad_lists conn bad; exact no (possible ℕ L (fun v => (size v).ge))
  · intro good C _ L size
    unfold Gallai at good
    push Not at good; obtain ⟨B, b, maxBad⟩ := good; exact color_of_piece conn b.1 maxBad L size

end SimpleGraph.DegreeList
