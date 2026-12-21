/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Push
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.List.OfFn

/-!
# Folkman's chromatic bound

For a vertex set $U$, the hypothesis is $|S|-2\alpha(S)\le k$ for every $S\subseteq U$, where
$\alpha(S)$ is the independence number of the induced subgraph on $S$. The proof assumes a
counterexample on $U$ of minimum size: for every graph on the same ambient vertex type, every
smaller vertex set $W$, and every bound $b$ valid on all subsets of $W$, the induced subgraph
on $W$ is $(b+2)$-colourable.

The proof excludes induced diamonds and induced even cycles, then extends a colouring across a
maximum clique or a shortest odd cycle. The palette counts in terms of $k$ are derived here:
`paint_outside` colours the rest of $U$ with at most $k+1$ colours, and `no_insulated` uses
the spare colour in the $k+2$ palette for vertices whose colours conflict with the clique or cycle.

On a nonempty induced subgraph with $h$ vertices and independence number $\alpha$, the
existence of at most $k$ deletions leaving a half-stable graph is equivalent to $h-2\alpha\le k$.
The deletion set can depend on the induced subgraph. Deleting at most $k$ vertices need not,
in general, suffice to make the whole graph bipartite.

Source: M. Bonamy et al., *Revisiting a theorem by Folkman on graph colouring*,
[Theorem 1.3, Proposition 1.4 and §2, pp. 3–7](https://arxiv.org/pdf/1907.11429v2#page=3),
for the theorem and the structural proof.
For the distinction from deletion to a bipartite graph, see
[Question 1.2 and Figure 1, p. 2](https://arxiv.org/pdf/1907.11429v2#page=2).
-/

namespace MathlibExt.GraphTheory.Folkman
open Finset

private def Stable {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ¬ G.Adj x y

private def Good {V : Type*} (G : SimpleGraph V) (U : Finset V) (k : ℕ) : Prop :=
  ∀ S ⊆ U, ∃ I ⊆ S, Stable G I ∧ S.card ≤ 2 * I.card + k

private def Paint {V : Type*} (G : SimpleGraph V) (U : Finset V) (q : ℕ) : Prop :=
  ∃ f : V → ℕ, (∀ x ∈ U, f x < q) ∧
    ∀ ⦃x⦄, x ∈ U → ∀ ⦃y⦄, y ∈ U → G.Adj x y → f x ≠ f y

private structure Minimal {V : Type*} (G : SimpleGraph V) (U : Finset V) (k : ℕ) : Prop where
  good : Good G U k
  bad : ¬ Paint G U (k + 2)
  smaller : ∀ H : SimpleGraph V, ∀ W : Finset V, W.card < U.card →
    ∀ b, Good H W b → Paint H W (b + 2)

variable {V : Type*} {G : SimpleGraph V}

private lemma stable_sub {A B : Finset V} (h : Stable G B) (sub : A ⊆ B) : Stable G A :=
  fun _ hx _ hy => h (sub hx) (sub hy)

private noncomputable abbrev alpha (G : SimpleGraph V) (S : Finset V) : ℕ :=
  (G.induce (S : Set V)).indepNum

private lemma le_alpha {I S : Finset V} (sub : I ⊆ S) (st : Stable G I) : I.card ≤ alpha G S := by
  classical
  let J := I.subtype (· ∈ S)
  have stable : (G.induce (S : Set V)).IsIndepSet (J : Set S) :=
    fun _ hx _ hy _ => st (mem_subtype.mp hx) (mem_subtype.mp hy)
  have eqn : J.card = I.card := by
    simpa only [card_map] using congrArg card (subtype_map_of_mem (s := I) (p := (· ∈ S))
      (fun _ h => sub h))
  exact eqn ▸ stable.card_le_indepNum

private lemma alpha_spec (G : SimpleGraph V) (S : Finset V) :
    ∃ I ⊆ S, Stable G I ∧ I.card = alpha G S := by
  classical
  obtain ⟨J, hJ⟩ := (G.induce (S : Set V)).exists_isNIndepSet_indepNum
  refine ⟨J.map (Function.Embedding.subtype _), fun _ h => property_of_mem_map_subtype _ h, ?_,
    (card_map _).trans hJ.card_eq⟩
  intro _ hx _ hy edge
  obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
  exact hJ.isIndepSet ha hb (fun eq => edge.ne (congrArg Subtype.val eq)) edge

private lemma good_iff {S : Finset V} {k : ℕ} :
    Good G S k ↔ ∀ T ⊆ S, T.card ≤ 2 * alpha G T + k := by
  constructor
  · intro good T sub; obtain ⟨I, hs, st, bd⟩ := good T sub; have := le_alpha hs st; omega
  · intro good T sub; obtain ⟨I, si, st, eqn⟩ := alpha_spec G T
    exact ⟨I, si, st, eqn ▸ good T sub⟩

private lemma alpha_mono {A B : Finset V} (sub : A ⊆ B) : alpha G A ≤ alpha G B := by
  obtain ⟨I, hi, st, sz⟩ := alpha_spec G A; exact sz ▸ le_alpha (hi.trans sub) st

private lemma good_sub {A B : Finset V} {k : ℕ} (g : Good G B k) (sub : A ⊆ B) : Good G A k :=
  fun S hs => g S (hs.trans sub)

private lemma stable_iff {A : Finset V} : Stable G A ↔ G.IsIndepSet (A : Set V) := by
  constructor
  · intro h x hx y hy _; exact h hx hy
  · intro h x hx y hy e; exact h hx hy e.ne e

-- Hajnal's inequality: intersecting a family of maximum stable sets loses no more
-- vertices than taking their union gains. In particular a strict majority has a common vertex.
private lemma core_vertex (G : SimpleGraph V) (U : Finset V) (h : U.card < 2 * alpha G U) :
    ∃ w ∈ U, ∀ I ⊆ U, Stable G I → I.card = alpha G U → w ∈ I := by
  classical
  obtain ⟨I₀, s₀, st₀, sz₀⟩ := alpha_spec G U
  let F := U.powerset.filter fun I => Stable G I ∧ I.card = alpha G U
  have aux (T : Finset (Finset V)) (sub : T ⊆ F) :
      ∃ C W : Finset V, C ⊆ U ∧ W ⊆ U ∧ (∀ x ∈ C, ∀ y ∈ W, ¬ G.Adj x y) ∧ Stable G C ∧
        2 * alpha G U ≤ C.card + W.card ∧ ∀ I ∈ T, C ⊆ I := by
    induction T using Finset.induction_on with
    | empty => exact ⟨I₀, I₀, s₀, s₀, fun _ hx _ hy => st₀ hx hy, st₀, by omega, by simp⟩
    | @insert I T off ih =>
      obtain ⟨C, W, cu, wu, apart, stC, size, core⟩ := ih (fun _ hx => sub (mem_insert_of_mem hx))
      obtain ⟨su, st, sz⟩ := mem_filter.mp (sub (mem_insert_self I T))
      have iu := mem_powerset.mp su
      let A := (I ∩ W) ∪ (C \ I)
      have bound : A.card ≤ alpha G U := by
        apply le_alpha (union_subset ((inter_subset_left).trans iu) (sdiff_subset.trans cu))
        intro x hx y hy e
        rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
        · exact st (mem_inter.mp hx).1 (mem_inter.mp hy).1 e
        · exact apart y (mem_sdiff.mp hy).1 x (mem_inter.mp hx).2 e.symm
        · exact apart x (mem_sdiff.mp hx).1 y (mem_inter.mp hy).2 e
        · exact stC (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 e
      have dis : Disjoint (I ∩ W) (C \ I) := disjoint_left.mpr fun _ h₁ h₂ =>
        (mem_sdiff.mp h₂).2 (mem_inter.mp h₁).1
      change ((I ∩ W) ∪ (C \ I)).card ≤ _ at bound; rw [card_union_of_disjoint dis] at bound
      refine ⟨C ∩ I, I ∪ W, inter_subset_left.trans cu, union_subset iu wu, ?_,
        stable_sub stC inter_subset_left, ?_, ?_⟩
      · intro x hx y hy
        rcases mem_union.mp hy with hy | hy
        · exact st (mem_inter.mp hx).2 hy
        · exact apart x (mem_inter.mp hx).1 y hy
      · have := card_union_add_card_inter I W; have := card_sdiff_add_card_inter C I; omega
      · intro J hJ; rcases mem_insert.mp hJ with rfl | mem
        · exact inter_subset_right
        · exact inter_subset_left.trans (core J mem)
  obtain ⟨C, W, cu, wu, _, _, size, core⟩ := aux F Subset.rfl
  have pos : 0 < C.card := by have := card_le_card wu; omega
  obtain ⟨w, hw⟩ := card_pos.mp pos
  exact ⟨w, cu hw, fun I sub st sz => core I (mem_filter.mpr ⟨mem_powerset.mpr sub, st, sz⟩) hw⟩

-- A disjoint block whose deficit is at least one pays for one fewer color outside it.
private lemma paint_outside [DecidableEq V] {U B : Finset V} {k : ℕ} (m : Minimal G U k)
    (bu : B ⊆ U)
    (loss : 2 * alpha G B < B.card) : Paint G (U \ B) (k + 1) := by
  classical
  have pos : 0 < k := by have := good_iff.mp m.good B bu; omega
  have shrink : (U \ B).card < U.card := by
    rw [card_sdiff_of_subset bu]; have := card_le_card bu; omega
  rw [show k + 1 = (k - 1) + 2 by omega]; apply m.smaller G _ shrink
  intro S sub
  have dis : Disjoint S B := disjoint_left.mpr fun _ hx => (mem_sdiff.mp (sub hx)).2
  obtain ⟨I, hi, st, bd⟩ := m.good (S ∪ B) (union_subset (sub.trans sdiff_subset) bu)
  have cut : I \ B ⊆ S := by
    intro x hx
    exact (mem_union.mp (hi (mem_sdiff.mp hx).1)).resolve_right (mem_sdiff.mp hx).2
  have part := le_alpha (inter_subset_right : I ∩ B ⊆ B) (stable_sub st inter_subset_left)
  rw [card_union_of_disjoint dis] at bd
  exact ⟨I \ B, cut, stable_sub st sdiff_subset, by have := card_sdiff_add_card_inter I B; omega⟩

variable [DecidableEq V]

private lemma card_attach {S T : Finset V} (I : Finset V) (sub : I ⊆ S ∪ T) :
    I.card ≤ (I ∩ S).card + (I ∩ T).card := by
  have eqn : I = (I ∩ S) ∪ (I ∩ T) := by ext x; specialize @sub x; simp_all; tauto
  calc _ = ((I ∩ S) ∪ (I ∩ T)).card := congrArg card eqn
       _ ≤ _ := card_union_le _ _

private lemma clique_one {S T : Finset V} (cl : ∀ ⦃a⦄, a ∈ T → ∀ ⦃b⦄, b ∈ T → a ≠ b → G.Adj a b)
    (st : Stable G S) : (S ∩ T).card ≤ 1 := by
  apply card_le_one.mpr; intro a ha b hb; by_contra ne
  obtain ⟨as', at'⟩ := mem_inter.mp ha; obtain ⟨bs, bt⟩ := mem_inter.mp hb
  exact st as' bs (cl at' bt ne)

-- Recolor an adjacent pair x, y. A missing color on their common neighborhood
-- can be used on x: the vertices that need to change to the new color cannot see y.
omit [DecidableEq V] in
private lemma pair_extend {U : Finset V} {x y : V} {q : ℕ} (f : V → ℕ)
    (hf : ∀ v ∈ U, v ≠ x → v ≠ y → f v < q)
    (proper : ∀ a ∈ U, a ≠ x → a ≠ y → ∀ b ∈ U, b ≠ x → b ≠ y → G.Adj a b → f a ≠ f b)
    (c : ℕ) (hc : c < q) (missing : ∀ v ∈ U, G.Adj x v → G.Adj y v → f v ≠ c) :
    Paint G U (q + 1) := by
  classical
  let F v := if v = x then c else if v = y then q else if G.Adj x v ∧ f v = c then q else f v
  refine ⟨F, ?_, ?_⟩
  · intro v hv; dsimp [F]; split_ifs <;> grind
  · intro a ha b hb e; have ne := e.ne
    have h₁ := hf a ha; have h₂ := hf b hb
    have h₃ := proper a ha; have h₄ := missing a ha; have h₅ := missing b hb
    dsimp only [F]; split_ifs <;> grind [SimpleGraph.adj_comm]

private def merge (G : SimpleGraph V) (u v : V) : SimpleGraph V :=
  SimpleGraph.fromRel fun a b => G.Adj a b ∨ (a = u ∧ G.Adj v b) ∨ (b = u ∧ G.Adj a v)

omit [DecidableEq V] in
private lemma merge_adj {u v a b : V} : (merge G u v).Adj a b ↔ a ≠ b ∧
    (G.Adj a b ∨ (a = u ∧ G.Adj v b) ∨ (b = u ∧ G.Adj a v)) := by
  rw [merge, SimpleGraph.fromRel_adj]; grind [SimpleGraph.adj_comm]

private def replaceAt (G : SimpleGraph V) (x : V) (A : Finset V) : SimpleGraph V :=
  SimpleGraph.fromRel fun a b => if a = x then b ∈ A else if b = x then a ∈ A else G.Adj a b

private lemma replace_old {x a b : V} {A : Finset V} (ha : a ≠ x) (hb : b ≠ x) :
    (replaceAt G x A).Adj a b ↔ G.Adj a b := by
  rw [replaceAt, SimpleGraph.fromRel_adj]
  simp only [ite_eq_right ha, ite_eq_right hb]; grind [SimpleGraph.adj_comm]

private lemma replace_new {x b : V} {A : Finset V} (ne : b ≠ x) :
    (replaceAt G x A).Adj x b ↔ b ∈ A := by
  simp [replaceAt, SimpleGraph.fromRel_adj, ne, Ne.symm ne]

private noncomputable def common (G : SimpleGraph V) (U : Finset V) (x y : V) : Finset V := by
  classical exact U.filter fun v => G.Adj x v ∧ G.Adj y v

omit [DecidableEq V] in
private lemma in_common {U : Finset V} {x y v : V} :
    v ∈ common G U x y ↔ v ∈ U ∧ G.Adj x v ∧ G.Adj y v := by classical exact mem_filter

-- If nonadjacent u, v both see the ends of an edge, merging u, v after deleting
-- that edge's ends frees a color: expand any witness by the diamond to see the potential gain.
omit [DecidableEq V] in
private lemma common_big {U : Finset V} {k : ℕ} (m : Minimal G U k) {x y u v : V}
    (xu : x ∈ U) (yu : y ∈ U) (xy : G.Adj x y) (hu : u ∈ common G U x y)
    (hv : v ∈ common G U x y) (uv : u ≠ v) (non : ¬ G.Adj u v) : k + 2 ≤ (common G U x y).card := by
  classical
  obtain ⟨uu, xu', yu'⟩ := in_common.mp hu; obtain ⟨vu, xv, yv⟩ := in_common.mp hv
  have dxy := xy.ne; have dxu := xu'.ne; have dyu := yu'.ne; have dxv := xv.ne; have dyv := yv.ne
  let R := (U.erase x).erase y
  let W := R.erase v
  let H := merge G u v
  have inR (z : V) : z ∈ R ↔ z ≠ y ∧ z ≠ x ∧ z ∈ U := by simp [R]
  have inW (z : V) : z ∈ W ↔ z ≠ v ∧ z ≠ y ∧ z ≠ x ∧ z ∈ U := by simp [W, inR]
  have wu : W.card < U.card := (card_le_card (erase_subset ..)).trans_lt
    ((card_le_card (erase_subset ..)).trans_lt (card_erase_lt_of_mem xu))
  have tri : ∀ ⦃a⦄, a ∈ ({x, y, u} : Finset V) →
      ∀ ⦃b⦄, b ∈ ({x, y, u} : Finset V) → a ≠ b → G.Adj a b := by
    intro a ha b hb ne; simp only [mem_insert, mem_singleton] at ha hb; grind [SimpleGraph.adj_comm]
  have tri' : ∀ ⦃a⦄, a ∈ ({x, y, v} : Finset V) →
      ∀ ⦃b⦄, b ∈ ({x, y, v} : Finset V) → a ≠ b → G.Adj a b := by
    intro a ha b hb ne; simp only [mem_insert, mem_singleton] at ha hb; grind [SimpleGraph.adj_comm]
  have sizes (S : Finset V) (sw : S ⊆ W) : ∀ z ∈ S, z ≠ v ∧ z ≠ y ∧ z ≠ x :=
    fun z hz => by obtain ⟨a, b, c, _⟩ := (inW z).mp (sw hz); exact ⟨a, b, c⟩
  have boost (S : Finset V) (sw : S ⊆ W) : S.card + 3 ≤ 2 * alpha H S + 2 + k := by
    let P := if u ∈ S then v else u
    have px : P ≠ x := by simp only [P]; split <;> grind
    have py : P ≠ y := by simp only [P]; split <;> grind
    have ps : P ∉ S := by dsimp [P]; split <;> grind
    have xs : x ∉ S := by intro h; exact (sizes S sw x h).2.2 rfl
    have ys : y ∉ S := by intro h; exact (sizes S sw y h).2.1 rfl
    let Q := insert x (insert y (insert P S))
    have sz : Q.card = S.card + 3 := by simp [Q, xy.ne, px.symm, py.symm, ps, xs, ys]
    have su : S ⊆ U := fun z hz => ((inW z).mp (sw hz)).2.2.2
    have pu : P ∈ U := by dsimp [P]; split <;> assumption
    obtain ⟨I, iq, st, bd⟩ := m.good Q (insert_subset xu (insert_subset yu (insert_subset pu su)))
    suffices I.card ≤ alpha H S + 1 by omega
    let O := S.erase u
    have external : Stable H (I ∩ O) := by
      intro a ha b hb e; obtain ⟨ai, ao⟩ := mem_inter.mp ha; obtain ⟨bi, bo⟩ := mem_inter.mp hb
      have := (mem_erase.mp ao).1; have := (mem_erase.mp bo).1
      exact st ai bi (by have := (merge_adj.mp e).2; tauto)
    have lower : (I ∩ O).card ≤ alpha H S :=
      le_alpha (inter_subset_right.trans (erase_subset u S)) external
    have iq' (z) (hz : z ∈ I) : z = x ∨ z = y ∨ z = u ∨ z = v ∨ z ∈ O := by
      have h := iq hz; simp only [Q, mem_insert] at h
      dsimp [O, P] at *; simp only [mem_erase]; split_ifs at h <;> tauto
    by_cases both : u ∈ I ∧ v ∈ I
    · have us : u ∈ S := by by_contra h; have := iq both.2; simp [Q, P, h] at this; grind
      have extra : Stable H (insert u (I ∩ O)) := by
        intro a ha b hb e; simp only [mem_insert, mem_inter] at ha hb
        obtain ⟨ne, edge⟩ := merge_adj.mp e; grind [Stable]
      have oi : u ∉ I ∩ O := by simp [O]
      have two := le_alpha (insert_subset us (inter_subset_right.trans (erase_subset u S))) extra
      rw [card_insert_of_notMem oi] at two
      have incl : I ⊆ insert u (insert v (I ∩ O)) := by
        intro z hz; have := iq' z hz; simp only [mem_insert, mem_inter]; grind [Stable]
      have := card_le_card incl; have := card_insert_le u (insert v (I ∩ O))
      have := card_insert_le v (I ∩ O); omega
    · let t := if u ∈ I then u else v
      have cut : I ⊆ O ∪ {x, y, t} := by
        intro z hz; have := iq' z hz; simp [t]; split <;> grind
      have bound := card_attach I cut
      have one : (I ∩ {x, y, t}).card ≤ 1 := by
        dsimp [t]; split <;> first | exact clique_one tri st | exact clique_one tri' st
      omega
  have pos : 0 < k := by
    have h := boost ∅ (empty_subset W)
    have az : alpha H ∅ = 0 := by
      obtain ⟨I, hi, _, sz⟩ := alpha_spec H ∅; simpa [subset_empty.mp hi] using sz.symm
    simp [az] at h; omega
  have good : Good H W (k - 1) := good_iff.mpr fun S hs => by have := boost S hs; omega
  obtain ⟨g, range, proper⟩ := m.smaller H W wu (k - 1) good
  let f z := if z = v then g u else g z
  have us : u ∈ W := (inW u).mpr (by grind)
  have fbound (z) (hz : z ∈ U) (nx : z ≠ x) (ny : z ≠ y) : f z < k + 1 := by
    dsimp [f]; split
    · have := range u us; omega
    · have := range z ((inW z).mpr (by tauto)); omega
  have fp (a) (ha : a ∈ U) (ax : a ≠ x) (ay : a ≠ y) (b) (hb : b ∈ U) (bx : b ≠ x) (by' : b ≠ y)
      (e : G.Adj a b) : f a ≠ f b := by
    let rep (z : V) := if z = v then u else z
    have mem (z) (hz : z ∈ U) (nx : z ≠ x) (ny : z ≠ y) : rep z ∈ W := by
      dsimp [rep]; split
      · exact us
      · exact (inW _).mpr (by tauto)
    have lift (z) : f z = g (rep z) := by by_cases h : z = v <;> simp [f, rep, h]
    rw [lift, lift]; apply proper (mem a ha ax ay) (mem b hb bx by'); apply merge_adj.mpr
    dsimp [rep]; split_ifs <;> grind [SimpleGraph.adj_comm, e.ne]
  by_contra! small
  let A := (common G U x y).erase v
  have sz : A.card < k + 1 := by dsimp only [A]; rw [card_erase_of_mem hv]; omega
  have miss : ¬ Finset.range (k + 1) ⊆ A.image f := by
    intro h; have := card_le_card h; have := card_image_le (s := A) (f := f); simp at *; omega
  obtain ⟨c, rb, unused⟩ := not_subset.mp miss
  apply m.bad; apply pair_extend f fbound fp c (mem_range.mp rb)
  intro z hz ex ey eqn; apply unused; by_cases zv : z = v
  · exact mem_image.mpr ⟨u, mem_erase.mpr ⟨uv, hu⟩, by simpa [f, zv, uv] using eqn⟩
  · exact mem_image.mpr ⟨z, mem_erase.mpr ⟨zv, in_common.mpr ⟨hz, ex, ey⟩⟩, eqn⟩

-- Replacing the ends of an edge by a single vertex adjacent only to their common
-- neighbors gives a tight witness. Its maximum stable sets away from the common
-- neighborhood contradict Hajnal's core inequality if that neighborhood is not a clique.
omit [DecidableEq V] in
private lemma no_diamond {U : Finset V} {k : ℕ} (m : Minimal G U k) {x y : V}
    (xu : x ∈ U) (yu : y ∈ U) (xy : G.Adj x y) {u v : V}
    (hu : u ∈ common G U x y) (hv : v ∈ common G U x y) (uv : u ≠ v) : G.Adj u v := by
  classical
  by_contra non
  let A := common G U x y
  let H := replaceAt G x A
  let W := U.erase y
  have a_size := common_big m xu yu xy hu hv uv non
  change k + 2 ≤ A.card at a_size
  have Au : A ⊆ U := fun _ h => (in_common.mp h).1
  have ax : x ∉ A := fun h => G.loopless.irrefl _ (in_common.mp h).2.1
  have ay : y ∉ A := fun h => G.loopless.irrefl _ (in_common.mp h).2.2
  have kpos : 0 < k := by
    let C : Finset V := {x, y, u}
    have h₁ := in_common.mp hu; have dx := xy.ne; have d₁ := h₁.2.1.ne; have d₂ := h₁.2.2.ne
    obtain ⟨I, iC, st, sz⟩ := m.good C
      (insert_subset xu (insert_subset yu (singleton_subset_iff.mpr h₁.1)))
    have cnt : C.card = 3 := by simp [C, dx, d₁, d₂]
    have one : I.card ≤ 1 := card_le_one.mpr (by
      intro a ha b hb; have aa := iC ha; have bb := iC hb
      simp only [C, mem_insert, mem_singleton] at aa bb
      by_contra ne; exact st ha hb (by grind [SimpleGraph.adj_comm]))
    omega
  have fail : ¬ Good H W (k - 1) := by
    intro good; obtain ⟨f, rg, pr⟩ := m.smaller H W (card_erase_lt_of_mem yu) _ good
    have wx : x ∈ W := mem_erase.mpr ⟨xy.ne, xu⟩
    have range (a) (ha : a ∈ U) (ne : a ≠ y) : f a < k + 1 := by
      have := rg a (mem_erase.mpr ⟨ne, ha⟩); omega
    apply m.bad
    refine pair_extend (x := x) (y := y) f (fun z h _ => range z h) ?_ (f x) (range x xu xy.ne) ?_
    · intro a ha ax ay b hb bx by' e
      exact pr (mem_erase.mpr ⟨ay, ha⟩) (mem_erase.mpr ⟨by', hb⟩) ((replace_old ax bx).mpr e)
    · intro z hz ex ey; exact Ne.symm (pr wx (mem_erase.mpr ⟨ey.ne.symm, hz⟩)
        ((replace_new ex.ne.symm).mpr (in_common.mpr ⟨hz, ex, ey⟩)))
  rw [good_iff] at fail; push Not at fail
  obtain ⟨S, sw, large⟩ := fail
  have replace_bound (T : Finset V) (tw : T ⊆ W) (xt : x ∈ T) : T.card + 1 ≤ 2 * alpha H T + k := by
    have yt : y ∉ T := fun h => (mem_erase.mp (tw h)).1 rfl
    obtain ⟨I, isub, st, bd⟩ := m.good (insert y T) (insert_subset yu (tw.trans (erase_subset ..)))
    rw [card_insert_of_notMem yt] at bd
    let f z := if z = y then x else z
    have sub : I.image f ⊆ T := by
      intro z hz; obtain ⟨a, ia, rfl⟩ := mem_image.mp hz; dsimp [f]
      split
      · exact xt
      · exact (mem_insert.mp (isub ia)).resolve_left (by assumption)
    have inj : Set.InjOn f (I : Set V) := by
      intro a ia b ib eqn; dsimp [f] at eqn; split_ifs at eqn <;> grind [Stable]
    have stable : Stable H (I.image f) := by
      intro a ha b hb e
      obtain ⟨i, ii, rfl⟩ := mem_image.mp ha; obtain ⟨j, jj, rfl⟩ := mem_image.mp hb
      have miss (i) (hi : i ∈ I) (j) (hj : j ∈ I) (hx : f i = x) : j ∉ A := by
        intro h; have hj' := (in_common.mp h).2; dsimp [f] at hx; grind [Stable]
      by_cases ix : f i = x
      · have jx : f j ≠ x := fun h => e.ne (ix.trans h.symm)
        have fj : f j = j := by dsimp [f] at *; split_ifs <;> grind
        have ee := ix ▸ e; change (replaceAt G x A).Adj x (f j) at ee
        exact miss i ii j jj ix (fj ▸ (replace_new jx).mp ee)
      by_cases jx : f j = x
      · have fi : f i = i := by dsimp [f] at *; split_ifs <;> grind
        have ee := jx ▸ e.symm; change (replaceAt G x A).Adj x (f i) at ee
        exact miss j jj i ii jx (fi ▸ (replace_new ix).mp ee)
      have old := (replace_old ix jx).mp e
      dsimp [f] at old ix jx; split_ifs at * <;> grind [Stable]
    have b := le_alpha sub stable; rw [card_image_of_injOn inj] at b; omega
  have xs : x ∉ S := fun h => by have := replace_bound S sw h; omega
  have ys : y ∉ S := fun h => (mem_erase.mp (sw h)).1 rfl
  have su : S ⊆ U := sw.trans (erase_subset ..)
  have eq_old : alpha G S ≤ alpha H S := by
    obtain ⟨I, sub, st, sz⟩ := alpha_spec G S; rw [← sz]; apply le_alpha sub
    intro a ha b hb e; apply st ha hb
    exact (replace_old (x := x) (a := a) (b := b)
      (fun eq => xs (eq ▸ sub ha)) (fun eq => xs (eq ▸ sub hb))).mp e
  have tight := good_iff.mp m.good S su
  have eqn : S.card = 2 * alpha G S + k := by omega
  have largeI := replace_bound (insert x S)
    (insert_subset (mem_erase.mpr ⟨xy.ne, xu⟩) sw) (mem_insert_self ..)
  rw [card_insert_of_notMem xs] at largeI
  obtain ⟨I, sub, st, sz⟩ := alpha_spec H (insert x S)
  have has : x ∈ I := by
    by_contra hx
    have is : I ⊆ S := fun z hz => (mem_insert.mp (sub hz)).resolve_left (fun e => hx (e ▸ hz))
    have b := le_alpha is st; omega
  have clean : I.erase x ⊆ S \ A := by
    intro z hz; obtain ⟨ne, mem⟩ := mem_erase.mp hz
    refine mem_sdiff.mpr ⟨(mem_insert.mp (sub mem)).resolve_left ne, ?_⟩
    exact fun h => st has mem ((replace_new ne).mpr h)
  have cg : Stable G (I.erase x) := fun _ ha _ hb e =>
    st (mem_of_mem_erase ha) (mem_of_mem_erase hb)
    ((replace_old (mem_erase.mp ha).1 (mem_erase.mp hb).1).mpr e)
  have b := le_alpha clean cg; rw [card_erase_of_mem has] at b
  have both : alpha G (S \ A) = alpha G S := by
    have := alpha_mono (G := G) (sdiff_subset (s := S) (t := A)); omega
  have asub : A ⊆ S := by
    intro z hz; by_contra off
    have zj := in_common.mp hz
    let C : Finset V := {x, y, z}
    have tri : ∀ ⦃a⦄, a ∈ C → ∀ ⦃b⦄, b ∈ C → a ≠ b → G.Adj a b := by
      intro a ha b hb ne; simp only [C, mem_insert, mem_singleton] at ha hb
      grind [SimpleGraph.adj_comm]
    have cs : C ⊆ U := insert_subset xu (insert_subset yu (singleton_subset_iff.mpr zj.1))
    have dis : Disjoint S C := disjoint_left.mpr (by
      intro a ha hc; simp only [C, mem_insert, mem_singleton] at hc; grind)
    obtain ⟨J, js, st, bd⟩ := m.good (S ∪ C) (union_subset su cs)
    have card := card_attach J js; have one := clique_one tri st
    have lim := le_alpha (G := G) (inter_subset_right : J ∩ S ⊆ S) (stable_sub st inter_subset_left)
    have cc : C.card = 3 := by simp [C, xy.ne, zj.2.1.ne, zj.2.2.ne]
    rw [card_union_of_disjoint dis, cc] at bd; omega
  have maj : (S \ A).card < 2 * alpha G (S \ A) := by
    rw [card_sdiff_of_subset asub, both]; have := card_le_card asub; omega
  obtain ⟨w, wm, core⟩ := core_vertex G (S \ A) maj
  let Q := insert x (insert y (S.erase w))
  have qsz : Q.card = S.card + 1 := by
    have hd := (mem_sdiff.mp wm).1
    simp [Q, xy.ne, xs, ys, card_erase_of_mem hd]; omega
  obtain ⟨J, jsub, st, bd⟩ := m.good Q
    (insert_subset xu (insert_subset yu ((erase_subset ..).trans su)))
  have zmem (z) (hz : z ∈ J) : z = x ∨ z = y ∨ z ∈ S.erase w := by simpa [Q] using jsub hz
  have edge : x ∈ J ∨ y ∈ J := by
    by_contra! h
    have lim := le_alpha (G := G) (S := S) (I := J) (fun z hz => by have := zmem z hz; grind) st
    omega
  let K := J \ {x, y}
  have ks : K ⊆ S \ A := by
    intro z hz; obtain ⟨hJ, ne⟩ := mem_sdiff.mp hz
    simp only [mem_insert, mem_singleton, not_or] at ne
    have ms := (zmem z hJ).resolve_left ne.1 |>.resolve_left ne.2
    refine mem_sdiff.mpr ⟨mem_of_mem_erase ms, ?_⟩; intro az; have e := (in_common.mp az).2
    rcases edge with hx | hy
    · exact st hx hJ e.1
    · exact st hy hJ e.2
  have stk := stable_sub st (sdiff_subset : K ⊆ J)
  have pair : (J ∩ {x, y}).card ≤ 1 := clique_one (by
    intro a ha b hb ne; simp only [mem_insert, mem_singleton] at ha hb
    grind [SimpleGraph.adj_comm]) st
  have split := card_sdiff_add_card_inter J {x, y}; change K.card + _ = _ at split
  have lo := le_alpha ks stk; have kin := core K ks stk (by omega)
  obtain ⟨wj, ne⟩ := mem_sdiff.mp kin; simp only [mem_insert, mem_singleton, not_or] at ne
  exact (mem_erase.mp (((zmem w wj).resolve_left ne.1).resolve_left ne.2)).1 rfl

private def identify (G : SimpleGraph V) (U : Finset V) (f : V → V) : SimpleGraph V :=
  SimpleGraph.fromRel fun p q => ∃ x ∈ U, ∃ y ∈ U, G.Adj x y ∧ f x = p ∧ f y = q

-- Compress two sides of a balanced block to two vertices. The only stable sets
-- of size p in the block are its two sides. Every compressed test set can absorb
-- the 2p - 2 deleted vertices at an increase of at most p - 1 in independence number.
private lemma no_block {U : Finset V} {k : ℕ} (m : Minimal G U k) (A B : Finset V) {p : ℕ}
    (hp : 2 ≤ p) (au : A ⊆ U) (bu : B ⊆ U) (dis : Disjoint A B)
    (sa : Stable G A) (sb : Stable G B) (asz : A.card = p) (bsz : B.card = p)
    (maximal : ∀ I ⊆ A ∪ B, Stable G I → I.card < p ∨ I = A ∨ I = B) : False := by
  classical
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < A.card)
  obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < B.card)
  have apart : ∀ x ∈ A, x ∉ B := disjoint_left.mp dis
  have ab : a ≠ b := fun e => apart a ha (e ▸ hb)
  let D := A.erase a ∪ B.erase b
  let W := U \ D
  let f (x : V) := if x ∈ A then a else if x ∈ B then b else x
  let H := identify G U f
  have du : D ⊆ U := union_subset ((erase_subset ..).trans au) ((erase_subset ..).trans bu)
  have da : a ∉ D := by simp [D, apart a ha]
  have db : b ∉ D := by simp [D, show b ∉ A from fun h => apart _ h hb]
  have ds : D.card = 2 * (p - 1) := by
    dsimp only [D]; rw [card_union_of_disjoint (dis.mono (erase_subset ..) (erase_subset ..)),
      card_erase_of_mem ha, card_erase_of_mem hb, asz, bsz]; omega
  have smaller : W.card < U.card := by
    dsimp only [W]; rw [card_sdiff_of_subset du]; have := card_le_card du; omega
  have good : Good H W k := by
    intro S sw
    obtain ⟨I, iQ, st, bd⟩ := m.good (S ∪ D) (union_subset (sw.trans sdiff_subset) du)
    have sd : Disjoint S D := disjoint_left.mpr fun _ h => (mem_sdiff.mp (sw h)).2
    rw [card_union_of_disjoint sd, ds] at bd
    let O := I \ (A ∪ B)
    let J := if A ⊆ I then insert a O else if B ⊆ I then insert b O else O
    have os : O ⊆ S := by
      intro x hx; obtain ⟨xi, notin⟩ := mem_sdiff.mp hx
      apply (mem_union.mp (iQ xi)).resolve_right
      intro xd; rcases mem_union.mp xd with xd | xd
      · exact notin (mem_union_left _ (mem_of_mem_erase xd))
      · exact notin (mem_union_right _ (mem_of_mem_erase xd))
    have jS : J ⊆ S := by
      dsimp only [J]; split <;> rename_i hs
      · exact insert_subset ((mem_union.mp (iQ (hs ha))).resolve_right da) os
      · split <;> rename_i ht
        · exact insert_subset ((mem_union.mp (iQ (ht hb))).resolve_right db) os
        · exact os
    have oa : a ∉ O := fun e => (mem_sdiff.mp e).2 (mem_union_left _ ha)
    have ob : b ∉ O := fun e => (mem_sdiff.mp e).2 (mem_union_right _ hb)
    have pull (x : V) (inJ : f x ∈ J) : x ∈ I := by
      dsimp only [J, f] at inJ
      split_ifs at inJ <;> try simp only [mem_insert] at inJ
      all_goals grind
    have jstab : Stable H J := by
      intro x hx y hy e
      obtain ⟨_, e | e⟩ := (SimpleGraph.fromRel_adj ..).mp e <;>
        obtain ⟨s, _, t, _, edge, rfl, rfl⟩ := e
      · exact st (pull s hx) (pull t hy) edge
      · exact st (pull s hy) (pull t hx) edge
    refine ⟨J, jS, jstab, ?_⟩
    have split := card_sdiff_add_card_inter I (A ∪ B); change O.card + _ = _ at split
    rcases maximal (I ∩ (A ∪ B)) inter_subset_right (stable_sub st inter_subset_left) with
      lt | eq | eq
    · have oj : O ⊆ J := by dsimp [J]; split_ifs <;> simp
      have := card_le_card oj; omega
    · have ai : A ⊆ I := eq ▸ inter_subset_left
      rw [eq, asz] at split; simp only [J, ite_eq_left ai, card_insert_of_notMem oa]; omega
    · have bi : B ⊆ I := eq ▸ inter_subset_left
      rw [eq, bsz] at split; simp only [J, ite_eq_left bi]; split <;> simp [oa, ob] <;> omega
  obtain ⟨g, range, proper⟩ := m.smaller H W smaller k good
  have maps (x) (hx : x ∈ U) : f x ∈ W := by
    dsimp [f]; split <;> rename_i h
    · exact mem_sdiff.mpr ⟨au ha, da⟩
    · split <;> rename_i t
      · exact mem_sdiff.mpr ⟨bu hb, db⟩
      · exact mem_sdiff.mpr ⟨hx, by simp [D, h, t]⟩
  apply m.bad; refine ⟨g ∘ f, fun x hx => range _ (maps x hx), ?_⟩
  intro x hx y hy edge; apply proper (maps x hx) (maps y hy)
  apply (SimpleGraph.fromRel_adj ..).mpr; refine ⟨?_,.inl ⟨x, hx, y, hy, edge, rfl, rfl⟩⟩
  dsimp only [f]; split_ifs <;> grind [Stable, edge.ne]

-- Circle positions are naturals modulo n. This lets the same path argument start
-- anywhere on the circle, without separate cases for an arc crossing index zero.
private structure RingOn (G : SimpleGraph V) (U : Finset V) (n : ℕ) where
  long : 3 ≤ n
  v : ℕ → V
  inside : ∀ i, v i ∈ U
  same : ∀ i j, v i = v j ↔ i ≡ j [MOD n]
  next : ∀ i, G.Adj (v i) (v (i + 1))

private def cyclicAdj (n i j : ℕ) : Prop := i + 1 ≡ j [MOD n] ∨ j + 1 ≡ i [MOD n]

private abbrev Clean {U : Finset V} {n : ℕ} (C : RingOn G U n) : Prop :=
  ∀ i j, G.Adj (C.v i) (C.v j) → cyclicAdj n i j

private def RingOn.nodes {U : Finset V} {n : ℕ} (C : RingOn G U n) : Finset V :=
  (range n).image C.v

private lemma RingOn.node {U : Finset V} {n : ℕ} (C : RingOn G U n) (i : ℕ) : C.v i ∈ C.nodes := by
  refine mem_image.mpr ⟨i % n, mem_range.mpr (Nat.mod_lt _ (by have := C.long; omega)), ?_⟩
  exact (C.same ..).mpr (by simp [Nat.ModEq])

private lemma RingOn.sub {U : Finset V} {n : ℕ} (C : RingOn G U n) : C.nodes ⊆ U := by
  intro x hx; obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact C.inside i

omit [DecidableEq V] in
private lemma RingOn.inj {U : Finset V} {n : ℕ} (C : RingOn G U n) :
    Set.InjOn C.v (range n : Finset ℕ) := by
  intro i hi j hj eqn; have h := (C.same i j).mp eqn
  change i % n = j % n at h
  simpa only [Nat.mod_eq_of_lt (mem_range.mp hi), Nat.mod_eq_of_lt (mem_range.mp hj)] using h

private lemma RingOn.size {U : Finset V} {n : ℕ} (C : RingOn G U n) : C.nodes.card = n := by
  rw [RingOn.nodes, card_image_of_injOn C.inj, card_range]

omit [DecidableEq V] in
private lemma RingOn.period {U : Finset V} {n : ℕ} (C : RingOn G U n) (i : ℕ) :
    C.v (i + n) = C.v i :=
  (C.same ..).mpr (by simp [Nat.ModEq])

omit [DecidableEq V] in
private lemma ring_of_list {U : Finset V} (l : List V) (len : 3 ≤ l.length) (nd : l.Nodup)
    (inside : ∀ x ∈ l, x ∈ U) (hn : l ≠ []) (ch : (l ++ [l.head hn]).IsChain G.Adj) :
    Nonempty (RingOn G U l.length) := by
  let atI (i : ℕ) : Fin l.length := ⟨i % l.length, Nat.mod_lt _ (by omega)⟩
  let get i := l.get (atI i)
  refine ⟨⟨len, get, fun i => inside _ (List.get_mem ..), ?_, ?_⟩⟩
  · intro i j; exact (List.nodup_iff_injective_get.mp nd).eq_iff.trans Fin.ext_iff
  · intro i
    have hi := (atI i).isLt
    have step := List.isChain_iff_getElem.mp ch (atI i).val (by simp)
    rw [List.getElem_append_left hi] at step
    by_cases nxt : (atI i).val + 1 < l.length
    · rw [List.getElem_append_left nxt] at step
      have e : (atI (i + 1)).val = (atI i).val + 1 := by
        change (i + 1) % l.length = i % l.length + 1
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < l.length), Nat.mod_eq_of_lt nxt]
      change G.Adj l[(atI i).val] l[(atI (i + 1)).val]; simpa only [e] using step
    · have e : (atI i).val + 1 = l.length := by omega
      have zero : (atI (i + 1)).val = 0 := by
        dsimp [atI] at e ⊢; rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < l.length), e,
          Nat.mod_self]
      rw [List.getElem_append_right (by omega)] at step
      change G.Adj l[(atI i).val] l[(atI (i + 1)).val]
      simpa [e, zero, List.head_eq_getElem] using step

omit [DecidableEq V] in
private lemma some_ring {U : Finset V} {k : ℕ} (m : Minimal G U k) :
    ∃ n, Nonempty (RingOn G U n) := by
  classical
  let H := G.induce (U : Set V)
  have cyclic : ¬ H.IsAcyclic := by
    intro ac; obtain ⟨c⟩ := ac.colorable_two
    apply m.bad; refine ⟨fun x => if h : x ∈ U then (c ⟨x, h⟩).val else 0, ?_, ?_⟩
    · intro x hx; simp only [dite_eq_left hx]; have := (c ⟨x, hx⟩).isLt; omega
    · intro x hx y hy e; simp only [dite_eq_left hx, dite_eq_left hy]
      exact fun same => c.valid (v := ⟨x, hx⟩) (w := ⟨y, hy⟩) e (Fin.ext same)
  obtain ⟨a, w, cy⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp cyclic
  let l := w.support.dropLast
  have len : 3 ≤ l.length := by have := cy.isCircuit.three_le_length; simp [l]; omega
  have ne : l ≠ [] := by intro h; simp [h] at len
  have loop : (l ++ [l.head ne]).IsChain H.Adj := by
    have first : l.head ne = a := (List.head_dropLast ne).trans w.head_support
    simp only [first, l, ← w.getLast_support, List.dropLast_append_getLast]
    exact w.isChain_adj_support
  let L := l.map Subtype.val
  have long : 3 ≤ L.length := by simpa [L] using len
  have non : L ≠ [] := by intro e; simp [e] at long
  refine ⟨_, ring_of_list L long (cy.nodup_dropLast_support.map Subtype.val_injective) ?_ non ?_⟩
  · intro x hx; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact i.prop
  · have hc := (List.isChain_map Subtype.val).mpr
      (show (l ++ [l.head ne]).IsChain (fun a b => G.Adj a.val b.val) from loop)
    simpa only [L, List.map_append, List.map_cons, List.map_nil, List.head_map] using hc

private lemma cut_arc {U : Finset V} {n : ℕ} (C : RingOn G U n) (i d : ℕ) (hd : d < n)
    (L : List V) (nd : L.Nodup) (away : ∀ x ∈ L, x ∉ C.nodes) (inside : ∀ x ∈ L, x ∈ U)
    (join : (C.v (i + d) :: (L ++ [C.v i])).IsChain G.Adj) (len : 3 ≤ d + 1 + L.length) :
    Nonempty (RingOn G U (d + 1 + L.length)) := by
  let arc := List.ofFn (fun j : Fin (d + 1) => C.v (i + j.val))
  have sz : arc.length = d + 1 := List.length_ofFn
  have non : arc ≠ [] := by simp [arc]
  have inj : arc.Nodup := by
    apply List.nodup_ofFn.mpr; intro a b eqn
    have e := (Nat.ModEq.add_iff_left (Nat.ModEq.refl i)).mp ((C.same ..).mp eqn)
    change a.val % n = b.val % n at e
    apply Fin.ext; simpa only [Nat.mod_eq_of_lt (by have := a.isLt; omega : a.val < n),
      Nat.mod_eq_of_lt (by have := b.isLt; omega : b.val < n)] using e
  have on : ∀ x ∈ arc, x ∈ C.nodes := by
    intro x hx; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx; exact C.node _
  have first : arc.head non = C.v i := by simp [arc]
  have last : arc.getLast non = C.v (i + d) := by
    simp only [arc, List.getLast_ofFn, Nat.add_sub_cancel]
  have chain : arc.IsChain G.Adj := by
    apply List.isChain_iff_getElem.mpr; intro j hj; simp only [arc, List.getElem_ofFn]
    exact (Nat.add_assoc i j 1) ▸ C.next (i + j)
  let l := arc ++ L
  have length : l.length = d + 1 + L.length := by simp [l, sz]
  have hne := List.append_ne_nil_of_left_ne_nil non L
  rw [← length]; refine ring_of_list l (by omega) (List.nodup_append.mpr
    ⟨inj, nd, fun a ha b hb e => away b hb (e ▸ on a ha)⟩) ?_ hne ?_
  · intro x hx; rcases List.mem_append.mp hx with h | h
    · exact C.sub (on _ h)
    · exact inside _ h
  · simp only [l, List.head_append_of_ne_nil non, first, List.append_assoc]
    apply List.isChain_append.mpr
    refine ⟨chain, join.of_cons, ?_⟩; intro a ha b hb
    have e : C.v (i + d) = a := by simpa [List.getLast?_eq_some_getLast non, last] using ha
    exact e ▸ (List.isChain_cons.mp join).1 b hb

private lemma mod_adj {n i j : ℕ} (hn : 3 ≤ n) (hi : i < n) (hj : j < n) :
    cyclicAdj n i j ↔ i + 1 = j ∨ j + 1 = i ∨ (i + 1 = n ∧ j = 0) ∨ (j + 1 = n ∧ i = 0) := by
  have succ (t : ℕ) (ht : t < n) : (t + 1) % n = if t + 1 = n then 0 else t + 1 := by
    split <;> rename_i e
    · rw [e, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  simp only [cyclicAdj, Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj, succ i hi, succ j hj]
  split_ifs <;> omega

omit [DecidableEq V] in
private lemma clean_shortest {U : Finset V} {n : ℕ} (C : RingOn G U n)
    (short : ∀ d, Nonempty (RingOn G U d) → n ≤ d) : Clean C := by
  classical
  have ordered (i j : ℕ) (lt : i < j) (jn : j < n) (e : G.Adj (C.v i) (C.v j)) :
      cyclicAdj n i j := by
    apply (mod_adj C.long (by omega) jn).mpr; by_contra! no
    let d := j - i
    have a := cut_arc C i d (by dsimp [d]; omega) [] (by simp) (by simp) (by simp)
      (by simpa [d, Nat.add_sub_of_le lt.le] using e.symm) (by dsimp [d]; simp; omega)
    have := short _ a; simp only [List.length_nil, Nat.add_zero] at this; dsimp [d] at this; omega
  intro i j adj
  have norm (i : ℕ) : C.v (i % n) = C.v i := (C.same ..).mpr (by simp [Nat.ModEq])
  rw [← norm i, ← norm j] at adj
  have bound (t : ℕ) := Nat.mod_lt t (by have := C.long; omega : 0 < n)
  have neq : i % n ≠ j % n := fun e => adj.ne (congrArg C.v e)
  have step : cyclicAdj n (i % n) (j % n) := by
    rcases lt_or_gt_of_ne neq with lt | gt
    · exact ordered _ _ lt (bound _) adj
    · exact (ordered _ _ gt (bound _) adj.symm).symm
  rcases step with h | h
  · exact .inl (((Nat.mod_modEq i n).add_right 1).symm.trans (h.trans (Nat.mod_modEq j n)))
  · exact .inr (((Nat.mod_modEq j n).add_right 1).symm.trans (h.trans (Nat.mod_modEq i n)))

private lemma ring_pair_count {U : Finset V} {n : ℕ} (C : RingOn G U n) {I : Finset V}
    (sub : I ⊆ C.nodes) (st : Stable G I) : 2 * I.card ≤ n ∧ (2 * I.card = n →
      ∀ i, C.v (i + 1) ∈ I ↔ C.v i ∉ I) := by
  classical
  let J := (range n).filter fun i => C.v i ∈ I
  have ji : J.image C.v = I := by
    ext v; simp only [J, mem_image, mem_filter, mem_range]; constructor
    · rintro ⟨i, ⟨_, inI⟩, rfl⟩; exact inI
    · intro hv; obtain ⟨i, ir, rfl⟩ := mem_image.mp (sub hv); exact ⟨i, ⟨mem_range.mp ir, hv⟩, rfl⟩
  have jc : J.card = I.card := by
    rw [← ji, card_image_of_injOn (C.inj.mono (by exact filter_subset ..))]
  let K := J.image fun i => C.v (i + 1)
  have kc : K.card = I.card := by
    rw [←jc]; apply card_image_of_injOn; intro i hi j hj eqn
    have h := (Nat.ModEq.add_iff_right (Nat.ModEq.refl 1)).mp ((C.same ..).mp eqn)
    change i % n = j % n at h
    simpa only [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hi).1),
      Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hj).1)] using h
  have ks : K ⊆ C.nodes := by intro x hx; obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact C.node _
  have dis : Disjoint I K := disjoint_left.mpr fun x hx hk => by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hk; exact st (mem_filter.mp hi).2 hx (C.next i)
  have total := card_union_of_disjoint dis
  have subset := union_subset sub ks
  have le := card_le_card subset; rw [C.size] at le; refine ⟨by omega, ?_⟩
  intro full i
  have all : I ∪ K = C.nodes := eq_of_subset_of_card_le subset (by rw [C.size]; omega)
  constructor
  · exact fun h hi => st hi h (C.next i)
  · intro no; by_contra miss
    have cover : C.v (i + 1) ∈ I ∪ K := all ▸ C.node (i + 1)
    obtain ⟨j, hj, e⟩ := mem_image.mp ((mem_union.mp cover).resolve_left miss)
    have eq := (Nat.ModEq.add_iff_right (Nat.ModEq.refl 1)).mp ((C.same ..).mp e)
    exact no (((C.same ..).mpr eq) ▸ (mem_filter.mp hj).2)

omit [DecidableEq V] in
private lemma no_even_ring {U : Finset V} {k n : ℕ} (m : Minimal G U k) (C : RingOn G U n)
    (clean : Clean C) (even : n % 2 = 0) : False := by
  classical
  let p := n / 2
  have npos := C.long
  have split : n = p + p := by dsimp [p]; omega
  have parity (i j : ℕ) (e : G.Adj (C.v i) (C.v j)) : i % 2 ≠ j % 2 := by
    rcases clean i j e with eq | eq
    · have := eq.of_dvd (Nat.dvd_of_mod_eq_zero even); change (i + 1) % 2 = j % 2 at this; omega
    · have := eq.of_dvd (Nat.dvd_of_mod_eq_zero even); change (j + 1) % 2 = i % 2 at this; omega
  let side (c : ℕ) := (range p).image fun j => C.v (2 * j + c)
  have idx (c : ℕ) (hc : c < 2) (i : ℕ) : C.v i ∈ side c ↔ i % 2 = c := by
    constructor
    · rintro h; obtain ⟨j, hj, e⟩ := mem_image.mp h
      have eq := ((C.same ..).mp e).of_dvd (Nat.dvd_of_mod_eq_zero even)
      change (2 * j + c) % 2 = i % 2 at eq; omega
    · intro e; have t := Nat.mod_lt i (by omega : 0<n)
      have par := (Nat.mod_modEq i n).of_dvd (Nat.dvd_of_mod_eq_zero even)
      change (i % n) % 2 = i % 2 at par
      refine mem_image.mpr ⟨(i % n) / 2, mem_range.mpr (by omega), (C.same ..).mpr ?_⟩
      rw [show 2 * ((i % n) / 2) + c = i % n by omega]; exact Nat.mod_modEq i n
  have card (c) (hc : c < 2) : (side c).card = p := by
    apply Eq.trans (card_image_of_injOn ?_) (card_range p)
    intro i hi j hj eqn; have si := mem_range.mp hi; have sj := mem_range.mp hj
    have eq := (C.same ..).mp eqn; change (2 * i + c) % n = (2 * j + c) % n at eq
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at eq; omega
  have sub (c) : side c ⊆ C.nodes := by
    intro x hx; obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact C.node _
  have stable (c) : Stable G (side c) := by
    intro x hx y hy edge
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx; obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    exact parity _ _ edge (by omega)
  have dis : Disjoint (side 0) (side 1) := disjoint_left.mpr fun x hx hy => by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx; have := (idx 1 (by decide) _).mp hy; omega
  apply no_block m (side 0) (side 1) (by omega : 2 ≤ p) ((sub _).trans C.sub) ((sub _).trans C.sub)
    dis (stable _) (stable _) (card _ (by decide)) (card _ (by decide))
  intro I hs st
  obtain ⟨lim, alt⟩ := ring_pair_count C (hs.trans (union_subset (sub _) (sub _))) st
  by_cases lt : I.card < p
  · exact .inl lt
  have flip := alt (by omega)
  let c := if C.v 0 ∈ I then 0 else 1
  have par (i : ℕ) : C.v i ∈ I ↔ i % 2 = c := by
    induction i with
    | zero => dsimp [c]; split <;> simp_all
    | succ i ih => rw [flip, ih]; dsimp [c]; split <;> omega
  have hc : c < 2 := by dsimp [c]; split <;> decide
  have eqn : I = side c := by
    ext x; by_cases mem : x ∈ C.nodes
    · obtain ⟨i, _, rfl⟩ := mem_image.mp mem; exact (par i).trans (idx c hc i).symm
    · have iS := hs.trans (union_subset (sub _) (sub _))
      exact iff_of_false (fun h => mem (iS h)) (fun h => mem (sub _ h))
  rcases (by omega : c = 0 ∨ c = 1) with e | e
  · exact .inr (.inl (e ▸ eqn))
  · exact .inr (.inr (e ▸ eqn))

private def Insulated (G : SimpleGraph V) (U B : Finset V) : Prop :=
  ∀ x ∈ U, x ∉ B → ∀ y ∈ U, y ∉ B → x = y ∨ G.Adj x y →
    ∀ a ∈ B, G.Adj x a → ∀ b ∈ B, G.Adj y b → a = b

omit [DecidableEq V] in
private lemma no_insulated {U B : Finset V} {k : ℕ} (m : Minimal G U k) (bu : B ⊆ U)
    (loss : 2 * alpha G B < B.card) (shield : Insulated G U B) (colored : Paint G B (k + 2)) :
    False := by
  classical
  obtain ⟨g, rg, pg⟩ := paint_outside m bu loss
  obtain ⟨c, rc, pc⟩ := colored
  let clash x := ∃ a ∈ B, G.Adj x a ∧ g x = c a
  let f x := if x ∈ B then c x else if clash x then k + 1 else g x
  apply m.bad
  refine ⟨f, ?_, ?_⟩
  · intro x hx; dsimp [f]; split_ifs <;> grind
  · intro x hx y hy edge; have alt := edge.symm
    have cross (x y : V) (xx : x ∈ B) (yy : y ∉ B) (yu : y ∈ U) (e : G.Adj y x) : f x ≠ f y := by
      simp only [f, ite_eq_left xx, ite_eq_right yy]; split <;> rename_i h
      · obtain ⟨a, ab, adj, same⟩ := h
        have ax := shield y yu yy y yu yy (.inl rfl) a ab adj x xx e
        rw [ax] at same; have := rg y (mem_sdiff.mpr ⟨yu, yy⟩); omega
      · exact fun eqn => h ⟨x, xx, e, eqn.symm⟩
    by_cases xb : x ∈ B
    · by_cases yb : y ∈ B
      · simpa only [f, ite_eq_left xb, ite_eq_left yb] using pc xb yb edge
      · exact cross x y xb yb hy alt
    · by_cases yb : y ∈ B
      · exact Ne.symm (cross y x yb xb hx edge)
      have xs := mem_sdiff.mpr ⟨hx, xb⟩; have ys := mem_sdiff.mpr ⟨hy, yb⟩
      have rx := rg x xs; have ry := rg y ys; have neq := pg xs ys edge
      simp only [f, ite_eq_right xb, ite_eq_right yb]; split_ifs <;> try omega
      obtain ⟨a, ab, ax, s₁⟩ := ‹clash x›; obtain ⟨b, bb, by', s₂⟩ := ‹clash y›
      have eqn := shield x hx xb y hy yb (.inr edge) a ab ax b bb by'; grind

-- Two disjoint stable pairs with all four cross edges form a compressible four-cycle.
omit [DecidableEq V] in
private lemma no_square {U : Finset V} {k : ℕ} (m : Minimal G U k)
    {a b c d : V} (au : a ∈ U) (bu : b ∈ U) (cu : c ∈ U) (du : d ∈ U)
    (ac : a ≠ c) (bd : b ≠ d) (nac : ¬ G.Adj a c) (nbd : ¬ G.Adj b d)
    (ab : G.Adj a b) (cb : G.Adj c b) (cd : G.Adj c d) (ad : G.Adj a d) : False := by
  classical
  let A : Finset V := {a, c}; let B : Finset V := {b, d}
  have cross : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y := by
    intro x hx y hy; simp only [A, B, mem_insert, mem_singleton] at hx hy; grind
  have stable {i j : V} (no : ¬ G.Adj i j) : Stable G {i, j} := by
    intro x hx y hy; simp only [mem_insert, mem_singleton] at hx hy; grind [SimpleGraph.adj_comm]
  have acard : A.card = 2 := by simp [A, ac]
  have bcard : B.card = 2 := by simp [B, bd]
  apply no_block m A B (by decide : 2 ≤ 2) (insert_subset au (singleton_subset_iff.mpr cu))
    (insert_subset bu (singleton_subset_iff.mpr du))
    (disjoint_left.mpr fun z za zb => (cross z za z zb).ne rfl)
    (stable nac) (stable nbd) acard bcard
  intro I sub st; by_cases lt : I.card < 2
  · exact .inl lt
  by_cases ia : I ⊆ A
  · exact .inr (.inl (eq_of_subset_of_card_le ia (by omega)))
  · obtain ⟨v, vi, va⟩ := not_subset.mp ia; have vb := (mem_union.mp (sub vi)).resolve_left va
    apply Or.inr ∘ Or.inr; apply eq_of_subset_of_card_le _ (by omega)
    exact fun z zi => (mem_union.mp (sub zi)).resolve_left (fun za => st zi vi (cross z za v vb))

omit [DecidableEq V] in
private lemma no_triangle {U : Finset V} {k : ℕ} (m : Minimal G U k) {D : Finset V}
    (sub : D ⊆ U) (cl : G.IsClique (D : Set V)) (three : 3 ≤ D.card) : False := by
  classical
  let fam := U.powerset.filter fun B : Finset V => G.IsClique (B : Set V)
  obtain ⟨B, bf, big⟩ := exists_max_image fam card ⟨D, mem_filter.mpr ⟨mem_powerset.mpr sub, cl⟩⟩
  obtain ⟨bu, cb⟩ := mem_filter.mp bf; have bU := mem_powerset.mp bu
  have min := big _ (mem_filter.mpr ⟨mem_powerset.mpr sub, cl⟩)
  obtain ⟨I, iB, st, sz⟩ := alpha_spec G B
  have lim : alpha G B ≤ 1 := by
    rw [← sz]; apply card_le_one.mpr
    intro a ha b hb; by_contra ne; exact st ha hb (cb (iB ha) (iB hb) ne)
  have bound := good_iff.mp m.good B bU
  have colors : Paint G B (k + 2) := by
    let number x := if h : x ∈ B then ((Finset.equivFin B) ⟨x, h⟩).val else 0
    refine ⟨number, fun x hx => ?_, ?_⟩
    · simp only [number, dite_eq_left hx]; have := ((Finset.equivFin B) ⟨x, hx⟩).isLt; omega
    · intro x hx y hy adj eqn; simp only [number, dite_eq_left hx, dite_eq_left hy] at eqn
      exact adj.ne (congrArg Subtype.val ((Finset.equivFin B).injective (Fin.ext eqn)))
  have unique (z : V) (zu : z ∈ U) (out : z ∉ B) {a b} (ab : a ∈ B) (bb : b ∈ B)
      (za : G.Adj z a) (zb : G.Adj z b) : a = b := by
    by_contra ne
    have edge := cb ab bb ne
    have all (v) (vb : v ∈ B) : G.Adj z v := by
      by_cases av : a = v
      · exact av ▸ za
      by_cases bv : b = v
      · exact bv ▸ zb
      apply no_diamond m (bU ab) (bU bb) edge (in_common.mpr ⟨zu, za.symm, zb.symm⟩)
        (in_common.mpr ⟨bU vb, cb ab vb av, cb bb vb bv⟩) (by rintro rfl; contradiction)
    have larger : G.IsClique ((insert z B : Finset V) : Set V) := by
      rw [coe_insert]; exact cb.insert (fun v hv _ => all v hv)
    have := big _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset zu bU), larger⟩)
    rw [card_insert_of_notMem out] at this; omega
  apply no_insulated m bU (by omega) _ colors
  intro x xu xb y yu yb link a ab xa b bb yb' ; rcases link with rfl | edge
  · exact unique x xu xb ab bb xa yb'
  · by_contra ne
    have no₁ : ¬ G.Adj x b := fun e => ne (unique x xu xb ab bb xa e)
    have no₂ : ¬ G.Adj y a := fun e => ne (unique y yu yb ab bb e yb')
    exact no_square m xu yu (bU bb) (bU ab) (fun h => xb (h ▸ bb)) (fun h => yb (h ▸ ab))
      no₁ no₂ edge yb'.symm (cb bb ab (Ne.symm ne)) xa

private lemma no_hex {U : Finset V} {k : ℕ} (m : Minimal G U k) {a b c d e f : V}
    (au : {a, c, e} ⊆ U) (bu : {b, d, f} ⊆ U) (dis : Disjoint ({a, c, e} : Finset V) {b, d, f})
    (sa : Stable G {a, c, e}) (sb : Stable G {b, d, f}) (ca : ({a, c, e} : Finset V).card = 3)
    (cb : ({b, d, f} : Finset V).card = 3) (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d)
    (de : G.Adj d e) (ef : G.Adj e f) (fa : G.Adj f a) : False := by
  apply no_block m _ _ (by decide : 2 ≤ 3) au bu dis sa sb ca cb
  intro I sub st
  by_cases lt : I.card < 3
  · exact .inl lt
  by_cases ia : I ⊆ {a, c, e}
  · exact .inr (.inl (eq_of_subset_of_card_le ia (by omega)))
  by_cases ib : I ⊆ {b, d, f}
  · exact .inr (.inr (eq_of_subset_of_card_le ib (by omega)))
  obtain ⟨x, xi, xa⟩ := not_subset.mp ia; obtain ⟨y, yi, yb⟩ := not_subset.mp ib
  have xb := (mem_union.mp (sub xi)).resolve_left xa
  have ya := (mem_union.mp (sub yi)).resolve_right yb
  have left : (I ∩ {a, c, e}).card ≤ 1 := by
    apply card_le_one.mpr; intro v hv w hw
    simp only [mem_inter, mem_insert, mem_singleton] at hv hw xb
    grind [Stable, SimpleGraph.adj_comm]
  have right : (I ∩ {b, d, f}).card ≤ 1 := by
    apply card_le_one.mpr; intro v hv w hw
    simp only [mem_inter, mem_insert, mem_singleton] at hv hw ya
    grind [Stable, SimpleGraph.adj_comm]
  have := card_attach I sub; omega

-- An exterior path between positions i<j closes up with either arc of the circle.
-- Minimality bounds both complementary arc lengths.
private lemma detours {U : Finset V} {n : ℕ} (C : RingOn G U n)
    (short : ∀ d, Nonempty (RingOn G U d) → n ≤ d) (i j : ℕ) (lt : i < j) (jn : j < n)
    (L : List V) (ne : L ≠ []) (nd : L.Nodup) (off : ∀ x ∈ L, x ∉ C.nodes) (inside : ∀ x ∈ L, x ∈ U)
    (p : (C.v j :: (L ++ [C.v i])).IsChain G.Adj)
    (q : (C.v i :: (L.reverse ++ [C.v j])).IsChain G.Adj) :
    n ≤ (j - i) + 1 + L.length ∧ n ≤ (n - (j - i)) + 1 + L.length := by
  have pos := List.length_pos_iff.mpr ne
  have e₁ : i + (j - i) = j := by omega
  have e₂ : j + (n - (j - i)) = i + n := by omega
  constructor
  · apply short; apply cut_arc C i (j - i) (by omega) L nd off inside _ (by omega)
    rwa [e₁]
  · rw [← List.length_reverse (as := L)]
    apply short; apply cut_arc C j (n - (j - i)) (by omega) L.reverse (by simpa using nd)
      (fun x h => off x (by simpa using h)) (fun x h => inside x (by simpa using h)) _
      (by simp; omega)
    rwa [e₂, C.period]

private lemma odd_shield {U : Finset V} {k n : ℕ} (m : Minimal G U k) (C : RingOn G U n)
    (large : 5 ≤ n) (odd : n % 2 = 1) (short : ∀ d, Nonempty (RingOn G U d) → n ≤ d) :
    Insulated G U C.nodes := by
  classical
  have clean := clean_shortest C short
  have uniq (x) (xu : x ∈ U) (out : x ∉ C.nodes) {a b} (am : a ∈ C.nodes) (bm : b ∈ C.nodes)
      (xa : G.Adj x a) (xb : G.Adj x b) : a = b := by
    have ord (i j : ℕ) (lt : i < j) (jn : j < n) (ex : G.Adj x (C.v i)) (ey : G.Adj x (C.v j)) :
        False := by
      obtain ⟨h₁, h₂⟩ := detours C short i j lt jn [x] (by simp) (by simp)
        (by simpa using out) (by simpa using xu) (by simp [List.isChain_cons_cons, ex, ey.symm])
        (by simp [List.isChain_cons_cons, ex.symm, ey])
      simp only [List.length_singleton] at h₁ h₂; omega
    obtain ⟨i, hi, rfl⟩ := mem_image.mp am; obtain ⟨j, hj, rfl⟩ := mem_image.mp bm
    rcases lt_trichotomy i j with lt | rfl | gt
    · exact (ord _ _ lt (mem_range.mp hj) xa xb).elim
    · rfl
    · exact (ord _ _ gt (mem_range.mp hi) xb xa).elim
  have badThree {x y} (xu : x ∈ U) (yu : y ∈ U) (xo : x ∉ C.nodes) (yo : y ∉ C.nodes)
      (xy : G.Adj x y) (t : ℕ) (five : n = 5) (xa : G.Adj x (C.v t))
      (yd : G.Adj y (C.v (t + 3))) : False := by
    let a := C.v t; let b := C.v (t + 1); let c := C.v (t + 2); let d := C.v (t + 3)
    have diff (i j : ℕ) (hi : i < 4) (hj : j < 4) (ne : i ≠ j) : C.v (t + i) ≠ C.v (t + j) := by
      intro eq; have h := (Nat.ModEq.add_iff_left (Nat.ModEq.refl t)).mp ((C.same ..).mp eq)
      change i % n = j % n at h
      rw [five, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h; contradiction
    have off₂ (j : ℕ) : ¬ G.Adj (C.v j) (C.v (j + 2)) := by
      intro h; rcases clean _ _ h with h | h <;> dsimp [Nat.ModEq] at h <;> rw [five] at h <;> omega
    have dc : a ≠ c := by
      simpa only [Nat.add_zero] using diff 0 2 (by decide) (by decide) (by decide)
    have ab : G.Adj a b := C.next _; have bc : G.Adj b c := C.next _
    have cd : G.Adj c d := C.next _
    have ac : ¬ G.Adj a c := off₂ t; have bd : ¬ G.Adj b d := off₂ (t + 1)
    have yd_only (z) (zC : z ∈ C.nodes) (ne : z ≠ d) : ¬ G.Adj y z :=
      fun h => ne (uniq y yu yo zC (C.node _) h yd)
    have xa_only (z) (zC : z ∈ C.nodes) (ne : z ≠ a) : ¬ G.Adj x z :=
      fun h => ne (uniq x xu xo zC (C.node _) h xa)
    have ad : a ≠ d := by
      simpa only [Nat.add_zero] using diff 0 3 (by decide) (by decide) (by decide)
    have bD : b ≠ d := diff 1 3 (by decide) (by decide) (by decide)
    have aC : a ∈ C.nodes := C.node _; have bC : b ∈ C.nodes := C.node _
    have cC : c ∈ C.nodes := C.node _; have dC : d ∈ C.nodes := C.node _
    have na := yd_only a aC ad; have nc := yd_only c cC cd.ne
    have nb := xa_only b bC ab.ne.symm; have nd := xa_only d dC ad.symm
    have neq := xy.ne; have eab := ab.ne; have ebc := bc.ne; have ecd := cd.ne
    have au := C.sub aC; have bu := C.sub bC; have cu := C.sub cC; have du := C.sub dC
    apply no_hex m (a := a) (b := b) (c := c) (d := d) (e := y) (f := x)
      (insert_subset au (insert_subset cu (singleton_subset_iff.mpr yu)))
      (insert_subset bu (insert_subset du (singleton_subset_iff.mpr xu)))
      _ _ _ _ _ ab bc cd yd.symm xy.symm xa
    · apply disjoint_left.mpr; intro z h₁ h₂; simp only [mem_insert, mem_singleton] at h₁ h₂; grind
    · intro z h₁ w h₂; simp only [mem_insert, mem_singleton] at h₁ h₂; grind [SimpleGraph.adj_comm]
    · intro z h₁ w h₂; simp only [mem_insert, mem_singleton] at h₁ h₂; grind [SimpleGraph.adj_comm]
    · simp [dc, show a ≠ y by grind, show c ≠ y by grind]
    · simp [bD, show b ≠ x by grind, show d ≠ x by grind]
  have ord {x y} (xu : x∈U) (xo : x ∉ C.nodes) (yu : y∈U) (yo : y ∉ C.nodes) (xy : G.Adj x y)
      (i j : ℕ) (lt : i<j) (jn : j<n) (xa : G.Adj x (C.v i)) (yb : G.Adj y (C.v j)) : False := by
    have off : ∀ z ∈ [y, x], z ∉ C.nodes := by simp [xo, yo]
    obtain ⟨h₁, h₂⟩ := detours C short i j lt jn [y, x] (by simp) (by simp [xy.ne.symm]) off
      (by simp [yu, xu]) (by simp [List.isChain_cons_cons, yb.symm, xy.symm, xa])
      (by simp [List.isChain_cons_cons, xa.symm, xy, yb])
    simp only [List.length_cons, List.length_nil] at h₁ h₂
    have five : n = 5 := by omega
    rcases (by omega : j = i + 3 ∨ i + n = j + 3) with h | h
    · apply badThree xu yu xo yo xy i five xa; rwa [←h]
    · apply badThree yu xu yo xo xy.symm j five yb; rwa [←h, C.period]
  intro x xu xo y yu yo link a am xa b bm yb
  rcases link with rfl | xy
  · exact uniq x xu xo am bm xa yb
  obtain ⟨i, hi, rfl⟩ := mem_image.mp am; obtain ⟨j, hj, rfl⟩ := mem_image.mp bm
  rcases lt_trichotomy i j with lt | rfl | gt
  · exact (ord xu xo yu yo xy _ _ lt (mem_range.mp hj) xa yb).elim
  · rfl
  · exact (ord yu yo xu xo xy.symm _ _ gt (mem_range.mp hi) yb xa).elim

omit [DecidableEq V] in
private lemma impossible {U : Finset V} {k : ℕ} (m : Minimal G U k) : False := by
  classical
  have existsCycle := some_ring m
  let n := Nat.find existsCycle
  obtain ⟨C⟩ : Nonempty (RingOn G U n) := Nat.find_spec existsCycle
  have short : ∀ d, Nonempty (RingOn G U d) → n ≤ d := fun _ => Nat.find_min' existsCycle
  have clean := clean_shortest C short
  have long := C.long
  by_cases even : n % 2 = 0
  · exact no_even_ring m C clean even
  have odd : n % 2 = 1 := by omega
  have big : 5 ≤ n := by
    by_contra! small
    have three : n = 3 := by omega
    apply no_triangle m C.sub _ (by rw [C.size]; omega)
    intro a am b bm ne
    obtain ⟨i, hi, rfl⟩ := mem_image.mp am; obtain ⟨j, hj, rfl⟩ := mem_image.mp bm
    have lt₁ := mem_range.mp hi; have lt₂ := mem_range.mp hj
    have ij : i ≠ j := fun e => ne (congrArg C.v e)
    have adj : cyclicAdj n i j := (mod_adj long lt₁ lt₂).mpr (by omega)
    rcases adj with eq | eq
    · exact (C.same _ _).mpr eq ▸ C.next i
    · exact ((C.same _ _).mpr eq ▸ C.next j).symm
  have loss : 2 * alpha G C.nodes < C.nodes.card := by
    obtain ⟨I, sub, st, size⟩ := alpha_spec G C.nodes
    have bound := (ring_pair_count C sub st).1
    rw [C.size]; omega
  have pos : 0 < k := by have := good_iff.mp m.good C.nodes C.sub; omega
  apply no_insulated m C.sub loss (odd_shield m C big odd short)
  let ix (x : V) := if hx : x ∈ C.nodes then (mem_image.mp hx).choose else 0
  have index (x) (hx : x ∈ C.nodes) : ix x < n ∧ C.v (ix x) = x := by
    simp only [ix, dite_eq_left hx]; have h := (mem_image.mp hx).choose_spec
    exact ⟨mem_range.mp h.1, h.2⟩
  let color (x : V) := if ix x + 1 = n then 2 else ix x % 2
  refine ⟨color, ?_, ?_⟩
  · intro x hx; dsimp [color]; split <;> omega
  · intro x hx y hy edge
    obtain ⟨ltx, ex⟩ := index x hx; obtain ⟨lty, ey⟩ := index y hy
    have circle := (mod_adj long ltx lty).mp (clean (ix x) (ix y) (ex.symm ▸ ey.symm ▸ edge))
    dsimp only [color]; split_ifs <;> omega

private lemma paint_good {V : Type*} (G : SimpleGraph V) (U : Finset V) (k : ℕ)
    (good : Good G U k) : Paint G U (k + 2) := by
  generalize count : U.card = n
  induction n using Nat.strong_induction_on generalizing G U k with
  | ind n ih =>
    by_contra bad
    exact impossible
      (⟨good, bad, fun H W lt b h => ih W.card (count ▸ lt) H W b h rfl⟩ : Minimal G U k)

end MathlibExt.GraphTheory.Folkman

@[expose] public section

namespace MathlibExt.GraphTheory.IndependentSetsChromaticBoundErdosProblem922Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #922, https://www.erdosproblems.com/922 (status
PROVED). UnsolvedMath record UM-30007089 (`EP-922`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Finite graphs (`V : Type` with `Fintype V`). A subgraph on a vertex set `S` has at least the
independent sets of the induced subgraph on `S`, so the hypothesis for all subgraphs is the same as
for all vertex sets `S`, which is how it is stated; `|I| ≥ (|S| - k)/2` is written `|S| - k ≤ 2|I|`
in `ℤ`, and chromatic number at most `k + 2` is `G.Colorable (k + 2)`. Compared with the
formal-conjectures statement `ErdosProblems/922.lean` (equivalent; no code imported).
-/

/-- Erdős Problem 922: for every `k ≥ 0`, a finite graph in which every set of `h` vertices
contains an independent set of size at least `(h - k) / 2` has chromatic number at most `k + 2`.
(Independent sets of a subgraph on a vertex set `S` include those of the induced subgraph on `S`,
so it suffices to require the bound for induced subgraphs.) -/
def chromaticBoundFromIndependentSets : Prop :=
  ∀ (k : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),
    (∀ S : Finset V, ∃ I ⊆ S, G.IsIndepSet (I : Set V) ∧ (S.card : ℤ) - k ≤ 2 * I.card) →
      G.Colorable (k + 2)

/--
Resolved true: Folkman proved that a graph in which every subgraph on `h` vertices has an
independent set of size at least `(h - k)/2` has chromatic number at most `k + 2` (Erdős and Hajnal
could not prove the case `k = 1`); erdosproblems.com/922 lists the problem as proved. Source: T. F.
Bloom, Erdős Problems, Problem #922, https://www.erdosproblems.com/922 (status PROVED); resolution:
J. H. Folkman, An upper bound on the chromatic number of a graph (1970), 437-457,
erdosproblems.com/922: 'This is true, and was proved by Folkman', https://www.erdosproblems.com/922.
-/
public theorem chromaticBoundFromIndependentSets_holds : chromaticBoundFromIndependentSets := by
  classical
  intro k V _ G condition
  have good : MathlibExt.GraphTheory.Folkman.Good G Finset.univ k := by
    intro S _; obtain ⟨I, sub, independent, size⟩ := condition S
    exact ⟨I, sub, MathlibExt.GraphTheory.Folkman.stable_iff.mpr independent, by omega⟩
  obtain ⟨f, range, proper⟩ := MathlibExt.GraphTheory.Folkman.paint_good G _ _ good
  exact ⟨.mk (fun x => ⟨f x, range _ (Finset.mem_univ _)⟩)
    (fun {_ _} edge eqn =>
      proper (Finset.mem_univ _) (Finset.mem_univ _) edge (congrArg Fin.val eqn))⟩

end MathlibExt.GraphTheory.IndependentSetsChromaticBoundErdosProblem922Wanted
