/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max

/-!
# Gallai's modular decomposition

Work within a finite vertex set so recursive nodes retain the original vertex labels. A
strong module is tested against *all* modules, not just the other strong ones. The children
are its maximal proper nonempty strong modules, not all its maximal ordinary modules.
-/
namespace SimpleGraph.ModularDecomposition
open Finset Function
variable {V : Type*} (G : SimpleGraph V)

/-- **Module of an induced graph.** A set `A` inside `S` is a module if each vertex of `S`
outside `A` sees either all or none of `A`. No condition is placed on edges internal to `A`.

Source: Michel Habib and Christophe Paul, [*A Survey on Algorithmic Aspects of Modular Decomposition*, Definition 5, p. 6](https://www.irif.fr/~habib/Documents/md-survey.pdf#page=6). -/
@[expose] public def IsModuleOn (S A : Finset V) : Prop := A ⊆ S ∧
  ∀ z ∈ S, z ∉ A → ∀ x ∈ A, ∀ y ∈ A, G.Adj z x ↔ G.Adj z y

/-- **Strong module.** A module is strong if every module meeting it is nested with it. In
particular singleton vertices and the whole vertex set are strong.

Source: Habib–Paul, [§§2.1–2.2, pp. 3–6](https://www.irif.fr/~habib/Documents/md-survey.pdf#page=6). -/
@[expose] public def Strong (S A : Finset V) : Prop := IsModuleOn G S A ∧
  ∀ B ∈ S.powerset, IsModuleOn G S B → ∀ x ∈ A, x ∈ B → A ⊆ B ∨ B ⊆ A

private lemma strong_self (S : Finset V) : Strong G S S :=
  ⟨⟨Subset.rfl, fun _ m no => (no m).elim⟩, fun _ _ mod _ _ _ => Or.inr mod.1⟩

private lemma strong_single {S : Finset V} {x} (mem : x ∈ S) : Strong G S {x} := by
  classical refine ⟨⟨singleton_subset_iff.mpr mem, ?_⟩, ?_⟩
  · intro z _ _ u hu v hv; rw [mem_singleton.mp hu, mem_singleton.mp hv]
  · intro B _ _ y hy yb; exact Or.inl (singleton_subset_iff.mpr (mem_singleton.mp hy ▸ yb))

private lemma nested {S A B : Finset V} (sa : Strong G S A) (mb : IsModuleOn G S B)
    {x} (xa : x ∈ A) (xb : x ∈ B) : A ⊆ B ∨ B ⊆ A := sa.2 B (mem_powerset.mpr mb.1) mb x xa xb

private lemma maxim {S A : Finset V} {P : Finset V → Prop} (h : P A) (sub : A ⊂ S) :
    ∃ B, A ⊆ B ∧ B ⊂ S ∧ P B ∧ ∀ D, B ⊆ D → D ⊂ S → P D → D = B := by
  classical
  let T := S.powerset.filter fun B => A ⊆ B ∧ B ⊂ S ∧ P B
  have m : A ∈ T := mem_filter.mpr ⟨mem_powerset.mpr sub.le, Subset.rfl, sub, h⟩
  obtain ⟨B, bm, best⟩ := exists_max_image T Finset.card ⟨A, m⟩
  obtain ⟨_, ab, bs, pb⟩ := mem_filter.mp bm; refine ⟨B, ab, bs, pb, ?_⟩
  intro D bd ds pd; exact (eq_of_subset_of_card_le bd (best D (mem_filter.mpr
    ⟨mem_powerset.mpr ds.le, ab.trans bd, ds, pd⟩))).symm

private abbrev Child (S A : Finset V) := A.Nonempty ∧ A ⊂ S ∧ Strong G S A ∧
  ∀ B ∈ S.powerset, A ⊆ B → B ⊂ S → Strong G S B → B = A

/-- **Maximal modular partition.** Enumerate the maximal proper nonempty strong modules of
`G[S]`. Distinct parts are disjoint, and they cover `S` whenever `S` has at least two vertices.

Source: Habib–Paul, [§2.2, Definition 6 and the maximal modular partition, p. 6](https://www.irif.fr/~habib/Documents/md-survey.pdf#page=6). -/
public noncomputable def children (S : Finset V) : Finset (Finset V) := by
  classical exact S.powerset.filter (Child G S)

private lemma child {S A : Finset V} : A ∈ children G S ↔ Child G S A := by
  classical rw [children, mem_filter]; exact ⟨And.right, fun h => ⟨mem_powerset.mpr h.2.1.le, h⟩⟩

/-- **Recognizing the children of a region.** Membership in the canonical partition means
being a nonempty proper strong module maximal among proper strong modules. This criterion
uses the original vertex labels, with no choice of a representative.

Source: Habib–Paul, [§2.2, Definition 6, p. 6](https://www.irif.fr/~habib/Documents/md-survey.pdf#page=6). -/
public theorem mem_children_iff {S A : Finset V} : A ∈ children G S ↔
    A.Nonempty ∧ A ⊂ S ∧ Strong G S A ∧
      ∀ B ∈ S.powerset, A ⊆ B → B ⊂ S → Strong G S B → B = A := child G

private lemma extend_child {S A : Finset V} (str : Strong G S A) (ne : A.Nonempty) (sub : A ⊂ S) :
    ∃ B ∈ children G S, A ⊆ B := by
  obtain ⟨B, ab, bs, pb, mx⟩ := maxim str sub
  exact ⟨B, (child G).mpr ⟨ne.mono ab, bs, pb, fun D _ => mx D⟩, ab⟩

private lemma identical {S A B : Finset V} (ha : A ∈ children G S) (hb : B ∈ children G S)
    {x} (xa : x ∈ A) (xb : x ∈ B) : A = B := by
  have a := (child G).mp ha; have b := (child G).mp hb
  rcases nested G a.2.2.1 b.2.2.1.1 xa xb with h | h
  · exact (a.2.2.2 _ (mem_powerset.mpr b.2.1.le) h b.2.1 b.2.2.1).symm
  · exact b.2.2.2 _ (mem_powerset.mpr a.2.1.le) h a.2.1 a.2.2.1

/-- **Unique child containing a vertex.** At a nonsingleton node each vertex belongs to
exactly one maximal proper strong module. Thus the children form a partition without a
choice of splitting order or representatives.

Source: Habib–Paul, [§2.2, pp. 6–8](https://www.irif.fr/~habib/Documents/md-survey.pdf#page=6). -/
public theorem partition {S : Finset V} (size : 1 < S.card) {x} (hx : x ∈ S) :
    ∃! A, A ∈ children G S ∧ x ∈ A := by
  classical
  have sub : {x} ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr hx, fun eq => by
    rw [← eq, card_singleton] at size; omega⟩
  obtain ⟨A, mem, xa⟩ := extend_child G (strong_single G hx) (singleton_nonempty _) sub
  have h := xa (mem_singleton_self _)
  exact ⟨A, ⟨mem, h⟩, fun B hb => identical G hb.1 mem hb.2 h⟩

/-- **Representative quotient graph.** Its vertices are the children of the given node.
Distinct blocks are adjacent exactly when some original edge joins them. Uniformity implies
that using any other representatives gives the same answer.

Source: Habib–Paul, [§2.2, Definition 7 and Observation 1, p. 6](https://www.irif.fr/~habib/Documents/md-survey.pdf#page=6). -/
@[expose] public def quotient (S : Finset V) : SimpleGraph (children G S) where
  Adj A B := A ≠ B ∧ ∃ x ∈ A.val, ∃ y ∈ B.val, G.Adj x y
  symm := ⟨by rintro A B ⟨ne, x, xa, y, yb, e⟩; exact ⟨ne.symm, y, yb, x, xa, e.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **Uniform adjacency between different blocks.** An edge of the representative quotient
is equivalent to adjacency of *every* chosen pair of representatives of the two blocks.

Source: Habib–Paul, [§2.2, Observation 1 and Definition 7, p. 6](https://www.irif.fr/~habib/Documents/md-survey.pdf#page=6). -/
public theorem quotient_adj {S : Finset V} {A B : children G S} (ne : A ≠ B) {x y : V}
    (xa : x ∈ A.val) (yb : y ∈ B.val) : (quotient G S).Adj A B ↔ G.Adj x y := by
  refine ⟨?_, fun e => ⟨ne, x, xa, y, yb, e⟩⟩
  rintro ⟨_, u, ua, v, vb, e⟩
  have a := ((child G).mp A.prop).2.2.1.1; have b := ((child G).mp B.prop).2.2.1.1
  have away (z) (za : z ∈ A.val) : z ∉ B.val :=
    fun m => ne (Subtype.ext (identical G A.prop B.prop za m))
  have vu := a.2 v (b.1 vb) (fun va => away v va vb) u ua x xa
  exact (b.2 x (a.1 xa) (away x xa) v vb y yb).mp (vu.mp e.symm).symm

private lemma union_mod [DecidableEq V] {S A B : Finset V} (a : IsModuleOn G S A)
    (b : IsModuleOn G S B) {i} (ia : i ∈ A) (ib : i ∈ B) : IsModuleOn G S (A ∪ B) := by
  refine ⟨union_subset a.1 b.1, ?_⟩; intro z zs out u hu v hv
  have toI (w) (m : w ∈ A ∪ B) : G.Adj z w ↔ G.Adj z i := by
    rcases mem_union.mp m with h | h
    · exact a.2 z zs (fun k => out (mem_union_left _ k)) w h i ia
    · exact b.2 z zs (fun k => out (mem_union_right _ k)) w h i ib
  exact (toI u hu).trans (toI v hv).symm

-- A maximal ordinary module which is not strong gives a monochromatic cut: an overlapping
-- module must cover the rest of the graph, since its union with the maximal module is a module.
private lemma bad_cut {S A : Finset V} (a : IsModuleOn G S A)
    (mx : ∀ B, A ⊆ B → B ⊂ S → IsModuleOn G S B → B = A) (bad : ¬Strong G S A) :
    ∃ t : Prop, ∀ x ∈ A, ∀ y ∈ S, y ∉ A → (G.Adj x y ↔ t) := by
  classical
  have no : ¬(∀ B ∈ S.powerset, IsModuleOn G S B → ∀ x ∈ A, x ∈ B → A ⊆ B ∨ B ⊆ A) :=
    fun h => bad ⟨a, h⟩
  push Not at no; obtain ⟨B, _, b, i, ia, ib, na, nb⟩ := no
  obtain ⟨u, ua, ub⟩ := Finset.not_subset.mp na
  have cover : A ∪ B = S := by
    by_contra n; have eq := mx _ subset_union_left (Finset.ssubset_iff_subset_ne.mpr
      ⟨union_subset a.1 b.1, n⟩) (union_mod G a b ia ib)
    exact nb (eq ▸ subset_union_right)
  refine ⟨G.Adj u i, ?_⟩; intro x xa y ys ya
  have yb := (mem_union.mp (cover ▸ ys)).resolve_left ya
  exact G.adj_comm x y |>.trans ((a.2 y ys ya x xa u ua).trans ((G.adj_comm y u).trans
    (b.2 u (a.1 ua) ub y yb i ib)))


private lemma compl_mod {S A : Finset V} : IsModuleOn Gᶜ S A ↔ IsModuleOn G S A := by
  have eq {z x y : V} (zx : z ≠ x) (zy : z ≠ y) :
      (Gᶜ.Adj z x ↔ Gᶜ.Adj z y) ↔ (G.Adj z x ↔ G.Adj z y) := by
    simp [compl_adj, zx, zy]; tauto
  unfold IsModuleOn; apply and_congr_right; intro _
  apply forall₂_congr; intro z zs; apply forall_congr'; intro za
  apply forall₂_congr; intro x xa; apply forall₂_congr; intro y ya
  exact eq (ne_of_mem_of_not_mem xa za).symm (ne_of_mem_of_not_mem ya za).symm

private lemma compl_strong {S A : Finset V} : Strong Gᶜ S A ↔ Strong G S A := by
  simp only [Strong, compl_mod]

/-- **Complement invariance of the modular partition.** Complementing adjacency preserves
all modules, strong modules and maximal proper strong blocks. It interchanges complete and
edgeless quotients without changing the partition of labels.

Source: Habib–Paul, [§2.2, pp. 6–8](https://www.irif.fr/~habib/Documents/md-survey.pdf#page=8). -/
public theorem children_compl (S : Finset V) : children Gᶜ S = children G S := by
  ext A; simp only [child, Child, compl_strong]

private noncomputable def component (S : Finset V) (r : S) : Finset V := by
  classical exact S.filter (fun x => ∃ hx : x ∈ S, (G.induce (S : Set V)).Reachable r ⟨x, hx⟩)
private lemma component_sub {S : Finset V} (r : S) : component G S r ⊆ S := by
  classical exact filter_subset ..
private lemma in_component {S : Finset V} (r x : S) : x.val ∈ component G S r ↔
    (G.induce (S : Set V)).Reachable r x := by classical simp [component, x.prop]
private lemma closed {S : Finset V} {r : S} {x y} (xc : x ∈ component G S r) (ys : y ∈ S)
    (e : G.Adj x y) : y ∈ component G S r := by
  let u : S := ⟨x, component_sub G r xc⟩; let v : S := ⟨y, ys⟩
  have adj : (G.induce (S : Set V)).Adj u v := e
  exact (in_component G r v).mpr (((in_component G r u).mp xc).trans adj.reachable)

private lemma strong_component {S : Finset V} (r : S) : Strong G S (component G S r) := by
  let C := component G S r
  refine ⟨⟨component_sub G r, ?_⟩, ?_⟩
  · intro z zs out x xc y yc
    exact iff_of_false (fun e => out (closed G xc zs e.symm)) (fun e => out (closed G yc zs e.symm))
  · intro B _ mb i ic ib; by_cases sub : B ⊆ C
    · exact Or.inr sub
    obtain ⟨b, bb, bc⟩ := Finset.not_subset.mp sub
    left; intro x xc
    let u : S := ⟨i, mb.1 ib⟩; let v : S := ⟨x, component_sub G r xc⟩
    have reach := ((in_component G r u).mp ic).symm.trans ((in_component G r v).mp xc)
    have both {w : S} (h : Relation.ReflTransGen (G.induce (S : Set V)).Adj u w) :
        w.val ∈ C ∧ w.val ∈ B := by
      induction h with
      | refl => exact ⟨ic, ib⟩
      | @tail p q _ edge ih =>
        have pq : G.Adj p.val q.val := edge
        have qc := closed G ih.1 q.prop pq
        refine ⟨qc, ?_⟩; by_contra out
        exact bc (closed G qc (mb.1 bb) ((mb.2 q.val q.prop out p.val ih.2 b bb).mp pq.symm))
    exact (both ((reachable_iff_reflTransGen ..).mp reach)).2

private lemma cut_disconnect {S A : Finset V} (asub : A ⊂ S) (non : A.Nonempty)
    (none : ∀ x ∈ A, ∀ y ∈ S, y ∉ A → ¬G.Adj x y) : ¬(G.induce (S : Set V)).Preconnected := by
  obtain ⟨x, xa⟩ := non; obtain ⟨y, ys, ya⟩ := Finset.exists_of_ssubset asub
  intro h; let u : S := ⟨x, asub.le xa⟩; let v : S := ⟨y, ys⟩
  have keep {w : S} (reach : Relation.ReflTransGen (G.induce (S : Set V)).Adj u w) : w.val ∈ A := by
    induction reach with
    | refl => exact xa
    | @tail p q _ edge ih => by_contra out; exact none p.val ih q.val q.prop out edge
  exact ya (keep ((reachable_iff_reflTransGen ..).mp (h u v)))

private lemma component_in {S A : Finset V} (disc : ¬(G.induce (S : Set V)).Preconnected)
    (part : A ∈ children G S) (r : S) (ra : r.val ∈ A) : component G S r ⊆ A := by
  let C := component G S r; have rc : r.val ∈ C := (in_component G r r).mpr Reachable.rfl
  have proper : C ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨component_sub G r, fun eq => by
    apply disc; intro u v
    have all (w : S) : w.val ∈ C := (congrArg (fun A : Finset V => w.val ∈ A) eq).mpr w.prop
    exact ((in_component G r u).mp (all u)).symm.trans ((in_component G r v).mp (all v))⟩
  have a := (child G).mp part; have sc := strong_component G r
  rcases nested G sc a.2.2.1.1 rc ra with sub | sub
  · exact sub
  · exact (a.2.2.2 C (mem_powerset.mpr proper.le) sub proper sc).le

private lemma no_cross {S A B : Finset V} (disc : ¬(G.induce (S : Set V)).Preconnected)
    (pa : A ∈ children G S) (pb : B ∈ children G S) (ne : A ≠ B) {x y} (xa : x ∈ A) (yb : y ∈ B) :
    ¬G.Adj x y := by
  intro edge
  have a := (child G).mp pa; have b := (child G).mp pb
  let r : S := ⟨x, a.2.1.le xa⟩; let C := component G S r
  have xc : x ∈ C := (in_component G r r).mpr Reachable.rfl
  have yc := closed G xc (b.2.1.le yb) edge
  exact ne (identical G pa pb (component_in G disc pa r xa yc) yb)

private lemma empty_quotient {S : Finset V} (disc : ¬(G.induce (S : Set V)).Preconnected) :
    quotient G S = ⊥ := by
  ext A B; apply iff_of_false _ id; rintro ⟨ne, x, xa, y, yb, e⟩
  exact no_cross G disc A.prop B.prop (fun eq => ne (Subtype.ext eq)) xa yb e

private lemma complete_quotient {S : Finset V} (disc : ¬(Gᶜ.induce (S : Set V)).Preconnected) :
    quotient G S = ⊤ := by
  ext A B; refine ⟨And.left, fun ne => ?_⟩
  obtain ⟨x, xa⟩ := ((child G).mp A.prop).1; obtain ⟨y, yb⟩ := ((child G).mp B.prop).1
  apply (quotient_adj G ne xa yb).mpr; by_contra no
  have cv (M : Finset V) : M ∈ children Gᶜ S ↔ M ∈ children G S := by rw [children_compl]
  have a := (cv _).mpr A.prop; have b := (cv _).mpr B.prop
  apply no_cross Gᶜ disc a b (fun eq => ne (Subtype.ext eq)) xa yb
  exact ⟨fun eq => ne (Subtype.ext (identical G A.prop B.prop (eq ▸ xa) yb)), no⟩

private lemma maximal_strong {S A : Finset V} (primeCase : quotient G S ≠ ⊥ ∧ quotient G S ≠ ⊤)
    (a : IsModuleOn G S A) (non : A.Nonempty) (proper : A ⊂ S)
    (mx : ∀ B, A ⊆ B → B ⊂ S → IsModuleOn G S B → B = A) : Strong G S A := by
  classical
  by_contra bad; obtain ⟨t, cut⟩ := bad_cut G a mx bad
  by_cases val : t
  · apply primeCase.2; apply complete_quotient; apply cut_disconnect Gᶜ proper non
    intro x xa y ys ya h; exact h.2 ((cut x xa y ys ya).mpr val)
  · apply primeCase.1; apply empty_quotient; apply cut_disconnect G proper non
    intro x xa y ys ya h; exact val ((cut x xa y ys ya).mp h)


private noncomputable def expand {S : Finset V} (X : Finset (children G S)) : Finset V := by
  classical exact X.biUnion Subtype.val
private lemma expanded {S : Finset V} {X : Finset (children G S)} {x : V} :
    x ∈ expand G X ↔ ∃ B ∈ X, x ∈ (B : Finset V) := by classical simp [expand]
private lemma in_union {S : Finset V} {X : Finset (children G S)} {A : children G S} {x : V}
    (xa : x ∈ A.val) : x ∈ expand G X ↔ A ∈ X := by
  constructor
  · intro mem; obtain ⟨B, bx, xb⟩ := (expanded G).mp mem
    exact (show B = A from Subtype.ext (identical G B.prop A.prop xb xa)) ▸ bx
  · intro m; exact (expanded G).mpr ⟨A, m, xa⟩

-- Pull a quotient module back to the union of its blocks, and conversely test uniformity
-- using representatives. No arbitrary edge or module is added to the finite input.
private lemma expand_iff {S : Finset V} (size : 1 < S.card) (X : Finset (children G S)) :
    IsModuleOn (quotient G S) univ X ↔ IsModuleOn G S (expand G X) := by
  classical
  constructor
  · intro mod; refine ⟨?_, ?_⟩
    · intro x mem; obtain ⟨B, _, xb⟩ := (expanded G).mp mem; exact ((child G).mp B.prop).2.1.le xb
    · intro z zs out x xm y ym; obtain ⟨B, ⟨bc, zb⟩, _⟩ := partition G size zs
      let b : children G S := ⟨B, bc⟩
      have off : b ∉ X := fun h => out ((expanded G).mpr ⟨b, h, zb⟩)
      obtain ⟨A, ax, xa⟩ := (expanded G).mp xm; obtain ⟨D, dx, yd⟩ := (expanded G).mp ym
      have ba : b ≠ A := fun eq => off (eq ▸ ax); have bd : b ≠ D := fun eq => off (eq ▸ dx)
      exact (quotient_adj G ba zb xa).symm.trans
        ((mod.2 b (mem_univ _) off A ax D dx).trans (quotient_adj G bd zb yd))
  · intro mod; refine ⟨subset_univ _, ?_⟩; intro B _ off A ax D dx
    obtain ⟨z, zb⟩ := ((child G).mp B.prop).1; obtain ⟨x, xa⟩ := ((child G).mp A.prop).1
    obtain ⟨y, yd⟩ := ((child G).mp D.prop).1
    have out : z ∉ expand G X := fun m => off ((in_union G zb).mp m)
    have h := mod.2 z (((child G).mp B.prop).2.1.le zb) out x ((in_union G xa).mpr ax)
      y ((in_union G yd).mpr dx)
    exact (quotient_adj G (ne_of_mem_of_not_mem ax off).symm zb xa).trans
      (h.trans (quotient_adj G (ne_of_mem_of_not_mem dx off).symm zb yd).symm)

/-- **Prime quotient in the modular decomposition.** Here prime means neither complete nor
edgeless and having no proper module of size greater than one. The explicit first two tests
distinguish the degenerate complete and edgeless cases even at small orders.

Source: Habib–Paul, [§§2.2–2.4, pp. 6–9](https://www.irif.fr/~habib/Documents/md-survey.pdf#page=8), for the prime, series and parallel types. -/
@[expose] public def Prime [Fintype V] (G : SimpleGraph V) : Prop :=
  G ≠ ⊥ ∧ G ≠ ⊤ ∧ ∀ A : Finset V, IsModuleOn G univ A → A = univ ∨ A.card ≤ 1

/-- **Gallai's modular decomposition theorem.** At each induced graph with at least two
vertices the quotient by its maximal proper strong modules is edgeless, complete, or prime.
In the prime case every proper quotient module is empty or a singleton.

Source: Habib–Paul, [Theorem 2, p. 8](https://www.irif.fr/~habib/Documents/md-survey.pdf#page=8), crediting Gallai and Chein–Habib–Maurer. -/
public theorem gallai {S : Finset V} (size : 1 < S.card) :
    quotient G S = ⊥ ∨ quotient G S = ⊤ ∨ Prime (quotient G S) := by
  classical
  by_cases bot : quotient G S = ⊥
  · exact Or.inl bot
  by_cases top : quotient G S = ⊤
  · exact Or.inr (Or.inl top)
  refine Or.inr (Or.inr ⟨bot, top, ?_⟩); intro X mod
  by_cases full : X = univ
  · exact Or.inl full
  right; by_contra! large
  obtain ⟨A, ax, D, dx, ne⟩ := one_lt_card.mp large
  obtain ⟨x, xa⟩ := ((child G).mp A.prop).1
  obtain ⟨B, _, off⟩ := Finset.not_subset.mp (show ¬univ ⊆ X from fun h => full (eq_univ_of_forall
    fun i => h (mem_univ i)))
  obtain ⟨z, zb⟩ := ((child G).mp B.prop).1
  have lifted := (expand_iff G size X).mp mod
  have proper : expand G X ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨lifted.1, fun eq => off
    ((in_union G zb).mp ((congrArg (fun M : Finset V => z ∈ M) eq).mpr
      (((child G).mp B.prop).2.1.le zb)))⟩
  obtain ⟨M, sub, ms, mm, mx⟩ := maxim lifted proper
  have xm := sub ((in_union G xa).mpr ax)
  have sm := maximal_strong G ⟨bot, top⟩ mm ⟨x, xm⟩ ms mx
  have part : M ∈ children G S := (child G).mpr ⟨⟨x, xm⟩, ms, sm, fun C _ mc cs c => mx C mc cs c.1⟩
  obtain ⟨y, yd⟩ := ((child G).mp D.prop).1
  exact ne (Subtype.ext ((identical G A.prop part xa xm).trans
    (identical G part D.prop (sub ((in_union G yd).mpr dx)) yd)))

private lemma quotient_cut {S : Finset V} (size : 1 < S.card) {t : Prop}
    (value : ∀ (A B : children G S), A ≠ B → ((quotient G S).Adj A B ↔ t)) :
    ∃ A ∈ children G S, ∀ x ∈ A, ∀ y ∈ S, y ∉ A → (G.Adj x y ↔ t) := by
  obtain ⟨u, us⟩ := card_pos.mp (by omega : 0 < S.card)
  obtain ⟨A, ⟨ac, _⟩, _⟩ := partition G size us; refine ⟨A, ac, ?_⟩
  intro x xa y ys ya; obtain ⟨B, ⟨bc, yb⟩, _⟩ := partition G size ys
  let a : children G S := ⟨A, ac⟩; let b : children G S := ⟨B, bc⟩
  have ne : a ≠ b := fun e =>
     ya ((congrArg (fun M : Finset V => y ∈ M) (congrArg Subtype.val e)).mpr yb)
  exact (quotient_adj G ne xa yb).symm.trans (value _ _ ne)

/-- **Parallel and series nodes detected by connectivity.** At an internal node, the
quotient is edgeless exactly when the induced graph is disconnected, and complete exactly
when the induced complement is disconnected. In particular the third type requires both
graphs to be connected.

Source: Habib–Paul, [§2.2, Theorem 2 and discussion, p. 8](https://www.irif.fr/~habib/Documents/md-survey.pdf#page=8). -/
public theorem node_types {S : Finset V} (size : 1 < S.card) :
    (quotient G S = ⊥ ↔ ¬(G.induce (S : Set V)).Preconnected) ∧
    (quotient G S = ⊤ ↔ ¬(Gᶜ.induce (S : Set V)).Preconnected) := by
  constructor
  · refine ⟨fun eq => ?_, empty_quotient G⟩
    obtain ⟨A, ac, cut⟩ := quotient_cut G size (t := False) (by simp [eq])
    have a := (child G).mp ac; exact cut_disconnect G a.2.1 a.1 fun x xa y ys ya =>
      (cut x xa y ys ya).mp
  · refine ⟨fun eq => ?_, complete_quotient G⟩
    obtain ⟨A, ac, cut⟩ := quotient_cut G size (t := True) (by simp [eq])
    have a := (child G).mp ac; exact cut_disconnect Gᶜ a.2.1 a.1 fun x xa y ys ya h =>
      h.2 ((cut x xa y ys ya).mpr trivial)


/-- **Substitution of graphs into a quotient.** Replace vertex `i` by its fiber graph `H i`.
An edge inside a fiber comes from that graph; an edge between fibers comes from the quotient.

Source: Habib–Paul, [§2.2, p. 8](https://www.irif.fr/~habib/Documents/md-survey.pdf#page=8), for substitution as the inverse of quotienting. -/
@[expose] public def substitute {I : Type*} {X : I → Type*} (Q : SimpleGraph I)
    (H : ∀ i, SimpleGraph (X i)) : SimpleGraph (Σ i, X i) where
  Adj u v := Q.Adj u.1 v.1 ∨ ∃ h : u.1 = v.1, (H v.1).Adj (h ▸ u.2) v.2
  symm := ⟨by
    rintro ⟨i, x⟩ ⟨j, y⟩ (e | ⟨h, e⟩)
    · exact Or.inl e.symm
    · cases h; exact Or.inr ⟨rfl, e.symm⟩⟩
  loopless := ⟨by rintro ⟨i, x⟩ (e | ⟨h, e⟩) <;> exact e.ne rfl⟩

/-- **Reconstruction by substitution.** The graph induced on an internal node is isomorphic
to its representative quotient with the actual induced child graphs substituted back. The
isomorphism sends a vertex in a child to its original label.

Source: Habib–Paul, [§2.2, pp. 6–8](https://www.irif.fr/~habib/Documents/md-survey.pdf#page=7), for the representative graph and substitution. -/
public noncomputable def reconstruct {S : Finset V} (size : 1 < S.card) :
    substitute (quotient G S) (fun A => G.induce (A.val : Set V)) ≃g G.induce (S : Set V) := by
  let f (u : Σ A : children G S, (A.val : Type _)) : S :=
    ⟨u.2.val, ((child G).mp u.1.prop).2.1.le u.2.prop⟩
  refine RelIso.ofBijective f ⟨?_, ?_⟩ ?_
  · rintro ⟨A, x⟩ ⟨B, y⟩ eq
    have val : x.val = y.val := congrArg Subtype.val eq
    have part : A = B := Subtype.ext (identical G A.prop B.prop x.prop (val ▸ y.prop))
    cases part; exact congrArg (Sigma.mk A) (Subtype.ext val)
  · intro z; obtain ⟨A, ⟨ac, za⟩, _⟩ := partition G size z.prop; exact ⟨⟨⟨A, ac⟩, ⟨z.val, za⟩⟩, rfl⟩
  · rintro ⟨A, x⟩ ⟨B, y⟩; by_cases eq : A = B
    · subst B; change G.Adj x.val y.val ↔ (quotient G S).Adj A A ∨ _
      exact ⟨fun e => Or.inr ⟨rfl, e⟩, fun h => h.elim (fun e => (e.ne rfl).elim) (fun ⟨_, e⟩ => e)⟩
    · exact ⟨fun e => Or.inl ((quotient_adj G eq x.prop y.prop).mpr e),
        fun h => h.elim ((quotient_adj G eq x.prop y.prop).mp) (fun ⟨e, _⟩ => (eq e).elim)⟩

/-- **Reconstruction preserves each vertex label.** For any vertex in a child graph, the
substitution isomorphism returns that very label in the parent, not just some isomorphic
copy of the parent graph.

Source: Habib–Paul, [§2.2, pp. 7–8](https://www.irif.fr/~habib/Documents/md-survey.pdf#page=7),
for representative graphs and substitution. -/
public theorem reconstruct_apply {S : Finset V} (size : 1 < S.card) (A : children G S)
    (x : A.val) : ((reconstruct G size) ⟨A, x⟩).val = x.val := by
  unfold reconstruct; rfl

private lemma restrict_mod {S T A : Finset V} (st : T ⊆ S) (at' : A ⊆ T)
    (m : IsModuleOn G S A) : IsModuleOn G T A := ⟨at', fun z zt => m.2 z (st zt)⟩
private lemma promote_mod {S T A : Finset V} (m : IsModuleOn G S T) (a : IsModuleOn G T A) :
    IsModuleOn G S A := by
  refine ⟨a.1.trans m.1, ?_⟩; intro z zs za x xa y ya; by_cases inside : z ∈ T
  · exact a.2 z inside za x xa y ya
  · exact m.2 z zs inside x (a.1 xa) y (a.1 ya)

/-- **Strong modules inside a strong module.** For a strong node `T`, restricting to its
induced graph gives exactly the same strong submodules inside `T` as in the ambient graph.
Thus recursive partitions are partitions of the original strong-module family.

Source: Habib–Paul, [§2.2, pp. 7–8](https://www.irif.fr/~habib/Documents/md-survey.pdf#page=8), recursive construction of the modular decomposition tree. -/
public theorem inside_strong {S T A : Finset V} (t : Strong G S T) (at' : A ⊆ T) :
    Strong G T A ↔ Strong G S A := by
  constructor
  · intro a; refine ⟨promote_mod G t.1 a.1, ?_⟩; intro B _ mb x xa xb
    rcases nested G t mb (at' xa) xb with tb | bt
    · exact Or.inl (at'.trans tb)
    · exact nested G a (restrict_mod G t.1.1 bt mb) xa xb
  · intro a; refine ⟨restrict_mod G t.1.1 at' a.1, ?_⟩
    intro B _ mb x xa xb; exact nested G a (promote_mod G t.1 mb) xa xb

/-- **Nodes of the canonical inclusion tree.** Take precisely the nonempty strong modules
of the region `S`. The empty region has no nodes; a singleton region is a single leaf. The
labels are the original vertex subsets, not names chosen during recursion.

Source: Habib–Paul, [§2.2, Figure 3 and Theorem 2, pp. 7–8](https://www.irif.fr/~habib/Documents/md-survey.pdf#page=7). -/
public noncomputable def nodes (S : Finset V) : Finset (Finset V) := by
  classical exact S.powerset.filter fun A => A.Nonempty ∧ Strong G S A
private lemma node {S A : Finset V} : A ∈ nodes G S ↔ A.Nonempty ∧ Strong G S A := by
  classical rw [nodes, mem_filter]; exact ⟨And.right, fun h => ⟨mem_powerset.mpr h.2.1.1, h⟩⟩

/-- **Tree arcs are the immediate inclusions.** The recursive children of a strong node
are exactly its strict subnodes with no strong node strictly between. This identifies the
recursion with the inclusion tree, independent of any chosen representation of its vertices.

Source: Habib–Paul, [§2.2, pp. 7–8](https://www.irif.fr/~habib/Documents/md-survey.pdf#page=7). -/
public theorem child_iff_cover {S A B : Finset V} (ha : A ∈ nodes G S) :
    B ∈ children G A ↔ B ∈ nodes G S ∧ B ⊂ A ∧
      ∀ M ∈ nodes G S, B ⊆ M → M ⊂ A → M = B := by
  have sa := ((node G).mp ha).2
  constructor
  · intro b; have h := (child G).mp b
    refine ⟨(node G).mpr ⟨h.1, (inside_strong G sa h.2.1.le).mp h.2.2.1⟩, h.2.1, ?_⟩
    intro M m bm ma; exact h.2.2.2 M (mem_powerset.mpr ma.le) bm ma
      ((inside_strong G sa ma.le).mpr ((node G).mp m).2)
  · rintro ⟨bn, ba, cover⟩; have b := (node G).mp bn
    refine (child G).mpr ⟨b.1, ba, (inside_strong G sa ba.le).mpr b.2, ?_⟩
    intro M _ bm ma m
    exact cover M ((node G).mpr ⟨b.1.mono bm, (inside_strong G sa ma.le).mp m⟩) bm ma

/-- **Unique parent of each nonroot node.** Each nonempty strong module other than `S` has
exactly one parent. Every parent strictly contains the child, so following parent arcs must
reach the root in finitely many steps.

Source: Habib–Paul, [§§2.1–2.2, Figures 1 and 3, pp. 4, 7](https://www.irif.fr/~habib/Documents/md-survey.pdf#page=7). -/
public theorem unique_parent {S B : Finset V} (bn : B ∈ nodes G S) (nr : B ≠ S) :
    ∃! A, A ∈ nodes G S ∧ B ∈ children G A := by
  classical
  obtain ⟨non, sb⟩ := (node G).mp bn; obtain ⟨x, xb⟩ := non
  let T := (nodes G S).filter (fun M => B ⊂ M)
  have sm : S ∈ T := mem_filter.mpr ⟨(node G).mpr ⟨⟨x, sb.1.1 xb⟩, strong_self G S⟩,
    Finset.ssubset_iff_subset_ne.mpr ⟨sb.1.1, nr⟩⟩
  obtain ⟨A, mem, mn⟩ := exists_min_image T Finset.card ⟨S, sm⟩
  obtain ⟨an, ba⟩ := mem_filter.mp mem
  have first {M} (m : M ∈ nodes G S) (bm : B ⊂ M) : A ⊆ M := by
    rcases nested G ((node G).mp an).2 ((node G).mp m).2.1 (ba.le xb) (bm.le xb) with am | ma
    · exact am
    · exact (eq_of_subset_of_card_le ma (mn M (mem_filter.mpr ⟨m, bm⟩))).ge
  refine ⟨A, ⟨an, (child_iff_cover G an).mpr ⟨bn, ba, ?_⟩⟩, ?_⟩
  · intro M m bm ma; by_contra ne
    exact ma.not_ge (first m (Finset.ssubset_iff_subset_ne.mpr ⟨bm, Ne.symm ne⟩))
  · rintro M ⟨m, has⟩; obtain ⟨_, bm, cm⟩ := (child_iff_cover G m).mp has
    have am := first m bm; by_contra ne
    exact ba.ne (cm A an ba.le (Finset.ssubset_iff_subset_ne.mpr ⟨am, Ne.symm ne⟩)).symm

/-- **Adjacency at the least common ancestor.** Two distinct original vertices have a
unique least strong node containing both. In that node they fall into different child blocks;
its quotient edge between those blocks is precisely the original adjacency.

Source: Habib–Paul, [§2.2, adjacency reconstruction, p. 7 and Notation 3, p. 8](https://www.irif.fr/~habib/Documents/md-survey.pdf#page=7). -/
public theorem ancestor_decode {S : Finset V} {x y : V} (xs : x ∈ S) (ys : y ∈ S) (ne : x ≠ y) :
    ∃! A, (A ∈ nodes G S ∧ x ∈ A ∧ y ∈ A ∧ ∀ M ∈ nodes G S, x ∈ M → y ∈ M → A ⊆ M) ∧
      ∃ B D : children G A, B ≠ D ∧ x ∈ B.val ∧ y ∈ D.val ∧
        ((quotient G A).Adj B D ↔ G.Adj x y) := by
  classical
  let T := (nodes G S).filter (fun M => x ∈ M ∧ y ∈ M)
  have sm : S ∈ T := mem_filter.mpr ⟨(node G).mpr ⟨⟨x, xs⟩, strong_self G S⟩, xs, ys⟩
  obtain ⟨A, mem, mn⟩ := exists_min_image T Finset.card ⟨S, sm⟩
  obtain ⟨an, xa, ya⟩ := mem_filter.mp mem
  have least (M) (m : M ∈ nodes G S) (xm : x ∈ M) (ym : y ∈ M) : A ⊆ M := by
    rcases nested G ((node G).mp an).2 ((node G).mp m).2.1 xa xm with am | ma
    · exact am
    · exact (eq_of_subset_of_card_le ma (mn M (mem_filter.mpr ⟨m, xm, ym⟩))).ge
  have sz : 1 < A.card := one_lt_card.mpr ⟨x, xa, y, ya, ne⟩
  obtain ⟨B, ⟨bc, xb⟩, _⟩ := partition G sz xa; obtain ⟨D, ⟨dc, yd⟩, _⟩ := partition G sz ya
  have distinct : (⟨B, bc⟩ : children G A) ≠ ⟨D, dc⟩ := by
    intro eq; have same : B = D := congrArg Subtype.val eq
    obtain ⟨b, ba, _⟩ := (child_iff_cover G an).mp bc
    exact ba.not_ge (least B b xb (same ▸ yd))
  refine ⟨A, ⟨⟨an, xa, ya, least⟩, ⟨B, bc⟩, ⟨D, dc⟩, distinct, xb, yd,
    quotient_adj G distinct xb yd⟩, ?_⟩
  rintro M ⟨⟨m, xm, ym, l⟩, _⟩; exact Subset.antisymm (l A an xa ya) (least M m xm ym)


/-- **Connected components are exactly the parallel children.** In a disconnected region,
two vertices lie in the same maximal strong block exactly when there is a walk between them
in the induced graph. Applying this to the complement gives the co-components at series
nodes, since the children are complement invariant.

Source: Habib–Paul, [§2.2, p. 6 and Theorem 2, p. 8](https://www.irif.fr/~habib/Documents/md-survey.pdf#page=6). -/
public theorem component_partition {S : Finset V} (size : 1 < S.card)
    (disc : ¬(G.induce (S : Set V)).Preconnected) (r v : S) :
    (∃ A ∈ children G S, r.val ∈ A ∧ v.val ∈ A) ↔ (G.induce (S : Set V)).Reachable r v := by
  classical
  constructor
  · rintro ⟨A, pa, ra, va⟩; have a := (child G).mp pa
    obtain ⟨z, zs, za⟩ := Finset.exists_of_ssubset a.2.1
    let w : S := ⟨z, zs⟩
    obtain ⟨B, ⟨pb, zb⟩, _⟩ := partition G size zs
    let U := component G S r ∪ component G S w
    have noOut {i j} (ui : i ∈ U) (js : j ∈ S) (e : G.Adj i j) : j ∈ U :=
      (mem_union.mp ui).elim (fun m => mem_union_left _ (closed G m js e))
        (fun m => mem_union_right _ (closed G m js e))
    have um : IsModuleOn G S U := ⟨union_subset (component_sub G r) (component_sub G w),
      fun j js out i im k km => iff_of_false (fun e => out (noOut im js e.symm))
        (fun e => out (noOut km js e.symm))⟩
    have ru : r.val ∈ U := mem_union_left _ ((in_component G r r).mpr Reachable.rfl)
    have zu : z ∈ U := mem_union_right _ ((in_component G w w).mpr Reachable.rfl)
    rcases nested G a.2.2.1 um ra ru with au | ua
    · rcases mem_union.mp (au va) with vc | other
      · exact (in_component G r v).mp vc
      · have vb := component_in G disc pb w zb other
        exact (za ((identical G pa pb va vb) ▸ zb)).elim
    · exact (za (ua zu)).elim
  · intro walk; obtain ⟨A, ⟨pa, ra⟩, _⟩ := partition G size r.prop
    exact ⟨A, pa, ra, component_in G disc pa r ra ((in_component G r v).mpr walk)⟩

/-- **Internal nodes branch and singletons stop.** The partition contains at least two
children exactly at regions with at least two vertices. Regions of size zero or one have no
children. In the nonempty strong-module tree the leaves are therefore exactly the singletons.

Source: Habib–Paul, [§§2.1–2.2, pp. 4–8](https://www.irif.fr/~habib/Documents/md-survey.pdf#page=7), for the inclusion tree of strong modules. -/
public theorem branching (S : Finset V) :
    (1 < S.card → 1 < (children G S).card) ∧ (S.card ≤ 1 → children G S = ∅) := by
  classical
  constructor
  · intro sz; obtain ⟨x, sx⟩ := card_pos.mp (by omega : 0 < S.card)
    obtain ⟨A, ⟨pa, _⟩, _⟩ := partition G sz sx
    obtain ⟨y, ys, ya⟩ := Finset.exists_of_ssubset ((child G).mp pa).2.1
    obtain ⟨B, ⟨pb, yb⟩, _⟩ := partition G sz ys
    exact one_lt_card.mpr ⟨A, pa, B, pb, fun h => ya (h ▸ yb)⟩
  · intro sz; apply eq_empty_iff_forall_notMem.mpr; intro A pa
    have a := (child G).mp pa; have := card_pos.mpr a.1; have := card_lt_card a.2.1; omega

/-- **Testing the module condition.** Check uniform adjacency from each external vertex to
the set. All quantifiers are bounded by the finite input, so this works even if the ambient
vertex type is infinite.

Source: Habib–Paul, [§2.2, Definition 5, p. 6](https://www.irif.fr/~habib/Documents/md-survey.pdf#page=6). -/
@[expose] public def moduleCheck [DecidableEq V] [DecidableRel G.Adj] (S A : Finset V) : Bool :=
  decide (A ⊆ S ∧ ∀ z ∈ S, z ∉ A → ∀ x ∈ A, ∀ y ∈ A, G.Adj z x ↔ G.Adj z y)

/-- **Testing strong modules.** Enumerate candidate modules in the region and require every
one meeting the tested set to be nested with it. Testing only other strong sets would not
implement the strong-module definition.

Source: Habib–Paul, [§§2.1–2.2, pp. 3–6](https://www.irif.fr/~habib/Documents/md-survey.pdf#page=6). -/
@[expose] public def strongCheck [DecidableEq V] [DecidableRel G.Adj] (S A : Finset V) : Bool :=
  moduleCheck G S A && decide (∀ B ∈ S.powerset, moduleCheck G S B = true →
    ∀ x ∈ A, x ∈ B → A ⊆ B ∨ B ⊆ A)

private lemma mod_ok [DecidableEq V] [DecidableRel G.Adj] (S A : Finset V) :
    moduleCheck G S A = true ↔ IsModuleOn G S A := by simp [moduleCheck, IsModuleOn]
private lemma strong_ok [DecidableEq V] [DecidableRel G.Adj] (S A : Finset V) :
    strongCheck G S A = true ↔ Strong G S A := by simp only [strongCheck, Bool.and_eq_true,
      decide_eq_true_eq, mod_ok, Strong]

/-- **Computing the maximal modular partition.** Filter the powerset by nonempty proper
strongness and maximality. This finite reference evaluator does not claim the running time
of specialized modular decomposition algorithms.

Source: Habib–Paul, [§2.2, maximal modular partition, p. 6](https://www.irif.fr/~habib/Documents/md-survey.pdf#page=6); this implementation is exhaustive. -/
@[expose] public def blocks [DecidableEq V] [DecidableRel G.Adj] (S : Finset V) :
    Finset (Finset V) :=
  S.powerset.filter fun A => A.Nonempty ∧ A ⊂ S ∧ strongCheck G S A = true ∧
    ∀ B ∈ S.powerset, A ⊆ B → B ⊂ S → strongCheck G S B = true → B = A

/-- **Correctness of block computation.** The computed vertex subsets are exactly the
canonical children; their labels and hence the quotient do not depend on tie breaking.

Source: Habib–Paul, [§2.2, pp. 6–8](https://www.irif.fr/~habib/Documents/md-survey.pdf#page=6). -/
public theorem blocks_spec [DecidableEq V] [DecidableRel G.Adj] (S : Finset V) :
    blocks G S = children G S := by
  ext A; rw [blocks, mem_filter, child]; simp only [mem_powerset, strong_ok, Child]
  exact ⟨And.right, fun h => ⟨h.2.1.le, h⟩⟩

/-- **Recursive construction of the modular decomposition tree.** Return original-label
nodes, descending only through the computed maximal modular partition. Inclusion supplies
the parent-child relation. A positive budget processes the root; an empty input stays empty.

Source: Habib–Paul, [§2.2, recursion following Theorem 2, p. 8](https://www.irif.fr/~habib/Documents/md-survey.pdf#page=8). -/
@[expose] public def tree [DecidableEq V] [DecidableRel G.Adj] : ℕ → Finset V → Finset (Finset V)
  | 0, _ => ∅
  | k + 1, S => if S.Nonempty then insert S ((blocks G S).biUnion (tree k)) else ∅

/-- **Correctness of the recursive tree.** The vertex count is a sufficient depth budget:
the computed family is exactly the canonical inclusion tree of all nonempty strong modules,
not merely a decomposition whose quotients happen to reconstruct the graph.

Source: Habib–Paul, [§2.2, Theorem 2 and the recursive construction, pp. 7–8](https://www.irif.fr/~habib/Documents/md-survey.pdf#page=8). -/
public theorem tree_spec [DecidableEq V] [DecidableRel G.Adj] (S : Finset V) (k : ℕ)
    (budget : S.card ≤ k) : tree G k S = nodes G S := by
  induction k generalizing S with
  | zero =>
    ext A; simp only [tree, notMem_empty, false_iff, node]; rintro ⟨ne, sa⟩
    have := card_le_card sa.1.1; have := card_pos.mpr ne; omega
  | succ k ih =>
    ext A; rw [tree, blocks_spec, node]; by_cases ne : S.Nonempty
    · rw [ite_eq_left ne, mem_insert, mem_biUnion]; constructor
      · rintro (rfl | ⟨B, bc, m⟩)
        · exact ⟨ne, strong_self G _⟩
        · have ch := (child G).mp bc; have lt := card_lt_card ch.2.1
          rw [ih _ (by omega), node] at m
          exact ⟨m.1, (inside_strong G ch.2.2.1 m.2.1.1).mp m.2⟩
      · rintro ⟨an, sa⟩; by_cases eq : A = S
        · exact Or.inl eq
        obtain ⟨B, bc, ab⟩ := extend_child G sa an (Finset.ssubset_iff_subset_ne.mpr ⟨sa.1.1, eq⟩)
        have ch := (child G).mp bc; have lt := card_lt_card ch.2.1
        refine Or.inr ⟨B, bc, ?_⟩; rw [ih _ (by omega), node]
        exact ⟨an, (inside_strong G ch.2.2.1 ab).mpr sa⟩
    · rw [ite_eq_right ne]; simp only [notMem_empty, false_iff]
      exact fun h => ne (h.1.mono h.2.1.1)


/-- **Module correspondence under quotienting.** A collection of children is a module of
the quotient exactly when the union of those children is a module of the original region.
This concerns all modules, not just nodes of the strong-module tree.

Source: Habib–Paul, [§2.2, Lemma 2, p. 7](https://www.irif.fr/~habib/Documents/md-survey.pdf#page=7). -/
public theorem quotient_modules [DecidableEq V] {S : Finset V} (sz : 1 < S.card)
    (X : Finset (children G S)) : IsModuleOn (quotient G S) univ X ↔
      IsModuleOn G S (X.biUnion Subtype.val) := by
  have eq : expand G X = X.biUnion Subtype.val := by ext; simp [expanded]
  rw [← eq]; exact expand_iff G sz X

/-- **Encoding a node's representative edges.** Store the ordered pairs of distinct child
blocks joined by an original edge. A present pair denotes all edges between its two blocks;
there are no entries within a block. Both directions are recorded.

Source: Habib–Paul, [§2.2, Definition 7, pp. 6–7](https://www.irif.fr/~habib/Documents/md-survey.pdf#page=6), for the representative graph. -/
@[expose] public def table [DecidableEq V] [DecidableRel G.Adj] (S : Finset V) :
    Finset (Finset V × Finset V) :=
  ((blocks G S) ×ˢ (blocks G S)).filter fun z => z.1 ≠ z.2 ∧ ∃ x ∈ z.1, ∃ y ∈ z.2, G.Adj x y

private lemma in_table [DecidableEq V] [DecidableRel G.Adj] {S A B : Finset V} :
    (A, B) ∈ table G S ↔ ∃ (pa : A ∈ children G S) (pb : B ∈ children G S),
      (quotient G S).Adj ⟨A, pa⟩ ⟨B, pb⟩ := by
  simp only [table, mem_filter, mem_product, blocks_spec, quotient, ne_eq, Subtype.mk.injEq]; tauto

/-- **Encoding adjacency across the modular tree.** Collect the representative edges of all
nodes of the recursively computed tree. Each stored pair identifies two blocks by their
original vertex labels. Only edges are stored: an empty region and any edgeless region have
the same empty table. Retain the region or node family separately when it is needed.

Source: Habib–Paul, [§2.2, Figure 3 and adjacency reconstruction, p. 7](https://www.irif.fr/~habib/Documents/md-survey.pdf#page=7); this finite encoding is derived here. -/
@[expose] public def encode [DecidableEq V] [DecidableRel G.Adj] (S : Finset V) :
    Finset (Finset V × Finset V) := (tree G S.card S).biUnion (table G)

/-- **Reading adjacency from the stored block pairs.** Check whether some recorded edge
joins a block containing `x` to a block containing `y`. The decoder takes no graph argument.

Source: Habib–Paul, [§2.2, p. 7](https://www.irif.fr/~habib/Documents/md-survey.pdf#page=7), for adjacency at the least common ancestor. -/
@[expose] public def decode [DecidableEq V] (pairs : Finset (Finset V × Finset V)) (x y : V) :
    Bool := decide (∃ z ∈ pairs, x ∈ z.1 ∧ y ∈ z.2)

/-- **Exact adjacency reconstruction from the encoded tree.** After encoding, the original
adjacency relation is recovered within the region using only the saved block pairs. The
least common ancestor supplies a record for each edge, and uniformity rules out false edges.

Source: Habib–Paul, [§2.2, pp. 7–8](https://www.irif.fr/~habib/Documents/md-survey.pdf#page=7), for labeled modular-tree reconstruction. -/
public theorem decode_spec [DecidableEq V] [DecidableRel G.Adj] {S : Finset V} {x y : V}
    (xs : x ∈ S) (ys : y ∈ S) : decode (encode G S) x y = true ↔ G.Adj x y := by
  rw [decode, decide_eq_true_eq, encode, tree_spec G S _ le_rfl]; constructor
  · rintro ⟨⟨B, D⟩, mem, xb, yd⟩; obtain ⟨A, _, tab⟩ := mem_biUnion.mp mem
    obtain ⟨pb, pd, edge⟩ := (in_table G).mp tab
    exact (quotient_adj G edge.1 xb yd).mp edge
  · intro e; obtain ⟨A, ⟨⟨an, _, _, _⟩, B, D, _, xb, yd, look⟩, _⟩ := ancestor_decode G xs ys e.ne
    exact ⟨(B.val, D.val), mem_biUnion.mpr
      ⟨A, an, (in_table G).mpr ⟨B.prop, D.prop, look.mpr e⟩⟩, xb, yd⟩


/-- **A labeled presentation retains the nodes as well as adjacency.** Save the family of
nodes and the quotient-edge pairs. The first includes isolated vertices as singleton nodes;
the second answers adjacency queries on the region without the input graph.

Source: Habib–Paul, [§2.2, Figure 3, p. 7](https://www.irif.fr/~habib/Documents/md-survey.pdf#page=7),
for the inclusion tree with representative graphs. -/
@[expose] public def presentation [DecidableEq V] [DecidableRel G.Adj] (S : Finset V) :
    Finset (Finset V) × Finset (Finset V × Finset V) := (tree G S.card S, encode G S)

/-- **Reading a labeled presentation.** Its saved nodes are exactly the nonempty strong
modules. Its block pairs recover adjacency between any two labels in the original region.
In particular an edgeless region retains all its nodes even though it has no quotient edges.

Source: Habib–Paul, [§2.2, Figure 3 and adjacency reconstruction, p. 7](https://www.irif.fr/~habib/Documents/md-survey.pdf#page=7). -/
public theorem presentation_spec [DecidableEq V] [DecidableRel G.Adj] (S : Finset V) :
    (∀ A, A ∈ (presentation G S).1 ↔ A.Nonempty ∧ Strong G S A) ∧
      ∀ x ∈ S, ∀ y ∈ S, decode (presentation G S).2 x y = true ↔ G.Adj x y := by
  refine ⟨fun A => ?_, fun _ xs _ ys => decode_spec G xs ys⟩
  change A ∈ tree G S.card S ↔ _
  rw [tree_spec G S _ le_rfl, node]

/-- **Testing a prime internal node.** Inspect the computed quotient for both an edge and a
missing edge between distinct blocks. Gallai's theorem makes this sufficient for primality
of a canonical quotient; it is not a general primality test on an arbitrary mixed graph.

Source: Habib–Paul, [§2.2, Theorem 2, p. 8](https://www.irif.fr/~habib/Documents/md-survey.pdf#page=8), for the three quotient types. -/
@[expose] public def primeCheck [DecidableEq V] [DecidableRel G.Adj] (S : Finset V) : Bool :=
  decide ((table G S).Nonempty ∧ ∃ A ∈ blocks G S, ∃ B ∈ blocks G S,
    A ≠ B ∧ (A, B) ∉ table G S)

/-- **Correctness of prime-node detection.** At every internal node the computed mixed-edge
test is equivalent to the quotient having only trivial modules and being neither complete
nor edgeless. This also distinguishes prime nodes from two-vertex degenerate nodes.

Source: Habib–Paul, [§2.2, Theorem 2, p. 8](https://www.irif.fr/~habib/Documents/md-survey.pdf#page=8). -/
public theorem primeCheck_spec [DecidableEq V] [DecidableRel G.Adj] {S : Finset V}
    (sz : 1 < S.card) : primeCheck G S = true ↔ Prime (quotient G S) := by
  classical
  rw [primeCheck, decide_eq_true_eq, blocks_spec]; constructor
  · rintro ⟨⟨⟨A, B⟩, edge⟩, C, cc, D, dc, cd, missing⟩
    obtain ⟨pa, pb, e⟩ := (in_table G).mp edge
    rcases gallai G sz with bot | top | prime
    · rw [bot] at e; exact e.elim
    · exfalso; apply missing; apply (in_table G).mpr
      refine ⟨cc, dc, ?_⟩; rw [top]; exact fun eq => cd (congrArg Subtype.val eq)
    · exact prime
  · intro h; constructor
    · by_contra! no; apply h.1; ext A B; apply iff_of_false _ id; intro e
      have mem := (in_table G).mpr ⟨A.prop, B.prop, e⟩; simp [no] at mem
    · by_contra! all; apply h.2.1; ext A B; refine ⟨And.left, fun ne => ?_⟩
      have tab := all A.val A.prop B.val B.prop (fun eq => ne (Subtype.ext eq))
      obtain ⟨_, _, adj⟩ := (in_table G).mp tab; exact adj

end SimpleGraph.ModularDecomposition
