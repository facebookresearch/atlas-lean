/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sym

/-!
# Henneberg constructions of Laman graphs

The finite carrier is explicit so that a construction retains the original vertex
labels. Edges are unordered pairs. The theorem concerns combinatorial `(2,3)`-tightness,
not the rigidity of a particular realization in the plane.

For the inverse degree-three move, a missing edge fails precisely when a tight subset
contains its two ends. No tight block in the remainder can contain all three neighbors.
If all three pairs were blocked, two blocks overlapping in at least two vertices would
uncross to a forbidden tight union. Otherwise the three pairwise intersections are
distinct singletons: their internal edge sets are disjoint, and counting again forces
the union to be tight. This supplies an admissible inverse without a geometric argument.

`laman_iff_constructible` expresses construction in terms of exact labeled replay.
`from_prescribed_edge` can protect any chosen seed edge throughout the construction.
`reductions` and `certificates` implement exhaustive local checks and bounded synthesis.
-/
namespace SimpleGraph.Henneberg
open Finset
variable {V : Type*} [DecidableEq V]
private abbrev Edges (V : Type*) := Finset (Sym2 V)

/-- **Edges induced by a vertex subset.** Retain each supplied unordered pair whose two
endpoints lie in the subset. This operation does not test simplicity: a diagonal pair
at a vertex in the subset is retained if supplied. Such pairs cannot occur in a Laman graph.

Source: Zhao, Sun, Zelazo, Trinh and Ahn, [*Laman Graphs are Generically Bearing Rigid in Arbitrary Dimensions*, Def. 2, p. 3](https://arxiv.org/pdf/1703.04035v2#page=3). -/
@[expose] public def inside (F : Finset (Sym2 V)) (X : Finset V) := F ∩ X.sym2

/-- **A simple edge set on a specified carrier.** Edges have two distinct ends
in `S`. Isolated vertices, when present, are not silently dropped.

Source: Zhao et al., [Def. 2, p. 3](https://arxiv.org/pdf/1703.04035v2#page=3). -/
@[expose] public def On (S : Finset V) (F : Finset (Sym2 V)) := F ⊆ S.sym2 ∧ ∀ e ∈ F, ¬e.IsDiag

/-- **(2,3)-sparsity on a carrier.** Each subset of the carrier with at least two vertices
spans at most twice its size minus three pairs. This is only the subset-count condition: it
does not assert that the supplied pairs are loopless or supported on the carrier.

Source: Zhao et al., [Def. 2, p. 3](https://arxiv.org/pdf/1703.04035v2#page=3). -/
@[expose] public def Sparse (S : Finset V) (F : Finset (Sym2 V)) :=
    ∀ X ∈ S.powerset, 2 ≤ X.card → (inside F X).card + 3 ≤ 2 * X.card

/-- **Laman graph on a finite labeled carrier.** The graph is simple, its carrier
has at least two vertices, and it is sparse with equality in the total edge count.

Source: G. Laman, *On graphs and rigidity of plane skeletal structures* (1970) (not read; unverified); Zhao et al., [Def. 2, p. 3](https://arxiv.org/pdf/1703.04035v2#page=3). -/
@[expose] public def Laman (S : Finset V) (F : Finset (Sym2 V)) :=
    On S F ∧ 2 ≤ S.card ∧ Sparse S F ∧ F.card + 3 = 2 * S.card

/-- **Tight vertex block.** A nonsingleton vertex set that attains its local
sparsity bound prevents the insertion of an extra internal edge.

Source: Zhao et al., [Def. 2, p. 3](https://arxiv.org/pdf/1703.04035v2#page=3); the blocking test is derived from the subset inequalities. -/
@[expose] public def Tight (F : Finset (Sym2 V)) (X : Finset V) := 2 ≤ X.card ∧
    (inside F X).card + 3 = 2 * X.card

/-- **Edges from a new vertex to its attachments.** The labels in `N` are all
distinct; a Henneberg step requires that they be old vertices and the center be fresh.

Source: Zhao et al., [Def. 3 and Fig. 2, p. 3](https://arxiv.org/pdf/1703.04035v2#page=3). -/
@[expose] public def spokes (v : V) (N : Finset V) := N.image (Sym2.mk v)
private lemma mk_mem {F : Edges V} {X : Finset V} {a b : V} :
    s(a, b) ∈ inside F X ↔ s(a, b) ∈ F ∧ a ∈ X ∧ b ∈ X := by
  simp [inside]
omit [DecidableEq V] in
private lemma sym_mono {X Y : Finset V} (h : X ⊆ Y) : X.sym2 ⊆ Y.sym2 :=
    fun _ m => mem_sym2_iff.mpr (fun x xm => h (mem_sym2_iff.mp m x xm))
private lemma sub_in {F : Edges V} {X Y : Finset V} (h : X ⊆ Y) : inside F X ⊆ inside F Y :=
    fun _ m => mem_inter.mpr ⟨(mem_inter.mp m).1, sym_mono h (mem_inter.mp m).2⟩
private lemma nested {F : Edges V} {X Y : Finset V} (h : X ⊆ Y) : inside
    (inside F Y) X = inside F X := by
  ext e
  simp only [inside, mem_inter]
  exact ⟨fun ⟨⟨m, _⟩, x⟩ => ⟨m, x⟩, fun ⟨m, x⟩ => ⟨⟨m, sym_mono h x⟩, x⟩⟩
private lemma restriction {S X : Finset V} {F : Edges V} (onS : On S F) : On X (inside F X) :=
    ⟨inter_subset_right, fun e m => onS.2 e (mem_inter.mp m).1⟩
private lemma sparse_restrict {S X : Finset V} {F : Edges V} (sp : Sparse S F) (sub : X ⊆ S) :
    Sparse X (inside F X) := by
  intro Y m h
  have y := mem_powerset.mp m; rw [nested y]; exact sp Y (mem_powerset.mpr (y.trans sub)) h
private lemma inside_on {S : Finset V} {F : Edges V} (onS : On S F) : inside F S = F :=
    inter_eq_left.mpr onS.1
private lemma star_card (x : V) (N : Finset V) : (spokes x N).card = N.card :=
    card_image_of_injective _ (fun _ _ => Sym2.congr_right.mp)
private lemma small {S X : Finset V} {F : Edges V} (onS : On S F) (h : X.card ≤ 1) :
    inside F X = ∅ := by
  apply eq_empty_of_forall_notMem; intro e; induction e using Sym2.inductionOn with | _ a b =>
    intro m
    obtain ⟨m, am, bm⟩ := mk_mem.mp m
    have ne : a ≠ b := fun eq => onS.2 _ m (Sym2.mk_isDiag_iff.mpr eq)
    have := one_lt_card.mpr ⟨a, am, b, bm, ne⟩; omega
private lemma pair_bound {S : Finset V} {F : Edges V} (onS : On S F) (a b : V) : inside F
    {a, b} ⊆ {s(a, b)} := by
  intro e; induction e using Sym2.inductionOn with | _ x y =>
    intro m
    obtain ⟨em, xm, ym⟩ := mk_mem.mp m
    have ne : x ≠ y := fun eq => onS.2 _ em (Sym2.mk_isDiag_iff.mpr eq)
    simp only [mem_insert, mem_singleton] at xm ym ⊢
    rcases xm with rfl | rfl <;> rcases ym with rfl | rfl <;> first | contradiction | rfl | exact
      Sym2.eq_swap
private lemma pair_tight {S : Finset V} {F : Edges V} (onS : On S F) {a b : V} (em :
    s(a, b) ∈ F) : Tight F {a, b} := by
  have ne : a ≠ b := fun eq => onS.2 _ em (Sym2.mk_isDiag_iff.mpr eq)
  have eq : inside F {a, b} = {s(a, b)} := Subset.antisymm (pair_bound onS ..)
    (singleton_subset_iff.mpr (mk_mem.mpr ⟨em, by simp, by simp⟩))
  simp [Tight, eq, ne]
private lemma neighbors_in {F : Edges V} {v : V} {N X : Finset V} (h : v ∉ X) : Disjoint
    (inside F X) (spokes v N) := by
  apply Finset.disjoint_left.mpr
  intro e m sm; obtain ⟨y, _, rfl⟩ := mem_image.mp sm; exact h (mk_mem.mp m).2.1
private lemma add_on {R N : Finset V} {H : Edges V} {v : V} (onR : On R H) (vn : v ∉ R) (sub :
    N ⊆ R) : On (insert v R) (H ∪ spokes v N) := by
  constructor
  · intro e m; rcases mem_union.mp m with hm | sm; · exact sym_mono (subset_insert ..) (onR.1 hm)
    obtain ⟨y, ym, rfl⟩ := mem_image.mp sm
    exact mk_mem_sym2_iff.mpr ⟨mem_insert_self .., mem_insert_of_mem (sub ym)⟩
  · intro e m; rcases mem_union.mp m with hm | sm; · exact onR.2 e hm
    obtain ⟨y, ym, rfl⟩ := mem_image.mp sm; exact fun eq => vn ((Sym2.mk_isDiag_iff.mp eq) ▸ sub ym)
private lemma add_count {R : Finset V} {H : Edges V} {v : V} (onR : On R H) (vn : v ∉ R) (N :
    Finset V) : (H ∪ spokes v N).card = H.card + N.card := by
  have dis := neighbors_in (F := H) (v := v) (N := N) vn; rw [inside_on onR] at dis
  rw [card_union_of_disjoint dis, star_card]
private lemma add_inside {R Y N : Finset V} {H : Edges V} {v : V} (onR : On R H) (vn : v ∉ R)
    (ns : N ⊆ R) :
    inside (H ∪ spokes v N) (insert v Y) = inside H Y ∪ spokes v (N ∩ Y) := by
  have lift {e : Sym2 V} (m : e ∈ H) (both : e ∈ (insert v Y).sym2) : e ∈ Y.sym2 := by
    apply mem_sym2_iff.mpr
    intro a am
    exact (mem_insert.mp (mem_sym2_iff.mp both a am)).resolve_left (fun eq => vn
      (eq ▸ mem_sym2_iff.mp (onR.1 m) a am))
  ext e; constructor
  · rintro m; obtain ⟨em, both⟩ := mem_inter.mp m; rcases mem_union.mp em with hm | sm
    · exact mem_union_left _ (mem_inter.mpr ⟨hm, lift hm both⟩)
    · obtain ⟨y, ym, rfl⟩ := mem_image.mp sm; have yz := (mk_mem_sym2_iff.mp both).2
      exact mem_union_right _ (mem_image.mpr ⟨y, mem_inter.mpr ⟨ym,
        (mem_insert.mp yz).resolve_left (fun eq => vn (eq ▸ ns ym))⟩, rfl⟩)
  · intro m; rcases mem_union.mp m with hm | sm
    · exact mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp hm).1, sym_mono (subset_insert ..)
        (mem_inter.mp hm).2⟩
    · obtain ⟨y, ym, rfl⟩ := mem_image.mp sm
      exact mk_mem.mpr ⟨mem_union_right _ (mem_image.mpr ⟨y, (mem_inter.mp ym).1, rfl⟩),
        mem_insert_self .., mem_insert_of_mem (mem_inter.mp ym).2⟩
private lemma no_center {X N : Finset V} {H : Edges V} {v : V} (vn : v ∉ X) : inside
    (H ∪ spokes v N) X = inside H X := by
  ext e; simp only [inside, mem_inter, mem_union]; constructor
  · rintro ⟨em, xm⟩; rcases em with em | m; · exact ⟨em, xm⟩
    obtain ⟨y, ym, rfl⟩ := mem_image.mp m; exact (vn (mk_mem_sym2_iff.mp xm).1).elim
  · rintro ⟨hm, xm⟩; exact ⟨Or.inl hm, xm⟩
private lemma peel {S : Finset V} {F : Edges V} (onS : On S F) {v : V} :
    let R := S.erase v
    let N := R.filter fun y => s(v, y) ∈ F
    F = inside F R ∪ spokes v N := by
  dsimp only; ext e; constructor
  · intro m; by_cases ev : v ∈ e
    · obtain ⟨y, h⟩ := Sym2.mem_iff_exists.mp ev; subst e; have ne := onS.2 _ m
      exact mem_union_right _ (mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_erase.mpr ⟨fun eq => ne
        (Sym2.mk_isDiag_iff.mpr eq.symm), (mk_mem_sym2_iff.mp (onS.1 m)).2⟩, m⟩, rfl⟩)
    · exact mem_union_left _ (mem_inter.mpr ⟨m, mem_sym2_iff.mpr (fun a am => mem_erase.mpr
        ⟨fun eq => ev (eq ▸ am), mem_sym2_iff.mp (onS.1 m) a am⟩)⟩)
  · intro m; rcases mem_union.mp m with hm | sm; · exact (mem_inter.mp hm).1
    obtain ⟨y, ym, rfl⟩ := mem_image.mp sm; exact (mem_filter.mp ym).2


private lemma inside_inter (F : Edges V) (X Y : Finset V) : inside F
    (X ∩ Y) = inside F X ∩ inside F Y := by
  ext e; induction e using Sym2.inductionOn with | _ a b => simp only [mem_inter, mk_mem]; tauto
private lemma supermod (F : Edges V) (X Y : Finset V) : (inside F X).card + (inside F Y).card ≤
    (inside F (X ∪ Y)).card + (inside F (X ∩ Y)).card := by
  rw [inside_inter, ← card_union_add_card_inter]
  exact Nat.add_le_add_right (card_le_card (union_subset (sub_in subset_union_left)
    (sub_in subset_union_right))) _

/-- **Uncrossing tight blocks.** If two tight subsets of a sparse graph share at
least two vertices, then both their union and their intersection are tight. A single
common vertex does not suffice for this conclusion.

Source: Zhao et al., [Def. 2, p. 3](https://arxiv.org/pdf/1703.04035v2#page=3); the uncrossing lemma is derived here from the induced-edge inequalities. -/
public theorem tight_union_inter {S X Y : Finset V} {F : Finset (Sym2 V)} (sp : Sparse S F) (xs :
    X ⊆ S) (ys : Y ⊆ S)
    (tx : Tight F X) (ty : Tight F Y) (overlap : 2 ≤ (X ∩ Y).card) : Tight F (X ∪ Y) ∧
      Tight F (X ∩ Y) := by
  have u2 := tx.1.trans (card_le_card (subset_union_left (s₂ := Y)))
  have us := sp _ (mem_powerset.mpr (union_subset xs ys)) u2
  have is := sp _ (mem_powerset.mpr (inter_subset_left.trans xs)) overlap
  have count := supermod F X Y; have vertices := card_union_add_card_inter X Y
  have x := tx.2; have y := ty.2; exact ⟨⟨u2, by omega⟩, ⟨overlap, by omega⟩⟩

/-- **Exact obstruction to inserting a nonedge.** In a sparse graph, adding one
missing pair breaks sparsity exactly when a tight vertex subset already contains
both endpoints. This tests obstructions beyond an edge already being present.

Source: Zhao et al., [Def. 2, p. 3](https://arxiv.org/pdf/1703.04035v2#page=3); the obstruction criterion follows directly from the subset bounds. -/
public theorem insert_sparse_iff {S : Finset V} {F : Finset (Sym2 V)} (sp : Sparse S F) {a b :
    V} (missing : s(a, b) ∉ F) :
    Sparse S (insert s(a, b) F) ↔ ¬∃ X ⊆ S, Tight F X ∧ a ∈ X ∧ b ∈ X := by
  have calcE (X : Finset V) : inside (insert s(a, b) F) X = if a ∈ X ∧
    b ∈ X then insert s(a, b) (inside F X) else inside F X := by
    by_cases both : a ∈ X ∧ b ∈ X <;> ext e <;> simp only [inside, mem_inter, mem_insert, both,
      ite_false] <;> grind [mk_mem_sym2_iff]
  have no (X : Finset V) : s(a, b) ∉ inside F X := fun h => missing (mem_inter.mp h).1
  constructor
  · rintro ins ⟨X, xs, t, m, n⟩
    have le := ins X (mem_powerset.mpr xs) t.1
    rw [calcE, ite_eq_left ⟨m, n⟩, card_insert_of_notMem (no X)] at le; have eq := t.2; omega
  · intro unblocked X xm two; rw [calcE]; have le := sp X xm two; split_ifs with h
    · rw [card_insert_of_notMem (no X)]
      by_contra! bad; exact unblocked ⟨X, mem_powerset.mp xm, ⟨two, by omega⟩, h⟩
    · exact le
private lemma one_inter {X Y : Finset V} {x : V} (m : x ∈ X ∩ Y) (small : ¬2 ≤ (X ∩ Y).card) :
    X ∩ Y = {x} := by
  apply eq_of_subset_of_card_le (singleton_subset_iff.mpr m) (by simp; omega) |>.symm
private lemma triple_union {S A B C : Finset V} {F : Edges V} (onS : On S F) (sp : Sparse S F)
    (sa : A ⊆ S) (sb : B ⊆ S) (sc : C ⊆ S)
    (ta : Tight F A) (tb : Tight F B) (tc : Tight F C) {x y z : V} (yz : y ≠ z)
    (ab : A ∩ B = {x}) (ac : A ∩ C = {y}) (bc : B ∩ C = {z}) : Tight F (A ∪ B ∪ C) := by
  have dis {P Q : Finset V} {v : V} (h : P ∩ Q = {v}) : Disjoint (inside F P) (inside F Q) := by
    rw [disjoint_iff_inter_eq_empty, ← inside_inter, h]; exact small onS (by simp)
  have disAB := dis ab; have disC := Finset.disjoint_union_left.mpr ⟨dis ac, dis bc⟩
  have sub : inside F A ∪ inside F B ∪ inside F C ⊆ inside F (A ∪ B ∪ C) :=
    union_subset (union_subset (sub_in (subset_union_left.trans subset_union_left)) (sub_in
      (subset_union_right.trans subset_union_left))) (sub_in subset_union_right)
  have edges := card_le_card sub
  rw [card_union_of_disjoint disC, card_union_of_disjoint disAB] at edges
  have v1 := card_union_add_card_inter A B; rw [ab, card_singleton] at v1
  have h : (A ∪ B) ∩ C = {y, z} := by
    ext v
    simp only [mem_inter, mem_union, mem_insert, mem_singleton]
    have h1 := Finset.ext_iff.mp ac v
    have h2 := Finset.ext_iff.mp bc v; simp only [mem_inter, mem_singleton] at h1 h2; tauto
  have v2 := card_union_add_card_inter (A ∪ B) C; rw [h, card_pair yz] at v2
  have two := tc.1.trans (card_le_card (subset_union_right (s₁ := A ∪ B)))
  have le := sp _ (mem_powerset.mpr (union_subset (union_subset sa sb) sc)) two
  have x1 := ta.2; have x2 := tb.2; have x3 := tc.2; exact ⟨two, by omega⟩

/-- **An admissible pair at a degree-three vertex.** Delete a fresh vertex joined
to exactly `a,b,c` in a sparse graph. Among its three neighbor pairs, at least one
is a nonedge whose insertion into the remainder preserves sparsity. This is the
inverse edge-splitting step; the choice of pair is not arbitrary.

Source: Daescu and Kurdia, [*Towards an optimal algorithm for recognizing Laman graphs*, §6, printed p. 9 (PDF p. 10)](https://arxiv.org/pdf/0801.2404v1#page=10), for an inverse move with only one possible pair; Zhao et al., [Def. 3, p. 3](https://arxiv.org/pdf/1703.04035v2#page=3). -/
public theorem admissible_pair {R : Finset V} {H : Finset (Sym2 V)} {v a b c : V} (onR :
    On R H) (vn : v ∉ R) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ns : ({a, b, c} : Finset V) ⊆ R) (sp : Sparse (insert v R) (H ∪ spokes v {a, b, c})) :
    ∃ p ∈ ({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 V)), p ∉ H ∧ Sparse R (insert p H) := by
  let N : Finset V := {a, b, c}; have nc : N.card = 3 := by simp [N, ab, ac, bc]
  have rest : Sparse R H := by
    intro X xm two; have xs := mem_powerset.mp xm; have vo : v ∉ X := fun m => vn (xs m)
    have le := sp X (mem_powerset.mpr (xs.trans (subset_insert ..))) two; rwa [no_center vo] at le
  have notall {X : Finset V} (xs : X ⊆ R) (t : Tight H X) (all : N ⊆ X) : False := by
    have vo : v ∉ X := fun m => vn (xs m); have sz : 2 ≤ (insert v X).card := by
      rw [card_insert_of_notMem vo]; have := t.1; omega
    have le := sp _ (mem_powerset.mpr (insert_subset_insert v xs)) sz
    rw [add_inside onR vn ns, inter_eq_left.mpr all, card_union_of_disjoint (neighbors_in vo),
      star_card, card_insert_of_notMem vo] at le
    have eq := t.2; change (inside H X).card + N.card + 3 ≤ _ at le; omega
  by_contra! no
  have block {x y : V} (pair : s(x, y) ∈ ({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 V))) (xy :
    ({x, y} : Finset V) ⊆ R) : ∃ X ⊆ R, Tight H X ∧ x ∈ X ∧ y ∈ X := by
    by_cases existsEdge : s(x, y) ∈ H
    · exact ⟨{x, y}, xy, pair_tight onR existsEdge, by simp, by simp⟩
    · exact Classical.not_not.mp (fun neg => no _ pair existsEdge
        ((insert_sparse_iff rest existsEdge).mpr neg))
  have va : a ∈ R := ns (by simp); have vb : b ∈ R := ns (by simp); have vc : c ∈ R := ns (by simp)
  obtain ⟨A, sa, ta, aA, bA⟩ := block (x := a) (y :=
    b) (by simp) (by simp [insert_subset_iff, singleton_subset_iff, va, vb])
  obtain ⟨B, sb, tb, aB, cB⟩ := block (x := a) (y :=
    c) (by simp) (by simp [insert_subset_iff, singleton_subset_iff, va, vc])
  obtain ⟨C, sc, tc, bC, cC⟩ := block (x := b) (y :=
    c) (by simp) (by simp [insert_subset_iff, singleton_subset_iff, vb, vc])
  -- A two-vertex overlap would already give a tight block on all three neighbors.
  have smallAB : ¬2 ≤ (A ∩ B).card := fun over => notall (union_subset sa sb)
    (tight_union_inter rest sa sb ta tb over).1 (by simp [N, insert_subset_iff,
      singleton_subset_iff, aA, bA, cB])
  have smallAC : ¬2 ≤ (A ∩ C).card := fun over => notall (union_subset sa sc)
    (tight_union_inter rest sa sc ta tc over).1 (by simp [N, insert_subset_iff,
      singleton_subset_iff, aA, bA, cC])
  have smallBC : ¬2 ≤ (B ∩ C).card := fun over => notall (union_subset sb sc)
    (tight_union_inter rest sb sc tb tc over).1 (by simp [N, insert_subset_iff,
      singleton_subset_iff, aB, bC, cB])
  -- Otherwise the three blocks meet only at the three designated singletons.
  exact notall (union_subset (union_subset sa sb) sc) (triple_union onR rest sa sb sc ta tb tc bc
    (one_inter (mem_inter.mpr ⟨aA, aB⟩) smallAB) (one_inter (mem_inter.mpr ⟨bA, bC⟩) smallAC)
      (one_inter (mem_inter.mpr ⟨cB, cC⟩) smallBC)) (by simp [N, insert_subset_iff,
        singleton_subset_iff, aA, bA, cC])


/-- **A finite labeled graph under construction.** The first coordinate keeps the
vertex set and the second keeps the unordered edges. Legality of a construction from
a single edge implies that no loops or edges outside the carrier are introduced.

Source: Zhao et al., [Def. 3, p. 3](https://arxiv.org/pdf/1703.04035v2#page=3). -/
public abbrev Frame (V : Type*) := Finset V × Finset (Sym2 V)

/-- **Data for one Henneberg move.** Give the new vertex, its distinct attachment
set, and an optional old edge to split. Absence of an edge denotes type I.

Source: Zhao et al., [Def. 3 and Fig. 2, p. 3](https://arxiv.org/pdf/1703.04035v2#page=3). -/
public abbrev Move (V : Type*) := V × Finset V × Option (Sym2 V)

/-- **Legality of an extension.** Type I attaches a fresh vertex to two old ones. Type II
attaches to three and selects an existing pair supported on those attachments to delete.
On a simple input the pair has distinct endpoints and the remaining attachment is the
third vertex. This move test does not certify the input graph itself is simple.

Source: Zhao et al., [Def. 3 and Fig. 2, p. 3](https://arxiv.org/pdf/1703.04035v2#page=3). -/
@[expose] public def Legal (G : Frame V) (m : Move V) := m.1 ∉ G.1 ∧ m.2.1 ⊆ G.1 ∧ match m.2.2 with
  | none => m.2.1.card = 2
  | some e => m.2.1.card = 3 ∧ e ∈ G.2 ∧ e ∈ m.2.1.sym2

/-- **Perform the labeled extension.** Erase the split edge in type II, insert
exactly the specified spokes, and retain every other old vertex and edge. Legality
is separate, so this operation can also be used in an executable replay checker.

Source: Zhao et al., [Def. 3 and Fig. 2, p. 3](https://arxiv.org/pdf/1703.04035v2#page=3). -/
@[expose] public def extend (G : Frame V) (m : Move V) : Frame V :=
  (insert m.1 G.1, (m.2.2.elim G.2 (fun e => G.2.erase e)) ∪ spokes m.1 m.2.1)

/-- **The initial single edge.** The generation theorem requires distinct labels
for these two vertices.

Source: Zhao et al., [paragraph after Def. 3, p. 3](https://arxiv.org/pdf/1703.04035v2#page=3). -/
@[expose] public def seed (a b : V) : Frame V := ({a, b}, {s(a, b)})
private lemma seed_laman {a b : V} (ne : a ≠ b) : Laman (seed a b).1 (seed a b).2 := by
  change Laman {a, b} {s(a, b)}
  have onS : On {a, b} {s(a, b)} := ⟨singleton_subset_iff.mpr (mk_mem_sym2_iff.mpr ⟨by simp,
    by simp⟩), by simpa using ne⟩
  have card := card_pair ne; refine ⟨onS, by omega, ?_, by simp [ne]⟩
  intro X _ two
  have le := card_le_card (inter_subset_left (s₁ := ({s(a, b)} : Edges V)) (s₂ := X.sym2))
  change (inside {s(a, b)} X).card ≤ _ at le; rw [card_singleton] at le; omega
private lemma sparse_down {S : Finset V} {F H : Edges V} (sp : Sparse S F) (sub : H ⊆ F) :
    Sparse S H := fun X xm two =>
  (Nat.add_le_add_right (card_le_card (show inside H X ⊆ inside F X from
    fun _ m => mem_inter.mpr ⟨sub (mem_inter.mp m).1, (mem_inter.mp m).2⟩)) 3).trans (sp X xm two)
private lemma extend_sparse {R N : Finset V} {v : V} {H : Edges V} (onR : On R H) (vn : v ∉ R)
    (ns : N ⊆ R) (three : N.card ≤ 3) (sp : Sparse R H)
    (room : ∀ Y ⊆ R, 2 ≤ Y.card → 3 ≤ (N ∩ Y).card → (inside H Y).card + 4 ≤
      2 * Y.card) : Sparse (insert v R) (H ∪ spokes v N) := by
  intro X xm two; have xs := mem_powerset.mp xm
  by_cases inX : v ∈ X
  · let Y := X.erase v
    have vo : v ∉ Y := notMem_erase v X; have eq : insert v Y = X := insert_erase inX
    have ys : Y ⊆ R := by
      intro x m; obtain ⟨ne, mem⟩ := mem_erase.mp m; exact (mem_insert.mp (xs mem)).resolve_left ne
    rw [← eq, add_inside onR vn ns, card_union_of_disjoint (neighbors_in vo), star_card,
      card_insert_of_notMem vo]
    have count := card_le_card (inter_subset_right (s₁ := N) (s₂ := Y)); by_cases y2 : 2 ≤ Y.card
    · have le := sp Y (mem_powerset.mpr ys) y2
      have k := card_le_card (inter_subset_left (s₁ := N) (s₂ := Y))
      by_cases large : 3 ≤ (N ∩ Y).card
      · have := room Y ys y2 large; omega
      · omega
    · rw [small onR (by omega : Y.card ≤ 1), card_empty]
      have cardY : Y.card = X.card - 1 := card_erase_of_mem inX; omega
  · rw [no_center inX]
    apply sp X _ two
    apply mem_powerset.mpr
    intro x m; exact (mem_insert.mp (xs m)).resolve_left (fun eq => inX (eq ▸ m))
private lemma forward {S : Finset V} {F : Edges V} {m : Move V} (h : Laman S F) (leg : Legal
    (S, F) m) : Laman (extend (S, F) m).1 (extend (S, F) m).2 := by
  obtain ⟨v, N, o⟩ := m
  obtain ⟨vn, ns, act⟩ := leg; change v ∉ S at vn; change N ⊆ S at ns; obtain ⟨onS, sz, sp, eq⟩ := h
  have cardV := card_insert_of_notMem vn
  cases o with
  | none =>
    change N.card = 2 at act; change Laman (insert v S) (F ∪ spokes v N)
    have count := add_count onS vn N
    refine ⟨add_on onS vn ns, by omega, extend_sparse onS vn ns (by omega) sp ?_, by omega⟩
    intro Y _ _ le; have k := card_le_card (inter_subset_left (s₁ := N) (s₂ := Y)); omega
  | some e =>
    obtain ⟨n3, em, en⟩ := act
    change e ∈ F at em; change e ∈ N.sym2 at en; change Laman (insert v S) (F.erase e ∪ spokes v N)
    have old : On S (F.erase e) := ⟨(erase_subset ..).trans onS.1, fun x m => onS.2 x
      (mem_erase.mp m).2⟩
    have count := add_count old vn N
    have lost := card_erase_of_mem em; have pos := card_pos.mpr ⟨e, em⟩
    change N.card = 3 at n3
    refine ⟨add_on old vn ns, by omega, extend_sparse old vn ns (by omega) (sparse_down sp
      (erase_subset ..)) ?_, by omega⟩
    intro Y ys two large
    have eqN := eq_of_subset_of_card_le (inter_subset_left (s₁ := N) (s₂ := Y)) (by omega)
    have sub : N ⊆ Y := eqN ▸ inter_subset_right; have ey := sym_mono sub en
    have id : inside (F.erase e) Y = (inside F Y).erase e := by
      ext z; simp only [inside, mem_inter, mem_erase]; tauto
    have insideE : e ∈ inside F Y := mem_inter.mpr ⟨em, ey⟩
    rw [id, card_erase_of_mem insideE]
    have bound := sp Y (mem_powerset.mpr ys) two; have pos := card_pos.mpr ⟨e, insideE⟩; omega

/-- **Both Henneberg moves preserve the Laman inequalities.** For type II every
vertex subset inducing all three new spokes contains both ends of the old edge, so losing
that edge pays for the third spoke.

Source: Zhao et al., [Def. 3 and the following paragraph, p. 3](https://arxiv.org/pdf/1703.04035v2#page=3). -/
public theorem extend_laman (G : Frame V) (m : Move V) (h : Laman G.1 G.2) (leg : Legal G m) :
    Laman (extend G m).1 (extend G m).2 := forward h leg

private def neighbors (S : Finset V) (F : Edges V) (v : V) :=
    (S.erase v).filter fun y => s(v, y) ∈ F
private lemma handshake {S : Finset V} {F : Edges V} (onS : On S F) : ∑ v ∈ S,
    (neighbors S F v).card = 2 * F.card := by
  have atV (v : V) : (neighbors S F v).card = ∑ e ∈ F, (if v ∈ e then 1 else 0 : ℕ) := by
    have eq : spokes v (neighbors S F v) = F.filter (fun e => v ∈ e) := by
      ext e; constructor
      · intro m
        obtain ⟨y, ym, rfl⟩ := mem_image.mp m
        exact mem_filter.mpr ⟨(mem_filter.mp ym).2, Sym2.mem_mk_left ..⟩
      · intro m; obtain ⟨em, vm⟩ := mem_filter.mp m; obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp vm
        exact mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_erase.mpr ⟨fun eq => onS.2 _ em
          (Sym2.mk_isDiag_iff.mpr eq.symm), (mk_mem_sym2_iff.mp (onS.1 em)).2⟩, em⟩, rfl⟩
    rw [← star_card v _, eq, sum_boole]; rfl
  simp_rw [atV]; rw [sum_comm]; calc
    _ = ∑ _e ∈ F, 2 := by
      apply sum_congr rfl; intro e em; rw [sum_boole]
      have eq : S.filter (fun v => v ∈ e) = e.toFinset := by
        ext v
        simp only [mem_filter, Sym2.mem_toFinset]
        exact and_iff_right_of_imp (mem_sym2_iff.mp (onS.1 em) v)
      rw [eq]; exact_mod_cast Sym2.card_toFinset_of_not_isDiag e (onS.2 e em)
    _ = _ := by simp [Nat.mul_comm]

private lemma min_degree {S : Finset V} {F : Edges V} (h : Laman S F) (big : 2 < S.card) {v :
    V} (vm : v ∈ S) : 2 ≤ (neighbors S F v).card := by
  let R := S.erase v; let N := neighbors S F v; let H := inside F R
  have rc : R.card = S.card - 1 := card_erase_of_mem vm
  have bound := h.2.2.1 R (mem_powerset.mpr (erase_subset ..)) (by omega : 2 ≤ R.card)
  have count := congrArg card (peel (v := v) h.1); change F.card = (H ∪ spokes v N).card at count
  rw [add_count (show On R H from restriction h.1) (notMem_erase v S)] at count
  change H.card + 3 ≤ 2 * R.card at bound; have total := h.2.2.2; change 2 ≤ N.card; omega
private lemma low_degree {S : Finset V} {F : Edges V} (h : Laman S F) (big : 2 < S.card) :
    ∃ v ∈ S, (neighbors S F v).card = 2 ∨ (neighbors S F v).card = 3 := by
  obtain ⟨onS, _, sp, total⟩ := h
  obtain ⟨v, vm, lt⟩ : ∃ v ∈ S, (neighbors S F v).card < 4 := by
    by_contra! all
    have le := sum_le_sum all
    have eq := handshake onS; simp only [sum_const, nsmul_eq_mul, Nat.cast_id] at le; omega
  have lower := min_degree (show Laman S F from ⟨onS, by omega, sp, total⟩) big vm
  exact ⟨v, vm, by omega⟩

private lemma inverse_at {S : Finset V} {F : Edges V} (h : Laman S F) (big : 2 < S.card) {v :
    V} (vm : v ∈ S)
    (deg : (neighbors S F v).card = 2 ∨ (neighbors S F v).card = 3) :
    ∃ (p : Option (Sym2 V)) (H : Edges V), Laman (S.erase v) H ∧
      Legal (S.erase v, H) (v, neighbors S F v, p) ∧
        extend (S.erase v, H) (v, neighbors S F v, p) = (S, F) := by
  obtain ⟨onS, _, sp, total⟩ := h; let R := S.erase v; let N := neighbors S F v; let B := inside F R
  have fresh : v ∉ R := notMem_erase v S; have ns : N ⊆ R := filter_subset ..
  have onR : On R B := restriction onS
  have rest : Sparse R B := sparse_restrict sp (erase_subset ..)
  have ver : insert v R = S := insert_erase vm; have edges : F = B ∪ spokes v N := peel (v := v) onS
  have rc : R.card = S.card - 1 := card_erase_of_mem vm
  have ec := congrArg card edges; rw [add_count onR fresh] at ec
  change ∃ (p : Option (Sym2 V)) (H : Edges V), Laman R H ∧ Legal (R, H) (v, N, p) ∧
    extend (R, H) (v, N, p) = (S, F)
  rcases deg with two | three
  · change N.card = 2 at two
    exact ⟨none, B, ⟨onR, by omega, rest, by omega⟩, ⟨fresh, ns, two⟩, Prod.ext ver edges.symm⟩
  · change N.card = 3 at three; obtain ⟨a, b, c, ab, ac, bc, id⟩ := card_eq_three.mp three
    have sparse : Sparse (insert v R) (B ∪ spokes v N) := by rwa [ver, ← edges]
    rw [id] at sparse
    obtain ⟨e, among, missing, ok⟩ := admissible_pair onR fresh ab ac bc (id ▸ ns) sparse
    have en : e ∈ N.sym2 ∧ ¬e.IsDiag := by
      rw [id]
      simp only [mem_insert, mem_singleton] at among
      rcases among with rfl | rfl | rfl <;> simp [Sym2.mk_isDiag_iff, ab, ac, bc]
    have simpleNew : On R (insert e B) := ⟨insert_subset_iff.mpr ⟨sym_mono ns en.1, onR.1⟩, by
      intro f m; rcases mem_insert.mp m with rfl | m
      · exact en.2
      · exact onR.2 _ m⟩
    have add := card_insert_of_notMem missing
    refine ⟨some e, insert e B, ⟨simpleNew, by omega, ok, by omega⟩, ⟨fresh, ns, three,
      mem_insert_self .., en.1⟩, Prod.ext ver ?_⟩
    change (insert e B).erase e ∪ spokes v N = F; rw [erase_insert missing, ← edges]

/-- **Every nonbase Laman graph reduces by a legal inverse move.** The predecessor
is itself Laman, has exactly one fewer vertex, and the forward move recovers every
original vertex and edge with its label unchanged.

Source: Zhao et al., [Def. 3 and following paragraph, p. 3](https://arxiv.org/pdf/1703.04035v2#page=3); Daescu–Kurdia, [§6, printed p. 9 (PDF p. 10)](https://arxiv.org/pdf/0801.2404v1#page=10). -/
public theorem exists_predecessor (G : Frame V) (h : Laman G.1 G.2) (big : 2 < G.1.card) :
    ∃ (P : Frame V) (m : Move V), P.1.card + 1 = G.1.card ∧ Laman P.1 P.2 ∧ Legal P m ∧
      extend P m = G := by
  obtain ⟨S, F⟩ := G
  change Laman S F at h
  change 2 < S.card at big
  obtain ⟨v, vm, deg⟩ := low_degree h big; obtain ⟨p, H, lam, leg, eq⟩ := inverse_at h big vm deg
  refine ⟨(S.erase v, H), (v, neighbors S F v, p), ?_, lam, leg, eq⟩
  change (S.erase v).card + 1 = S.card
  have pos := card_pos.mpr ⟨v, vm⟩; rw [card_erase_of_mem vm]; omega
/-- **Replay an extension certificate.** Evaluate each move against the current
labeled graph, stopping with `none` at the first illegal move. In particular a type II
move cannot split a missing edge even if its three neighbors would be valid attachments.
The starting frame is not checked: an empty script returns it unchanged. A construction
certificate starts from a single edge with distinct endpoints.

Source: Zhao et al., [Def. 3, p. 3](https://arxiv.org/pdf/1703.04035v2#page=3); the checked replay is derived here. -/
@[expose] public def replay (G : Frame V) : List (Move V) → Option (Frame V)
  | [] => some G
  | m :: ms => if @decide (Legal G m)
    (by unfold Legal; cases m.2.2 <;> infer_instance) then replay (extend G m) ms else none
private lemma replay_cons (G : Frame V) (m : Move V) (ms : List (Move V)) (H : Frame V) :
    replay G (m :: ms) = some H ↔ Legal G m ∧ replay (extend G m) ms = some H := by
  rw [replay]; split_ifs with h <;> simp_all
private lemma replay_append (G : Frame V) (l r : List (Move V)) : replay G (l ++ r) =
    (replay G l).bind (fun Q => replay Q r) := by
  induction l generalizing G with
  | nil => rfl
  | cons m l ih => simp only [List.cons_append, replay]; split_ifs; · exact ih _
                   · rfl
private lemma replay_laman {S H : Frame V} {l : List (Move V)} (h : Laman S.1 S.2) (trace :
    replay S l = some H) : Laman H.1 H.2 := by
  induction l generalizing S with
  | nil => exact (Option.some.inj trace) ▸ h
  | cons m l ih =>
    obtain ⟨leg, later⟩ := (replay_cons ..).mp trace
    exact ih (extend_laman S m h leg) later
private lemma base {S : Finset V} {F : Edges V} (h : Laman S F) (sz : S.card = 2) :
    ∃ a b, a ≠ b ∧ seed a b = (S, F) := by
  obtain ⟨a, b, ne, rfl⟩ := card_eq_two.mp sz
  have sub := pair_bound h.1 a b; rw [inside_on h.1] at sub
  have count := h.2.2.2
  have eq : F = {s(a, b)} := eq_of_subset_of_card_le sub (by rw [card_singleton]; omega)
  exact ⟨a, b, ne, Prod.ext rfl eq.symm⟩

/-- **Henneberg construction theorem for Laman graphs.** A finite labeled graph
is simple and `(2,3)`-tight if and only if a finite sequence of legal Henneberg I and
II moves constructs it from two distinct vertices and their edge. This is the
combinatorial theorem, not a claim about the rigidity of any particular framework.

Source: L. Henneberg (not read; unverified); G. Laman (not read; unverified); Zhao et al., [Defs. 2–3 and the following paragraph, p. 3](https://arxiv.org/pdf/1703.04035v2#page=3). -/
public theorem laman_iff_constructible (G : Frame V) : Laman G.1 G.2 ↔ ∃ a b, a ≠ b ∧ ∃ l :
    List (Move V), replay (seed a b) l = some G := by
  refine ⟨?_, fun ⟨a, b, ne, l, eq⟩ => replay_laman (seed_laman ne) eq⟩
  intro h; generalize measure : G.1.card = n; induction n using
    Nat.strong_induction_on generalizing G with | ind n ih =>
    by_cases two : G.1.card = 2
    · obtain ⟨a, b, ne, eq⟩ := base h two; exact ⟨a, b, ne, [], by rw [replay, eq]⟩
    · have minSize := h.2.1; obtain ⟨P, m, sz, old, leg, eq⟩ := exists_predecessor G h (by omega)
      obtain ⟨a, b, ne, l, run⟩ := ih P.1.card (by omega) P old rfl; refine ⟨a, b, ne, l ++ [m], ?_⟩
      rw [replay_append, run]; exact (replay_cons ..).mpr ⟨leg, congrArg some eq⟩

/-- **Ordinary simple graphs and induced edge counts.** On the full finite vertex
type, the labeled definition is precisely the standard global count and subset bounds
on the graph's edge finset, or equivalently on its induced subgraphs.

Source: Zhao et al., [Def. 2, p. 3](https://arxiv.org/pdf/1703.04035v2#page=3). -/
public theorem simpleGraph_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Laman univ G.edgeFinset ↔ 2 ≤ Fintype.card V ∧ G.edgeFinset.card + 3 = 2 * Fintype.card V ∧
      ∀ X : Finset V, 2 ≤ X.card → (G.induce (X : Set V)).edgeFinset.card + 3 ≤ 2 * X.card := by
  have ok : On univ G.edgeFinset := ⟨fun e _ => mem_sym2_iff.mpr (fun _ _ => mem_univ _),
    fun _ => G.not_isDiag_of_mem_edgeFinset⟩
  have eq (X : Finset V) : (inside G.edgeFinset X).card =
    (G.induce (X : Set V)).edgeFinset.card := by
    rw [inside, ← G.filter_edgeFinset_toFinset_subset, G.card_filter_edgeFinset_toFinset_subset]
  simp only [Laman, ok, true_and, Sparse, mem_powerset, subset_univ, forall_const, eq, card_univ]
  tauto


private lemma avoid_pair {S : Finset V} {F : Edges V} (h : Laman S F) (big : 2 < S.card) {a b :
    V} (ab : a ≠ b) (am : a ∈ S) (bm : b ∈ S) :
    ∃ v ∈ S, v ≠ a ∧ v ≠ b ∧ ((neighbors S F v).card = 2 ∨ (neighbors S F v).card = 3) := by
  let D (v : V) := (neighbors S F v).card; let R := (S.erase a).erase b
  have bmem : b ∈ S.erase a := mem_erase.mpr ⟨Ne.symm ab, bm⟩
  have rsz : R.card = (S.card - 1) - 1 := by
    rw [show R = (S.erase a).erase b from rfl, card_erase_of_mem bmem, card_erase_of_mem am]
  have found : ∃ v ∈ R, D v < 4 := by
    by_contra! all
    have lower := sum_le_sum all; simp only [sum_const, nsmul_eq_mul, Nat.cast_id] at lower
    have sa := sum_erase_add S D am; have sb := sum_erase_add (S.erase a) D bmem
    change (∑ v ∈ R, D v) + D b = _ at sb
    have da : 2 ≤ D a := min_degree h big am; have db : 2 ≤ D b := min_degree h big bm
    have eq := handshake h.1; change (∑ v ∈ S, D v) = 2 * F.card at eq; have tot := h.2.2.2; omega
  obtain ⟨v, vm, hi⟩ := found
  obtain ⟨vb, mem⟩ := mem_erase.mp vm; obtain ⟨va, vs⟩ := mem_erase.mp mem
  have lo : 2 ≤ D v := min_degree h big vs
  exact ⟨v, vs, va, vb, by change D v = 2 ∨ D v = 3; omega⟩
private lemma untouched {P : Frame V} {m : Move V} {a b : V} (away : m.1 ≠ a ∧ m.1 ≠ b) (em :
    s(a, b) ∈ (extend P m).2) :
    s(a, b) ∈ P.2 ∧ m.2.2 ≠ some s(a, b) := by
  have notsp : s(a, b) ∉ spokes m.1 m.2.1 := by
    intro sm; obtain ⟨z, _, id⟩ := mem_image.mp sm; rcases Sym2.eq_iff.mp id with h | h
    · exact away.1 h.1
    · exact away.2 h.1
  have old := (mem_union.mp em).resolve_right notsp
  cases id : m.2.2 with
  | none => simpa [id] using old
  | some e => change s(a, b) ∈ m.2.2.elim P.2 (fun e => P.2.erase e) at old; rw [id] at old
              obtain ⟨ne, orig⟩ := mem_erase.mp old
              exact ⟨orig, fun eq => ne (Option.some.inj eq).symm⟩

/-- **Any prescribed graph edge may be retained as the seed.** Given a Laman
graph and one of its edges `ab`, there is a construction starting specifically at
`ab`, with no type II move ever splitting it. The degree-sum argument leaves a
removable vertex outside both protected endpoints until the base edge remains.

Source: Zhao et al., [Defs. 2–3, p. 3](https://arxiv.org/pdf/1703.04035v2#page=3), unanchored construction; this fixed-edge refinement is derived here. -/
public theorem from_prescribed_edge (G : Frame V) (h : Laman G.1 G.2) (a b : V) (em :
    s(a, b) ∈ G.2) :
    ∃ l : List (Move V), replay (seed a b) l = some G ∧ ∀ m ∈ l, m.2.2 ≠ some s(a, b) := by
  generalize measure : G.1.card = n
  induction n using Nat.strong_induction_on generalizing G with | ind n ih =>
    have ab : a ≠ b := fun eq => h.1.2 _ em (Sym2.mk_isDiag_iff.mpr eq)
    obtain ⟨am, bm⟩ := mk_mem_sym2_iff.mp (h.1.1 em)
    by_cases two : G.1.card = 2
    · have eqS : G.1 = {a, b} := (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨am,
        singleton_subset_iff.mpr bm⟩) (by rw [two, card_pair ab])).symm
      have eqF : G.2 = {s(a, b)} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr em)
        (by rw [card_singleton]; have cnt := h.2.2.2; omega)).symm
      exact ⟨[], congrArg some (Prod.ext eqS.symm eqF.symm), by simp⟩
    · have big : 2 < G.1.card := by have := h.2.1; omega
      obtain ⟨v, vm, va, vb, deg⟩ := avoid_pair h big ab am bm
      obtain ⟨p, H, lam, leg, eq⟩ := inverse_at h big vm deg
      let P : Frame V := (G.1.erase v, H); let m : Move V := (v, neighbors G.1 G.2 v, p)
      have restore : extend P m = G := eq
      have keep := untouched (P := P) (m := m) ⟨va, vb⟩ (restore ▸ em)
      have lt : P.1.card < n := by rw [← measure]; exact card_erase_lt_of_mem vm
      obtain ⟨l, run, safe⟩ := ih P.1.card lt P lam keep.1 rfl
      refine ⟨l ++ [m], ?_, ?_⟩
      · rw [replay_append, run]; exact (replay_cons P m [] G).mpr ⟨leg, congrArg some restore⟩
      · intro q qm; rcases List.mem_append.mp qm with old | last; · exact safe q old
        obtain rfl := List.mem_singleton.mp last; exact keep.2

/-- **Executable Laman test.** Check the carrier, absence of loops, total edge
count, and every induced subset inequality. This is an exhaustive reference test,
not a claim about the running time of rigidity-recognition algorithms.

Source: Zhao et al., [Def. 2, p. 3](https://arxiv.org/pdf/1703.04035v2#page=3). -/
@[expose] public def check (G : Frame V) : Bool := @decide (Laman G.1 G.2)
    (by unfold Laman On Sparse; infer_instance)

/-- **Recognition agrees with sparsity and tightness.** The test certifies the
full local condition, not just the global count `2n−3`.

Source: Zhao et al., [Def. 2, p. 3](https://arxiv.org/pdf/1703.04035v2#page=3); verification of the finite test is derived here. -/
public theorem check_iff (G : Frame V) : check G = true ↔ Laman G.1 G.2 := by
  unfold check Laman On Sparse; exact decide_eq_true_iff

/-- **New vertices count the moves.** Every successful replay increases the
vertex count by exactly its length. Hence every complete construction on `n` vertices
uses exactly `n−2` moves, regardless of the admissible pairs chosen.

Source: Zhao et al., [Def. 3, p. 3](https://arxiv.org/pdf/1703.04035v2#page=3); this length invariant is derived here. -/
public theorem replay_size {G H : Frame V} {l : List (Move V)} (run : replay G l = some H) :
    H.1.card = G.1.card + l.length := by
  induction l generalizing G with
  | nil => cases Option.some.inj run; simp
  | cons m l ih =>
    obtain ⟨legal, tail⟩ := (replay_cons ..).mp run
    have sz := ih tail
    change H.1.card = (insert m.1 G.1).card + l.length at sz
    rw [card_insert_of_notMem legal.1] at sz; simp only [List.length_cons]; omega

/-- **Reverse a proposed extension on the same labels.** Drop the center and
its incident edges, restoring the split edge if present. This is an unchecked
operation: admissibility and exact reassembly are tested by `reductions`.

Source: Daescu–Kurdia, [§6, printed p. 9 (PDF p. 10)](https://arxiv.org/pdf/0801.2404v1#page=10), reverse vertex removal and edge restoration. -/
@[expose] public def previous (G : Frame V) (m : Move V) : Frame V :=
  let R := G.1.erase m.1; let H := inside G.2 R
  (R, m.2.2.elim H (fun p => insert p H))
private lemma undo {G : Frame V} (onS : On G.1 G.2) {m : Move V} (leg : Legal G m) : previous
    (extend G m) m = G := by
  obtain ⟨S, F⟩ := G
  obtain ⟨v, N, o⟩ := m; change On S F at onS; obtain ⟨vn, _, act⟩ := leg; change v ∉ S at vn
  cases o with
  | none =>
    change ((insert v S).erase v, inside (F ∪ spokes v N) ((insert v S).erase v)) = (S, F)
    rw [erase_insert vn, no_center vn, inside_on onS]
  | some e =>
    obtain ⟨_, em, _⟩ := act; change e ∈ F at em
    have old : On S (F.erase e) :=
      ⟨(erase_subset ..).trans onS.1, fun x m => onS.2 x (mem_erase.mp m).2⟩
    change ((insert v S).erase v, insert e (inside (F.erase e ∪ spokes v N)
      ((insert v S).erase v))) = (S, F)
    rw [erase_insert vn, no_center vn, inside_on old, insert_erase em]

/-- **Certified single-vertex reductions.** At the specified vertex enumerate
an inverse type I or the possible pairs for inverse type II. Keep a move only if its
predecessor is Laman, replay is legal, and replay restores the given graph exactly.

Source: Daescu–Kurdia, [§6, printed p. 9 (PDF p. 10)](https://arxiv.org/pdf/0801.2404v1#page=10), inverse moves; this labeled check is derived here. -/
@[expose] public def reductions (G : Frame V) (v : V) : Finset (Move V) :=
  let N := (G.1.erase v).filter fun y => s(v, y) ∈ G.2
  let pairs := insert none (N.sym2.image some)
  (pairs.image (fun o => (v, N, o))).filter fun m => check (previous G m) && decide (replay
    (previous G m) [m] = some G)
private lemma red_ok {G : Frame V} {v : V} {m : Move V} (r : m ∈ reductions G v) : Laman
    (previous G m).1 (previous G m).2 ∧ Legal (previous G m) m ∧ extend (previous G m) m = G := by
  have e := (mem_filter.mp r).2
  change (check (previous G m) && decide (replay (previous G m) [m] = some G)) = true at e
  rw [Bool.and_eq_true, check_iff, decide_eq_true_eq, replay_cons] at e
  exact ⟨e.1, e.2.1, Option.some.inj e.2.2⟩

/-- **Completeness at each low-degree vertex.** In a Laman graph of order greater
than two, *every* degree-two or degree-three vertex admits a certified reduction.
Any center of one of those two degrees works; higher-degree centers need not admit
either reduction. At a degree-three center even a missing pair can fail.

Source: Zhao et al., [Defs. 2–3, p. 3](https://arxiv.org/pdf/1703.04035v2#page=3); Daescu–Kurdia, [§6, printed p. 9 (PDF p. 10)](https://arxiv.org/pdf/0801.2404v1#page=10), pair choice. -/
public theorem reductions_nonempty (G : Frame V) (h : Laman G.1 G.2) (big : 2 < G.1.card) {v :
    V} (vm : v ∈ G.1)
    (deg : let n := ((G.1.erase v).filter fun y => s(v, y) ∈ G.2).card; n = 2 ∨ n =
      3) : (reductions G v).Nonempty := by
  obtain ⟨S, F⟩ := G; let N := neighbors S F v
  obtain ⟨p, H, lam, leg, recover⟩ := inverse_at h big vm deg
  let m : Move V := (v, N, p); let P : Frame V := (S.erase v, H)
  have prev : previous (S, F) m = P := by rw [← recover]; exact undo lam.1 leg
  have allowed : p ∈ insert none (N.sym2.image some) := by
    cases p with | none => simp | some e => exact mem_insert_of_mem (mem_image.mpr ⟨e,
      leg.2.2.2.2, rfl⟩)
  refine ⟨m, mem_filter.mpr ⟨mem_image.mpr ⟨p, allowed, rfl⟩, ?_⟩⟩
  change (check (previous (S, F) m) && decide (replay (previous (S, F) m) [m] = some (S, F))) = true
  rw [prev, Bool.and_eq_true, check_iff, decide_eq_true_eq]
  exact ⟨lam, (replay_cons P m [] (S, F)).mpr ⟨leg, congrArg some recover⟩⟩

section Search
-- Certificate equality traverses nested products, lists, finite sets and unordered pairs.
set_option synthInstance.maxSize 512

/-- **Search for labeled construction certificates with a step budget.** A
certificate records the ordered seed endpoints and the chronological list of moves.
The base test matches edges as well as vertices. The reverse search tries only checked
predecessors, so no geometric coordinates or guesses about vertex relabeling are needed.

Source: Zhao et al., [Def. 3 and Fig. 3, p. 3](https://arxiv.org/pdf/1703.04035v2#page=3); the bounded search is derived here. -/
@[expose] public def certificates (G : Frame V) (fuel : ℕ) : Finset (V × V × List (Move V)) :=
  let starts := ((G.1 ×ˢ G.1).filter (fun p => p.1 ≠ p.2 ∧ seed p.1 p.2 =
    G)).image (fun p => (p.1, p.2, []))
  match fuel with
  | 0 => starts
  | n + 1 => starts ∪ G.1.biUnion (fun v => (reductions G v).biUnion (fun m =>
      (certificates (previous G m) n).image (fun p => (p.1, p.2.1, p.2.2++[m]))))
private lemma start_ok {G : Frame V} {a b : V} {l : List (Move V)} (h : (a, b, l) ∈
    (((G.1 ×ˢ G.1).filter (fun p => p.1 ≠ p.2 ∧ seed p.1 p.2 =
      G)).image (fun p => (p.1, p.2, [])))) : a ≠ b ∧ replay (seed a b) l = some G := by
  obtain ⟨⟨x, y⟩, pm, eq⟩ := mem_image.mp h
  cases eq; obtain ⟨ne, eq⟩ := (mem_filter.mp pm).2; exact ⟨ne, congrArg some eq⟩

/-- **Every output certificate is sound.** Replaying it from its distinct seed
endpoints produces the exact input, not merely an isomorphic Laman graph.

Source: Zhao et al., [Def. 3, p. 3](https://arxiv.org/pdf/1703.04035v2#page=3); soundness of the labeled search is derived here. -/
public theorem certificate_sound {G : Frame V} {a b : V} {l : List (Move V)} {n : ℕ} (h :
    (a, b, l) ∈ certificates G n) : a ≠ b ∧ replay (seed a b) l = some G := by
  induction n generalizing G l with
  | zero => exact start_ok h
  | succ n ih =>
    rcases mem_union.mp h with base | step; · exact start_ok base
    obtain ⟨v, _, vm⟩ := mem_biUnion.mp step; obtain ⟨m, rm, found⟩ := mem_biUnion.mp vm
    obtain ⟨⟨x, y, k⟩, prev, eq⟩ := mem_image.mp found
    cases eq; obtain ⟨ne, run⟩ := ih prev; have good := red_ok rm
    refine ⟨ne, ?_⟩
    rw [replay_append, run]; exact (replay_cons ..).mpr ⟨good.2.1, congrArg some good.2.2⟩

private lemma seed_found {a b : V} (ne : a ≠ b) (n : ℕ) : (certificates (seed a b) n).Nonempty := by
  have m : (a, b, ([] : List (Move V))) ∈ (((seed a b).1 ×ˢ (seed a b).1).filter
    (fun p => p.1 ≠ p.2 ∧ seed p.1 p.2 = seed a b)).image (fun p => (p.1, p.2, [])) :=
    mem_image.mpr ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨by simp [seed], by simp [seed]⟩, ne,
      rfl⟩, rfl⟩
  cases n with
  | zero => exact ⟨_, m⟩
  | succ n => exact ⟨_, mem_union_left _ m⟩

/-- **Constructive completeness with the sharp budget.** The search finds a
certificate exactly for Laman graphs whenever the budget is at least the carrier size
minus two. On a Laman graph every complete script from a two-vertex seed has exactly
that length, even when more fuel is supplied.

Source: Zhao et al., [Defs. 2–3, p. 3](https://arxiv.org/pdf/1703.04035v2#page=3); completeness of the bounded search is derived here. -/
public theorem certificates_iff (G : Frame V) (n : ℕ) (budget : G.1.card ≤ n + 2) :
    (certificates G n).Nonempty ↔ Laman G.1 G.2 := by
  refine ⟨fun ⟨⟨a, b, l⟩, m⟩ => let ⟨ne, run⟩ := certificate_sound m;
    (laman_iff_constructible G).mpr ⟨a, b, ne, l, run⟩, ?_⟩
  intro h; induction n generalizing G with
  | zero =>
    have minSize := h.2.1; obtain ⟨a, b, ne, eq⟩ := base h (by omega)
    exact (show seed a b = G from eq) ▸ seed_found ne 0
  | succ n ih =>
    by_cases start : G.1.card = 2
    · obtain ⟨a, b, ne, eq⟩ := base h start
      exact (show seed a b = G from eq) ▸ seed_found ne (n + 1)
    have big : 2 < G.1.card := by have := h.2.1; omega
    obtain ⟨v, vm, deg⟩ := low_degree h big; obtain ⟨m, rm⟩ := reductions_nonempty G h big vm deg
    have ok := red_ok rm; have sz := card_insert_of_notMem ok.2.1.1
    have delta : G.1.card = (previous G m).1.card + 1 := by
      rw [← sz]; exact congrArg (fun P : Frame V => P.1.card) ok.2.2.symm
    obtain ⟨⟨a, b, l⟩, old⟩ := ih (previous G m) (by omega) ok.1
    exact ⟨_, mem_union_right _ (mem_biUnion.mpr ⟨v, vm, mem_biUnion.mpr ⟨m, rm, mem_image.mpr
      ⟨(a, b, l), old, rfl⟩⟩⟩)⟩

end Search
end SimpleGraph.Henneberg
