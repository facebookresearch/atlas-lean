/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.TerminalFresh
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A selected triangle contributes exactly two old inks. The three edges to an outside
vertex avoid both inks and have pairwise different colours, even if some are fresh. -/

@[expose] public section

namespace FourFiveColouring

namespace MergedPalette

open Finset FiniteNibble MarkedTriangleIncidence AlternatingSquare TestCoverage ResidualGraph
open OldColouring RequestRows TerminalFresh

/-- **Colouring with disjoint palettes.** Use the selected triangle's old colour if present on
$ab$; otherwise use the fresh colour of the unordered set $\{a,b\}$. The two kinds of colours take
values in a disjoint union.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of equation (2) after Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
noncomputable def merge {V C A : Type*} [DecidableEq V] [DecidableEq C] (M : Finset (Label V C))
    (x : Finset V → A) (a b : V) : C ⊕ A :=
  match colour M a b with
  | some i => .inl i
  | none => .inr (x {a,b})

/-- **Retention test for a marked triangle.** All five required copies must be retained, while the
copy $(a,j)$ pairing the marked vertex $a$ and the secondary colour $j$ must be absent.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of equation (2) after Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
def Kept {V C : Type*} [DecidableEq V] [DecidableEq C] (ρ : V × C → Bool) (g : Label V C) :=
  ρ (g.mark, g.secondary) = false ∧ ∀ z ∈ (chart V C).copies g, ρ z = true

/-- **Colours visible on four vertices.** Given a four-vertex embedding $w$ and an assignment $f$,
take all $f(w(i),w(j))$ for $i\ne j$. Symmetry is not required.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of equation (2) after Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
def seen {V A : Type*} [DecidableEq A] (f : V → V → A) (w : Fin 4 ↪ V) :=
  (univ : Finset (Fin 4)).offDiag.image fun p => f (w p.1) (w p.2)

/-- **An off-diagonal pair contributes a visible colour.** For any colour assignment, if $a,b$ are
distinct and lie in the image of the four-vertex embedding, the colour assigned to $(a,b)$ belongs
to the set of visible colours.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of equation (2) after Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
theorem visible {V A : Type*} [DecidableEq V] [DecidableEq A] (f : V → V → A) (w : Fin 4 ↪ V)
    {a b : V} (ha : a ∈ univ.image w) (hb : b ∈ univ.image w) (ne : a ≠ b) : f a b ∈ seen f w := by
  obtain ⟨i, _, rfl⟩ := mem_image.mp ha
  obtain ⟨j, _, rfl⟩ := mem_image.mp hb
  exact mem_image.mpr ⟨(i,j), mem_offDiag.mpr
    ⟨mem_univ _, mem_univ _, fun h => ne (congrArg w h)⟩, rfl⟩

/-- **Symmetry of the combined colouring.** For a matching of marked labels, merging its old
colours with any fresh colouring of unordered vertex sets gives the same colour to $(a,b)$ and
$(b,a)$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of equation (2) after Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
theorem symm {V C A : Type*} [DecidableEq V] [DecidableEq C] {M : Finset (Label V C)}
    (hm : Matching (chart V C).support M) (x : Finset V → A) (a b : V) :
    merge M x a b = merge M x b a := by rw [merge, merge, symmetric hm a b, pair_comm a b]

/-- **A defined old colour has a selected owner.** If the old assignment of $M$ gives colour $i$
to $ab$, then at least one label in $M$ paints $ab$ with $i$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of equation (2) after Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
theorem owner {V C : Type*} [DecidableEq V] [DecidableEq C] {M : Finset (Label V C)}
    {a b : V} {i : C} (h : colour M a b = some i) : ∃ g ∈ M, paints g a b i := by
  classical
  unfold colour at h
  split at h
  · rename_i p
    obtain ⟨hg, hab, ha, hb⟩ := mem_filter.mp p.choose_spec
    exact ⟨p.choose, hg, hab, ha, hb, Option.some.inj h⟩
  · contradiction

private theorem copy {V C : Type*} [DecidableEq V] [DecidableEq C] {g : Label V C} {a b : V} {i : C}
    (h : paints g a b i) : (a,i) ∈ (chart V C).copies g :=
  h.2.2.2 ▸ (chart V C).uses g a h.2.1 b h.2.2.1 h.1

private theorem same_label {V C : Type*} [DecidableEq V] [DecidableEq C] {M : Finset (Label V C)}
    (hm : Matching (chart V C).support M) {g f : Label V C} (hg : g ∈ M) (hf : f ∈ M)
    {z : Finset V ⊕ V × C} (a : z ∈ (chart V C).support g) (b : z ∈ (chart V C).support f) :
    g = f := by by_contra ne; exact disjoint_left.mp (hm g hg f hf ne) a b

/-- **Uncoloured pairs are residual edges.** For distinct $a,b$ in a finite vertex set, the old
assignment is undefined on $ab$ exactly when $\{a,b\}$ remains in the complete graph after
removing the edges of the selected triangles.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of equation (2) after Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
theorem no_owner_iff {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
    {M : Finset (Label V C)} {a b : V} (ne : a ≠ b) :
    colour M a b = none ↔ {a,b} ∈ remain (graphEdges V) M := by
  rw [no_colour ne]; simp [remain, graphEdges, card_pair ne]

/-- **Equal adjacent colours force one selected triangle.** For a matching with a safe fresh
colouring of its complement, if $a,b,d$ are distinct and the merged colours on $ab$ and $ad$
agree, one selected triangle contains $a,b,d$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of equation (2) after Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
theorem wedge {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C] {M : Finset (Label V C)}
    (hm : Matching (chart V C).support M) {t : ℕ} {x : Finset V → Fin t}
    (safe : Safe (remain (graphEdges V) M) (colour M) x) {a b d : V} (ab : a ≠ b) (ad : a ≠ d)
    (bd : b ≠ d) (eq : merge M x a b = merge M x a d) :
    ∃ f ∈ M, a ∈ f.triangle ∧ b ∈ f.triangle ∧ d ∈ f.triangle := by
  cases hb : colour M a b with
  | none =>
    cases hd : colour M a d with
    | none => exact (safe.1 a b d ab ad bd ((no_owner_iff ab).mp hb) ((no_owner_iff ad).mp hd)
        (by simpa [merge, hb, hd] using eq)).elim
    | some i => simp [merge, hb, hd] at eq
  | some i =>
    cases hd : colour M a d with
    | none => simp [merge, hb, hd] at eq
    | some j =>
      have ij : i = j := by simpa [merge, hb, hd] using eq
      subst j
      obtain ⟨f, hf, cf⟩ := owner hb
      obtain ⟨g, hg, cg⟩ := owner hd
      have fg := same_label hm hf hg (inr_mem_disjSum.mpr (copy cf)) (inr_mem_disjSum.mpr (copy cg))
      exact ⟨f, hf, cf.2.1, cf.2.2.1, fg ▸ cg.2.2.1⟩

private theorem edge_mem {V C : Type*} [DecidableEq V] [DecidableEq C] {g : Label V C} {a b : V}
    (ha : a ∈ g.triangle) (hb : b ∈ g.triangle) (ne : a ≠ b) :
    Sum.inl ({a,b} : Finset V) ∈ (chart V C).support g := inl_mem_disjSum.mpr (mem_powersetCard.mpr
      ⟨insert_subset ha (singleton_subset_iff.mpr hb), card_pair ne⟩)

private theorem avoid_inks {V C A : Type*} [DecidableEq V] [DecidableEq C] {M : Finset (Label V C)}
    (hm : Matching (chart V C).support M) (ρ : V × C → Bool) (keep : ∀ e ∈ M, Kept ρ e)
    (x : Finset V → A) {g : Label V C} (hg : g ∈ M) {d b : V} (hd : d ∉ g.triangle)
    (hb : b ∈ g.triangle) :
    merge M x b d ≠ Sum.inl g.primary ∧ merge M x b d ≠ Sum.inl g.secondary := by
  cases hc : colour M b d with
  | none => simp [merge, hc]
  | some i =>
    obtain ⟨f, hf, hp⟩ := owner hc
    have neq : g ≠ f := fun h => hd (h ▸ hp.2.2.1)
    have out : (b,i) ∉ (chart V C).copies g := fun h => neq
      (same_label hm hg hf (inr_mem_disjSum.mpr h) (inr_mem_disjSum.mpr (copy hp)))
    simp only [merge, hc, Sum.inl.injEq, ne_eq]
    constructor
    · intro eq; apply out; exact mem_union_left _ (mem_product.mpr ⟨hb, mem_singleton.mpr eq⟩)
    · intro eq
      by_cases h : b = g.mark
      · have on := (keep f hf).2 _ (copy hp)
        rw [h, eq, (keep g hg).1] at on; contradiction
      · exact out (mem_union_right _ (mem_product.mpr ⟨mem_erase.mpr ⟨h,hb⟩, mem_singleton.mpr eq⟩))

/-- **Four vertices containing a complete selected triangle.** If every label of a matching passes
the common retention test and the fresh assignment is safe on the complement, any four-set
containing the carrier of a selected label sees at least $5$ merged colours.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of equation (2) after Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
theorem whole {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C] {M : Finset (Label V C)}
    (hm : Matching (chart V C).support M) (ρ : V × C → Bool) (keep : ∀ e ∈ M, Kept ρ e)
    {t : ℕ} {x : Finset V → Fin t} (safe : Safe (remain (graphEdges V) M) (colour M) x)
    (w : Fin 4 ↪ V) {g : Label V C} (hg : g ∈ M) (sub : g.triangle ⊆ univ.image w) :
    5 ≤ (seen (merge M x) w).card := by
  classical
  let Q := univ.image w
  have four : Q.card = 4 := (card_image_of_injective _ w.injective).trans (by simp)
  obtain ⟨d, hd, dout⟩ := not_subset.mp (show ¬ Q ⊆ g.triangle by
    intro h; have le := card_le_card h; rw [four, g.three] at le; omega)
  let f := merge M x
  let A := g.triangle.image (fun b => f b d)
  have inj : Set.InjOn (fun b => f b d) (g.triangle : Set V) := by
    intro b hb a ha eq
    by_contra ne
    have eq' : f d b = f d a := (symm hm x d b).trans (eq.trans (symm hm x a d))
    have db : d ≠ b := fun h => dout (h ▸ hb)
    have da : d ≠ a := fun h => dout (h ▸ ha)
    obtain ⟨j,hj,dj,bj,aj⟩ := wedge hm safe db da ne eq'
    exact dout ((same_label hm hg hj (edge_mem hb ha ne) (edge_mem bj aj ne)) ▸ dj)
  have cardA : A.card = 3 := (card_image_of_injOn inj).trans g.three
  let old : Finset (C ⊕ Fin t) := {Sum.inl g.primary, Sum.inl g.secondary}
  have cardOld : old.card = 2 := card_pair (fun h => g.different (Sum.inl.inj h))
  have dis : Disjoint A old := by
    apply disjoint_left.mpr
    intro i hi hold
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hi
    exact (mem_insert.mp hold).elim (avoid_inks hm ρ keep x hg dout hb).1
      (fun h => (avoid_inks hm ρ keep x hg dout hb).2 (mem_singleton.mp h))
  have allA : A ⊆ seen f w := by
    intro i hi; obtain ⟨b, hb, rfl⟩ := mem_image.mp hi
    exact visible f w (sub hb) hd (fun h => dout (h ▸ hb))
  obtain ⟨u,v,uv,base⟩ := card_eq_two.mp (show (g.triangle.erase g.mark).card = 2 by
    rw [card_erase_of_mem g.inside,g.three])
  have gu := mem_erase.mp (show u ∈ g.triangle.erase g.mark from base ▸ mem_insert_self ..)
  have gv := mem_erase.mp (show v ∈ g.triangle.erase g.mark from
    base ▸ mem_insert_of_mem (mem_singleton_self _))
  have pri : f g.mark u = .inl g.primary := by
    have p : paints g g.mark u g.primary := ⟨gu.1.symm, g.inside, gu.2, by simp [chart]⟩
    simp [f, merge, of_paints hm hg p]
  have sec : f u v = .inl g.secondary := by
    have p : paints g u v g.secondary := ⟨uv, gu.2, gv.2, by simp [chart, gu.1, gv.1]⟩
    simp [f, merge, of_paints hm hg p]
  have allOld : old ⊆ seen f w := insert_subset
    (pri ▸ visible f w (sub g.inside) (sub gu.2) gu.1.symm)
    (singleton_subset_iff.mpr (sec ▸ visible f w (sub gu.2) (sub gv.2) uv))
  have bound := card_le_card (union_subset allA allOld)
  rw [card_union_of_disjoint dis, cardOld, cardA] at bound
  exact bound

end MergedPalette

attribute [inherit_doc MergedPalette.seen] MergedPalette.seen.eq_1
attribute [inherit_doc MergedPalette.Kept] MergedPalette.Kept.eq_1
attribute [inherit_doc MergedPalette.merge] MergedPalette.merge.eq_1

end FourFiveColouring
