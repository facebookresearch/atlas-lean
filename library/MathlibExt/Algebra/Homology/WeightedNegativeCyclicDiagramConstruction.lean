/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.WeightedNegativeCyclicDiagrams
import MathlibExt.Algebra.Homology.CyclicModuleHomology

/-!
# The weighted negative-cyclic diagram of a diagram of graded mixed complexes

For a diagram `F` over a commutative ring and any integer weight `p`, the degree `n` term
at `j` is the product of the pieces of `F.obj j` in weights `p + i` and degrees `n - 2*i`
for `i : ℕ`. The differential is `d + u ε` and the maps act coefficientwise.

Reference: PTVV arXiv:1111.3209v4 §1.1, Definitions 1.7--1.8.
-/

@[expose] public noncomputable section

open CategoryTheory CochainComplex.HomComplex
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open MathlibExt.Algebra.Homology.WeightedNegativeCyclicDiagrams

universe u v w

namespace MathlibExt.Algebra.Homology.GradedMixedCochainModels

variable {k : Type u} [CommRing k] {G H : GradedMixed k} {r s t a b c e : ℤ}

-- Keep the weight transport in `incoming` separate from the product indices.
private def epsilonAt (G : GradedMixed k) (hr : r + 1 = s) (ha : a + -1 = b) :
    (G.weight r).X a ⟶ (G.weight s).X b :=
  (G.epsilon r).v a b ha ≫ eqToHom (by rw [hr])

private lemma epsilonAt_closed (G : GradedMixed k) (hr : r + 1 = s) (ha : a + -1 = b)
    (hc : c + -1 = e) (hac : a + 1 = c) (x : (G.weight r).X a) :
    (G.weight s).d b e (epsilonAt G hr ha x) +
      epsilonAt G hr hc ((G.weight r).d a c x) = 0 := by
  subst s
  have h := δ_v (-1) 0 (by omega) (G.epsilon r) a e (by omega) b c (by omega) hac
  rw [G.closed] at h
  simpa [epsilonAt] using (ConcreteCategory.congr_hom h x).symm

private lemma epsilonAt_square (G : GradedMixed k) (hr : r + 1 = s) (hs : s + 1 = t)
    (ha : a + -1 = b) (hb : b + -1 = c) (x : (G.weight r).X a) :
    epsilonAt G hs hb (epsilonAt G hr ha x) = 0 := by
  subst t s
  have h := Cochain.comp_v (G.epsilon r) (G.epsilon (r + 1))
    (show (-1 : ℤ) + -1 = -2 by omega) a b c ha hb
  rw [G.square] at h
  simpa [epsilonAt] using (ConcreteCategory.congr_hom h x).symm

private lemma epsilonAt_natural (f : MixedMap G H) (hr : r + 1 = s) (ha : a + -1 = b)
    (x : (G.weight r).X a) :
    epsilonAt H hr ha ((f.map r).f a x) = (f.map s).f b (epsilonAt G hr ha x) := by
  subst s
  simpa [epsilonAt] using (ConcreteCategory.congr_hom (f.epsilon r a b ha) x).symm

private lemma incoming_succ (G : GradedMixed k) (p n : ℤ) (i : ℕ) (x : term G p n) :
    incoming G p n (i + 1) x =
      epsilonAt G (r := p + i) (a := n - 2 * i) (by omega) (by omega) (x i) := rfl

private lemma differential_apply (G : GradedMixed k) (p n : ℤ) (x : term G p n) (i : ℕ) :
    (differential G p n).hom x i =
      (G.weight (p + i)).d (n - 2 * i) (n + 1 - 2 * i) (x i) + incoming G p n i x := rfl

/-- For a graded mixed complex over a commutative ring and any integer weight, the product
negative-cyclic differential squares to zero. -/
theorem differential_comp_differential (G : GradedMixed k) (p n : ℤ) :
    differential G p n ≫ differential G p (n + 1) = 0 := by
  ext x
  funext i
  change (differential G p (n + 1)).hom ((differential G p n).hom x) i = 0
  rw [differential_apply, differential_apply, map_add, HomologicalComplex.d_comp_d_apply, zero_add]
  cases i with
  | zero => exact (add_zero _).trans (map_zero _)
  | succ i =>
    rw [incoming_succ, incoming_succ, differential_apply, map_add]
    have h : epsilonAt G (r := p + i) (s := p + ((i + 1 : ℕ) : ℤ))
        (a := n + 1 - 2 * i) (b := n + 1 + 1 - 2 * ((i + 1 : ℕ) : ℤ))
        (by omega) (by omega) (incoming G p n i x) = 0 := by
      cases i with
      | zero => exact map_zero _
      | succ j => rw [incoming_succ]; exact epsilonAt_square G _ _ _ _ _
    rw [h, add_zero]
    exact epsilonAt_closed G _ _ _ (by omega) _

/-- A morphism of graded mixed complexes over a commutative ring acts on the product terms
in any integer weight by maps commuting with the negative-cyclic differential. -/
theorem termMap_differential (f : MixedMap G H) (p n : ℤ) :
    termMap f p n ≫ differential H p n = differential G p n ≫ termMap f p (n + 1) := by
  ext x
  funext i
  change (differential H p n).hom ((termMap f p n).hom x) i =
    (f.map (p + i)).f (n + 1 - 2 * i) ((differential G p n).hom x i)
  rw [differential_apply, differential_apply, map_add]
  congr 1
  · exact ConcreteCategory.congr_hom ((f.map (p + i)).comm _ _) (x i)
  · cases i with
    | zero => exact (map_zero _).symm
    | succ j => rw [incoming_succ, incoming_succ]; exact epsilonAt_natural f _ _ _

end MathlibExt.Algebra.Homology.GradedMixedCochainModels

/-- Assemble actual weighted NC complexes and maps into the normalized diagram. -/
@[nolint defsWithUnderscore]
def weighted_negative_cyclic_diagram (k : Type u) [CommRing k]
    (J : Type v) [Category.{w} J] (F : J ⥤ GradedMixed k) (p : ℤ) :
    NegativeCyclicDiagram F p where
  complex :=
    { obj j := CochainComplex.of (term (F.obj j) p) (differential (F.obj j) p)
        (differential_comp_differential (F.obj j) p)
      map f := CochainComplex.ofHom (termMap (F.map f) p) (fun n => by
        dsimp only [CochainComplex.of]
        rw [CochainComplex.of_d, CochainComplex.of_d, termMap_differential])
      map_id j := by
        ext1 n
        change termMap (F.map (𝟙 j)) p n = 𝟙 _
        rw [F.map_id]
        rfl
      map_comp f g := by
        ext1 n
        change termMap (F.map (f ≫ g)) p n = termMap (F.map f) p n ≫ termMap (F.map g) p n
        rw [F.map_comp]
        rfl }
  termIso _ _ := Iso.refl _
  differential_eq j n := by
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    exact CochainComplex.of_d _ _ n
  map_eq _ _ _ _ := by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
