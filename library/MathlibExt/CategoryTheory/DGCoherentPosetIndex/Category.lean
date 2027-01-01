/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGCoherentPosetIndex.Spaces

/-!
# Cochain enrichment of word spaces

For a poset and a field `k`, the degree-`r` Hom space from `a` to `b` is freely spanned over
`k` by composable words of degree `r` from `a` to `b`. The signed string boundary is the
differential, concatenation is composition, and the empty word is the identity.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.DGCoherentPosetIndex

open _root_.CategoryTheory MathlibExt.DGSource DGModelContracts DGCoherentIndexModels
open MathlibExt.Algebra.Homology.DGCyclicMixedModels

universe u
variable (k : Type u) [Field k] {J : Type u} [PartialOrder J] {a b c : J}

/-- The string boundary restricted to homogeneous word spaces. -/
def differential (a b : J) (p : ℤ) : space k a b p →ₗ[k] space k a b (p + 1) :=
  (boundary.comp (space k a b p).subtype).codRestrict _ fun x ↦ boundary_mem_space x.property

/-- The morphism complex with the word basis. -/
abbrev hom (a b : J) : Cochains k := CochainComplex.of (fun p ↦ ModuleCat.of k (space k a b p))
  (fun p ↦ ModuleCat.ofHom (differential k a b p)) fun p ↦ by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Subtype.ext (boundary_square x.val)

/-- Forgetting the degree exposes the original string differential. -/
theorem hom_d_val (a b : J) (p : ℤ) (x : space k a b p) :
    (((hom k a b).d p (p + 1)).hom x : space k a b (p + 1)).val = boundary x.val := by
  dsimp only [hom, CochainComplex.of]
  rw [CochainComplex.of_d]
  rfl

/-- Multiplication of homogeneous composable morphisms. -/
def product (p q n : ℤ) (h : p + q = n) :
    space k a b p →ₗ[k] space k b c q →ₗ[k] space k a c n :=
  LinearMap.mk₂ k (fun x y ↦ ⟨x.val * y.val, mul_mem_space h x.property y.property⟩)
    (fun _ _ _ ↦ Subtype.ext (add_mul ..)) (fun _ _ _ ↦ Subtype.ext (smul_mul_assoc ..))
    (fun _ _ _ ↦ Subtype.ext (mul_add ..)) (fun _ _ _ ↦ Subtype.ext (mul_smul_comm ..))

/-- The cochain-enriched category data, with the empty word as the unit. -/
def categoryData (J : Type u) [PartialOrder J] : DGCategoryData k J where
  hom := hom k
  comp := product k
  id a := ⟨1, monomial_mem (k := k) (.nil a) rfl⟩
  d_comp {a b c p q n} h x y := by
    apply Subtype.ext
    change (((hom k a c).d n (n + 1)).hom _ : space k a c _).val =
      (((hom k a b).d p (p + 1)).hom x : space k a b _).val * y.val +
        p.negOnePow • (x.val * (((hom k b c).d q (q + 1)).hom y : space k b c _).val)
    simp only [hom, CochainComplex.of, CochainComplex.of_d]
    exact boundary_mul x.property y.val
  comp_assoc _ _ _ x y z := Subtype.ext (mul_assoc x.val y.val z.val)
  id_comp x := Subtype.ext (one_mul x.val)
  comp_id x := Subtype.ext (mul_one x.val)

/-- The DG category of the poset's composable chain words. -/
def indexCategory (J : Type u) [PartialOrder J] : DGCat k where
  carrier := J
  dg := (categoryData k J).toDGCategory

/-- A generator in the enriched category. -/
def generatorCell {m : ℕ} (g : Generator J a b m) : space k a b (-(m : ℤ)) :=
  ⟨atom (segment g), segment_mem g⟩

/-- In the word enrichment, evaluating a formal word yields its basis monomial. -/
theorem wordElement_val (w : Word J a b) :
    (wordElement (indexCategory k J) (Equiv.refl J) (generatorCell k) w :
      space k a b w.degree).val = monomial w := by
  induction w with
  | nil a =>
    change (@dgId k _ J (categoryData k J).toDGCategory a : space k a a 0).val = _
    exact congrArg Subtype.val ((categoryData k J).dgId_toDGCategory a)
  | @cons a b c m g w ih =>
    let t := wordElement (indexCategory k J) (Equiv.refl J) (generatorCell k) w
    have hc := (categoryData k J).dgComp_toDGCategory (X := a) (Y := b) (Z := c)
      (p := -(m : ℤ)) (q := w.degree) (generatorCell k g) t rfl
    refine (congrArg Subtype.val hc).trans ?_
    change atom (segment g) * _ = atom (segment g ++ encode w)
    simp only [atom, FreeMonoid.ofList_append, map_mul]
    exact congrArg (atom (segment g) * ·) ih

/-- Degree transport does not change the underlying string. -/
theorem degreeCast_val {p q : ℤ} (h : p = q) (x : space k a b p) :
    (degreeCast (hom k a b) h x : space k a b q).val = x.val := by
  subst q
  rfl

end MathlibExt.CategoryTheory.DGCoherentPosetIndex
