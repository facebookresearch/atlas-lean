/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts

/-!
# Term coordinates of cofiber maps from commuting squares

Let C be preadditive with binary biproducts, and let c have decidable
differential relation and a predecessor in every degree. A commuting square
with source map a:F → F′ and target map b:G → G′ from φ:F → G to
ψ:F′ → G′ induces M:Cofib(φ) → Cofib(ψ).

For c.Rel(j,i), the canonical degree-j charts identify Mⱼ with
aᵢ ⊞ bⱼ:Fᵢ ⊞ Gⱼ → F′ᵢ ⊞ G′ⱼ. Thus Mⱼ is monic when aᵢ and bⱼ
are monic. Reverse component maps r and s define a reverse term map
in the same charts; if they retract aᵢ and bⱼ, this term map retracts
Mⱼ. Split monomorphisms of the two components therefore give a split
monomorphism of the cofiber component.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex.homotopyCofiber

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
variable {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
variable {F G F' G' : HomologicalComplex C c} {φ : F ⟶ G} {ψ : F' ⟶ G'}
variable (h : ∀ j, ∃ i, c.Rel i j) (a : Arrow.mk φ ⟶ Arrow.mk ψ)

/-- **Cofiber map in biproduct coordinates.** Let $\mathcal C$ be a preadditive category with binary
biproducts, and let $c$ have decidable differential relation with every degree the target of a
differential. A commuting square $(a,b)$ from $\varphi:F\to G$ to $\psi:F'\to G'$ induces a
cofiber map $M$. Whenever the shape permits $j\to i$, let
$\beta_\varphi:\operatorname{Cofib}(\varphi)_j\cong F_i\oplus G_j$ and
$\beta_\psi:\operatorname{Cofib}(\psi)_j\cong F'_i\oplus G'_j$ be the canonical charts. Then
$\beta_\psi\circ M_j\circ\beta_\varphi^{-1}=a_i\oplus b_j$.

Source: derived here. -/
theorem XIsoBiprod_inv_mapArrowHom_hom (i j : ι) (hji : c.Rel j i)
 :
    (XIsoBiprod φ j i hji).inv ≫ (mapArrowHom φ ψ h a).f j ≫
        (XIsoBiprod ψ j i hji).hom = biprod.map (a.left.f i) (a.right.f j) := by
  apply biprod.hom_ext'
  · simp only [inl_XIsoBiprod_inv_assoc, inlX_mapArrowHom_assoc,
      inlX_XIsoBiprod_hom, biprod.inl_map]
    rfl
  · simp only [inr_XIsoBiprod_inv_assoc, inrX_mapArrowHom_assoc,
      inrX_XIsoBiprod_hom, biprod.inr_map]
    rfl

/-- **Monic component of a cofiber map.** Let $\mathcal C$ be a preadditive category with binary
biproducts, and let $c$ have decidable differential relation with every degree the target of a
differential. Let $(a,b)$ be a commuting square from $\varphi:F\to G$ to $\psi:F'\to G'$,
inducing a cofiber map $M$. If the shape permits $j\to i$ and $a_i:F_i\to F'_i$ and $b_j:G_j\to
G'_j$ are monomorphisms, then $M_j$ is a monomorphism.

Source: derived here. -/
theorem mono_mapArrowHom_f (i j : ι) (hji : c.Rel j i)
    [Mono (a.left.f i)] [Mono (a.right.f j)] : Mono ((mapArrowHom φ ψ h a).f j) := by
  have hf : (mapArrowHom φ ψ h a).f j =
      (XIsoBiprod φ j i hji).hom ≫ biprod.map (a.left.f i) (a.right.f j) ≫
        (XIsoBiprod ψ j i hji).inv := by
    calc
      _ = (XIsoBiprod φ j i hji).hom ≫
          ((XIsoBiprod φ j i hji).inv ≫ (mapArrowHom φ ψ h a).f j ≫
            (XIsoBiprod ψ j i hji).hom) ≫ (XIsoBiprod ψ j i hji).inv := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc,
          Iso.hom_inv_id, Category.comp_id]
      _ = _ := by
        rw [XIsoBiprod_inv_mapArrowHom_hom]
        rfl
  rw [hf]
  infer_instance

/-- **Reverse cofiber component in biproduct coordinates.** Let $\mathcal C$ be a preadditive
category with binary biproducts, let $c$ have decidable differential relation, and let
$\varphi:F\to G$ and $\psi:F'\to G'$ be complex maps. If the shape permits $j\to i$, let
$\beta_\varphi:\operatorname{Cofib}(\varphi)_j\cong F_i\oplus G_j$ and
$\beta_\psi:\operatorname{Cofib}(\psi)_j\cong F'_i\oplus G'_j$ be the canonical charts. Maps
$r:F'_i\to F_i$ and $s:G'_j\to G_j$ define the reverse component
$R_j=\beta_\varphi^{-1}\circ(r\oplus s)\circ\beta_\psi$.

Source: derived here. -/
def mapArrowHomTermRetraction (i j : ι) (hji : c.Rel j i)
    (r : F'.X i ⟶ F.X i) (s : G'.X j ⟶ G.X j) :
    (homotopyCofiber ψ).X j ⟶ (homotopyCofiber φ).X j :=
  (XIsoBiprod ψ j i hji).hom ≫ biprod.map r s ≫ (XIsoBiprod φ j i hji).inv

/-- **Retraction of a cofiber-map component.** Let $\mathcal C$ be a preadditive category with
binary biproducts, and let $c$ have decidable differential relation with every degree the target
of a differential. Let $(a,b)$ be a commuting square from $\varphi:F\to G$ to $\psi:F'\to G'$,
inducing a cofiber map $M$. Suppose the shape permits $j\to i$ and maps $r:F'_i\to F_i$,
$s:G'_j\to G_j$ satisfy $r\circ a_i=\mathrm{id}_{F_i}$ and $s\circ b_j=\mathrm{id}_{G_j}$. The
reverse component $R_j=\beta_\varphi^{-1}\circ(r\oplus s)\circ\beta_\psi$, defined by the
canonical biproduct charts, satisfies $R_j\circ
M_j=\mathrm{id}_{\operatorname{Cofib}(\varphi)_j}$.

Source: derived here. -/
theorem mapArrowHom_f_retraction (i j : ι) (hji : c.Rel j i)
    (r : F'.X i ⟶ F.X i) (s : G'.X j ⟶ G.X j)
    (hr : a.left.f i ≫ r = 𝟙 (F.X i)) (hs : a.right.f j ≫ s = 𝟙 (G.X j)) :
    (mapArrowHom φ ψ h a).f j ≫ mapArrowHomTermRetraction i j hji r s =
      𝟙 ((homotopyCofiber φ).X j) := by
  have hMap : biprod.map (a.left.f i) (a.right.f j) ≫ biprod.map r s =
      𝟙 (F.X i ⊞ G.X j) := by
    apply biprod.hom_ext'
    · simp only [biprod.inl_map_assoc, biprod.inl_map]
      calc
        _ = (a.left.f i ≫ r) ≫ (biprod.inl : F.X i ⟶ F.X i ⊞ G.X j) :=
          (Category.assoc _ _ _).symm
        _ = 𝟙 (F.X i) ≫ biprod.inl := congrArg (fun t => t ≫ biprod.inl) hr
        _ = biprod.inl := Category.id_comp _
        _ = biprod.inl ≫ 𝟙 _ := (Category.comp_id _).symm
    · simp only [biprod.inr_map_assoc, biprod.inr_map]
      calc
        _ = (a.right.f j ≫ s) ≫ (biprod.inr : G.X j ⟶ F.X i ⊞ G.X j) :=
          (Category.assoc _ _ _).symm
        _ = 𝟙 (G.X j) ≫ biprod.inr := congrArg (fun t => t ≫ biprod.inr) hs
        _ = biprod.inr := Category.id_comp _
        _ = biprod.inr ≫ 𝟙 _ := (Category.comp_id _).symm
  rw [← cancel_epi (XIsoBiprod φ j i hji).inv]
  calc
    _ = ((XIsoBiprod φ j i hji).inv ≫ (mapArrowHom φ ψ h a).f j ≫
        (XIsoBiprod ψ j i hji).hom) ≫ biprod.map r s ≫ (XIsoBiprod φ j i hji).inv := by
      simp only [mapArrowHomTermRetraction, Category.assoc]
    _ = biprod.map (a.left.f i) (a.right.f j) ≫ biprod.map r s ≫
        (XIsoBiprod φ j i hji).inv := by
      rw [XIsoBiprod_inv_mapArrowHom_hom]
      rfl
    _ = (XIsoBiprod φ j i hji).inv := by
      rw [← Category.assoc, hMap]
      exact Category.id_comp _
    _ = _ := (Category.comp_id _).symm

/-- **Split monic component of a cofiber map.** Let $\mathcal C$ be a preadditive category with
binary biproducts, and let $c$ have decidable differential relation with every degree the target
of a differential. Let $(a,b)$ be a commuting square from $\varphi:F\to G$ to $\psi:F'\to G'$,
inducing a cofiber map $M$. If the shape permits $j\to i$ and $a_i:F_i\to F'_i$ and $b_j:G_j\to
G'_j$ are split monomorphisms, then $M_j$ is split monic.

Source: derived here. -/
theorem isSplitMono_mapArrowHom_f (i j : ι) (hji : c.Rel j i)
    [IsSplitMono (a.left.f i)] [IsSplitMono (a.right.f j)] :
    IsSplitMono ((mapArrowHom φ ψ h a).f j) := by
  let r := (inferInstance : IsSplitMono (a.left.f i)).exists_splitMono.some
  let s := (inferInstance : IsSplitMono (a.right.f j)).exists_splitMono.some
  exact IsSplitMono.mk' ⟨mapArrowHomTermRetraction i j hji r.retraction s.retraction,
    mapArrowHom_f_retraction h a i j hji r.retraction s.retraction r.id s.id⟩

end HomologicalComplex.homotopyCofiber

end
