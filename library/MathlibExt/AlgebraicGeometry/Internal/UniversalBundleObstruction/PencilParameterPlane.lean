/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.CurvePencilKernel
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.CoordinateOrder

@[expose] public noncomputable section

/-!
# The affine parameter plane and surjectivity of the pencil
-/

namespace MathlibExt.AlgebraicGeometry.UniversalBundleObstruction.Internal

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory TopologicalSpace
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CurveVectorBundles
open MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

universe u
variable {k : Type u} [Field k]

-- The polynomial ring in the two parameters.
abbrev PlaneRing (k : Type u) [Field k] := MvPolynomial (Fin 2) k

-- The affine scheme of an algebra, regarded as a scheme over the ground field.
def affineOver (k : Type u) [Field k]
    (A : Type u) [CommRing A] [Algebra k A] : Over (Spec (.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A)))

-- A global function on an affine scheme.
abbrev affSec {A : Type u} [CommRing A] [Algebra k A] (a : A) : Γ((affineOver k A).left, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of A)).inv a

-- Pull a function on a parameter scheme back to the product.
def onProduct (C B : Over (Spec (.of k))) : Γ(B.left, ⊤) →+* Γ((prod C B).left, ⊤) :=
  (prod.snd : prod C B ⟶ B).left.appTop.hom

-- A choice of the two parameters on a base.
structure Params (B : Over (Spec (.of k))) where
  -- First parameter.
  u : Γ(B.left, ⊤)
  -- Second parameter.
  z : Γ(B.left, ⊤)

-- The two coordinate functions of the affine plane.
def planeParams (k : Type u) [Field k] : Params (affineOver k (PlaneRing k)) where
  u := affSec (MvPolynomial.X 0 : PlaneRing k)
  z := affSec (MvPolynomial.X 1 : PlaneRing k)

-- The two parameters pulled back by a morphism.
def Params.comp {B B' : Over (Spec (.of k))} (D : Params B) (g : B' ⟶ B) : Params B' :=
  ⟨g.left.appTop D.u, g.left.appTop D.z⟩

variable {C B B' : Over (Spec (.of k))}

-- The pullback of the constant in a product.
def constantSec (C B : Over (Spec (.of k))) : k →+* Γ((prod C B).left, ⊤) :=
  (prod.fst : prod C B ⟶ C).left.appTop.hom.comp (globalScalarMap C.hom)

-- The curve morphism pulled back to the product and deformed by the two parameters.
abbrev familyMap {M N : C.left.Modules} (F : Five M N) (D : Params B) (n : ℕ) (ζ : k) :=
  (F.pull (prod.fst : prod C B ⟶ C).left).pencil n (constantSec C B ζ)
    (onProduct C B D.u) (onProduct C B D.z)

-- The projection away from a proper scheme is closed.
private theorem closed_snd (C B : Over (Spec (.of k))) [IsProper C.hom] :
    IsClosedMap (prod.snd : prod C B ⟶ B).left := by
  rw [← Over.prodLeftIsoPullback_hom_snd]
  exact Scheme.Hom.isClosedMap _

private theorem exists_open_of_epi {M N : C.left.Modules} (F : Five M N) (hF : F.Generates)
    {r : ℕ} (hn : IsVectorBundle N r) [IsProper C.hom] (D : Params B) (n : ℕ) (ζ : k)
    (b : B.left) (hb : b ∉ B.left.basicOpen (D.z ^ n - 1)) :
    ∃ W : B.left.Opens, b ∈ W ∧ (prod.snd : prod C B ⟶ B).left ⁻¹ᵁ W ≤
      epiOpen (familyMap (C := C) F D n ζ) := by
  let p := (prod.snd : prod C B ⟶ B).left
  let q := (prod.fst : prod C B ⟶ C).left
  let U := epiOpen (familyMap (C := C) F D n ζ)
  let Z := (U : Set (prod C B).left)ᶜ
  have hz : IsClosed (p '' Z) := closed_snd C B _ U.isOpen.isClosed_compl
  refine ⟨⟨_, hz.isOpen_compl⟩, ?_, fun x hx ↦ by_contra fun h ↦ hx ⟨x, h, rfl⟩⟩
  rintro ⟨y, hy, he⟩
  apply hy
  apply Five.Generates.mem_epiOpen (F := F.pull q) (hF.pull q) (vb_pullback q hn)
  have h0 : y ∉ p ⁻¹ᵁ B.left.basicOpen (D.z ^ n - 1) := fun h ↦ hb (he ▸ h)
  rw [Scheme.Hom.preimage_basicOpen_top, map_sub, map_pow, map_one] at h0
  exact h0

-- The distinguished point on the affine plane with both coordinates equal to one.
def planeOne (k : Type u) [Field k] : (affineOver k (PlaneRing k)).left :=
  (Spec.map (CommRingCat.ofHom (MvPolynomial.eval (fun _ : Fin 2 ↦ (1 : k)))))
    (genericPoint (Spec (.of k)))

private theorem planeOne_not_mem (k : Type u) [Field k] (n : ℕ) :
    planeOne k ∉ (affineOver k (PlaneRing k)).left.basicOpen ((planeParams k).z ^ n - 1) := by
  let g : Spec (.of k) ⟶ (affineOver k (PlaneRing k)).left :=
    Spec.map (CommRingCat.ofHom (MvPolynomial.eval (fun _ : Fin 2 ↦ (1 : k))))
  have he : g.appTop (planeParams k).z = 1 := by
    have h := ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom
        (MvPolynomial.eval (fun _ : Fin 2 ↦ (1 : k))))) (MvPolynomial.X 1)
    refine h.symm.trans ?_
    change (Scheme.ΓSpecIso (CommRingCat.of k)).inv
      (MvPolynomial.eval (fun _ : Fin 2 ↦ (1 : k)) (MvPolynomial.X 1)) = 1
    rw [MvPolynomial.eval_X, map_one]
  change genericPoint (Spec (.of k)) ∉ g ⁻¹ᵁ (affineOver k (PlaneRing k)).left.basicOpen _
  rw [Scheme.Hom.preimage_basicOpen_top, map_sub, map_pow, map_one, he, one_pow, sub_self,
    Scheme.basicOpen_zero]
  exact fun h ↦ h

-- A common open neighbourhood of the distinguished point on which the maps from any two
-- specified twists are surjective.
theorem exists_open_both {M N M' N' : C.left.Modules} (F : Five M N) (G : Five M' N')
    (hF : F.Generates) (hG : G.Generates) {r s : ℕ} (hn : IsVectorBundle N r)
    (hn' : IsVectorBundle N' s) [IsProper C.hom] (n : ℕ) (ζ : k) :
    ∃ W : (affineOver k (PlaneRing k)).left.Opens, planeOne k ∈ W ∧
      (prod.snd : prod C (affineOver k (PlaneRing k)) ⟶ _).left ⁻¹ᵁ W ≤
        epiOpen (familyMap (C := C) F (planeParams k) n ζ) ⊓
          epiOpen (familyMap (C := C) G (planeParams k) n ζ) := by
  obtain ⟨W, hw, h₁⟩ := exists_open_of_epi (C :=
    C) F hF hn (planeParams k) n ζ _ (planeOne_not_mem k n)
  obtain ⟨V, hv, h₂⟩ := exists_open_of_epi (C :=
    C) G hG hn' (planeParams k) n ζ _ (planeOne_not_mem k n)
  exact ⟨W ⊓ V, ⟨hw, hv⟩, inf_le_inf h₁ h₂⟩

end MathlibExt.AlgebraicGeometry.UniversalBundleObstruction.Internal
