/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DeligneSymbolModels
public import MathlibExt.AlgebraicGeometry.NativeTensorComparisons

/-!
# Comparing the sheaf Koszul complexes

The local pure tensor equations determine every insertion. Use the presheaf
tensor before sheafification to test equality on a list of distinct factors.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Opposite
open _root_.AlgebraicGeometry
open scoped TensorProduct

namespace MathlibExt.AlgebraicGeometry.DeligneSymbolModels

open LineBundleTaskContracts AlgebraicLineBundleFamilies NativeTensorComparisons
open CoherentCurveLinearSeries RelativeDeterminantPairings

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

variable {X : Scheme.{0}} {m : ℕ} (N : Fin m → X.Modules)

private theorem sectionTensor_congr (U : X.Opens) (l : List (Fin m))
    (a b : ∀ i, Γ(N i, U)) (h : ∀ i ∈ l, a i = b i) :
    sectionTensor N U a l = sectionTensor N U b l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [sectionTensor, sectionTensor, h i (by simp), ih (fun j hj ↦ h j (by simp [hj]))]

open CategoryTheory.MonoidalCategory in
/-- For the tensor product `L` of the module sheaves indexed by a duplicate-free list, there is a
local isomorphism `u : P ⟶ L` from a presheaf of modules such that, on every open `U`, linear maps
out of `Γ(L, U)` which agree on pure tensors agree on the image of `u` over `U`. -/
theorem sectionTensor_generates (l : List (Fin m)) (hl : l.Nodup) :
    let L := l.foldr (fun i M ↦ moduleTensor X (N i) M) (structureModule X)
    ∃ (P : ModulePresheaves X) (u : P ⟶ (forgetModules X).obj L), localIso X u ∧
      ∀ (U : X.Opens) (M : ModuleCat.{0} Γ(X, U)) (f g : Γ(L, U) →ₗ[Γ(X, U)] M),
        (∀ a, f (sectionTensor N U a l) = g (sectionTensor N U a l)) →
          ∀ x : P.obj (op U), f (u.app' (op U) x) = g (u.app' (op U) x) := by
  induction l with
  | nil =>
    refine ⟨_, 𝟙 _, (localIso_iff X _).mpr (by rw [(sheafifyModules X).map_id]; infer_instance), ?_⟩
    intro U M f g h x
    have h1 : f (1 : Γ(X, U)) = g (1 : Γ(X, U)) := h (fun _ ↦ 0)
    change Γ(X, U) at x
    change f x = g x
    have e : x = (x : Γ(X, U)) • (1 : Γ(X, U)) := (mul_one _).symm
    rw [e, map_smul, map_smul, h1]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    obtain ⟨P, u, hu, he⟩ := ih hl
    let L := l.foldr (fun j M ↦ moduleTensor X (N j) M) (structureModule X)
    let W := (forgetModules X).obj (N i)
    let v := (W ◁ u) ≫ (moduleAdjunction X).unit.app _
    refine ⟨W ⊗ P, v, (localIso X).comp_mem _ _
      (MorphismProperty.IsMonoidal.whiskerLeft W u hu) (unit_localIso X _), ?_⟩
    intro U M f g h x
    change (W.obj (op U) ⊗[Γ(X, U)] P.obj (op U)) at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul y z =>
      let k : Γ(L, U) →ₗ[Γ(X, U)] Γ(moduleTensor X (N i) L, U) :=
        (((moduleAdjunction X).unit.app (W ⊗ (forgetModules X).obj L)).app' (op U)).hom.comp
          (TensorProduct.mk (Γ(X, U)) _ _ y)
      refine he U M (f.comp k) (g.comp k) (fun a ↦ ?_) z
      let b := Function.update a i y
      have eq : sectionTensor N U b (i :: l) = k (sectionTensor N U a l) := by
        rw [sectionTensor, sectionTensor_congr N U l b a
          (fun j hj ↦ Function.update_of_ne (by rintro rfl; contradiction) _ _)]
        dsimp only [b]
        rw [Function.update_self]
        rfl
      have hb := h b
      rw [eq] at hb
      exact hb

variable {N}

private theorem ext_of_localIso {P : ModulePresheaves X} {L M : X.Modules}
    (u : P ⟶ (forgetModules X).obj L) (hu : localIso X u) {f g : L ⟶ M}
    (h : u ≫ (forgetModules X).map f = u ≫ (forgetModules X).map g) : f = g := by
  have hi := (localIso_iff X u).mp hu
  let adj := moduleAdjunction X
  have : IsIso adj.counit := by
    let a := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
    exact (inferInstance : IsIso a.counit)
  apply (cancel_epi (adj.counit.app L)).mp
  apply (cancel_epi ((sheafifyModules X).map u)).mp
  apply (adj.homEquiv P M).injective
  rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_left,
    adj.homEquiv_naturality_right, adj.homEquiv_naturality_right,
    adj.homEquiv_unit, adj.right_triangle_components L, id_comp, id_comp]
  exact h

/-- For the same sheaves and sections, the local pure tensor normalizations determine
each insertion in any two full section Koszul complexes for a subset and a missing index. -/
theorem FullSectionKoszul.insertion_eq {s : ∀ i, Γ(N i, ⊤)} (A B : FullSectionKoszul N s)
    (t : Finset (Fin m)) (j : Fin m) (hj : j ∉ t) :
    A.insertion t j hj = B.insertion t j hj := by
  obtain ⟨P, u, hu, he⟩ := sectionTensor_generates N (t.sort (· ≤ ·)) (Finset.sort_nodup _ _)
  apply ext_of_localIso (L := subsetTensor N t) u hu
  ext U : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  refine he U.unop (ModuleCat.of Γ(X, U.unop) Γ(subsetTensor N (insert j t), U.unop))
    ((A.insertion t j hj).val.app U).hom
    ((B.insertion t j hj).val.app U).hom (fun a ↦ ?_) x
  exact (A.insertion_normalized t j hj U.unop a).trans
    (B.insertion_normalized t j hj U.unop a).symm

namespace FullSectionKoszul

variable {s : ∀ i, Γ(N i, ⊤)} (A B : FullSectionKoszul N s)

private theorem block_eq (t u : Finset (Fin m)) :
    A.toKoszulSubsetTerms.block t u = B.toKoszulSubsetTerms.block t u := by
  by_cases h : ∃ j, j ∉ t ∧ insert j t = u
  · obtain ⟨j, hj, rfl⟩ := h
    rw [A.differential_insert t j hj, B.differential_insert t j hj, A.insertion_eq B]
  · push Not at h
    rw [A.differential_other t u h, B.differential_other t u h]

local instance finiteSums (Z : Scheme.{0}) : HasFiniteBiproducts Z.Modules :=
  HasFiniteBiproducts.of_hasFiniteProducts

/-- The comparison of two full section Koszul complexes of the same tuple
which acts by the identity on every named subset summand. -/
def comparison : A.cochain ≅ B.cochain :=
  HomologicalComplex.Hom.isoOfComponents (fun i ↦ A.terms i ≪≫ (B.terms i).symm) (by
    intro i j _
    dsimp only [Iso.trans_hom, Iso.symm_hom]
    rw [← cancel_epi (A.terms i).inv, ← cancel_mono (B.terms j).hom]
    simp only [assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, comp_id]
    apply biproduct.hom_ext'
    intro t
    apply biproduct.hom_ext
    intro u
    rcases t with ⟨t, rfl⟩
    rcases u with ⟨u, rfl⟩
    have e := A.block_eq B t u
    unfold KoszulSubsetTerms.block KoszulSubsetTerms.inclusion KoszulSubsetTerms.projection at e
    simpa only [assoc] using e.symm)

/-- On every subset, the comparison between two full section Koszul
complexes for the same tuple intertwines their specified inclusions. -/
@[reassoc]
theorem inclusion_comparison (t : Finset (Fin m)) :
    A.toKoszulSubsetTerms.inclusion t ≫
      (A.comparison B).hom.f (CanonicalKoszulDeterminants.subsetDegree t) =
        B.toKoszulSubsetTerms.inclusion t := by
  simp [KoszulSubsetTerms.inclusion, comparison]

end FullSectionKoszul

end MathlibExt.AlgebraicGeometry.DeligneSymbolModels
