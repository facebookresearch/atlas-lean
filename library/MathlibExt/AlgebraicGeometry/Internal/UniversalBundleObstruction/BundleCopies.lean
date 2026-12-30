/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.VectorBundleKernel
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.CurvePencilPresentation

@[expose] public noncomputable section

/-!
# Matrices acting on families of copies of a bundle
-/

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open _root_.WantedExt.AlgebraicGeometry.HermitianModels

universe u
attribute [local instance] Abelian.hasFiniteBiproducts

variable {X Y : Scheme.{u}} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

-- A finite direct sum of identical sheaves.
abbrev copies (I : Type) [Fintype I] (M : X.Modules) := ⨁ fun _ : I ↦ M

-- Projection from a direct sum of copies.
abbrev pr (M : X.Modules) (i : I) := biproduct.π (fun _ : I ↦ M) i

-- Injection into a direct sum of copies.
abbrev inj (M : X.Modules) (i : I) := biproduct.ι (fun _ : I ↦ M) i

private def flatten (M : X.Modules) (I : Type) [Fintype I] (r : ℕ) :
    (∐ fun _ : I ↦ ∐ fun _ : Fin r ↦ M) ≅ ∐ fun _ : Fin (Fintype.card I * r) ↦ M := by
  let e : I × Fin r ≃ Fin (Fintype.card I * r) := Fintype.equivFinOfCardEq (by simp)
  let f := fun _ : Fin (Fintype.card I * r) ↦ M
  let g := fun _ : Fin r ↦ M
  let h := fun _ : I ↦ ∐ g
  refine ⟨Sigma.desc (f := h) (fun i ↦ Sigma.desc (f := g) (fun j ↦ Sigma.ι f (e (i, j)))),
    Sigma.desc (f := f) (fun l ↦ Sigma.ι g (e.symm l).2 ≫ Sigma.ι h (e.symm l).1), ?_, ?_⟩
  · refine Sigma.hom_ext _ _ (fun i ↦ Sigma.hom_ext _ _ (fun j ↦ ?_))
    simp [f, g, h]
  · refine Sigma.hom_ext _ _ (fun j ↦ ?_)
    simp [f, g, h]

-- The direct sum of copies of a vector bundle of rank `r` indexed by a finite type `I` is a vector
-- bundle of rank `|I| r`.
theorem bundle_copies {M : X.Modules} {r : ℕ} (h : IsVectorBundle M r) (I : Type) [Fintype I] :
    IsVectorBundle (copies I M) (Fintype.card I * r) := fun x ↦ by
  obtain ⟨U, hx, ⟨e⟩⟩ := h x
  exact ⟨U, hx, ⟨(Scheme.Modules.pullback U.ι).mapBiproduct _ ≪≫
    biproduct.mapIso (fun _ ↦ e) ≪≫ biproduct.isoCoproduct _ ≪≫ flatten (structureModule U) I r⟩⟩

private theorem cohomology_copies {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) (M : X.Modules)
    (I : Type) [Fintype I] (j : ℕ) [FiniteDimensional k (cohomology f M j)] :
    Module.finrank k (cohomology f (copies I M) j) = Fintype.card I *
      Module.finrank k (cohomology f M j) := by
  let G := (sectionsFunctor f).rightDerived j
  let e : G.obj (copies I M) ≅ ⨁ fun _ : I ↦ G.obj M := G.mapBiproduct _
  rw [e.toLinearEquiv.finrank_eq, (ModuleCat.biproductIsoPi _).toLinearEquiv.finrank_eq]
  have : FiniteDimensional k (G.obj M) := ‹_›
  rw [Module.finrank_pi_fintype]
  simp [G]

-- On an integral proper curve over a field, the direct sum of copies of a vector bundle `M`
-- indexed by a finite type `I` has degree `|I| · deg M`.
theorem degree_copies {k : Type u} [Field k] [IsIntegral X] (f : X ⟶ Spec (.of k))
    [IsProperCurve f] {M : X.Modules} {r : ℕ} (h : IsVectorBundle M r) (I : Type) [Fintype I] :
    bundleDegree f _ _ (bundle_copies h I) = Fintype.card I * bundleDegree f _ r h := by
  have h0 := finiteDimensional_cohomology f h zero_le_one
  have h1 := finiteDimensional_cohomology f h le_rfl
  rw [bundleDegree, bundleDegree, cohomology_copies f M I 0, cohomology_copies f M I 1]
  push_cast
  ring

variable {M N R : X.Modules}

-- Morphism defined by a rectangular matrix of bundle maps, equal to
-- `biproduct.matrix fun j i ↦ A i j`.
def arrayMap (A : I → J → (M ⟶ N)) : copies J M ⟶ copies I N :=
  biproduct.matrix fun j i ↦ A i j

-- The component of a matrix morphism.
theorem arrayMap_entry (A : I → J → (M ⟶ N)) (i : I) (j : J) :
    inj M j ≫ arrayMap A ≫ pr N i = A i j := by simp [inj, pr, arrayMap]

-- A morphism between sums of copies is determined by its components.
theorem arrayMap_ext {a b : copies J M ⟶ copies I N}
    (h : ∀ i j, inj M j ≫ a ≫ pr N i = inj M j ≫ b ≫ pr N i) : a = b := by
  refine biproduct.hom_ext _ _ fun i ↦ biproduct.hom_ext' _ _ fun j ↦ ?_
  exact h i j

-- The component of a composite of two matrix morphisms.
theorem arrayMap_comp_entry (A : I → J → (M ⟶ N)) (B : K → I → (N ⟶ R)) (l : K) (j : J) :
    inj M j ≫ arrayMap A ≫ arrayMap B ≫ pr R l = ∑ i, A i j ≫ B l i := by
  have he : inj M j ≫ arrayMap A = biproduct.lift (f := fun _ : I ↦ N) (fun i ↦ A i j) := by
    refine biproduct.hom_ext _ _ (fun i ↦ ?_)
    rw [Category.assoc, arrayMap_entry, biproduct.lift_π]
  rw [← Category.assoc, he]
  simp only [arrayMap, pr, biproduct.matrix_π, biproduct.lift_desc]

-- The projections of a section determine it.
theorem copies_ext {W : X.Opens} {x y : Γ(copies I M, W)}
    (h : ∀ i : I, (pr M i).app W x = (pr M i).app W y) : x = y := by
  have ht : ∑ i : I, pr M i ≫ inj M i = 𝟙 _ := biproduct.total
  calc
    x = (∑ i : I, pr M i ≫ inj M i : copies I M ⟶ copies I M).app W x := by rw [ht]; rfl
    _ = (∑ i : I, pr M i ≫ inj M i : copies I M ⟶ copies I M).app W y := by
      rw [sum_app, sum_app]
      exact Finset.sum_congr rfl (fun i _ ↦ congrArg ((inj M i).app W) (h i))
    _ = y := by rw [ht]; rfl

-- Action of a matrix morphism on sections, one component at a time.
theorem arrayMap_apply (A : I → J → (M ⟶ N)) (W : X.Opens) (x : Γ(copies J M, W)) (i : I) :
    (pr N i).app W ((arrayMap A).app W x) = ∑ j, (A i j).app W ((pr M j).app W x) := by
  have he : arrayMap A ≫ pr N i = ∑ j, pr M j ≫ A i j := by
    rw [← Category.id_comp (arrayMap A ≫ pr N i), ← biproduct.total, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Category.assoc, arrayMap_entry]
  rw [← CategoryTheory.comp_apply, ← Scheme.Modules.Hom.comp_app, he, sum_app]
  rfl

-- Base change of a direct sum of copies, followed by a fixed isomorphism on each factor.
def pullCopies (g : Y ⟶ X) {P : Y.Modules} (e : (Scheme.Modules.pullback g).obj M ≅ P)
    (I : Type) [Fintype I] : (Scheme.Modules.pullback g).obj (copies I M) ≅ copies I P :=
  (Scheme.Modules.pullback g).mapBiproduct _ ≪≫ biproduct.mapIso (fun _ ↦ e)

-- Projection formula for the direct sum comparison.
theorem pullCopies_pr (g : Y ⟶ X) {P : Y.Modules} (e : (Scheme.Modules.pullback g).obj M ≅ P)
    (i : I) : (pullCopies g e I).hom ≫ pr P i = (Scheme.Modules.pullback g).map (pr M i) ≫
      e.hom := by
  unfold pullCopies pr
  rw [Iso.trans_hom, Category.assoc, biproduct.mapIso_hom, biproduct.map_π,
    ← Category.assoc, Functor.mapBiproduct_hom]
  erw [biproduct.lift_π]

-- Injection formula for the direct sum comparison.
private theorem inj_pullCopies (g : Y ⟶ X) {P : Y.Modules} (e :
    (Scheme.Modules.pullback g).obj M ≅ P)
    (i : I) : inj P i ≫ (pullCopies g e I).inv = e.inv ≫
      (Scheme.Modules.pullback g).map (inj M i) := by
  unfold pullCopies inj
  rw [Iso.trans_inv, biproduct.mapIso_inv, biproduct.ι_map_assoc, Functor.mapBiproduct_inv,
    biproduct.ι_desc]

-- Entrywise base change of a matrix morphism.
theorem pullCopies_arrayMap (g : Y ⟶ X) {P Q : Y.Modules}
    (e : (Scheme.Modules.pullback g).obj M ≅ P) (d : (Scheme.Modules.pullback g).obj N ≅ Q)
    (A : I → J → (M ⟶ N)) (B : I → J → (P ⟶ Q))
    (h : ∀ i j, (Scheme.Modules.pullback g).map (A i j) ≫ d.hom = e.hom ≫ B i j) :
    (Scheme.Modules.pullback g).map (arrayMap A) ≫ (pullCopies g d I).hom =
      (pullCopies g e J).hom ≫ arrayMap B := by
  rw [← cancel_epi (pullCopies g e J).inv, Iso.inv_hom_id_assoc]
  refine arrayMap_ext (fun i j ↦ ?_)
  rw [← Category.assoc, ← Category.assoc, inj_pullCopies, Category.assoc, Category.assoc,
    Category.assoc, pullCopies_pr, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
    Category.assoc, arrayMap_entry, h, Iso.inv_hom_id_assoc, arrayMap_entry]

end MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
