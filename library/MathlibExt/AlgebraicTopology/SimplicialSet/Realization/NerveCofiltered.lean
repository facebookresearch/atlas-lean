/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.FiniteSupport
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.CategoryTheory.Filtered.Basic
public import MathlibExt.CategoryTheory.FunctorMix

/-!
# The nerve of a cofiltered category

The realization of the nerve of a cofiltered category is contractible.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory

namespace SSet

open BasePullback CategoryTheory.FunctorMix

/-- The end of a simplicial homotopy which starts at a constant map realizes to a null-homotopic
map. -/
lemma nullhomotopic_of_homotopy {A K : SSet.{u}} (H : A ⊗ Δ[1] ⟶ K) (y : K _⦋0⦌)
    (h : ι₀ ≫ H = SSet.const y) : (toTop.map (ι₁ ≫ H)).hom.Nullhomotopic := by
  have h1 := (Realization.realizingHomotopic _ _ H h rfl).symm
  have h2 : (SSet.const y : A ⟶ K) = stdSimplex.isTerminalObj₀.from A ≫ yonedaEquiv.symm y := by
    refine hom_ext_deg fun k x => ?_
    change K.map _ y = K.map _ y
    congr 1
  rw [h2, toTop.map_comp (stdSimplex.isTerminalObj₀.from A), TopCat.hom_comp] at h1
  have h3 : (ContinuousMap.id (toTop.obj (Δ[0] : SSet.{u}))).Nullhomotopic := id_nullhomotopic _
  obtain ⟨z, hz⟩ := (h3.comp_right (toTop.map (yonedaEquiv.symm y)).hom).comp_left
    (toTop.map (stdSimplex.isTerminalObj₀.from A)).hom
  rw [ContinuousMap.comp_id] at hz
  exact ⟨z, h1.trans hz⟩

/-- **The nerve of a cofiltered category.** The realization of the nerve of a cofiltered category is
contractible. -/
theorem contractibleSpace_nerve (𝓔 : Type u) [Category.{v} 𝓔] [IsCofiltered 𝓔] :
    ContractibleSpace (toTop.obj (nerve 𝓔)) := by
  classical
  refine contractibleSpace_of_finite _ fun t => ?_
  let O : Finset 𝓔 := t.biUnion fun s => Finset.univ.image fun i => s.2.obj i
  have hO (s) (hs : s ∈ t) (i) : s.2.obj i ∈ O :=
    Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  let Mor := Σ' (X Y : 𝓔) (_ : X ∈ O) (_ : Y ∈ O), X ⟶ Y
  let H : Finset Mor := t.attach.biUnion fun s =>
    (Finset.univ : Finset {p : Fin (s.1.1 + 1) × Fin (s.1.1 + 1) // p.1 ≤ p.2}).image fun p =>
      ⟨_, _, hO s.1 s.2 p.1.1, hO s.1 s.2 p.1.2, s.1.2.map (homOfLE p.2)⟩
  obtain ⟨S, T, hT⟩ := IsCofiltered.inf_exists O H
  let A : (nerve 𝓔).Subcomplex :=
    { obj := fun k => {x | ∃ h : ∀ i, x.obj i ∈ O, ∀ i j (hij : i ≤ j),
        T (h i) ≫ x.map (homOfLE hij) = T (h j)}
      map := fun θ x ⟨h, h'⟩ => ⟨fun i => h _, fun i j hij => h' _ _ _⟩ }
  let α {k : SimplexCategoryᵒᵖ} (x : A.obj k) :
      (Functor.const (Fin (k.unop.len + 1))).obj S ⟶ x.1 :=
    { app := fun i => T (x.2.choose i)
      naturality := fun i j f => by
        exact (Category.id_comp _).trans (x.2.choose_spec i j f.le).symm }
  let G : (A : SSet) ⊗ Δ[1] ⟶ nerve 𝓔 :=
    { app := fun k => ↾fun p => mix (α p.1) (stdSimplex.objEquiv p.2).toOrderHom
        fun f => (stdSimplex.objEquiv p.2).toOrderHom.monotone f.le
      naturality := fun k l θ => rfl }
  refine ⟨A, fun s hs => ⟨hO s hs, fun i j hij => hT _ _ ?_⟩, ?_⟩
  · refine Finset.mem_biUnion.mpr ⟨⟨s, hs⟩, Finset.mem_attach _ _, ?_⟩
    exact Finset.mem_image.mpr ⟨⟨(i, j), hij⟩, Finset.mem_univ _, rfl⟩
  · have h1 : ι₁ ≫ G = A.ι := rfl
    rw [← h1]
    exact nullhomotopic_of_homotopy G (ComposableArrows.mk₀ S) rfl

end SSet
