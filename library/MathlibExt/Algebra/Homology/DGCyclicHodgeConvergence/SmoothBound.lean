/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence.Layers
public import MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
import MathlibExt.CategoryTheory.DGPerfectExtension.Representables

/-!
# Cohomology bounds from a perfect DG module

Suppose a DG functor from right modules to cochain complexes sends objectwise
quasi-isomorphisms to quasi-isomorphisms and has cohomology bounded above on each
representable. Its values on finite cells and their retracts in the module localization
then have cohomology bounded above.
-/

@[expose] public noncomputable section

namespace MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence

open _root_.CategoryTheory Limits Opposite CochainComplex.HomComplex
open MathlibExt.DGSource MathlibExt.DGPerfectExtension
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.PerfectDGModuleModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels

set_option backward.isDefEq.respectTransparency false

universe u

variable {k : Type u} [CommRing k] {E : DGCat k}

private lemma intoCell_weak (x : E) :
    moduleWeakEquivalences (fun y ↦ canonicalEvaluation y) (intoCell x) := by
  rintro ⟨y⟩
  change QuasiIso (moduleComponent (intoCell x) (op y))
  rw [intoCell_component]
  have := embedding_iso y x
  infer_instance

variable (T : EnrichedFunctor (Cochains k) (RightModule k E) (Cochains k))

/-- Apply a DG functor on right modules to a closed, degree-zero module map. -/
def onClosed {V W : RightModule k E} (f : V ⟶ W) : T.obj V ⟶ T.obj W := by
  let z := DGFunctor.homEquivDGCycles k V W f
  refine Cocycle.homOf (Cocycle.mk (T.dgMap 0 z.val) 1 rfl ?_)
  have h := T.dgDifferential_dgMap_eq_zero ((mem_dgCycles k).mp z.property)
  rw [dgDifferential_linearHomComplex] at h
  exact h

/-- The ordinary functor on right modules obtained by using closed morphisms
of degree zero. -/
def onModules : RightModule k E ⥤ Cochains k where
  obj := T.obj
  map := onClosed T
  map_id V := by
    ext1 n
    change (T.dgMap 0 (DGFunctor.homEquivDGCycles k V V (𝟙 V)).val :
      Cochain _ _ 0).v n n _ = _
    rw [DGFunctor.homEquivDGCycles_id, T.dgMap_dgId, dgId_linearHomComplex]
    rfl
  map_comp {V W Z} f g := by
    ext1 n
    change (T.dgMap 0 (DGFunctor.homEquivDGCycles k V Z (f ≫ g)).val :
      Cochain _ _ 0).v n n _ = _
    rw [DGFunctor.homEquivDGCycles_comp, dgCompZero_def, T.dgMap_dgComp,
      dgComp_linearHomComplex]
    simp only [mul_zero, Int.negOnePow_zero, one_smul]
    exact Cochain.comp_v _ _ _ n n n _ _

/-- Suppose a DG functor on right modules sends objectwise quasi-isomorphisms
to quasi-isomorphisms and has cohomology bounded above on each representable.
Its value on any perfect module then has cohomology bounded above. -/
lemma bounded_perfect
    (hT : ∀ {V W : RightModule k E} (f : V ⟶ W),
      moduleWeakEquivalences (fun x ↦ canonicalEvaluation x) f → QuasiIso (onClosed T f))
    (base : ∀ x : E, ∃ b : ℤ, ∀ n : ℤ, b < n →
      IsZero ((T.obj ⟨dgRepresentable k x⟩).homology n))
    (V : RightModule k E) (hv : IsPerfectModule E V) :
    ∃ b : ℤ, ∀ n : ℤ, b < n → IsZero ((T.obj V).homology n) := by
  obtain ⟨P, i, r, hir⟩ := hv
  let F := (realize (rawCellEmbedding E)).comp (Cochains k) T
  let H (n : ℤ) := HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (.up ℤ) n
  have generators (x : E) :
      ∃ b : ℤ, ∀ n : ℤ, b < n → IsZero ((F.obj ((rawCellEmbedding E).obj x)).homology n) := by
    obtain ⟨b, hb⟩ := base x
    refine ⟨b, fun n hn ↦ ?_⟩
    have := hT _ (intoCell_weak x)
    exact (hb n hn).of_iso
      (asIso (HomologicalComplex.homologyMap (onClosed T (intoCell x)) n)).symm
  have hc := bounded_twisted F generators P.obj P.property
  change ∃ b : ℤ, ∀ n : ℤ, b < n → IsZero ((T.obj (realization _ P.obj)).homology n) at hc
  rw [← cellModule_realization] at hc
  obtain ⟨b, hb⟩ := hc
  refine ⟨b, fun n hn ↦ ?_⟩
  let W := moduleWeakEquivalences (k := k) (C := E) (fun x ↦ canonicalEvaluation x)
  let G := onModules T ⋙ H n
  have hG : W.IsInvertedBy G := by
    intro A B f hf
    have := hT f hf
    change IsIso (HomologicalComplex.homologyMap (onClosed T f) n)
    infer_instance
  let L := Localization.lift G hG W.Q
  let e : W.Q ⋙ L ≅ G := Localization.fac G hG W.Q
  have hP : IsZero (L.obj (W.Q.obj (cellModule P))) :=
    (hb n hn).of_iso (e.app (cellModule P))
  suffices h : IsZero (L.obj (W.Q.obj V)) from h.of_iso (e.app V).symm
  apply (IsZero.iff_id_eq_zero _).mpr
  rw [← L.map_id, ← hir, L.map_comp, hP.eq_of_tgt (L.map i) 0, zero_comp]

end MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence
