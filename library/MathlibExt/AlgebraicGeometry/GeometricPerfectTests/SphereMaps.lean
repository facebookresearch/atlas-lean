/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.SphereModule
public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.ClosedPair
public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.PrimitiveCriterion

/-! # Cocycles and morphisms out of sphere modules -/

@[expose] public noncomputable section

open CategoryTheory Opposite MathlibExt.DGSource CochainComplex.HomComplex
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels

namespace MathlibExt.CategoryTheory.DGModuleCells

universe u
variable {k : Type u} [CommRing k] {C : DGCat k} {x : C} {n r : ℤ} {A B : RightModule k C}

/-- Evaluate a graded module map on the sphere generator in a specified target degree. -/
def readAt (a : DGHom k r (sphere x n) A) (t : ℤ) (ht : n + r = t) :
    (A.toEnrichedFunctor.obj (op x)).X t :=
  (DGFunctor.dgApp k r (op x) a : Cochain _ _ r).v n t ht (generator x n)

/-- The homogeneous module map on a single generator with the specified value. -/
def sphereFrom (x : C) (n r t : ℤ) (h : n + r = t) (A : RightModule k C)
    (v : (A.toEnrichedFunctor.obj (op x)).X t) : DGHom k r (sphere x n) A := by
  subst t
  exact sphereHom x n r A v

/-- Evaluation recovers the element used to construct the map. -/
theorem readAt_from (x : C) (n r t : ℤ) (h : n + r = t) (v : (A.toEnrichedFunctor.obj (op x)).X t) :
    readAt (sphereFrom x n r t h A v) t h = v := by
  subst t
  exact readGenerator_sphereHom x n r A v

/-- Evaluation is injective at any presentation of the target degree. -/
theorem readAt_injective (x : C) (n r t : ℤ) (h : n + r = t) (A : RightModule k C) :
    Function.Injective (fun a : DGHom k r (sphere x n) A ↦ readAt a t h) := by
  subst t
  exact readGenerator_injective x n r A

/-- Evaluation on the generator commutes with the differential. -/
theorem readAt_d (a : DGHom k r (sphere x n) A) (i j : ℤ)
    (hi : n + r = i) (hj : n + (r + 1) = j) :
    readAt (dgDifferential k r a) j hj =
      (A.toEnrichedFunctor.obj (op x)).d i j (readAt a i hi) := by
  unfold readAt
  rw [← component_delta]
  exact δ_v_apply_of_d_eq_zero _ hi hj (generator_closed x n)

/-- Postcomposition applies the evaluated map to the specified value. -/
theorem readAt_post (a : DGHom k r (sphere x n) A) (q : A ⟶ B) (t : ℤ) (h : n + r = t) :
    readAt ((homPostcompose (sphere x n) q).f r a) t h =
      (moduleComponent q (op x)).f t (readAt a t h) := by
  unfold readAt
  rw [homPostcompose_app, Cochain.comp_zero_cochain_v, Cochain.ofHom_v]
  rfl

/-- The zero homogeneous map has zero generator value. -/
theorem readAt_zero (x : C) (n r t : ℤ) (h : n + r = t) (A : RightModule k C) :
    readAt (0 : DGHom k r (sphere x n) A) t h = 0 := by
  unfold readAt
  rw [map_zero]
  rfl

/-- A closed degree-zero map evaluated at the generator coincides with the ordinary module map. -/
theorem readAt_cycle (a : sphere x n ⟶ A) : readAt (moduleCycle a) n (add_zero n) =
    (moduleComponent a (op x)).f n (generator x n) := by
  unfold readAt moduleCycle
  rw [DGFunctor.dgApp_homEquivDGCycles_apply, ← DGNatTrans.dgApp_eq_dgClosedHom]
  rfl

/-- The closed sphere map with the given cycle as value of its free generator. -/
def sphereMap (x : C) (n : ℤ) (A : RightModule k C) (v : (A.toEnrichedFunctor.obj (op x)).X n)
    (hv : (A.toEnrichedFunctor.obj (op x)).d n (n + 1) v = 0) : sphere x n ⟶ A := by
  let a := sphereFrom x n 0 n (add_zero n) A v
  refine (DGFunctor.homEquivDGCycles k (sphere x n) A).symm ?_
  refine ⟨a, (mem_dgCycles k).2 ?_⟩
  apply readAt_injective x n (0 + 1) (n + 1) (by omega) A
  exact (readAt_d a n (n + 1) (add_zero n) (by omega)).trans
    (((congrArg ((A.toEnrichedFunctor.obj (op x)).d n (n + 1)) (readAt_from x n 0 n _ v)).trans
      hv).trans (readAt_zero x n _ _ _ A).symm)

/-- The sphere map sends the identity generator to the input cycle. -/
theorem sphereMap_generator (x : C) (n : ℤ) (A : RightModule k C)
    (v : (A.toEnrichedFunctor.obj (op x)).X n) (hv) :
    (moduleComponent (sphereMap x n A v hv) (op x)).f n (generator x n) = v := by
  rw [← readAt_cycle, sphereMap, moduleCycle, Equiv.apply_symm_apply]
  exact readAt_from x n 0 n (add_zero n) v

/-- Two sphere maps agreeing on the generator agree on all homogeneous inputs. -/
theorem sphereMap_ext {a b : sphere x n ⟶ A} (h : (moduleComponent a (op x)).f n (generator x n) =
    (moduleComponent b (op x)).f n (generator x n)) : a = b := by
  apply (DGFunctor.homEquivDGCycles k _ _).injective
  apply Subtype.ext
  apply readAt_injective x n 0 n (add_zero n) A
  exact (readAt_cycle a).trans (h.trans (readAt_cycle b).symm)

end MathlibExt.CategoryTheory.DGModuleCells
