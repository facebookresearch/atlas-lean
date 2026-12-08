/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.FiniteWindowCoefficientComplex
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

/-!
# Noninvertible naturality on a genuinely unbounded torsion complex

The coefficient is ℤ/6 in every integer degree. Actual coefficient maps
and natural scalar transformations of the derived identity functor act
on its native homology and finite-window coordinates. Doubling the
coordinate-one class gives a nonzero coordinate-two class; subsequent
tripling kills it. The doubling transformation is not invertible, since
it kills the nonzero coordinate-three class. These statements retain
the actual maps and the actual finite-window naturality square.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DerivedCategory.FiniteWindow.TorsionNaturality

universe w
variable [HasDerivedCategory.{w} (ModuleCat.{0} ℤ)]
open CoefficientComplex

def residues : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 6)
def scaleMap (k : ℕ) : residues ⟶ residues := k • 𝟙 residues

private theorem nsmul_id_apply (M : ModuleCat.{0} ℤ) (k : ℕ) (x : M) :
    (k • (𝟙 M : M ⟶ M)) x = k • x := by
  change (k • (LinearMap.id : M →ₗ[ℤ] M)) x = k • x
  exact LinearMap.smul_apply k (LinearMap.id : M →ₗ[ℤ] M) x

theorem scaleMap_apply (k : ℕ) (x : ZMod 6) : scaleMap k x = k • x := by
  let y : residues := x
  change (k • (𝟙 residues : residues ⟶ residues)) y = k • y
  exact nsmul_id_apply residues k y

/-- The original coefficient action is the actual cohomology action in every integer degree. -/
theorem scale_degreeClass (k : ℕ) (n : ℤ) (x : ZMod 6) :
    (homologyFunctor (ModuleCat.{0} ℤ) n).map (objectMap (scaleMap k)) (degreeClass residues n x) =
      degreeClass residues n (k • x) := by
  simpa only [scaleMap_apply] using degreeClass_map (scaleMap k) n x

/-- The same coefficient map acts on the actual finite-window class, without changing its value. -/
theorem scale_windowClass (k : ℕ) (n : ℤ) (x : ZMod 6) :
    (homologyFunctor (ModuleCat.{0} ℤ) n).map ((window n n).map (objectMap (scaleMap k)))
        (windowClass residues n x) = windowClass residues n (k • x) := by
  simpa only [scaleMap_apply] using windowClass_map (scaleMap k) n x

theorem window_one_ne_zero (n : ℤ) : windowClass residues n (1 : ZMod 6) ≠ 0 := by
  intro h
  have hv : (1 : ZMod 6) = 0 := (windowClass_eq_zero_iff residues n (1 : ZMod 6)).mp h
  exact (show (1 : ZMod 6) ≠ 0 by decide) hv

theorem window_two_ne_zero (n : ℤ) : windowClass residues n (2 : ZMod 6) ≠ 0 := by
  intro h
  have hv : (2 : ZMod 6) = 0 := (windowClass_eq_zero_iff residues n (2 : ZMod 6)).mp h
  exact (show (2 : ZMod 6) ≠ 0 by decide) hv

theorem degree_three_ne_zero (n : ℤ) : degreeClass residues n (3 : ZMod 6) ≠ 0 := by
  intro h
  have hv : (3 : ZMod 6) = 0 := (degreeClass_eq_zero_iff residues n (3 : ZMod 6)).mp h
  exact (show (3 : ZMod 6) ≠ 0 by decide) hv

/-- Doubling the actual coordinate-one window class produces the nonzero coordinate-two class. -/
theorem double_one (n : ℤ) :
    (homologyFunctor (ModuleCat.{0} ℤ) n).map ((window n n).map (objectMap (scaleMap 2)))
      (windowClass residues n (1 : ZMod 6)) = windowClass residues n (2 : ZMod 6) := by
  rw [scale_windowClass, show (2 : ℕ) • (1 : ZMod 6) = 2 by norm_num]

/-- Tripling the nonzero coordinate-two window class really annihilates it. -/
theorem triple_two (n : ℤ) :
    (homologyFunctor (ModuleCat.{0} ℤ) n).map ((window n n).map (objectMap (scaleMap 3)))
      (windowClass residues n (2 : ZMod 6)) = 0 := by
  have h : (3 : ℕ) • (2 : ZMod 6) = 0 :=
    (nsmul_eq_mul 3 (2 : ZMod 6)).trans (by decide)
  exact (scale_windowClass 3 n (2 : ZMod 6)).trans
    ((congrArg (fun z : ZMod 6 => windowClass residues n z) h).trans
      ((windowClass_eq_zero_iff residues n 0).mpr rfl))

theorem triple_after_double_one (n : ℤ) :
    (homologyFunctor (ModuleCat.{0} ℤ) n).map ((window n n).map (objectMap (scaleMap 3)))
      ((homologyFunctor (ModuleCat.{0} ℤ) n).map ((window n n).map (objectMap (scaleMap 2)))
        (windowClass residues n (1 : ZMod 6))) = 0 := by rw [double_one, triple_two]

/-- Natural scalar transformations of the actual derived identity functor. -/
def scalarTransformation (k : ℕ) :
    𝟭 (DerivedCategory (ModuleCat.{0} ℤ)) ⟶ 𝟭 (DerivedCategory (ModuleCat.{0} ℤ)) :=
  k • 𝟙 (𝟭 (DerivedCategory (ModuleCat.{0} ℤ)))

@[simp]
theorem scalarTransformation_app (k : ℕ) (K : DerivedCategory (ModuleCat.{0} ℤ)) :
    (scalarTransformation k).app K = k • 𝟙 K := by simp [scalarTransformation, NatTrans.app_nsmul]

/-- The native additive homology functor computes the actual transformation on cohomology. -/
theorem homology_scalarTransformation (k : ℕ) (n : ℤ) (K : DerivedCategory (ModuleCat.{0} ℤ)) :
    (homologyFunctor (ModuleCat.{0} ℤ) n).map ((scalarTransformation k).app K) =
      k • 𝟙 ((homologyFunctor (ModuleCat.{0} ℤ) n).obj K) := by
  let H := homologyFunctor (ModuleCat.{0} ℤ) n
  calc
    _ = H.map (k • 𝟙 K) := congrArg H.map (scalarTransformation_app k K)
    _ = k • H.map (𝟙 K) := H.map_nsmul
    _ = _ := congrArg (fun g : H.obj K ⟶ H.obj K => k • g) (H.map_id K)

theorem scalarTransformation_degreeClass (k : ℕ) (n : ℤ) (x : ZMod 6) :
    (homologyFunctor (ModuleCat.{0} ℤ) n).map ((scalarTransformation k).app (object residues))
      (degreeClass residues n x) = degreeClass residues n (k • x) := by
  let y : residues := x
  let K := object residues
  let H := homologyFunctor (ModuleCat.{0} ℤ) n
  let e : H.obj K ≅ residues := cohomologyIso residues n
  change H.map ((scalarTransformation k).app K) (e.inv y) = e.inv (k • y)
  calc
    _ = (k • 𝟙 (H.obj K)) (e.inv y) :=
      congrArg (fun g : H.obj K ⟶ H.obj K => g (e.inv y)) (homology_scalarTransformation k n K)
    _ = k • e.inv y := nsmul_id_apply (H.obj K) k (e.inv y)
    _ = _ := (map_nsmul e.inv.hom k y).symm

theorem scalarTransformation_windowClass (k : ℕ) (n : ℤ) (x : ZMod 6) :
    (homologyFunctor (ModuleCat.{0} ℤ) n).map
      ((scalarTransformation k).app ((window n n).obj (object residues)))
      (windowClass residues n x) = windowClass residues n (k • x) := by
  let y : residues := x
  let K := (window n n).obj (object residues)
  let H := homologyFunctor (ModuleCat.{0} ℤ) n
  let e : H.obj K ≅ residues := windowCohomologyIso residues n
  change H.map ((scalarTransformation k).app K) (e.inv y) = e.inv (k • y)
  calc
    _ = (k • 𝟙 (H.obj K)) (e.inv y) :=
      congrArg (fun g : H.obj K ⟶ H.obj K => g (e.inv y)) (homology_scalarTransformation k n K)
    _ = k • e.inv y := nsmul_id_apply (H.obj K) k (e.inv y)
    _ = _ := (map_nsmul e.inv.hom k y).symm

/-- The doubling transformation is genuinely noninvertible on this unbounded object. -/
theorem scalarTransformation_two_not_isIso (n : ℤ) :
    ¬ IsIso ((scalarTransformation 2).app (object residues)) := by
  intro h
  letI := h
  apply degree_three_ne_zero n
  apply (ModuleCat.mono_iff_injective _).mp
    (inferInstance : Mono ((homologyFunctor (ModuleCat.{0} ℤ) n).map
      ((scalarTransformation 2).app (object residues))))
  let g := (homologyFunctor (ModuleCat.{0} ℤ) n).map
    ((scalarTransformation 2).app (object residues))
  have hzero : (2 : ℕ) • (3 : ZMod 6) = 0 :=
    (nsmul_eq_mul 2 (3 : ZMod 6)).trans (by decide)
  change g (degreeClass residues n (3 : ZMod 6)) = g 0
  calc
    _ = degreeClass residues n ((2 : ℕ) • (3 : ZMod 6)) :=
      scalarTransformation_degreeClass 2 n (3 : ZMod 6)
    _ = degreeClass residues n 0 :=
      congrArg (fun z : ZMod 6 => degreeClass residues n z) hzero
    _ = 0 := (degreeClass_eq_zero_iff residues n 0).mpr rfl
    _ = _ := (map_zero g.hom).symm

/-- The actual noninvertible transformation satisfies the finite-window comparison square. -/
theorem scalarTransformation_window_square (k : ℕ) (n : ℤ) :
    (homologyFunctor (ModuleCat.{0} ℤ) n).map ((scalarTransformation k).app (object residues)) ≫
      (comparisonIso (𝟭 (DerivedCategory (ModuleCat.{0} ℤ))) 0 0 n n n (by omega) (by omega)
        (object residues)).hom =
    (comparisonIso (𝟭 (DerivedCategory (ModuleCat.{0} ℤ))) 0 0 n n n
      (by omega) (by omega) (object residues)).hom ≫
      (homologyFunctor (ModuleCat.{0} ℤ) n).map
        ((scalarTransformation k).app ((window n n).obj (object residues))) :=
  comparisonIso_transformation (𝟭 (DerivedCategory (ModuleCat.{0} ℤ)))
    (𝟭 (DerivedCategory (ModuleCat.{0} ℤ))) 0 0 0 0 n n n
    (by omega) (by omega) (by omega) (by omega) (scalarTransformation k) (object residues)

/-- All three coefficient classes are retained on an object unbounded in both directions. -/
theorem residues_object_unbounded (a b : ℤ) :
    ¬ (object residues).IsGE a ∧ ¬ (object residues).IsLE b := by
  have h : (1 : ZMod 6) ≠ 0 := by decide
  exact ⟨object_not_isGE residues (1 : ZMod 6) h a,
    object_not_isLE residues (1 : ZMod 6) h b⟩

end DerivedCategory.FiniteWindow.TorsionNaturality
