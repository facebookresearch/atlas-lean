/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGPerfectExtension.PathObject

/-!
# The maps of the mapping path factorization

The inclusion of the second summand splits its projection. For a map `p`, the other
projection sends `(v, w, h)` to `v + p w` and restricts to `p` along the inclusion.
-/

public noncomputable section

open MathlibExt.CategoryTheory
open CategoryTheory Opposite HomologicalComplex
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.PerfectDGModuleModels
open CochainComplex.HomComplex

namespace MathlibExt.DGPerfectExtension.Path
universe u
variable {k : Type u} [CommRing k] {C : DGCat k} (M N : RightModule k C)

variable {x y z : Cᵒᵖ} {p q n i j l : ℤ}
private def mkMap {A B : RightModule k C} (g : ∀ x, V A x ⟶ V B x)
    (hg : ∀ {x y : Cᵒᵖ} {p i j : ℤ} (a : DGHom k p x y) (h : i + p = j) (v : Fiber A x i),
      (g y).f j (act A a h v) = act B a h ((g x).f i v)) : A ⟶ B := by
  refine DGNatTrans.ofDGApp (fun x => Cochain.ofHom (g x)) ?_ ?_
  · intro x
    exact (mem_dgCycles k).mpr ((dgDifferential_linearHomComplex k 0 _).trans (δ_ofHom _))
  · intro x y p a
    refine Cochain.ext _ _ fun i j h => ?_
    rw [dgComp_v k _ _ _ i j j h (add_zero j), dgComp_v k _ _ _ i i j (add_zero i) h]
    simp only [mul_zero, zero_mul, Int.negOnePow_zero, one_smul]
    exact ModuleCat.hom_ext (LinearMap.ext (hg a h))

private theorem component_mkMap {A B : RightModule k C} (g : ∀ x, V A x ⟶ V B x)
    (hg) (x : Cᵒᵖ) : moduleComponent (mkMap g hg) x = g x := by
  ext1 i
  change (((mkMap g hg).dgApp x : Cochain _ _ 0).v i i _) = _
  unfold mkMap
  generalize_proofs
  rw [DGNatTrans.dgApp_ofDGApp] <;> first | assumption | rfl

/-- The projection onto the unshifted contractible coordinate at one object. -/
@[expose] def fstAt (x : Cᵒᵖ) : pathComplex M N x ⟶ V M x :=
  CochainComplex.ofHom (fun _ => ModuleCat.ofHom (LinearMap.fst k _ _)) (by
    intro i
    rw [path_d]
    rfl)

/-- The second projection at one object of the DG category. -/
@[expose] def sndAt (x : Cᵒᵖ) : pathComplex M N x ⟶ V N x :=
  CochainComplex.ofHom (fun _ => ModuleCat.ofHom ((LinearMap.fst k _ _).comp (LinearMap.snd k _ _)))
    (by intro i; rw [path_d]; rfl)

/-- The natural projection from the path module to its second summand. -/
def snd : pathModule M N ⟶ N :=
  mkMap (sndAt M N) (fun a h v => congrArg (fun t => t.2.1) (path_act M N a h v))

/-- The inclusion of the second summand at one object. -/
@[expose] def sectionAt (x : Cᵒᵖ) : V N x ⟶ pathComplex M N x :=
  CochainComplex.ofHom (fun _ => ModuleCat.ofHom (LinearMap.prod 0 (LinearMap.prod LinearMap.id 0)))
    (by
      intro i
      rw [path_d]
      refine ModuleCat.hom_ext (LinearMap.ext fun v => term_ext M N (l := i) rfl ?_ rfl ?_)
      · exact map_zero ((V M x).d i (i + 1)).hom
      · change 0 - (V M x).d (i - 1) i 0 = 0
        rw [map_zero, sub_zero])

/-- Add the contractible coordinate to the composite with the given module map. -/
def projTo (p : N ⟶ M) : pathModule M N ⟶ M :=
  mkMap (fun x => fstAt M N x + sndAt M N x ≫ moduleComponent p x) (by
    intro x y n i j a h t
    change (act (pathModule M N) a h t : T M N y j).1 + (moduleComponent p y).f j
      (act (pathModule M N) a h t : T M N y j).2.1 =
        act M a h (t.1 + (moduleComponent p x).f i t.2.1)
    rw [map_add]
    refine (congrArg (fun v : T M N y j => v.1 + (moduleComponent p y).f j v.2.1)
      (path_act M N a h t)).trans ?_
    exact congrArg (fun v => act M a h t.1 + v) <| congrArg
      (fun g : Fiber N x i ⟶ Fiber M y j => g t.2.1)
      (DGModuleConeShiftModels.moduleComponent_dgMap p a i j h))

/-- At each object the path projection adds the first coordinate to the image of the second. -/
theorem proj_component (p : N ⟶ M) (x : Cᵒᵖ) : moduleComponent (projTo M N p) x =
    fstAt M N x + sndAt M N x ≫ moduleComponent p x := component_mkMap _ _ _

/-- The module map including the second summand in the path object. -/
def sectionMap : N ⟶ pathModule M N := mkMap (sectionAt M N) (by
  intro x y p i j a h v
  symm
  refine (path_act M N a h _).trans (term_ext M N (l := j - 1) (by omega) ?_ rfl ?_)
  · exact map_zero (act M a h)
  · change p.negOnePow • act M a (show i - 1 + p = j - 1 by omega) 0 = 0
    rw [map_zero, smul_zero])

/-- The component of the section is the inclusion into the second coordinate. -/
theorem eval_section (x : Cᵒᵖ) : moduleComponent (sectionMap M N) x = sectionAt M N x :=
  component_mkMap _ _ _

/-- The component of the second projection is the second coordinate map. -/
theorem eval_snd (x : Cᵒᵖ) : moduleComponent (snd M N) x = sndAt M N x :=
  component_mkMap _ _ _

private theorem ext_components {A B : RightModule k C} {a b : A ⟶ B}
    (e : ∀ x, moduleComponent a x = moduleComponent b x) : a = b := by
  refine DGNatTrans.ext_dgApp fun x => Cochain.ext₀ _ _ fun i => ?_
  exact congrArg (fun g => HomologicalComplex.Hom.f g i) (e x)

/-- The second projection retracts the section strictly. -/
theorem section_snd : sectionMap M N ≫ snd M N = 𝟙 N := by
  apply ext_components
  intro x
  rw [moduleComponent_comp, eval_section M N x, eval_snd M N x, show moduleComponent
      (𝟙 N) x = 𝟙 _ from
    (moduleEvaluationFunctor x).map_id N]
  ext1 i
  rfl

/-- Restriction of the path projection to the section recovers the factored map. -/
theorem section_proj (p : N ⟶ M) : sectionMap M N ≫ projTo M N p = p := by
  apply ext_components
  intro x
  rw [moduleComponent_comp, proj_component, eval_section M N x]
  ext1 i
  exact ModuleCat.hom_ext (LinearMap.ext fun _ => zero_add _)

end MathlibExt.DGPerfectExtension.Path
