/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
The construction from `resolutionComplex` through `resolve` adapts
`Mathlib/CategoryTheory/Abelian/Injective/Resolution.lean` (Mathlib).
Copyright (c) 2022 Jujian Zhang. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Jujian Zhang, Kim Morrison
-/
module

public import MathlibExt.AlgebraicGeometry.CurvePrincipalParts.PrincipalPartQuotient
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Low-degree cohomology by principal parts

Start an injective resolution of a module sheaf at a given embedding into
an injective. The cokernel is the kernel of the second differential, which
left exactness preserves. For an embedding into rational functions we can
therefore compute both right-derived functors in degrees zero and one using
the diagonal map to the principal parts.
-/

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open MathlibExt.AlgebraicGeometry.RationalFunctionModules
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

noncomputable section

namespace MathlibExt.AlgebraicGeometry.CurvePrincipalParts

universe u

section Resolution

variable {X : Scheme.{u}} {M I : X.Modules} [Injective I] (j : M ⟶ I) [Mono j]
open Injective

private def resolutionComplex : CochainComplex X.Modules ℕ :=
  CochainComplex.mk' I (Injective.syzygies j) (Injective.d j)
    fun f => ⟨_, Injective.d f, by simp⟩

omit [Injective I] [Mono j] in
private theorem res_exact (n : ℕ) : (resolutionComplex j).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 1 + 1) (by simp) (by simp)]
  simp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor', resolutionComplex,
    CochainComplex.mk', CochainComplex.mk, CochainComplex.of_d]
  match n with
  | 0 => apply exact_f_d ((CochainComplex.mkAux _ _ _ (d j) (d (d j)) _ _ 0).f)
  | n + 1 => apply exact_f_d ((CochainComplex.mkAux _ _ _ (d j) (d (d j)) _ _ (n + 1)).f)

local instance injective_term (n : ℕ) : Injective ((resolutionComplex j).X n) := by
  obtain (_ | _ | _ | n) := n
  · exact ‹Injective I›
  all_goals apply Injective.injective_under

private def resolve : InjectiveResolution M where
  cocomplex := resolutionComplex j
  ι := (CochainComplex.fromSingle₀Equiv _ _).symm ⟨j, by
    change j ≫ Injective.d j = 0
    simpa only [zero_comp] using (cokernel.condition_assoc j (Injective.ι (cokernel j)))⟩
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
      · refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).2
          ⟨exact_f_d j, by dsimp; infer_instance⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp)
          (by simp [resolutionComplex])
      all_goals rfl
    | succ n =>
      rw [quasiIsoAt_iff_exactAt]
      · exact res_exact j n
      · apply CochainComplex.exactAt_succ_single_obj
  ⟩

omit [Injective I] [Mono j] in
private theorem cycle_zero : Injective.ι (cokernel j) ≫ d (d j) = 0 := by
  rw [← cancel_epi (cokernel.π j), ← Category.assoc, comp_zero]
  change d j ≫ d (d j) = 0
  simp

omit [Injective I] [Mono j] in
private theorem cycle_exact :
    (ShortComplex.mk (Injective.ι (cokernel j)) (d (d j))
      (cycle_zero j)).Exact := by
  let S := ShortComplex.mk (d j) (d (d j)) (by simp)
  let T := ShortComplex.mk (Injective.ι (cokernel j)) (d (d j))
    (cycle_zero j)
  let φ : S ⟶ T := { τ₁ := cokernel.π j, τ₂ := 𝟙 _, τ₃ := 𝟙 _,
                     comm₁₂ := by dsimp [S, T]; rw [Category.comp_id] }
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mp (exact_f_d (d j))

variable {k : Type u} [Field k] (F : X.Modules ⥤ ModuleCat.{u} k) [F.Additive]
  [PreservesFiniteLimits F]

private def homologyData (S : ShortComplex (ModuleCat.{u} k)) {K : ModuleCat.{u} k}
    (f : S.X₁ ⟶ K) (a : K ⟶ S.X₂) [Mono a] (hf : f ≫ a = S.f)
    (ha : a ≫ S.g = 0) (h : IsLimit (KernelFork.ofι a ha)) :
    S.LeftHomologyData := by
  have he : h.lift (KernelFork.ofι S.f S.zero) = f := by
    rw [← cancel_mono a, hf]
    exact h.fac _ WalkingParallelPair.zero
  refine ⟨K, ModuleCat.of k (K ⧸ LinearMap.range f.hom), a,
    ModuleCat.ofHom (LinearMap.range f.hom).mkQ, ha, h, ?_, ?_⟩
  · rw [he]
    exact (ModuleCat.cokernelCocone f).condition
  · have aux (g : S.X₁ ⟶ K) (eg : g = f)
        (ew : g ≫ ModuleCat.ofHom (LinearMap.range f.hom).mkQ = 0) :
        IsColimit (CokernelCofork.ofπ (ModuleCat.ofHom (LinearMap.range f.hom).mkQ) ew) := by
      subst g
      exact ModuleCat.cokernelIsColimit f
    apply aux _ he

private def firstDerivedIso : (F.rightDerived 1).obj M ≅
    ModuleCat.of k (F.obj (cokernel j) ⧸ LinearMap.range (F.map (cokernel.π j)).hom) := by
  let K := (F.mapHomologicalComplex _).obj (resolve j).cocomplex
  let S := K.sc' 0 1 2
  let a := F.map (Injective.ι (cokernel j))
  have he : a ≫ S.g = 0 := by
    change F.map _ ≫ F.map (d (d j)) = 0
    rw [← F.map_comp, cycle_zero, F.map_zero]
  let H := homologyData S (F.map (cokernel.π j)) a (by unfold a; rw [← F.map_comp]; rfl)
    he (KernelFork.mapIsLimit _ (cycle_exact j).fIsKernel F)
  exact (resolve j).isoRightDerivedObj F 1 ≪≫
    K.homologyIsoSc' 0 1 2 (by simp) (by simp) ≪≫ H.homologyIso

end Resolution

variable {k : Type u} [Field k] {C : Over (Spec (.of k))} [IsProper C.hom]
  [SmoothOfRelativeDimension 1 C.hom] [IsIntegral C.left]

/-- On a smooth proper integral curve this subspace consists of zero and the
nonzero rational functions satisfying all the order bounds imposed by the divisor. -/
@[expose] public def bounded (d : Point C →₀ ℤ) : Submodule k C.left.functionField :=
  (box d).comap (diagonal C)

/-- A rational function on a smooth proper integral curve is bounded by a divisor
if and only if it is zero or its order at every nongeneric point is at least
the negative of the corresponding coefficient. -/
public theorem mem_bounded {d : Point C →₀ ℤ} {z : C.left.functionField} :
    z ∈ bounded d ↔ ∀ x : Point C, z ∈ lattice x (-d x) :=
  mem_box

/-- Restricted families on a smooth proper integral curve whose principal parts
for the given divisor come from a single rational function. -/
@[expose] public def principal (d : Point C →₀ ℤ) : Submodule k (restricted C) :=
  box d ⊔ LinearMap.range (diagonal C)

variable (C) in
/-- The function field of a smooth proper integral curve as global sections of
the rational sheaf over the base field, via `rationalSection`. -/
@[expose] public def rationalEquiv :
    C.left.functionField ≃ₗ[k] (sectionsFunctor C.hom).obj (rationalFunctions C.left) :=
  { (rationalSection C.left).toAddEquiv with
    map_smul' := fun c z => (rationalSection C.left).map_smul (globalScalarMap C.hom c) z }

namespace Presents

variable {M : C.left.Modules} {i : M ⟶ rationalFunctions C.left} [Mono i]
  {d : Point C →₀ ℤ} (h : Presents i d)

include h in
private theorem bounded_iff (z : C.left.functionField) :
    z ∈ bounded d ↔ (sectionsFunctor C.hom).map (cokernel.π i) (rationalEquiv C z) = 0 := by
  have he : (sectionsFunctor C.hom).map (cokernel.π i) (rationalEquiv C z) =
      h.quotientEquiv (Submodule.Quotient.mk (diagonal C z)) :=
    (h.quotientEquiv_diagonal z).symm
  rw [he, map_eq_zero_iff _ h.quotientEquiv.injective, Submodule.Quotient.mk_eq_zero]
  rfl

/-- For a monomorphism into rational functions presenting a divisor on a smooth
proper integral curve, global sections identify with the bounded functions
by left exactness of `sectionsFunctor`. -/
public def sectionsEquiv (h : Presents i d) :
    (sectionsFunctor C.hom).obj M ≃ₗ[k] bounded d := by
  let F := sectionsFunctor C.hom
  let f := (rationalEquiv C).symm.toLinearMap.comp (F.map i).hom
  have hf : Function.Injective f :=
    (rationalEquiv C).symm.injective.comp (app_injective i ⊤)
  have he : LinearMap.range f = bounded d := by
    let S := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
    have hs : S.ShortExact := { exact := ShortComplex.exact_cokernel i }
    have hr : LinearMap.range (F.map i).hom = LinearMap.ker (F.map (cokernel.π i)).hom :=
      ((Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono F).mp
        inferInstance S hs).1.moduleCat_range_eq_ker
    ext z
    rw [h.bounded_iff]
    change (∃ v, (rationalEquiv C).symm ((F.map i).hom v) = z) ↔
      rationalEquiv C z ∈ LinearMap.ker (F.map (cokernel.π i)).hom
    rw [← hr]
    simp only [LinearEquiv.symm_apply_eq, LinearMap.mem_range]
    rfl
  exact (LinearEquiv.ofInjective f hf).trans (LinearEquiv.ofEq _ _ he)

/-- Degree-zero cohomology of a module embedded in rational functions on a smooth
proper integral curve identifies with functions bounded by the presented
divisor by `Functor.rightDerivedZeroIsoSelf`. -/
public def zeroEquiv (h : Presents i d) : cohomology C.hom M 0 ≃ₗ[k] bounded d :=
  ((sectionsFunctor C.hom).rightDerivedZeroIsoSelf.app M).toLinearEquiv.trans h.sectionsEquiv

private theorem map_diagonal :
    ((LinearMap.range (diagonal C)).map (box d).mkQ).map h.quotientEquiv.toLinearMap =
      LinearMap.range ((sectionsFunctor C.hom).map (cokernel.π i)).hom := by
  ext s
  constructor
  · rintro ⟨_, ⟨_, ⟨z, rfl⟩, rfl⟩, rfl⟩
    exact ⟨rationalEquiv C z, (h.quotientEquiv_diagonal z).symm⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨z, rfl⟩ := (rationalEquiv C).surjective t
    exact ⟨_, ⟨_, ⟨z, rfl⟩, rfl⟩, h.quotientEquiv_diagonal z⟩

/-- Degree-one cohomology of a module embedded in rational functions on a smooth
proper integral curve identifies with restricted families modulo those coming
from rational functions for the presented divisor. This uses
`InjectiveResolution.isoRightDerivedObj` and `Submodule.quotientQuotientEquivQuotientSup`. -/
public def oneEquiv (h : Presents i d) :
    cohomology C.hom M 1 ≃ₗ[k] (restricted C ⧸ principal d) := by
  have := rational_injective C.left
  exact (firstDerivedIso i (sectionsFunctor C.hom)).toLinearEquiv.trans
    ((Submodule.Quotient.equiv _ _ _ h.map_diagonal).symm.trans
      (Submodule.quotientQuotientEquivQuotientSup (box d) (LinearMap.range (diagonal C))))

end Presents

end MathlibExt.AlgebraicGeometry.CurvePrincipalParts
