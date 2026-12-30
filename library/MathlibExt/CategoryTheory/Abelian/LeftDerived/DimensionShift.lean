/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.CategoryTheory.Abelian.DeltaFunctor.DimensionShift
public import MathlibExt.CategoryTheory.Abelian.LeftDerived.LongExact

/-!
# First left derivation as the kernel of a mapped monomorphism

Let `C,D` be abelian, with projective resolutions in `C`, and
`F : C → D` additive and preserving finite colimits. For short exact
`X₁ → X₂ → X₃` with `L₁F(X₂)=0`, the boundary identifies
`L₁F(X₃)` with `ker(F(X₁) → F(X₂))`. Its inclusion is the boundary
followed by the degree-zero comparison `L₀F(X₁) ≅ F(X₁)`.
-/

@[expose] public section

open CategoryTheory.Limits

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasProjectiveResolutions C]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D]

/-- Let `C,D` be abelian, with projective resolutions in `C`,
and `F : C → D` additive. Suppose `F` preserves finite colimits. For short exact `S : X₁ → X₂ → X₃`
with `L₁F(X₂)=0`,
the degree-one boundary gives an isomorphism
`L₁F(X₃) ≅ ker(F(S.f))`. -/
noncomputable def leftDerivedOneIsoKernel (F : C ⥤ D) [F.Additive]
    [PreservesFiniteColimits F] (S : ShortComplex.ShortExactSequences C)
    (h : IsZero ((F.leftDerived 1).obj S.obj.X₂)) :
    (F.leftDerived 1).obj S.obj.X₃ ≅ Limits.kernel (F.map S.obj.f) := by
  let f₀ := (F.leftDerived 0).map S.obj.f
  let δ := LeftDerivedDelta.LDdelta F 0 S.obj S.property
  let w : δ ≫ f₀ = 0 := (LeftDerivedDelta.LDexact_A F 0 S.obj S.property).elim (fun w _ => w)
  have hExact : (ShortComplex.mk δ f₀ w).Exact := by
    obtain ⟨_, hExact⟩ := LeftDerivedDelta.LDexact_A F 0 S.obj S.property
    exact hExact
  letI : Mono δ := by
    obtain ⟨_, hExact⟩ := LeftDerivedDelta.LDexact_C F 0 S.obj S.property
    exact hExact.mono_g (h.eq_zero_of_src _)
  let c : KernelFork f₀ := KernelFork.ofι δ w
  let k : KernelFork f₀ := KernelFork.ofι (kernel.ι f₀) (kernel.condition f₀)
  let hKernel : IsLimit c := hExact.fIsKernel
  let hChosen : IsLimit k := kernelIsKernel f₀
  let g : (F.leftDerived 1).obj S.obj.X₃ ≅ Limits.kernel f₀ :=
    KernelFork.mapIsoOfIsLimit (kf := c) (kf' := k) hKernel hChosen (Iso.refl (Arrow.mk f₀))
  let e : F.leftDerived 0 ≅ F := F.leftDerivedZeroIsoSelf
  exact g ≪≫ kernel.mapIso f₀ (F.map S.obj.f)
    (e.app S.obj.X₁) (e.app S.obj.X₂) (e.hom.naturality S.obj.f)

/-- Let `C,D` be abelian, with projective resolutions in `C`,
and `F : C → D` additive. Suppose `F` preserves finite colimits. For short exact `S : X₁ → X₂ → X₃`
with `L₁F(X₂)=0`,
the kernel isomorphism followed by `ker(F(S.f)) → F(X₁)` equals
`δ₀ : L₁F(X₃) → L₀F(X₁)` followed by `L₀F(X₁) ≅ F(X₁)`. -/
@[reassoc]
lemma leftDerivedOneIsoKernel_hom_ι (F : C ⥤ D) [F.Additive]
    [PreservesFiniteColimits F] (S : ShortComplex.ShortExactSequences C)
    (h : IsZero ((F.leftDerived 1).obj S.obj.X₂)) :
    (F.leftDerivedOneIsoKernel S h).hom ≫ kernel.ι (F.map S.obj.f) =
      LeftDerivedDelta.LDdelta F 0 S.obj S.property ≫
        F.leftDerivedZeroIsoSelf.hom.app S.obj.X₁ := by
  let f₀ := (F.leftDerived 0).map S.obj.f
  let δ := LeftDerivedDelta.LDdelta F 0 S.obj S.property
  let c : KernelFork f₀ := KernelFork.ofι δ
    ((LeftDerivedDelta.LDexact_A F 0 S.obj S.property).elim (fun w _ => w))
  let k : KernelFork f₀ := KernelFork.ofι (kernel.ι f₀) (kernel.condition f₀)
  let g : (F.leftDerived 1).obj S.obj.X₃ ⟶ Limits.kernel f₀ :=
    c.mapOfIsLimit (kf' := k) (kernelIsKernel f₀) (𝟙 (Arrow.mk f₀))
  let e : F.leftDerived 0 ≅ F := F.leftDerivedZeroIsoSelf
  let j := e.hom.app S.obj.X₁
  let v := kernel.mapIso f₀ (F.map S.obj.f)
    (e.app S.obj.X₁) (e.app S.obj.X₂) (e.hom.naturality S.obj.f)
  have hg : g ≫ kernel.ι f₀ = δ := by
    have H := KernelFork.mapOfIsLimit_ι c (kf' := k)
      (kernelIsKernel f₀) (𝟙 (Arrow.mk f₀))
    rw [Arrow.id_left] at H
    exact H.trans (Category.comp_id c.ι)
  have hv : v.hom ≫ kernel.ι (F.map S.obj.f) = kernel.ι f₀ ≫ j := by
    change kernel.map f₀ (F.map S.obj.f) (e.app S.obj.X₁).hom
      (e.app S.obj.X₂).hom (e.hom.naturality S.obj.f) ≫
        kernel.ι (F.map S.obj.f) = kernel.ι f₀ ≫ j
    exact kernel.lift_ι _ _ _
  have hHom : (F.leftDerivedOneIsoKernel S h).hom = g ≫ v.hom := rfl
  have h₀ : (F.leftDerivedOneIsoKernel S h).hom ≫ kernel.ι (F.map S.obj.f) =
      (g ≫ v.hom) ≫ kernel.ι (F.map S.obj.f) :=
    congrArg (fun u : (F.leftDerived 1).obj S.obj.X₃ ⟶ Limits.kernel (F.map S.obj.f) =>
      u ≫ kernel.ι (F.map S.obj.f)) hHom
  have h₁ : g ≫ (v.hom ≫ kernel.ι (F.map S.obj.f)) = g ≫ (kernel.ι f₀ ≫ j) :=
    congrArg (fun w : Limits.kernel f₀ ⟶ F.obj S.obj.X₁ => g ≫ w) hv
  have h₂ : (g ≫ kernel.ι f₀) ≫ j = δ ≫ j :=
    congrArg (fun w : (F.leftDerived 1).obj S.obj.X₃ ⟶ (F.leftDerived 0).obj S.obj.X₁ => w ≫ j) hg
  exact h₀.trans ((Category.assoc g v.hom (kernel.ι (F.map S.obj.f))).trans
    (h₁.trans ((Category.assoc g (kernel.ι f₀) j).symm.trans h₂)))

end CategoryTheory.Functor
