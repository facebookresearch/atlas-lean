/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredQuotientKernelChart
public import MathlibExt.Algebra.Homology.ShortComplex.RelativeSubmoduleQuotientSequence
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# The exact strictness-obstruction row

The kernel of a compatible quotient map has a canonical surjection onto
its strictness obstruction. The kernel of this surjection is the image
of the original kernel contribution `(F + ker f)/F`. The row is obtained
from the general nested-submodule sequence and the proved quotient-kernel
chart. Its final object is not assumed to vanish.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uN uT

open CategoryTheory CategoryTheory.Limits

namespace LinearMap

variable {R : Type uR} [Ring R]
  {M : Type uM} [AddCommGroup M] [Module R M]
  {N : Type uN} [AddCommGroup N] [Module R N]
  (f : M →ₗ[R] N) (F : Submodule R M) (G : Submodule R N)
  (h : F ≤ G.comap f)

private def relativeKernelRow : ShortComplex (ModuleCat.{uM} R) :=
  Submodule.relativeSubmoduleRow
    (Submodule.comap_mono (le_sup_left : F ≤ F ⊔ f.ker) :
      F.comap (G.comap f).subtype ≤
        (F ⊔ f.ker).comap (G.comap f).subtype)

/-- The original kernel contributes through `(F + ker f)/F`, taken
inside the preimage of `G`. This object is defined without assuming
that it exhausts the quotient-map kernel. -/
abbrev KernelFiltrationContribution :=
  ((F ⊔ f.ker).comap (G.comap f).subtype) ⧸
    (F.comap (G.comap f).subtype).comap
      ((F ⊔ f.ker).comap (G.comap f).subtype).subtype

/-- The quotient-map kernel projects to `f⁻¹(G)/(F + ker f)` through
its constructed preimage chart and the submodule quotient projection. -/
def quotientKernelToObstruction :
    (F.mapQ G f h).ker →ₗ[R] f.StrictnessObstruction F G :=
  (Submodule.factor
      (Submodule.comap_mono (le_sup_left : F ≤ F ⊔ f.ker) :
        F.comap (G.comap f).subtype ≤
          (F ⊔ f.ker).comap (G.comap f).subtype)).comp
    (f.quotientKernelChart F G h).symm.toLinearMap

/-- A kernel class represented by `x ∈ f⁻¹(G)` projects to the class
of that same representative in the obstruction quotient. -/
theorem quotientKernelToObstruction_preimage (x : G.comap f) :
    f.quotientKernelToObstruction F G h
        (f.preimageToQuotientKernel F G h x) =
      (Submodule.Quotient.mk x : f.StrictnessObstruction F G) := by
  rw [quotientKernelToObstruction, LinearMap.comp_apply,
    f.quotientKernelChart_symm_preimage F G h x]
  rfl

/-- The obstruction projection is surjective: both the kernel chart
and the nested-submodule quotient projection are surjective. -/
theorem quotientKernelToObstruction_surjective :
    Function.Surjective (f.quotientKernelToObstruction F G h) := by
  apply Function.Surjective.comp
  · exact Submodule.factor_surjective _
  · exact (f.quotientKernelChart F G h).symm.surjective

/-- The obstruction row has the kernel contribution at the left,
the kernel of `M/F → N/G` in the middle, and the strictness obstruction
at the right. The middle object is changed using the proved chart. -/
def quotientKernelObstructionRow : ShortComplex (ModuleCat.{uM} R) :=
  let S := Submodule.relativeSubmoduleRow
    (Submodule.comap_mono (le_sup_left : F ≤ F ⊔ f.ker) :
      F.comap (G.comap f).subtype ≤
        (F ⊔ f.ker).comap (G.comap f).subtype)
  let e := (f.quotientKernelChart F G h).toModuleIso
  ShortComplex.mk (S.f ≫ e.hom) (e.inv ≫ S.g) (by
    rw [Category.assoc, ← Category.assoc e.hom e.inv S.g,
      e.hom_inv_id, Category.id_comp, S.zero])

private def relativeKernelRowIso :
    f.relativeKernelRow F G ≅ f.quotientKernelObstructionRow F G h := by
  let S := f.relativeKernelRow F G
  let e := (f.quotientKernelChart F G h).toModuleIso
  refine ShortComplex.isoMk (Iso.refl _) e (Iso.refl _) ?_ ?_
  · change 𝟙 _ ≫ (S.f ≫ e.hom) = S.f ≫ e.hom
    exact Category.id_comp _
  · change e.hom ≫ (e.inv ≫ S.g) = S.g ≫ 𝟙 _
    rw [← Category.assoc, e.hom_inv_id, Category.id_comp, Category.comp_id]

/-- The obstruction row is short exact by transport of the general
nested-submodule row. Its exactness does not require strictness. -/
theorem quotientKernelObstructionRow_shortExact :
    (f.quotientKernelObstructionRow F G h).ShortExact := by
  apply ShortComplex.shortExact_of_iso (f.relativeKernelRowIso F G h)
  exact Submodule.relativeSubmoduleRow_shortExact _

/-- The final morphism of the short-exact row is the previously defined
obstruction projection, with the same source kernel and quotient target. -/
theorem quotientKernelObstructionRow_g :
    (f.quotientKernelObstructionRow F G h).g =
      ModuleCat.ofHom (f.quotientKernelToObstruction F G h) := rfl

/-- The first morphism of the row reads a represented element of
`F + ker f` as its represented class in the quotient-map kernel. -/
theorem quotientKernelObstructionRow_f_mk
    (x : (F ⊔ f.ker).comap (G.comap f).subtype) :
    (f.quotientKernelObstructionRow F G h).f
        (((F.comap (G.comap f).subtype).comap
          ((F ⊔ f.ker).comap (G.comap f).subtype).subtype).mkQ x) =
      f.preimageToQuotientKernel F G h (x : G.comap f) := by
  change f.quotientKernelChart F G h
      (Submodule.relativeQuotientInclusion _
        (((F.comap (G.comap f).subtype).comap
          ((F ⊔ f.ker).comap (G.comap f).subtype).subtype).mkQ x)) = _
  rw [Submodule.relativeQuotientInclusion_mk,
    f.quotientKernelChart_mk F G h (x : G.comap f)]

variable {T : Type uT} [AddCommGroup T] [Module R T]

/-- A linear map from the quotient-map kernel which kills the kernel
contribution descends to the strictness obstruction. The descent uses
the quotient universal property, not a chosen section. -/
def obstructionDesc (t : (F.mapQ G f h).ker →ₗ[R] T)
    (ht : t.comp (f.quotientKernelObstructionRow F G h).f.hom = 0) :
    f.StrictnessObstruction F G →ₗ[R] T :=
  ((F ⊔ f.ker).comap (G.comap f).subtype).liftQ
    (t.comp (f.preimageToQuotientKernel F G h)) (by
      intro x hx
      change t (f.preimageToQuotientKernel F G h x) = 0
      let y : (F ⊔ f.ker).comap (G.comap f).subtype := ⟨x, hx⟩
      have hy := congrArg (fun a : f.KernelFiltrationContribution F G →ₗ[R] T =>
        a (((F.comap (G.comap f).subtype).comap
          ((F ⊔ f.ker).comap (G.comap f).subtype).subtype).mkQ y)) ht
      simpa only [LinearMap.comp_apply, LinearMap.zero_apply,
        f.quotientKernelObstructionRow_f_mk F G h y] using hy)

/-- The descended map evaluates a represented obstruction class using
the preimage-to-kernel map followed by the given linear map. -/
theorem obstructionDesc_mk (t : (F.mapQ G f h).ker →ₗ[R] T)
    (ht : t.comp (f.quotientKernelObstructionRow F G h).f.hom = 0)
    (x : G.comap f) :
    f.obstructionDesc F G h t ht
        (Submodule.Quotient.mk x : f.StrictnessObstruction F G) =
      t (f.preimageToQuotientKernel F G h x) := rfl

/-- The descent factors the given kernel map through the obstruction
projection. -/
theorem obstructionDesc_fac (t : (F.mapQ G f h).ker →ₗ[R] T)
    (ht : t.comp (f.quotientKernelObstructionRow F G h).f.hom = 0) :
    (f.obstructionDesc F G h t ht).comp
      (f.quotientKernelToObstruction F G h) = t := by
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := f.preimageToQuotientKernel_surjective F G h y
  rw [LinearMap.comp_apply, f.quotientKernelToObstruction_preimage F G h x]
  exact f.obstructionDesc_mk F G h t ht x

/-- Factorization through the obstruction is unique because the
obstruction projection is surjective. -/
theorem obstructionDesc_unique (t : (F.mapQ G f h).ker →ₗ[R] T)
    (ht : t.comp (f.quotientKernelObstructionRow F G h).f.hom = 0)
    (d : f.StrictnessObstruction F G →ₗ[R] T)
    (hd : d.comp (f.quotientKernelToObstruction F G h) = t) :
    d = f.obstructionDesc F G h t ht := by
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := f.quotientKernelToObstruction_surjective F G h y
  have hd' := congrArg (fun a => a x) hd
  have hf' := congrArg (fun a => a x) (f.obstructionDesc_fac F G h t ht)
  exact hd'.trans hf'.symm

end LinearMap
