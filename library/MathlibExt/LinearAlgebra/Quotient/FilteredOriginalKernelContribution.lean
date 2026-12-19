/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredStrictnessNaturality

/-!
# The original-kernel contribution to filtered quotient kernels

The module `(F + ker f)/F` inside `f⁻¹(G)` is canonically isomorphic to
`ker f/(F ∩ ker f)`. The map is induced by the inclusion of the original
kernel. Transporting the strictness row along this proved isomorphism
gives a short-exact sequence with the original-kernel quotient at the
left and the strictness obstruction at the right.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uN

open CategoryTheory CategoryTheory.Limits

namespace LinearMap

variable {R : Type uR} [Ring R]
  {M : Type uM} [AddCommGroup M] [Module R M]
  {N : Type uN} [AddCommGroup N] [Module R N]
  (f : M →ₗ[R] N) (F : Submodule R M) (G : Submodule R N)

/-- A kernel element maps into the preimage contribution by its zero image
and its membership in the sum of F and the kernel. -/
def kernelIntoContribution :
    f.ker →ₗ[R] (F ⊔ f.ker).comap (G.comap f).subtype where
  toFun x := ⟨⟨(x : M), by
    change f (x : M) ∈ G
    rw [show f (x : M) = 0 from x.property]
    exact G.zero_mem⟩, (le_sup_right : f.ker ≤ F ⊔ f.ker) x.property⟩
  map_add' x y := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  map_smul' r x := by
    apply Subtype.ext
    apply Subtype.ext
    rfl

/-- The inclusion of `ker f` into `F + ker f` descends through
`F ∩ ker f` to the kernel contribution. -/
def originalKernelClassMap :
    (f.ker ⧸ F.comap f.ker.subtype) →ₗ[R] f.KernelFiltrationContribution F G :=
  (F.comap f.ker.subtype).liftQ
    (((F.comap (G.comap f).subtype).comap
      ((F ⊔ f.ker).comap (G.comap f).subtype).subtype).mkQ.comp
        (f.kernelIntoContribution F G)) (by
      intro x hx
      change (((F.comap (G.comap f).subtype).comap
        ((F ⊔ f.ker).comap (G.comap f).subtype).subtype).mkQ
          (f.kernelIntoContribution F G x)) = 0
      apply Submodule.Quotient.mk_eq_zero.mpr
      exact hx)

/-- The original-kernel class map keeps its represented kernel
element in the contribution quotient. -/
theorem originalKernelClassMap_mk (x : f.ker) :
    f.originalKernelClassMap F G ((F.comap f.ker.subtype).mkQ x) =
      ((F.comap (G.comap f).subtype).comap
        ((F ⊔ f.ker).comap (G.comap f).subtype).subtype).mkQ
          (f.kernelIntoContribution F G x) := rfl

/-- The original-kernel class map is injective: a represented kernel
element becomes zero precisely when it belongs to `F`. -/
theorem originalKernelClassMap_injective :
    Function.Injective (f.originalKernelClassMap F G) := by
  apply LinearMap.ker_eq_bot.mp
  apply Submodule.eq_bot_iff.mpr
  intro y hy
  obtain ⟨x, rfl⟩ := (F.comap f.ker.subtype).mkQ_surjective y
  change f.originalKernelClassMap F G ((F.comap f.ker.subtype).mkQ x) = 0 at hy
  rw [f.originalKernelClassMap_mk F G x] at hy
  have hx := Submodule.Quotient.mk_eq_zero.mp hy
  exact Submodule.Quotient.mk_eq_zero.mpr hx

/-- Every contribution class is represented by an original-kernel
element: its `F` summand disappears in the contribution quotient. -/
theorem originalKernelClassMap_surjective :
    Function.Surjective (f.originalKernelClassMap F G) := by
  intro y
  obtain ⟨x, rfl⟩ :=
    ((F.comap (G.comap f).subtype).comap
      ((F ⊔ f.ker).comap (G.comap f).subtype).subtype).mkQ_surjective y
  have hx : ((x : G.comap f) : M) ∈ F ⊔ f.ker := x.property
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx
  refine ⟨(F.comap f.ker.subtype).mkQ ⟨b, hb⟩, ?_⟩
  rw [f.originalKernelClassMap_mk]
  apply (Submodule.Quotient.eq _).mpr
  change b - ((x : G.comap f) : M) ∈ F
  rw [← hab]
  have he : b - (a + b) = -a := by
    simp [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
  rw [he]
  exact F.neg_mem ha

/-- The contribution isomorphism is constructed from the proved
bijectivity of the original-kernel class map. -/
def originalKernelContributionEquiv :
    (f.ker ⧸ F.comap f.ker.subtype) ≃ₗ[R] f.KernelFiltrationContribution F G :=
  LinearEquiv.ofBijective (f.originalKernelClassMap F G)
    ⟨f.originalKernelClassMap_injective F G, f.originalKernelClassMap_surjective F G⟩

/-- The contribution isomorphism has the same underlying linear map
as the original-kernel class map. -/
theorem originalKernelContributionEquiv_toLinearMap :
    (f.originalKernelContributionEquiv F G).toLinearMap =
      f.originalKernelClassMap F G := rfl

variable (h : F ≤ G.comap f)

/-- The original-kernel quotient maps to the quotient-map kernel
through the contribution inclusion of the short-exact row. -/
def originalKernelToQuotientKernel :
    (f.ker ⧸ F.comap f.ker.subtype) →ₗ[R] (F.mapQ G f h).ker :=
  (f.quotientKernelObstructionRow F G h).f.hom.comp
    (f.originalKernelClassMap F G)

/-- On an original-kernel representative, this map is the source
quotient class of that same representative. -/
theorem originalKernelToQuotientKernel_mk (x : f.ker) :
    (f.originalKernelToQuotientKernel F G h
      ((F.comap f.ker.subtype).mkQ x) : M ⧸ F) = F.mkQ (x : M) := by
  rw [originalKernelToQuotientKernel, LinearMap.comp_apply,
    f.originalKernelClassMap_mk, f.quotientKernelObstructionRow_f_mk]
  rfl

/-- The canonical row places `ker f/(F ∩ ker f)` at the left. Its
other two terms are the quotient-map kernel and strictness obstruction. -/
def canonicalKernelObstructionRow : ShortComplex (ModuleCat.{uM} R) :=
  let S := f.quotientKernelObstructionRow F G h
  let e := (f.originalKernelContributionEquiv F G).toModuleIso
  ShortComplex.mk (e.hom ≫ S.f) S.g (by
    rw [Category.assoc, S.zero, Limits.comp_zero])

private def contributionRowIso :
    f.quotientKernelObstructionRow F G h ≅
      f.canonicalKernelObstructionRow F G h := by
  let S := f.quotientKernelObstructionRow F G h
  let e := (f.originalKernelContributionEquiv F G).toModuleIso
  refine ShortComplex.isoMk e.symm (Iso.refl _) (Iso.refl _) ?_ ?_
  · change e.inv ≫ (e.hom ≫ S.f) = S.f ≫ 𝟙 _
    rw [← Category.assoc, e.inv_hom_id, Category.id_comp, Category.comp_id]
  · change 𝟙 _ ≫ S.g = S.g ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]

/-- The canonical original-kernel obstruction row is short exact,
by transport along the constructed contribution isomorphism. -/
theorem canonicalKernelObstructionRow_shortExact :
    (f.canonicalKernelObstructionRow F G h).ShortExact := by
  exact ShortComplex.shortExact_of_iso (f.contributionRowIso F G h)
    (f.quotientKernelObstructionRow_shortExact F G h)

/-- The first canonical morphism is the original-kernel class map
followed by its inclusion into the quotient-map kernel. -/
theorem canonicalKernelObstructionRow_f :
    (f.canonicalKernelObstructionRow F G h).f =
      ModuleCat.ofHom (f.originalKernelToQuotientKernel F G h) := rfl

/-- The final canonical morphism is the same obstruction projection
as in the contribution row. -/
theorem canonicalKernelObstructionRow_g :
    (f.canonicalKernelObstructionRow F G h).g =
      ModuleCat.ofHom (f.quotientKernelToObstruction F G h) := rfl

/-- Strictness is equivalent to the canonical obstruction projection
being zero. -/
theorem isStrictAt_iff_kernelProjection_zero :
    f.IsStrictAt F G ↔ f.quotientKernelToObstruction F G h = 0 := by
  rw [f.isStrictAt_iff_obstruction_vanishes F G h]
  constructor
  · intro hz
    apply LinearMap.ext
    intro x
    obtain ⟨a, rfl⟩ := f.preimageToQuotientKernel_surjective F G h x
    rw [f.quotientKernelToObstruction_preimage F G h a]
    exact hz a
  · intro hz x
    rw [← f.quotientKernelToObstruction_preimage F G h x, hz]
    rfl

/-- If the original linear map is injective, the canonical obstruction
projection is injective. Exactness removes only its original-kernel
contribution, without assuming strictness. -/
theorem quotientKernelToObstruction_injective_of_injective
    (hf : Function.Injective f) :
    Function.Injective (f.quotientKernelToObstruction F G h) := by
  let S := f.canonicalKernelObstructionRow F G h
  have hleft : ∀ a : f.ker ⧸ F.comap f.ker.subtype, a = 0 := by
    intro a
    obtain ⟨x, rfl⟩ := (F.comap f.ker.subtype).mkQ_surjective a
    have hx : (x : M) = 0 := hf (by simpa only [f.map_zero] using x.property)
    have hx' : x = 0 := Subtype.ext hx
    rw [hx']
    rfl
  intro x y hxy
  have hz : S.g (x - y) = 0 := by
    change f.quotientKernelToObstruction F G h (x - y) = 0
    rw [map_sub, hxy, sub_self]
  obtain ⟨a, ha⟩ := S.moduleCat_exact_iff.mp
    (f.canonicalKernelObstructionRow_shortExact F G h).exact (x - y) hz
  apply sub_eq_zero.mp
  calc
    x - y = S.f a := ha.symm
    _ = S.f 0 := congrArg S.f (hleft a)
    _ = 0 := map_zero _

/-- Original injectivity makes the quotient-map kernel canonically
isomorphic to the strictness obstruction, via the same projection. -/
def quotientKernelObstructionEquivOfInjective (hf : Function.Injective f) :
    (F.mapQ G f h).ker ≃ₗ[R] f.StrictnessObstruction F G :=
  LinearEquiv.ofBijective (f.quotientKernelToObstruction F G h)
    ⟨f.quotientKernelToObstruction_injective_of_injective F G h hf,
      f.quotientKernelToObstruction_surjective F G h⟩

end LinearMap
