/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.CurveAdeles.LocalRings
public import MathlibExt.AlgebraicGeometry.CurveCohomologyCalculus
public import MathlibExt.AlgebraicGeometry.RationalFunctionModules

import MathlibExt.AlgebraicGeometry.Modules.FlasqueAcyclic
import MathlibExt.AlgebraicGeometry.Modules.SectionsVanishingAtAllOrders
import MathlibExt.AlgebraicGeometry.SchemeModulesEpi
import MathlibExt.CategoryTheory.Abelian.RightDerived.DegreeOne
import MathlibExt.Topology.KrullDimensionOne
import Mathlib.Tactic

/-!
# Cohomology of subsheaves of the sheaf of rational functions on a curve

Let `C` be an integral scheme over a field `k` whose underlying space is Noetherian of Krull
dimension at most one, and let `ι : L ⟶ 𝒦` be a monomorphism from a sheaf of modules to the sheaf
of rational functions. Suppose that there is an idele `a` of the family of local rings of `C` such
that, at each point `x`, the rational functions that are images of germs of sections of `L` at `x`
are the multiples of `a x` by elements of the local ring. This file identifies `H⁰(C, L)` with the
kernel of the linear map `CurveAdeles.adelicMap` attached to `a`, and the Euler characteristic
`dim H⁰(C, L) - dim H¹(C, L)` with its index.

As in `MathlibExt.AlgebraicGeometry.CurveAdeles.LocalRings`, the hypothesis `hf` of the statements
says that the `k`-algebra structure of the function field is induced by the structure morphism.

## Main definitions

* `CurveAdeles.lattice`: the rational functions that are images of sections of `L` near a point.

## Main results

* `CurveAdeles.nonempty_cohomology_zero_equiv`: the description of `H⁰(C, L)`.
* `CurveAdeles.finrankEuler01_eq_index`: `dim H⁰(C, L) - dim H¹(C, L)` is the index of the linear
  map attached to `a`.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.CurveCohomologyCalculus
open MathlibExt.AlgebraicGeometry.RationalFunctionModules

universe u

namespace CurveAdeles

variable {C : Scheme.{u}} [IsIntegral C]

theorem map_rationalFunctionsEquiv_symm {U V : C.Opens} [Nonempty U] [Nonempty V] (i : U ⟶ V)
    (g : C.functionField) :
    (rationalFunctions C).presheaf.map i.op ((rationalFunctionsEquiv V).symm g) =
      (rationalFunctionsEquiv U).symm g := by
  apply (rationalFunctionsEquiv U).injective
  rw [rationalFunctionsEquiv_map, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

theorem subsingleton_rationalFunctions {U : C.Opens} (h : ¬ Nonempty U) :
    Subsingleton Γ(rationalFunctions C, U) :=
  ⟨fun _ _ ↦ TopCat.Presheaf.section_ext
    (⟨(rationalFunctions C).presheaf, (rationalFunctions C).isSheaf⟩ : TopCat.Sheaf Ab.{u} C)
    _ _ _ fun x hx ↦ absurd ⟨⟨x, hx⟩⟩ h⟩

/-- The sheaf of rational functions on an integral scheme is flasque: its restriction maps are
surjective. -/
private theorem surjective_map_rationalFunctions ⦃U V : C.Opens⦄ (h : U ≤ V) :
    Function.Surjective ((rationalFunctions C).presheaf.map (homOfLE h).op) := by
  intro s
  by_cases hU : Nonempty U
  · have hV : Nonempty V := ⟨⟨_, h hU.some.2⟩⟩
    refine ⟨(rationalFunctionsEquiv V).symm (rationalFunctionsEquiv U s), ?_⟩
    rw [map_rationalFunctionsEquiv_symm, LinearEquiv.symm_apply_apply]
  · exact ⟨0, (subsingleton_rationalFunctions hU).elim _ _⟩

variable {L Q : C.Modules}

/-- For a morphism `ι` from a sheaf of modules `L` on an integral scheme to the sheaf of rational
functions and a point `x`, the set of rational functions that are the image under `ι` of a section
of `L` over some open neighbourhood of `x`. -/
def lattice (ι : L ⟶ rationalFunctions C) (x : C) : Set C.functionField :=
  {g | ∃ (U : C.Opens) (hx : x ∈ U) (t : Γ(L, U)),
    ι.app U t = (@rationalFunctionsEquiv C _ U ⟨⟨x, hx⟩⟩).symm g}

/-- The germ at `x` of the image of a rational function in a quotient of the sheaf of rational
functions. -/
private noncomputable def principalPart (π : rationalFunctions C ⟶ Q) (x : C) :
    C.functionField →+ Q.presheaf.stalk x :=
  ((Q.presheaf.germ ⊤ x (Opens.mem_top x)).hom.comp (π.app ⊤).hom).comp
    (rationalFunctionsEquiv (X := C) ⊤).symm.toLinearMap.toAddMonoidHom

omit [IsIntegral C] in
private theorem app_naturality {M N : C.Modules} (φ : M ⟶ N) {U V : C.Opens} (i : U ⟶ V)
    (m : Γ(M, V)) : φ.app U (M.presheaf.map i.op m) = N.presheaf.map i.op (φ.app V m) :=
  ConcreteCategory.congr_hom (φ.mapPresheaf.naturality i.op) m

omit [IsIntegral C] in
private theorem globalSection_ext {M : C.Modules} (s t : Γ(M, ⊤))
    (h : ∀ x, M.presheaf.germ ⊤ x (Opens.mem_top x) s = M.presheaf.germ ⊤ x (Opens.mem_top x) t) :
    s = t :=
  TopCat.Presheaf.section_ext (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf Ab.{u} C) ⊤ s t
    fun x _ ↦ h x

private theorem germ_app_rationalFunctionsEquiv_symm (π : rationalFunctions C ⟶ Q) (U : C.Opens)
    [Nonempty U] (x : C) (hx : x ∈ U) (g : C.functionField) :
    Q.presheaf.germ U x hx (π.app U ((rationalFunctionsEquiv U).symm g)) = principalPart π x g := by
  rw [← map_rationalFunctionsEquiv_symm (homOfLE le_top : U ⟶ ⊤), app_naturality,
    TopCat.Presheaf.germ_res_apply]
  rfl

section Quotient

variable {ι : L ⟶ rationalFunctions C} {π : rationalFunctions C ⟶ Q} {w : ι ≫ π = 0}
  (hS : (ShortComplex.mk ι π w).ShortExact)
include hS

private theorem principalPart_eq_zero_iff (x : C) (g : C.functionField) :
    principalPart π x g = 0 ↔ g ∈ lattice ι x := by
  constructor
  · intro h
    obtain ⟨W, hxW, i, j, hW⟩ := Q.presheaf.germ_eq x (U := ⊤) (V := ⊤) (Opens.mem_top x)
      (Opens.mem_top x) (π.app ⊤ ((rationalFunctionsEquiv (X := C) ⊤).symm g)) 0 (by
        rw [map_zero]
        exact h)
    have : Nonempty W := ⟨⟨x, hxW⟩⟩
    rw [map_zero, ← app_naturality, map_rationalFunctionsEquiv_symm] at hW
    obtain ⟨t, ht⟩ := Scheme.Modules.exists_app_eq_of_shortExact hS W _ hW
    exact ⟨W, hxW, t, ht⟩
  · rintro ⟨W, hxW, t, ht⟩
    have : Nonempty W := ⟨⟨x, hxW⟩⟩
    rw [← germ_app_rationalFunctionsEquiv_symm π W x hxW, ← ht,
      ← ConcreteCategory.comp_apply (ι.app W), ← Scheme.Modules.Hom.comp_app, w]
    simp

/-- A family of rational functions that near each point is constant up to the lattices glues to a
global section of the quotient. -/
private theorem exists_germ_eq_principalPart (hdim : topologicalKrullDim C ≤ 1)
    (hη : lattice ι (genericPoint C) = Set.univ) (α : C → C.functionField)
    (hα : ∀ g, {x | α x - g ∉ lattice ι x}.Finite) :
    ∃ s : Γ(Q, ⊤), ∀ x, Q.presheaf.germ ⊤ x (Opens.mem_top x) s = principalPart π x (α x) := by
  let E : C → Set C := fun x ↦ {y | α y - α x ∉ lattice ι y}
  have hE : ∀ x, IsClosed (E x) := by
    intro x
    rw [← Set.biUnion_of_singleton (E x)]
    refine (hα (α x)).isClosed_biUnion fun y hy ↦ ?_
    refine (isClosed_singleton_or_eq_genericPoint_of_topologicalKrullDim_le_one hdim
      y).resolve_right ?_
    rintro rfl
    exact hy (by rw [hη]; trivial)
  let U : C → C.Opens := fun x ↦ ⟨(E x)ᶜ, (hE x).isOpen_compl⟩
  have hxU : ∀ x, x ∈ U x := by
    intro x hx
    refine hx ?_
    rw [sub_self, ← principalPart_eq_zero_iff hS, map_zero]
  have : ∀ x, Nonempty (U x) := fun x ↦ ⟨⟨x, hxU x⟩⟩
  let sf : ∀ x, Γ(Q, U x) := fun x ↦ π.app (U x) ((rationalFunctionsEquiv (U x)).symm (α x))
  have hgerm : ∀ x y (hy : y ∈ U x),
      Q.presheaf.germ (U x) y hy (sf x) = principalPart π y (α y) := by
    intro x y hy
    have h : α y - α x ∈ lattice ι y := not_not.mp hy
    rw [germ_app_rationalFunctionsEquiv_symm, eq_comm, ← sub_eq_zero, ← map_sub,
      principalPart_eq_zero_iff hS]
    exact h
  have hcompat : TopCat.Presheaf.IsCompatible Q.presheaf U sf := by
    intro x y
    refine TopCat.Presheaf.section_ext (⟨Q.presheaf, Q.isSheaf⟩ : TopCat.Sheaf Ab.{u} C) _ _ _
      fun z hz ↦ ?_
    change Q.presheaf.germ _ z hz (Q.presheaf.map _ _) = Q.presheaf.germ _ z hz (Q.presheaf.map _ _)
    rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply, hgerm, hgerm]
  obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing'
    (⟨Q.presheaf, Q.isSheaf⟩ : TopCat.Sheaf Ab.{u} C) U ⊤
    (fun _ ↦ homOfLE le_top) (fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hxU x⟩) sf hcompat
  refine ⟨s, fun x ↦ ?_⟩
  rw [← hgerm x x (hxU x), ← hs x]
  exact (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm

/-- Near each point, a global section of the quotient is the image of a rational function. -/
private theorem exists_principalPart_eq_germ (s : Γ(Q, ⊤)) (x : C) :
    ∃ (U : C.Opens) (_ : x ∈ U) (g : C.functionField), ∀ y (_ : y ∈ U),
      Q.presheaf.germ ⊤ y (Opens.mem_top y) s = principalPart π y g := by
  obtain ⟨U, i, hxU, t, ht⟩ :=
    (Scheme.Modules.Hom.epi_iff_locallySurjective π).mp hS.epi_g ⊤ s x trivial
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  refine ⟨U, hxU, rationalFunctionsEquiv U t, fun y hy ↦ ?_⟩
  rw [← germ_app_rationalFunctionsEquiv_symm π U y hy, LinearEquiv.symm_apply_apply, ht]
  exact (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm

end Quotient

variable {k : Type u} [Field k] [Algebra k C.functionField] {f : C ⟶ Spec (.of k)}
variable (hf : ∀ c : k, algebraMap k C.functionField c =
    C.germToFunctionField ⊤ (globalScalarMap f c))

include hf in
/-- The global sections of the sheaf of rational functions are the function field, `k`-linearly. -/
private noncomputable def globalRationalEquiv :
    (sectionsFunctor f).obj (rationalFunctions C) ≃ₗ[k] C.functionField where
  __ := (rationalFunctionsEquiv (X := C) ⊤).toAddEquiv
  map_smul' (c : k) (s : Γ(rationalFunctions C, ⊤)) := by
    change rationalFunctionsEquiv (X := C) ⊤ (globalScalarMap f c • s) = _
    rw [map_smul, Algebra.smul_def, RingHom.id_apply, Algebra.smul_def, hf c]
    rfl

include hf in
/-- The rational function defined by a global section of a sheaf mapping to the sheaf of rational
functions. -/
private noncomputable def sectionValue (ι : L ⟶ rationalFunctions C) :
    (sectionsFunctor f).obj L →ₗ[k] C.functionField :=
  (globalRationalEquiv hf).toLinearMap ∘ₗ ((sectionsFunctor f).map ι).hom

private theorem mem_range_sectionValue_iff {ι : L ⟶ rationalFunctions C}
    {π : rationalFunctions C ⟶ Q} {w : ι ≫ π = 0} (hS : (ShortComplex.mk ι π w).ShortExact)
    (g : C.functionField) :
    g ∈ LinearMap.range (sectionValue hf ι) ↔ ∀ x, g ∈ lattice ι x := by
  constructor
  · rintro ⟨s, rfl⟩ x
    exact ⟨⊤, trivial, s, ((rationalFunctionsEquiv (X := C) ⊤).symm_apply_apply _).symm⟩
  · intro h
    have h1 : π.app ⊤ ((rationalFunctionsEquiv (X := C) ⊤).symm g) = 0 := by
      refine globalSection_ext _ _ fun x ↦ ?_
      rw [map_zero, germ_app_rationalFunctionsEquiv_symm, principalPart_eq_zero_iff hS]
      exact h x
    obtain ⟨t, ht⟩ := Scheme.Modules.exists_app_eq_of_shortExact hS ⊤ _ h1
    refine ⟨t, ?_⟩
    change rationalFunctionsEquiv (X := C) ⊤ (ι.app ⊤ t) = g
    exact (congrArg _ ht).trans ((rationalFunctionsEquiv (X := C) ⊤).apply_symm_apply g)

private theorem sectionValue_injective (ι : L ⟶ rationalFunctions C) [Mono ι] :
    Function.Injective (sectionValue hf ι) :=
  (globalRationalEquiv hf).injective.comp
    ((ModuleCat.mono_iff_injective ((sectionsFunctor f).map ι)).mp inferInstance)

include hf in
private theorem principalPart_smul (π : rationalFunctions C ⟶ Q) (x : C) (c : k)
    (g : C.functionField) : principalPart π x (c • g) =
      C.presheaf.germ ⊤ x (Opens.mem_top x) (globalScalarMap f c) • principalPart π x g := by
  have h1 : (rationalFunctionsEquiv (X := C) ⊤).symm (c • g) =
      globalScalarMap f c • (rationalFunctionsEquiv (X := C) ⊤).symm g := by
    rw [← map_smul, Algebra.smul_def, Algebra.smul_def, hf c]
    rfl
  rw [← germ_app_rationalFunctionsEquiv_symm π ⊤ x (Opens.mem_top x), h1,
    Scheme.Modules.Hom.app_smul, Scheme.Modules.germ_smul, germ_app_rationalFunctionsEquiv_symm]

variable {a : (adeles (localRings hf))ˣ}

private theorem idele_mul_inv (a : (adeles (localRings hf))ˣ) (x : C) :
    (a : adeles (localRings hf)).1 x * (a⁻¹ : (adeles (localRings hf))ˣ).1.1 x = 1 :=
  congrArg (fun t : adeles (localRings hf) ↦ t.1 x) a.mul_inv

section Lattice

variable {ι : L ⟶ rationalFunctions C} {π : rationalFunctions C ⟶ Q} {w : ι ≫ π = 0}
  (ha : ∀ x g, g ∈ lattice ι x ↔
    ∃ o ∈ localRings hf x, g = (a : adeles (localRings hf)).1 x * o)
include ha

private theorem lattice_genericPoint : lattice ι (genericPoint C) = Set.univ := by
  refine Set.eq_univ_of_forall fun g ↦ (ha _ _).mpr
    ⟨(a⁻¹ : (adeles (localRings hf))ˣ).1.1 (genericPoint C) * g, ?_, ?_⟩
  · rw [localRings_genericPoint]
    trivial
  · rw [← mul_assoc, idele_mul_inv, one_mul]

private theorem finite_sub_notMem_lattice [NoetherianSpace C] (hdim : topologicalKrullDim C ≤ 1)
    (α : adeles (localRings hf)) (g : C.functionField) :
    {x | α.1 x - g ∉ lattice ι x}.Finite := by
  refine ((α.2.union (finite_notMem_localRings hf hdim g)).union
    (a⁻¹ : (adeles (localRings hf))ˣ).1.2).subset fun x hx ↦ ?_
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
  refine hx ((ha _ _).mpr ⟨_, mul_mem h.2 (sub_mem h.1.1 h.1.2), ?_⟩)
  rw [← mul_assoc, idele_mul_inv, one_mul]

/-- The gluing map from the adeles to the global sections of the quotient. -/
private theorem exists_gluing [NoetherianSpace C] (hdim : topologicalKrullDim C ≤ 1)
    (hS : (ShortComplex.mk ι π w).ShortExact) :
    ∃ σ : adeles (localRings hf) →ₗ[k] (sectionsFunctor f).obj Q, Function.Surjective σ ∧
      ∀ (α : adeles (localRings hf)) (x : C),
        Q.presheaf.germ ⊤ x (Opens.mem_top x) (show Γ(Q, ⊤) from σ α) =
          principalPart π x (α.1 x) := by
  choose σ hσ using fun α : adeles (localRings hf) ↦ exists_germ_eq_principalPart hS hdim
    (lattice_genericPoint hf ha) α.1 (finite_sub_notMem_lattice hf ha hdim α)
  let σ' : adeles (localRings hf) →ₗ[k] (sectionsFunctor f).obj Q :=
    { toFun := σ
      map_add' := fun α β ↦ globalSection_ext (M := Q) _ _ fun x ↦ by
        refine (hσ (α + β) x).trans ?_
        refine Eq.trans ?_
          (map_add (Q.presheaf.germ ⊤ x (Opens.mem_top x)).hom (σ α) (σ β)).symm
        refine Eq.trans ?_ (congrArg₂ _ (hσ α x) (hσ β x)).symm
        exact map_add (principalPart π x) (α.1 x) (β.1 x)
      map_smul' := fun c α ↦ globalSection_ext (M := Q) _ _ fun x ↦ by
        refine (hσ (c • α) x).trans ?_
        refine Eq.trans ?_
          (Scheme.Modules.germ_smul Q x ⊤ (Opens.mem_top x) (globalScalarMap f c) (σ α)).symm
        rw [hσ α x]
        exact principalPart_smul hf π x c (α.1 x) }
  refine ⟨σ', fun s ↦ ?_, hσ⟩
  choose U hU g hg using fun x ↦ exists_principalPart_eq_germ hS (show Γ(Q, ⊤) from s) x
  have hgmem : g ∈ adeles (localRings hf) := by
    refine (((finite_of_isClosed_of_ne_univ_of_topologicalKrullDim_le_one hdim
      (U (genericPoint C)).isOpen.isClosed_compl (Set.compl_ne_univ.mpr ⟨_, hU _⟩)).union
      (finite_notMem_localRings hf hdim (g (genericPoint C)))).union
        (a : adeles (localRings hf)).2).subset fun y hy ↦ ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_compl_iff, not_or, not_not] at h
    have h1 : principalPart π y (g y - g (genericPoint C)) = 0 := by
      rw [map_sub, ← hg y y (hU y), ← hg _ y h.1.1, sub_self]
    obtain ⟨o, ho, h2⟩ := (ha _ _).mp ((principalPart_eq_zero_iff hS _ _).mp h1)
    refine hy ?_
    rw [sub_eq_iff_eq_add.mp h2]
    exact add_mem (mul_mem h.2 ho) h.1.2
  refine ⟨⟨g, hgmem⟩, globalSection_ext (M := Q) _ _ fun x ↦ ?_⟩
  exact (hσ ⟨g, hgmem⟩ x).trans (hg x x (hU x)).symm

end Lattice

private theorem shortExact_cokernel (ι : L ⟶ rationalFunctions C) [Mono ι] :
    (ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)).ShortExact :=
  { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel ι)
    mono_f := inferInstanceAs (Mono ι)
    epi_g := inferInstanceAs (Epi (cokernel.π ι)) }

section Comparison

variable [NoetherianSpace C] (hdim : topologicalKrullDim C ≤ 1)
  (ι : L ⟶ rationalFunctions C) [Mono ι]
  (ha : ∀ x g, g ∈ lattice ι x ↔
    ∃ o ∈ localRings hf x, g = (a : adeles (localRings hf)).1 x * o)
include ha

/-- Let `C` be an integral scheme over a field `k` whose underlying space is Noetherian of Krull
dimension at most one, let `ι` be a monomorphism from a sheaf of modules `L` to the sheaf of
rational functions, and let `a` be an idele of the family of local rings such that, for each point
`x`, the rational functions that are images of sections of `L` near `x` are the products of `a x`
with elements of the local ring at `x`.
Then `H⁰(C, L)` is `k`-linearly isomorphic to the kernel of the linear map attached to `a`. -/
theorem nonempty_cohomology_zero_equiv :
    Nonempty (cohomology f L 0 ≃ₗ[k] LinearMap.ker
      (adelicMap (finite_notMem_localRings hf hdim) (a : adeles (localRings hf)))) := by
  let T := adelicMap (finite_notMem_localRings hf hdim) (a : adeles (localRings hf))
  let j : LinearMap.ker T →ₗ[k] C.functionField :=
    LinearMap.mulLeft k ((a : adeles (localRings hf)).1 (genericPoint C)) ∘ₗ
      (localRings hf (genericPoint C)).val.toLinearMap ∘ₗ
        LinearMap.proj (genericPoint C) ∘ₗ (LinearMap.ker T).subtype
  have hker : ∀ o : ∀ x, localRings hf x, T o = 0 ↔
      ∃ g : C.functionField, ∀ x, g = (a : adeles (localRings hf)).1 x * o x := by
    intro o
    refine (Submodule.Quotient.mk_eq_zero _).trans ⟨?_, ?_⟩
    · rintro ⟨g, hg⟩
      exact ⟨g, fun x ↦ congrArg (fun t : adeles (localRings hf) ↦ t.1 x) hg⟩
    · rintro ⟨g, hg⟩
      exact ⟨g, Subtype.ext (funext hg)⟩
  have hj : Function.Injective j := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨o, ho⟩ h
    obtain ⟨g, hg⟩ := (hker o).mp ho
    have hg0 : g = 0 := (hg (genericPoint C)).trans h
    refine Subtype.ext (funext fun x ↦ Subtype.ext ?_)
    have h1 := hg x
    rw [hg0, eq_comm, mul_eq_zero] at h1
    exact h1.resolve_left (left_ne_zero_of_mul (idele_mul_inv hf a x ▸ one_ne_zero))
  have hrange : LinearMap.range (sectionValue hf ι) = LinearMap.range j := by
    ext g
    rw [mem_range_sectionValue_iff hf (shortExact_cokernel ι)]
    constructor
    · intro h
      choose o ho hg using fun x ↦ (ha x g).mp (h x)
      exact ⟨⟨fun x ↦ ⟨o x, ho x⟩, (hker _).mpr ⟨g, hg⟩⟩, (hg _).symm⟩
    · rintro ⟨⟨o, ho⟩, rfl⟩ x
      obtain ⟨g, hg⟩ := (hker o).mp ho
      exact (ha _ _).mpr ⟨o x, (o x).2, (hg (genericPoint C)).symm.trans (hg x)⟩
  exact ⟨((sectionsFunctor f).rightDerivedZeroIsoSelf.app L).toLinearEquiv ≪≫ₗ
    LinearEquiv.ofInjective _ (sectionValue_injective hf ι) ≪≫ₗ
      LinearEquiv.ofEq _ _ hrange ≪≫ₗ (LinearEquiv.ofInjective j hj).symm⟩

/-- Let `C` be an integral scheme over a field `k` whose underlying space is Noetherian of Krull
dimension at most one, let `ι` be a monomorphism from a sheaf of modules `L` to the sheaf of
rational functions, and let `a` be an idele of the family of local rings such that, for each point
`x`, the rational functions that are images of sections of `L` near `x` are the products of `a x`
with elements of the local ring at `x`.
Then `H¹(C, L)` is `k`-linearly isomorphic to the cokernel of the linear map attached to `a`. -/
private theorem nonempty_cohomology_one_equiv :
    Nonempty (cohomology f L 1 ≃ₗ[k]
      ((adeles (localRings hf) ⧸ LinearMap.range
        (constants (finite_notMem_localRings hf hdim)).toLinearMap) ⧸ LinearMap.range
          (adelicMap (finite_notMem_localRings hf hdim) (a : adeles (localRings hf))))) := by
  let H := finite_notMem_localRings hf hdim
  let G := sectionsFunctor f
  let π := cokernel.π ι
  have hS := shortExact_cokernel ι
  obtain ⟨e⟩ := G.nonempty_rightDerived_one_equiv_of_isZero _ hS
    (Scheme.Modules.isZero_rightDerived_one_of_flasque f (rationalFunctions C)
      surjective_map_rationalFunctions)
  obtain ⟨σ, hσ, hσ'⟩ := exists_gluing hf ha hdim hS
  let r := rationalFunctionsEquiv (X := C) ⊤
  let p := (LinearMap.range (G.map π).hom).mkQ ∘ₗ σ
  let q := (LinearMap.range (adelicMap H (a : adeles (localRings hf)))).mkQ ∘ₗ
    (LinearMap.range (constants H).toLinearMap).mkQ
  have hp : Function.Surjective p := (Submodule.mkQ_surjective _).comp hσ
  have hq : Function.Surjective q := (Submodule.mkQ_surjective _).comp (Submodule.mkQ_surjective _)
  -- the kernel of the gluing map, and its values on constants
  have hσ0 : ∀ α, σ α = 0 ↔ ∃ o : ∀ x, localRings hf x, a * integralAdele o = α := by
    intro α
    constructor
    · intro h
      have h1 : ∀ x, ∃ o ∈ localRings hf x, α.1 x = (a : adeles (localRings hf)).1 x * o := by
        intro x
        refine (ha _ _).mp ((principalPart_eq_zero_iff hS _ _).mp ?_)
        rw [← hσ' α x]
        exact (congrArg _ h).trans
          (map_zero ((cokernel ι).presheaf.germ ⊤ x (Opens.mem_top x)).hom)
      choose o ho hα using h1
      exact ⟨fun x ↦ ⟨o x, ho x⟩, Subtype.ext (funext fun x ↦ (hα x).symm)⟩
    · rintro ⟨o, rfl⟩
      refine globalSection_ext (M := cokernel ι) _ _ fun x ↦ (hσ' _ x).trans ?_
      refine Eq.trans ?_ (map_zero ((cokernel ι).presheaf.germ ⊤ x (Opens.mem_top x)).hom).symm
      exact (principalPart_eq_zero_iff hS _ _).mpr ((ha _ _).mpr ⟨o x, (o x).2, rfl⟩)
  have hσc : ∀ g, σ (constants H g) = (G.map π).hom (r.symm g) := fun g ↦
    globalSection_ext (M := cokernel ι) _ _ fun x ↦ (hσ' _ x).trans
      (germ_app_rationalFunctionsEquiv_symm π ⊤ x (Opens.mem_top x) g).symm
  have hpq : LinearMap.ker p = LinearMap.ker q := by
    ext α
    have h1 : α ∈ LinearMap.ker p ↔ σ α ∈ LinearMap.range (G.map π).hom :=
      Submodule.Quotient.mk_eq_zero _
    have h2 : α ∈ LinearMap.ker q ↔ ∃ o : ∀ x, localRings hf x,
        a * integralAdele o - α ∈ LinearMap.range (constants H).toLinearMap :=
      (Submodule.Quotient.mk_eq_zero _).trans (exists_congr fun o ↦ Submodule.Quotient.eq _)
    rw [h1, h2]
    constructor
    · rintro ⟨m, hm⟩
      have h3 : r.symm (r m) = m := r.symm_apply_apply m
      obtain ⟨o, ho⟩ := (hσ0 (α - constants H (r m))).mp (by
        rw [map_sub, hσc, h3, ← hm, sub_self])
      refine ⟨o, -(r m), ?_⟩
      rw [ho, sub_sub_cancel_left, AlgHom.toLinearMap_apply, map_neg]
    · rintro ⟨o, g, hg⟩
      refine ⟨-(r.symm g), ?_⟩
      have h4 : α = a * integralAdele o - constants H g := by
        rw [AlgHom.toLinearMap_apply] at hg
        rw [hg, sub_sub_cancel]
      rw [h4, map_sub, (hσ0 _).mpr ⟨o, rfl⟩, hσc, zero_sub]
      exact map_neg (G.map π).hom _
  exact ⟨e ≪≫ₗ (p.quotKerEquivOfSurjective hp).symm ≪≫ₗ Submodule.quotEquivOfEq _ _ hpq ≪≫ₗ
    q.quotKerEquivOfSurjective hq⟩

/-- Let `C` be an integral scheme over a field `k` whose underlying space is Noetherian of Krull
dimension at most one, let `ι` be a monomorphism from a sheaf of modules `L` to the sheaf of
rational functions, and let `a` be an idele of the family of local rings such that, for each point
`x`, the rational functions that are images of sections of `L` near `x` are the products of `a x`
with elements of the local ring at `x`.
Then `finrank H⁰(C, L) - finrank H¹(C, L)` is the index of the linear map attached to `a`. -/
theorem finrankEuler01_eq_index :
    finrankEuler01 f L =
      (adelicMap (finite_notMem_localRings hf hdim) (a : adeles (localRings hf))).index := by
  obtain ⟨e₀⟩ := nonempty_cohomology_zero_equiv hf hdim ι ha
  obtain ⟨e₁⟩ := nonempty_cohomology_one_equiv hf hdim ι ha
  rw [finrankEuler01, e₀.finrank_eq, e₁.finrank_eq, LinearMap.index_eq_finrank_sub]

end Comparison

end CurveAdeles
