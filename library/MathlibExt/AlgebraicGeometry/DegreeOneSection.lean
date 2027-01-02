/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Modules.IsoLocus

import MathlibExt.AlgebraicGeometry.Modules.CechCohomologyOne
import MathlibExt.AlgebraicGeometry.Modules.FlasqueAcyclic
import MathlibExt.AlgebraicGeometry.SphericalTwists.AffineVanishing
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.Tactic

/-!
# Zeros of a section of an invertible sheaf of degree one

Let `X` be a reduced proper curve over a field `k` with `H⁰(X, 𝒪_X) = k` and `H¹(X, 𝒪_X) = 0`, and
let `s` be a global section of an invertible sheaf of degree one that does not vanish at the generic
points of `X`. This file proves that `s` vanishes at most at one point. The curve may be reducible,
and the field need not be algebraically closed.

## Main results

* `MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries.subsingleton_compl_isoLocus`
-/

public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

universe u

section Topology

variable {X : Type*} [TopologicalSpace X] [T0Space X]

/-- In a T₀ space of Krull dimension at most one, a point whose closure is not an irreducible
component is closed. -/
private theorem isClosed_singleton_of_topologicalKrullDim_le_one (hdim : topologicalKrullDim X ≤ 1)
    {x : X} (hx : closure {x} ∉ irreducibleComponents X) : IsClosed ({x} : Set X) := by
  let C : IrreducibleCloseds X := ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
  have hC : IsMin C := by
    refine ((Order.krullDim_le_one_iff.mp hdim) C).resolve_right fun hmax ↦ hx ?_
    refine ⟨isIrreducible_singleton.closure, fun T hT hle ↦ ?_⟩
    have h1 : C ≤ ⟨closure T, hT.closure, isClosed_closure⟩ := hle.trans subset_closure
    exact subset_closure.trans (hmax h1)
  have h1 : closure {x} = {x} := by
    refine Set.Subset.antisymm (fun y hy ↦ ?_) subset_closure
    let D : IrreducibleCloseds X := ⟨closure {y}, isIrreducible_singleton.closure, isClosed_closure⟩
    have h2 : D ≤ C := closure_minimal (Set.singleton_subset_iff.mpr hy) isClosed_closure
    have h3 : x ∈ closure {y} := hC h2 (subset_closure rfl)
    exact ((specializes_iff_mem_closure.mpr hy).antisymm
      (specializes_iff_mem_closure.mpr h3)).symm.eq
  exact h1 ▸ isClosed_closure

/-- In a Noetherian sober space of Krull dimension at most one, every subset of the complement of an
open subset that meets every irreducible component is closed. -/
private theorem isClosed_of_disjoint [NoetherianSpace X] [QuasiSober X]
    (hdim : topologicalKrullDim X ≤ 1) {U : Set X} (hU : IsOpen U)
    (h : ∀ T ∈ irreducibleComponents X, (T ∩ U).Nonempty) {A : Set X} (hA : Disjoint A U) :
    IsClosed A := by
  -- the points outside `U` are closed
  have hpt : ∀ x ∉ U, IsClosed ({x} : Set X) := fun x hx ↦ by
    refine isClosed_singleton_of_topologicalKrullDim_le_one hdim fun hT ↦ hx ?_
    obtain ⟨y, hy, hyU⟩ := h _ hT
    exact (specializes_iff_mem_closure.mpr hy).mem_open hU hyU
  -- there are finitely many of them
  have hfin : (Uᶜ).Finite := by
    obtain ⟨S, hS, hclosed, hirr, hZ⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible
      hU.isClosed_compl
    rw [hZ]
    refine hS.sUnion fun t ht ↦ ?_
    obtain ⟨x, hx⟩ := QuasiSober.sober (hirr t ht) (hclosed t ht)
    have hxU : x ∉ U := by
      have : x ∈ Uᶜ := hZ ▸ Set.mem_sUnion_of_mem (hx.def ▸ subset_closure rfl) ht
      exact this
    rw [← hx.def, (hpt x hxU).closure_eq]
    exact Set.finite_singleton x
  have hAfin : A.Finite := hfin.subset (Set.disjoint_left.mp hA)
  rw [← Set.biUnion_of_singleton A]
  exact hAfin.isClosed_biUnion fun x hx ↦ hpt x (Set.disjoint_left.mp hA hx)

end Topology

namespace MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

open Scheme.Modules
open MathlibExt.AlgebraicGeometry.FlasqueModules (flq)

variable {X : Scheme.{u}} {L : X.Modules} (s : structureModule X ⟶ L)

section Quotient

/-- A global section of a sheaf of modules on a reduced scheme that is an isomorphism over an open
subset meeting every irreducible component is a monomorphism. -/
private theorem mono_section [IsReduced X]
    (hs : ∀ T ∈ irreducibleComponents X, (T ∩ isoLocus s : Set X).Nonempty) : Mono s := by
  refine MathlibExt.AlgebraicGeometry.AffineVanishing.mono_of_injective_app s fun V ↦ ?_
  refine (injective_iff_map_eq_zero (s.app V).hom).mpr fun c hc ↦ ?_
  let c' : Γ(X, V) := c
  change c' = 0
  -- a function that vanishes on a dense open subset is zero
  have hc0 : X.presheaf.map (homOfLE (inf_le_left : V ⊓ isoLocus s ≤ V)).op c' = 0 := by
    refine ((isIsoOn_isoLocus s) _ inf_le_right).1 ?_
    refine (app_restr s inf_le_left c).trans ?_
    exact (congrArg (L.restr inf_le_left) hc).trans ((map_zero _).trans (map_zero _).symm)
  have hdisj : V ⊓ isoLocus s ⊓ X.basicOpen c' = ⊥ := by
    rw [← X.basicOpen_res c' (homOfLE inf_le_left).op, hc0, Scheme.basicOpen_zero]
  rw [← basicOpen_eq_bot_iff]
  refine bot_unique fun x hx ↦ ?_
  obtain ⟨y, hyT, hy⟩ := hs _ (irreducibleComponent_mem_irreducibleComponents x)
  obtain ⟨z, -, hz, hz'⟩ := isIrreducible_irreducibleComponent.isPreirreducible _ _
    (X.basicOpen c').isOpen (isoLocus s).isOpen ⟨x, mem_irreducibleComponent, hx⟩ ⟨y, hyT, hy⟩
  exact (hdisj.le ⟨⟨X.basicOpen_le c' hz, hz'⟩, hz⟩).elim

private theorem shortExact_cokernel [Mono s] :
    (ShortComplex.mk s (cokernel.π s) (cokernel.condition s)).ShortExact where
  exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel s)

/-- The cokernel of a section has no nonzero sections over an open subset where the section is an
isomorphism. -/
private theorem cokernel_eq_zero {V : X.Opens} (hV : V ≤ isoLocus s) (q : Γ(cokernel s, V)) :
    q = 0 := by
  have hepi : Epi (cokernel.π s) := inferInstance
  choose W hWV hxW t ht using fun x : V ↦
    (Scheme.Modules.Hom.epi_iff_locallySurjective _).1 hepi V q x x.2
  refine (cokernel s).eq_of_restr_eq W (fun x hx ↦ Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩) hWV
    fun x ↦ ?_
  obtain ⟨c, hc⟩ := ((isIsoOn_isoLocus s) (W x) ((hWV x).trans hV)).2 (t x)
  rw [map_zero]
  refine (ht x).symm.trans ?_
  rw [← hc]
  exact congr($(congrArg (fun φ ↦ Hom.app φ (W x)) (cokernel.condition s)) c)

/-- The cokernel of a section is flasque if every subset of its support is closed. -/
private theorem flq_cokernel
    (h : ∀ A : Set X, Disjoint A (isoLocus s : Set X) → IsClosed A) : flq X (cokernel s) := by
  intro V₁ V₂ hV q
  let B : X.Opens := ⟨((V₁ : Set X) \ isoLocus s)ᶜ, (h _ Set.disjoint_sdiff_left).isOpen_compl⟩
  -- extend by zero outside the support
  let W : Option PUnit.{u + 1} → X.Opens := fun o ↦ o.elim V₁ fun _ ↦ V₂ ⊓ B
  let t : ∀ o, Γ(cokernel s, W o) := fun o ↦ match o with
    | none => q
    | some _ => 0
  have hW : ∀ o, W o ≤ V₂ := fun o ↦ match o with
    | none => hV
    | some _ => inf_le_left
  have hcov : V₂ ≤ ⨆ o, W o := fun x hx ↦ by
    by_cases h1 : x ∈ V₁
    · exact Opens.mem_iSup.mpr ⟨none, h1⟩
    · exact Opens.mem_iSup.mpr ⟨some PUnit.unit, hx, fun h2 ↦ h1 h2.1⟩
  have hle : V₁ ⊓ B ≤ isoLocus s := fun x hx ↦ by
    by_contra h1
    exact hx.2 ⟨hx.1, h1⟩
  obtain ⟨r, hr⟩ := (cokernel s).exists_restr_eq W hW hcov t fun i j ↦ by
    match i, j with
    | none, none => rfl
    | none, some _ =>
      exact sub_eq_zero.mp (cokernel_eq_zero s ((inf_le_inf_left V₁ inf_le_right).trans hle) _)
    | some _, none =>
      exact sub_eq_zero.mp (cokernel_eq_zero s
        ((le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans hle) _)
    | some _, some _ => rfl
  exact ⟨r, hr none⟩

variable (h : ∀ A : Set X, Disjoint A (isoLocus s : Set X) → IsClosed A)

/-- The complement of the points outside the locus where a section is an isomorphism, except `z`. -/
private noncomputable def nbhd (z : X) : X.Opens :=
  ⟨((isoLocus s : Set X)ᶜ \ {z})ᶜ,
    (h _ (disjoint_compl_left.mono_left Set.sdiff_subset)).isOpen_compl⟩

private theorem mem_nbhd (z : X) : z ∈ nbhd s h z := fun hz ↦ hz.2 rfl

private theorem nbhd_inf_le {z₁ z₂ : X} (hne : z₁ ≠ z₂) :
    nbhd s h z₁ ⊓ nbhd s h z₂ ≤ isoLocus s := by
  intro x hx
  by_contra h1
  have h2 : x = z₁ := by_contra fun h2 ↦ hx.1 ⟨h1, h2⟩
  have h3 : x = z₂ := by_contra fun h3 ↦ hx.2 ⟨h1, h3⟩
  exact hne (h2.symm.trans h3)

include h in
/-- Let `s : 𝒪_X ⟶ L` be a monomorphism such that every subset of the complement of `isoLocus s` is
closed. If `z ∉ isoLocus s`, then the cokernel of `s` has a nonzero section over the open
neighbourhood `nbhd s h z` of `z`. -/
private theorem exists_ne_zero [Mono s] {z : X} (hz : z ∉ isoLocus s) :
    ∃ q : Γ(cokernel s, nbhd s h z), q ≠ 0 := by
  by_contra! h1
  refine hz (le_isoLocus_iff.mpr (fun V hV ↦ ⟨?_, fun l ↦ ?_⟩) (mem_nbhd s h z))
  · exact MathlibExt.AlgebraicGeometry.SectionExt.injective_app_of_mono s V
  · refine exists_app_eq_of_shortExact (shortExact_cokernel s) V l ?_
    obtain ⟨q, hq⟩ := flq_cokernel s h hV ((cokernel.π s).app V l)
    refine hq.symm.trans ?_
    rw [h1 q, map_zero]

/-- Let `s : 𝒪_X ⟶ L` be a monomorphism such that every subset of the complement of `isoLocus s` is
closed. For two different points `z₁` and `z₂`, if `z₁ ∉ isoLocus s`, then the cokernel of `s` has a
global section that is nonzero near `z₁` and zero near `z₂`. -/
private theorem exists_section [Mono s] {z₁ z₂ : X} (hne : z₁ ≠ z₂) (hz : z₁ ∉ isoLocus s) :
    ∃ u : Γ(cokernel s, ⊤), (cokernel s).restr (le_top : nbhd s h z₁ ≤ ⊤) u ≠ 0 ∧
      (cokernel s).restr (le_top : nbhd s h z₂ ≤ ⊤) u = 0 := by
  obtain ⟨q, hq⟩ := exists_ne_zero s h hz
  let W : Option PUnit.{u + 1} → X.Opens := fun o ↦ o.elim (nbhd s h z₁) fun _ ↦ nbhd s h z₂
  let t : ∀ o, Γ(cokernel s, W o) := fun o ↦ match o with
    | none => q
    | some _ => 0
  obtain ⟨r, hr⟩ := (cokernel s).exists_restr_eq W (le_iSup W) le_rfl t fun i j ↦ by
    match i, j with
    | none, none => rfl
    | none, some _ => exact sub_eq_zero.mp (cokernel_eq_zero s (nbhd_inf_le s h hne) _)
    | some _, none => exact sub_eq_zero.mp (cokernel_eq_zero s (nbhd_inf_le s h hne.symm) _)
    | some _, some _ => rfl
  obtain ⟨u, hu⟩ := flq_cokernel s h (le_top : ⨆ o, W o ≤ ⊤) r
  replace hu : (cokernel s).restr le_top u = r := hu
  refine ⟨u, ?_, ?_⟩
  · have h1 := hr none
    rw [← hu, restr_restr] at h1
    exact fun h2 ↦ hq (h1.symm.trans h2)
  · have h1 := hr (some PUnit.unit)
    rw [← hu, restr_restr] at h1
    exact h1

end Quotient

section Count

variable {k : Type u} [Field k] (f : X ⟶ Spec (.of k))

private theorem restr_smul_eq_zero (F : X.Modules) {V : X.Opens} (c : k)
    (u : (sectionsFunctor f).obj F) (hu : F.restr (le_top : V ≤ ⊤) u = 0) :
    F.restr (le_top : V ≤ ⊤) (c • u : (sectionsFunctor f).obj F) = 0 := by
  refine (F.restr_smul (le_top : V ≤ ⊤) (globalScalarMap f c) u).trans ?_
  rw [hu, smul_zero]

private theorem eq_zero_of_restr_smul (F : X.Modules) {V : X.Opens} {c : k}
    (u : (sectionsFunctor f).obj F) (hu : F.restr (le_top : V ≤ ⊤) u ≠ 0)
    (h : F.restr (le_top : V ≤ ⊤) (c • u : (sectionsFunctor f).obj F) = 0) : c = 0 := by
  by_contra hc
  refine hu ?_
  have h1 := restr_smul_eq_zero f F c⁻¹ _ h
  rwa [inv_smul_smul₀ hc] at h1

/-- Let `X` be a reduced proper curve over a field `k` with `H⁰(X, 𝒪_X) = k` and `H¹(X, 𝒪_X) = 0`,
and let `s` be a global section of an invertible sheaf of degree one that is a generator at the
generic point of every irreducible component. Then `s` is a generator at every point of `X` except
at most one. -/
theorem subsingleton_compl_isoLocus [IsProperCurve f] [HasConstantGlobalSections f] [IsReduced X]
    (h₁ : IsZero (cohomology f (structureModule X) 1)) (hL : IsLineBundle L)
    (hdeg : degree f L hL = 1)
    (hs : ∀ T ∈ irreducibleComponents X, (T ∩ isoLocus s : Set X).Nonempty) :
    ((isoLocus s : Set X)ᶜ).Subsingleton := by
  have hnoeth : IsNoetherian X :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian f
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace f }
  have := mono_section s hs
  have hS := shortExact_cokernel s
  have hclosed : ∀ A : Set X, Disjoint A (isoLocus s : Set X) → IsClosed A := fun A hA ↦
    isClosed_of_disjoint (IsProperCurve.topologicalKrullDim_eq_one (f := f)).le
      (isoLocus s).isOpen hs hA
  have hL1 : IsZero (cohomology f L 1) := isZero_cohomology_one_of_shortExact f hS h₁
    (isZero_rightDerived_one_of_flasque f _ (flq_cokernel s hclosed))
  let G := sectionsFunctor f
  have hdim : Module.finrank k (G.obj L) = 2 := by
    have h2 : Module.finrank k (cohomology f L 1) = 0 := by
      have := ModuleCat.subsingleton_of_isZero hL1
      exact Module.finrank_zero_of_subsingleton
    have h3 : Module.finrank k (cohomology f (structureModule X) 1) = 0 := by
      have := ModuleCat.subsingleton_of_isZero h₁
      exact Module.finrank_zero_of_subsingleton
    rw [degree, h2, h3, finrank_cohomology_zero_structureModule] at hdeg
    have h4 : Module.finrank k (cohomology f L 0) = 2 := by omega
    rwa [(G.rightDerivedZeroIsoSelf.app L).toLinearEquiv.finrank_eq] at h4
  have hfin : FiniteDimensional k (G.obj L) := Module.finite_of_finrank_pos (by omega)
  let T : G.obj L →ₗ[k] G.obj (cokernel s) := (G.map (cokernel.π s)).hom
  have hT : Function.Surjective T := surjective_app_top_of_isZero_cohomology_one f hS h₁
  -- the section itself spans a line in the kernel
  have hker : 0 < Module.finrank k (LinearMap.ker T) := by
    let e : G.obj L := G.map s (show G.obj (structureModule X) from (1 : Γ(X, ⊤)))
    have he : e ∈ LinearMap.ker T :=
      congr($(congrArg (fun φ ↦ Hom.app φ ⊤) (cokernel.condition s)) (1 : Γ(X, ⊤)))
    have he0 : e ≠ 0 := fun h0 ↦ by
      have h1 : (1 : Γ(X, ⊤)) = 0 :=
        MathlibExt.AlgebraicGeometry.SectionExt.injective_app_of_mono s ⊤
          (h0.trans (map_zero (s.app ⊤).hom).symm)
      have h2 : globalScalarMap f 1 = globalScalarMap f 0 := by rw [map_one, map_zero, h1]
      exact one_ne_zero (HasConstantGlobalSections.bijective.1 h2)
    have : Nontrivial (LinearMap.ker T) := ⟨⟨e, he⟩, 0, fun h1 ↦ he0 (congrArg Subtype.val h1)⟩
    exact Module.finrank_pos
  have hQ : Module.finrank k (G.obj (cokernel s)) ≤ 1 := by
    have h1 := T.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hT, finrank_top, hdim] at h1
    omega
  -- two zeros give two linearly independent sections of the cokernel
  intro z₁ hz₁ z₂ hz₂
  by_contra hne
  obtain ⟨u₁, h₁₁, h₁₂⟩ := exists_section s hclosed hne hz₁
  obtain ⟨u₂, h₂₂, h₂₁⟩ := exists_section s hclosed (Ne.symm hne) hz₂
  have hfinQ : FiniteDimensional k (G.obj (cokernel s)) := Module.Finite.of_surjective T hT
  have hli : LinearIndependent k ![(show G.obj (cokernel s) from u₁),
      (show G.obj (cokernel s) from u₂)] := by
    refine LinearIndependent.pair_iff.mpr fun a b hab ↦ ⟨?_, ?_⟩
    · refine eq_zero_of_restr_smul f (cokernel s) u₁ h₁₁ ?_
      let ρ := (cokernel s).restr (le_top : nbhd s hclosed z₁ ≤ ⊤)
      have h1 := (map_add ρ _ _).symm.trans ((congrArg ρ hab).trans (map_zero ρ))
      exact (add_zero _).symm.trans
        ((congrArg _ (restr_smul_eq_zero f _ b u₂ h₂₁).symm).trans h1)
    · refine eq_zero_of_restr_smul f (cokernel s) u₂ h₂₂ ?_
      let ρ := (cokernel s).restr (le_top : nbhd s hclosed z₂ ≤ ⊤)
      have h1 := (map_add ρ _ _).symm.trans ((congrArg ρ hab).trans (map_zero ρ))
      exact (zero_add _).symm.trans
        ((congrArg (· + _) (restr_smul_eq_zero f _ a u₁ h₁₂).symm).trans h1)
  have h2 := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at h2
  omega

end Count

end MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
