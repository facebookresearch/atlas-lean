/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The resolution starting with a specified monomorphism is adapted from
`Mathlib/CategoryTheory/Abelian/Injective/Resolution.lean` (Mathlib).
Copyright (c) 2022 Jujian Zhang. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Jujian Zhang, Kim Morrison
-/

module

public import Mathlib.CategoryTheory.Abelian.RightDerived
public import MathlibExt.CategoryTheory.Abelian.DiagramLemmas.CokernelCompShortExact
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The first two right derived functors under a modification

Embed two nested objects in the same injective. After applying a left exact functor,
the kernel and cokernel of the map to each quotient compute degrees zero and one.
The kernel-cokernel sequence of a composite then compares their dimensions.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u w

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]

namespace InjectivePresentation

open Injective

variable {A J : C} (j : A ⟶ J)

set_option backward.isDefEq.respectTransparency.types false in
private def complex : CochainComplex C ℕ :=
  CochainComplex.mk' J (Injective.syzygies j) (Injective.d j)
    fun f ↦ ⟨_, Injective.d f, by simp⟩

set_option backward.isDefEq.respectTransparency.types false in
private lemma complex_exact (n : ℕ) : (complex j).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 1 + 1) (by simp) (by simp)]
  simp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor', complex,
    CochainComplex.mk', CochainComplex.mk, CochainComplex.of_d]
  match n with
  | 0 => apply exact_f_d ((CochainComplex.mkAux _ _ _ (d j) (d (d j)) _ _ 0).f)
  | n + 1 => apply exact_f_d ((CochainComplex.mkAux _ _ _ (d j) (d (d j)) _ _ (n + 1)).f)

variable [Injective J] [Mono j]

set_option backward.isDefEq.respectTransparency false in
private def resolution : InjectiveResolution A where
  cocomplex := complex j
  injective n := by
    obtain (_ | _ | _ | n) := n
    · exact ‹Injective J›
    all_goals apply Injective.injective_under
  ι := (CochainComplex.fromSingle₀Equiv _ _).symm ⟨j, by
    simp [complex]⟩
  quasiIso := ⟨fun n ↦ by
    cases n with
    | zero =>
      rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
      · refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).2
          ⟨exact_f_d j, by dsimp; infer_instance⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp)
          (by simp [complex])
      all_goals rfl
    | succ n =>
      rw [quasiIsoAt_iff_exactAt]
      · exact complex_exact j n
      · apply CochainComplex.exactAt_succ_single_obj⟩

end InjectivePresentation

namespace Functor

section

variable {D : Type*} [Category* D] [Abelian D] (F : C ⥤ D) [F.Additive]
  [PreservesFiniteLimits F] {A J : C} (j : A ⟶ J)

private def kernelIsoOfExact (S : ShortComplex C) (h : S.Exact) [Mono S.f] :
    F.obj S.X₁ ≅ Limits.kernel (F.map S.g) :=
  have : Mono (S.map F).f := inferInstanceAs (Mono (F.map S.f))
  (h.map_of_mono_of_preservesKernel F inferInstance inferInstance).fIsKernel.conePointUniqueUpToIso
    (limit.isLimit _)

private def homologyIsoOfFactorization (S : ShortComplex D) {Y : D}
    (p : S.X₁ ⟶ Y) (i : Y ⟶ S.X₂) [Mono i] (h : p ≫ i = S.f)
    (w : i ≫ S.g = 0) (hi : (ShortComplex.mk i S.g w).Exact) :
    S.homology ≅ cokernel p := by
  let l : IsLimit (KernelFork.ofι i w) := hi.fIsKernel
  have e : l.lift (KernelFork.ofι _ S.zero) = p := by
    rw [← cancel_mono i, h]
    exact l.fac _ WalkingParallelPair.zero
  have colim : ∀ (b : S.X₁ ⟶ Y) (hb : b = p), IsColimit (CokernelCofork.ofπ (cokernel.π p)
      (show b ≫ cokernel.π p = 0 by rw [hb, cokernel.condition])) := by
    rintro _ rfl
    exact cokernelIsCokernel _
  let data : S.LeftHomologyData :=
    { K := Y
      H := cokernel p
      i := i
      π := cokernel.π p
      wi := w
      hi := l
      wπ := by rw [e, cokernel.condition]
      hπ := colim _ e }
  exact data.homologyIso

open Injective in
set_option backward.isDefEq.respectTransparency false in
private def cyclesComplex : ShortComplex C :=
  ShortComplex.mk (Injective.ι (cokernel j)) (d (d j)) (by
    rw [← cancel_epi (cokernel.π j), ← Category.assoc, comp_zero]
    exact (cokernel.condition_assoc (d j) (Injective.ι _)).trans zero_comp)

open Injective in
set_option backward.isDefEq.respectTransparency false in
private lemma cycles_exact : (cyclesComplex j).Exact := by
  let φ : ShortComplex.mk (d j) (d (d j))
      ((cokernel.condition_assoc (d j) (Injective.ι _)).trans zero_comp) ⟶ cyclesComplex j :=
    { τ₁ := cokernel.π j
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := by rw [Category.comp_id]; rfl
      comm₂₃ := by rw [Category.id_comp, Category.comp_id]; rfl }
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mp (exact_f_d (d j))

open Injective InjectivePresentation in
set_option backward.isDefEq.respectTransparency false in
/-- For a left exact additive functor and a monomorphism into an injective, the
first right derived object is the cokernel of the map to the quotient after
applying the functor. -/
def rightDerivedOneIsoCokernel [Mono j] [Injective J] :
    (F.rightDerived 1).obj A ≅ cokernel (F.map (cokernel.π j)) := by
  let I := resolution j
  let K := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  refine I.isoRightDerivedObj F 1 ≪≫ K.homologyIsoSc' 0 1 2 (by simp) (by simp) ≪≫ ?_
  have : Mono (cyclesComplex j).f := inferInstanceAs (Mono (Injective.ι (cokernel j)))
  have h := (cycles_exact j).map_of_mono_of_preservesKernel F inferInstance inferInstance
  let S := ShortComplex.mk (d j) (d (d j))
    ((cokernel.condition_assoc (d j) (Injective.ι _)).trans zero_comp)
  let e : K.sc' 0 1 2 ≅ S.map F :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [K, S, I, resolution, complex])
      (by
        simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
        change F.map (d (d j)) = F.map ((complex j).d 1 2)
        dsimp only [complex, CochainComplex.mk', CochainComplex.mk, CochainComplex.of]
        congr 1
        symm
        apply CochainComplex.of_d)
  refine ShortComplex.homologyMapIso e ≪≫ homologyIsoOfFactorization (S.map F)
    (F.map (cokernel.π j)) (F.map (Injective.ι (cokernel j))) ?_ ((cyclesComplex j).map F).zero h
  rw [← F.map_comp]
  rfl

end

variable {k : Type*} [Field k]

private lemma finrank_five {A B D E G : ModuleCat.{w} k}
    [Module.Finite k B] [Module.Finite k D] [Module.Finite k G]
    (a : A ⟶ B) (b : B ⟶ D) (c : D ⟶ E) (d : E ⟶ G)
    [Mono a] [Epi d] (hab : LinearMap.range a.hom = LinearMap.ker b.hom)
    (hbc : LinearMap.range b.hom = LinearMap.ker c.hom)
    (hcd : LinearMap.range c.hom = LinearMap.ker d.hom) :
    (Module.finrank k B : ℤ) - Module.finrank k G =
      (Module.finrank k A : ℤ) - Module.finrank k E + Module.finrank k D := by
  have ha : Function.Injective a.hom := (ModuleCat.mono_iff_injective a).mp inferInstance
  have hd : Function.Surjective d.hom := (ModuleCat.epi_iff_surjective d).mp inferInstance
  have : Module.Finite k A := Module.Finite.of_injective a.hom ha
  have : Module.Finite k E := Module.Finite.of_exact (f := c.hom) (g := d.hom)
    (LinearMap.exact_iff.mpr hcd.symm) hd
  have h₁ := LinearMap.finrank_range_add_finrank_ker b.hom
  have h₂ := LinearMap.finrank_range_add_finrank_ker c.hom
  have h₃ := LinearMap.finrank_range_add_finrank_ker d.hom
  rw [← hab, LinearMap.finrank_range_of_inj ha] at h₁
  rw [← hbc] at h₂
  rw [← hcd, LinearMap.range_eq_top.mpr hd, finrank_top] at h₃
  omega

private lemma finrank_comp {X Y Z : ModuleCat.{w} k} (p : X ⟶ Y) (q : Y ⟶ Z)
    [Epi q] [Module.Finite k ↥(Limits.kernel (p ≫ q))] [Module.Finite k ↥(Limits.kernel q)]
    [Module.Finite k ↥(cokernel (p ≫ q))] :
    (Module.finrank k ↥(Limits.kernel (p ≫ q)) : ℤ) - Module.finrank k ↥(cokernel (p ≫ q)) =
      (Module.finrank k ↥(Limits.kernel p) : ℤ) - Module.finrank k ↥(cokernel p) +
        Module.finrank k ↥(Limits.kernel q) := by
  let S := kernelCokernelCompSequence p q
  have hS := kernelCokernelCompSequence_exact p q
  have : Epi (S.map' 3 4) :=
    (hS.exact 3).epi_f ((isZero_cokernel_of_epi q).eq_of_tgt _ _)
  let a := S.map' 0 1
  let d := S.map' 3 4
  exact finrank_five a (S.map' 1 2) (S.map' 2 3) d
    (hS.exact 0).moduleCat_range_eq_ker (hS.exact 1).moduleCat_range_eq_ker
    (hS.exact 2).moduleCat_range_eq_ker

variable (F : C ⥤ ModuleCat.{w} k) [F.Additive] [PreservesFiniteLimits F]

private def rightDerivedZeroIsoKernel {A J : C} (j : A ⟶ J) [Mono j] :
    (F.rightDerived 0).obj A ≅ Limits.kernel (F.map (cokernel.π j)) :=
  have : Mono (ShortComplex.cokernelSequence j).f := inferInstanceAs (Mono j)
  F.rightDerivedZeroIsoSelf.app A ≪≫
    F.kernelIsoOfExact _ (ShortComplex.cokernelSequence_exact j)

/-- For a monomorphism into an object embedded in an injective, suppose the
map between the two quotients of that injective remains epic under a left
exact additive functor. If the larger object's first two derived spaces and
the image of the successive quotient are finite-dimensional, the difference
of the two Euler characteristics in degrees zero and one is the dimension
of the image of the successive quotient. -/
theorem finrank_rightDerived_sub_of_epi {K A J : C} (i : K ⟶ A) [Mono i]
    (j : A ⟶ J) [Mono j] [Injective J] (hq : Epi (F.map (cokernelCompShortComplex i j).g))
    [Module.Finite k ((F.rightDerived 0).obj A)] [Module.Finite k ((F.rightDerived 1).obj A)]
    [Module.Finite k (F.obj (cokernel i))] :
    (Module.finrank k ((F.rightDerived 0).obj A) : ℤ) -
        Module.finrank k ((F.rightDerived 1).obj A) =
      (Module.finrank k ((F.rightDerived 0).obj K) : ℤ) -
        Module.finrank k ((F.rightDerived 1).obj K)
        + Module.finrank k (F.obj (cokernel i)) := by
  let p := F.map (cokernel.π (i ≫ j))
  let q := F.map (cokernelCompShortComplex i j).g
  have hpq : p ≫ q = F.map (cokernel.π j) := by
    dsimp [p, q, cokernelCompShortComplex]
    rw [← F.map_comp]
    simp [cokernel.map]
  have : Mono (cokernelCompShortComplex i j).f :=
    (cokernelCompShortComplex_shortExact i j).mono_f
  let e : F.obj (cokernel i) ≅ Limits.kernel q :=
    F.kernelIsoOfExact _ (cokernelCompShortComplex_exact i j)
  have : Module.Finite k ↥(Limits.kernel q) := Module.Finite.equiv e.toLinearEquiv
  have : Module.Finite k ↥(Limits.kernel (p ≫ q)) := by
    rw [hpq]
    exact Module.Finite.equiv (F.rightDerivedZeroIsoKernel j).toLinearEquiv
  have : Module.Finite k ↥(cokernel (p ≫ q)) := by
    rw [hpq]
    exact Module.Finite.equiv (F.rightDerivedOneIsoCokernel j).toLinearEquiv
  have h := finrank_comp p q
  rw [hpq] at h
  rw [(F.rightDerivedZeroIsoKernel j).toLinearEquiv.finrank_eq,
    (F.rightDerivedOneIsoCokernel j).toLinearEquiv.finrank_eq,
    (F.rightDerivedZeroIsoKernel (i ≫ j)).toLinearEquiv.finrank_eq,
    (F.rightDerivedOneIsoCokernel (i ≫ j)).toLinearEquiv.finrank_eq,
    e.toLinearEquiv.finrank_eq]
  exact h

end Functor
end CategoryTheory
