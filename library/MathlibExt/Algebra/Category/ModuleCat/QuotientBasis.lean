/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.QuotientUnit
public import MathlibExt.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.LinearAlgebra.Basis.SMul

/-!
# Basis criterion over successive quotient rings

A semilinear map along a surjection matching two bases is surjective
and its kernel is contained in the multiples by the kernel ideal.
A surjection of modules with that kernel bound becomes invertible
after extension to any further quotient.
-/

@[expose] public noncomputable section

open CategoryTheory Function

universe u

/-- A semilinear map along a surjective ring map matching two bases
is surjective with kernel contained in the multiples by the kernel
of the scalar map. Compute coefficients via `Finsupp.mapRange.linearMap`. -/
theorem Module.Basis.surjective_ker_le_of_map {ι A D M N : Type*} [CommRing A] [CommRing D]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module D N] {p : A →+* D}
    (b : Module.Basis ι A M) (c : Module.Basis ι D N) (g : M →ₛₗ[p] N)
    (hp : Surjective p) (h : ∀ i, g (b i) = c i) :
    Surjective g ∧ LinearMap.ker g ≤ RingHom.ker p • ⊤ := by
  have : RingHomSurjective p := ⟨hp⟩
  constructor
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← c.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨b i, h i⟩
  · have he : c.repr.toLinearMap.comp g =
        (Finsupp.mapRange.linearMap p.toSemilinearMap).comp b.repr.toLinearMap := by
      apply b.ext
      intro i
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, h, Module.Basis.repr_self,
        Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single]
      change Finsupp.single i (1 : D) = Finsupp.single i (p 1)
      rw [map_one]
    intro m hm
    have hz := LinearMap.congr_fun he m
    rw [LinearMap.comp_apply, LinearMap.mem_ker.mp hm, map_zero] at hz
    rw [← b.linearCombination_repr m, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul ?_ Submodule.mem_top
    exact (DFunLike.congr_fun hz i).symm

namespace ModuleCat

variable {A D B : Type u} [CommRing A] [CommRing D] [CommRing B]

/-- A surjective module map whose kernel consists of multiples
by the kernel ideal of a quotient becomes invertible over that
quotient. Transport `LinearMap.ker_le_ideal_smul_top_iff_baseChange_quotient_injective`
along `surjectiveQuotientModuleIso` and use `LinearMap.baseChange_surjective`. -/
theorem isIso_extendScalars_map_of_surjective (f : A →+* B) (hf : Surjective f)
    {M N : ModuleCat.{u} A} (g : M ⟶ N) (hg : Surjective g)
    (hk : LinearMap.ker g.hom ≤ RingHom.ker f • ⊤) :
    IsIso ((extendScalars f).map g) := by
  let := f.toAlgebra
  let I := RingHom.ker f
  let e := (surjectiveQuotientModuleIso A B f hf).toLinearEquiv
  let t (V : ModuleCat.{u} A) := TensorProduct.congr e (LinearEquiv.refl A V)
  have hi := (LinearMap.ker_le_ideal_smul_top_iff_baseChange_quotient_injective I g.hom hg).mp hk
  rw [ConcreteCategory.isIso_iff_bijective]
  change Bijective (g.hom.baseChange B)
  refine ⟨?_, LinearMap.baseChange_surjective B (g := g.hom) hg⟩
  have h : ∀ z, g.hom.baseChange B (t M z) = t N (g.hom.baseChange (A ⧸ I) z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add _ _ h k =>
      erw [map_add, map_add, map_add, map_add, h, k]
      rfl
    | tmul _ _ => rfl
  rintro x y he
  obtain ⟨x, rfl⟩ := (t M).surjective x
  obtain ⟨y, rfl⟩ := (t M).surjective y
  rw [h, h] at he
  exact congrArg (t M) (hi ((t N).injective he))

/-- Suppose two surjective ring maps out of the same ring are
given, with the first factoring through the second. If a morphism
to a module over the second quotient matches the bases over the
source and the second quotient up to a unit, scalar extension to
the first quotient makes the morphism invertible. -/
theorem isIso_extendScalars_map_of_basis (f : A →+* B) (p : A →+* D)
    (hf : Surjective f) (hp : Surjective p) (hk : RingHom.ker p ≤ RingHom.ker f)
    {M : ModuleCat.{u} A} {N : ModuleCat.{u} D} (g : M ⟶ (restrictScalars p).obj N)
    {ι : Type*} (b : Module.Basis ι A M) (c : Module.Basis ι D N)
    (d : D) (hd : IsUnit d) (h : ∀ i, g (b i) = d • c i) :
    IsIso ((extendScalars f).map g) := by
  let v := (semilinearMapAddEquiv p M N).symm g
  obtain ⟨hs, ht⟩ := b.surjective_ker_le_of_map (hd.unit • c) v hp h
  exact isIso_extendScalars_map_of_surjective f hf g hs
    (ht.trans (Submodule.smul_mono_left hk))

/-- Restricting scalars along a surjection takes the multiples
by an ideal to the multiples by its preimage. This follows from
`Ideal.smul_restrictScalars` and `Ideal.map_comap_of_surjective`. -/
theorem mem_smul_top_restrictScalars (p : A →+* D) (hp : Surjective p)
    (N : ModuleCat.{u} D) (I : Ideal D) (x : (restrictScalars p).obj N) :
    x ∈ I.comap p • (⊤ : Submodule A ((restrictScalars p).obj N)) ↔
      (show N from x) ∈ I • (⊤ : Submodule D N) := by
  let := p.toAlgebra
  let := Module.compHom N p
  have : IsScalarTower A D N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have h := Ideal.smul_restrictScalars (I.comap p) (⊤ : Submodule D N)
  change (Ideal.map p (I.comap p) • (⊤ : Submodule D N)).restrictScalars A = _ at h
  rw [Ideal.map_comap_of_surjective p hp I, Submodule.restrictScalars_top] at h
  exact Iff.symm (SetLike.ext_iff.mp h x)

end ModuleCat
