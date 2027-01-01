/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import MathlibExt.RingTheory.Length.AnnihilatorQuotient
import MathlibExt.CategoryTheory.Abelian.LeftDerived.Linear
import MathlibExt.CategoryTheory.Abelian.LeftDerived.LongExact
import Mathlib.Algebra.Category.ModuleCat.Ext.DimensionShifting
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Length and vanishing for the derived tensor product of modules

All dimension shifts take place in the second variable of `CategoryTheory.Tor`.
For vanishing above a projective dimension bound, each inductive step uses
a projective presentation and lowers the bound on the kernel by one.
For finiteness over a noetherian ring, finite free covers of finite modules
have finite kernels.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

public section

namespace ModuleCat

variable {R : Type} [CommRing R] (M N : ModuleCat.{0} R)

/-- For modules over a commutative ring, all in `Type`, Tor vanishes in every degree
above a natural projective dimension bound for its second argument. This uses
`LeftDerivedDelta.LDexact_C` for the shift. -/
theorem isZero_Tor_of_hasProjectiveDimensionLE (d n : ℕ) [HasProjectiveDimensionLE N d]
    (hn : d < n) : IsZero (((Tor (ModuleCat.{0} R) n).obj M).obj N) := by
  let F := (tensoringLeft (ModuleCat.{0} R)).obj M
  change IsZero ((F.leftDerived n).obj N)
  induction d generalizing n N with
  | zero =>
    have : Projective N := (projective_iff_hasProjectiveDimensionLE_zero _).mpr ‹_›
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact F.isZero_leftDerived_obj_projective_succ n N
  | succ d ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hn)
    let S := N.projectiveShortComplex
    have hS : S.ShortExact := N.shortExact_projectiveShortComplex
    have : HasProjectiveDimensionLE S.X₁ d :=
      (hS.hasProjectiveDimensionLT_X₃_iff d inferInstance).mp ‹_›
    obtain ⟨_, he⟩ := LeftDerivedDelta.LDexact_C F m S hS
    exact he.isZero_of_both_isZero (F.isZero_leftDerived_obj_projective_succ m S.X₂)
      (ih S.X₁ m (Nat.lt_of_succ_lt_succ hn))

/-- For two finite modules over a commutative noetherian ring, all in `Type`, every
Tor module is finite. The proof uses `LeftDerivedDelta.LDexact_C` with finite free
presentations. -/
theorem finite_Tor [IsNoetherianRing R] [Module.Finite R M] [Module.Finite R N] (n : ℕ) :
    Module.Finite R (((Tor (ModuleCat.{0} R) n).obj M).obj N) := by
  let F := (tensoringLeft (ModuleCat.{0} R)).obj M
  change Module.Finite R ((F.leftDerived n).obj N)
  induction n generalizing N with
  | zero =>
    have : Module.Finite R (F.obj N) := inferInstanceAs (Module.Finite R (TensorProduct R M N))
    have : PreservesFiniteColimits F := inferInstanceAs (PreservesFiniteColimits (tensorLeft M))
    exact Module.Finite.of_surjective (F.leftDerivedZeroIsoSelf.inv.app N).hom
      ((epi_iff_surjective _).mp inferInstance)
  | succ n ih =>
    obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' R N
    let S := f.shortComplexKer
    have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer hf
    have : Projective S.X₂ := inferInstanceAs (Projective (ModuleCat.of R (Fin m → R)))
    have : Module.Finite R S.X₁ := inferInstanceAs (Module.Finite R (LinearMap.ker f))
    have := ih S.X₁
    obtain ⟨_, he⟩ := LeftDerivedDelta.LDexact_C F n S hS
    have hδ := he.mono_g ((F.isZero_leftDerived_obj_projective_succ n S.X₂).eq_of_src _ _)
    exact Module.Finite.of_injective (LeftDerivedDelta.LDdelta F n S hS).hom
      ((mono_iff_injective _).mp hδ)

/-- For two modules over a commutative ring, all in `Type`, the sum of the module
annihilators kills Tor in every degree. The scalar actions on the two factors use
`NatTrans.leftDerived_smul` and `Functor.leftDerived_linear`, respectively. -/
theorem sup_annihilator_le_annihilator_Tor (n : ℕ) :
    Module.annihilator R M ⊔ Module.annihilator R N ≤
      Module.annihilator R (((Tor (ModuleCat.{0} R) n).obj M).obj N) := by
  let F := (tensoringLeft (ModuleCat.{0} R)).obj M
  change _ ≤ Module.annihilator R ((F.leftDerived n).obj N)
  apply sup_le
  · intro r hr
    have hrM : r • 𝟙 M = 0 := by
      ext x
      exact Module.mem_annihilator.mp hr x
    have hrF : r • 𝟙 F = 0 := by
      ext X : 2
      change r • 𝟙 (M ⊗ X) = 0
      rw [← id_whiskerRight, ← MonoidalLinear.smul_whiskerRight, hrM,
        MonoidalPreadditive.zero_whiskerRight]
    have h := NatTrans.leftDerived_smul R r (𝟙 F) n
    rw [hrF, NatTrans.leftDerived_zero, NatTrans.leftDerived_id] at h
    exact Module.mem_annihilator.mpr fun x ↦ DFunLike.congr_fun
      (congrArg Hom.hom (congr_app h.symm N)) x
  · intro r hr
    have hrN : r • 𝟙 N = 0 := by
      ext x
      exact Module.mem_annihilator.mp hr x
    have h := (F.leftDerived n).map_smul r (𝟙 N)
    rw [hrN, Functor.map_zero, CategoryTheory.Functor.map_id] at h
    exact Module.mem_annihilator.mpr fun x ↦ DFunLike.congr_fun (congrArg Hom.hom h.symm) x

/-- For two finite modules over a commutative noetherian ring, all in `Type`, if each
prime containing both annihilators is maximal, Tor has finite length in every degree. This applies
`Module.length_ne_top_of_forall_isMaximal_mem_support` to the common support. -/
theorem length_Tor_ne_top [IsNoetherianRing R] [Module.Finite R M] [Module.Finite R N]
    (h : ∀ p : PrimeSpectrum R, Module.annihilator R M ≤ p.asIdeal →
      Module.annihilator R N ≤ p.asIdeal → p.asIdeal.IsMaximal) (n : ℕ) :
    Module.length R (((Tor (ModuleCat.{0} R) n).obj M).obj N) ≠ ⊤ := by
  have := finite_Tor M N n
  apply Module.length_ne_top_of_forall_isMaximal_mem_support
  intro p hp
  have hle := (sup_annihilator_le_annihilator_Tor M N n).trans
    (Module.annihilator_le_of_mem_support hp)
  exact h p (le_sup_left.trans hle) (le_sup_right.trans hle)

end ModuleCat
