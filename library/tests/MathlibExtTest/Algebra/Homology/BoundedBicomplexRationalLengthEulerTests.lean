/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Filtration.ModuleLength
import MathlibExt.Algebra.Homology.BoundedBicomplexLengthEuler
import MathlibExt.Algebra.Homology.VerticalHomologyComplex
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Ring.Rat
import Mathlib.Tactic

/-!
# A proper rational filtration and a nonzero bounded bicomplex Euler sum

The filtration of `ℚ²` is zero at negative stages, its first coordinate axis at
stage zero, and all of `ℚ²` from stage one. Its two actual consecutive-stage
cokernels have length one, and the general telescoping formula gives length two.

The bicomplex has only column zero, containing the chain complex
`ℚ² → ℚ` with the second-coordinate projection as its nonzero differential.
The native kernel fork computes its degree-one homology as `ℚ`; degree-zero
homology vanishes. The actual bounded-bicomplex Euler theorem gives `-1`, and
the total-homology length formulas give lengths zero and one in degrees zero
and one. Neither the homology computation nor the Euler value is an input.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex₂
open scoped BigOperators
open scoped ZeroObject

namespace BoundedBicomplexRationalLengthEulerTests

private abbrev C := ModuleCat.{0} ℚ
private abbrev Q : C := ModuleCat.of ℚ ℚ
private abbrev P : C := ModuleCat.of ℚ (ℚ × ℚ)

private def projection : P ⟶ Q := ModuleCat.ofHom (LinearMap.snd ℚ ℚ ℚ)
private def firstCoordinate : Q ⟶ P := ModuleCat.ofHom (LinearMap.inl ℚ ℚ ℚ)
private abbrev A := (LinearMap.snd ℚ ℚ ℚ).ker

private def firstAxisEquiv : A ≃ₗ[ℚ] ℚ where
  toFun x := x.1.1
  invFun x := ⟨(x, 0), by change (x, (0 : ℚ)).2 = 0; rfl⟩
  left_inv x := by
    have hx : x.1.2 = 0 := x.2
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact hx.symm
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem length_Q : Module.length ℚ Q = 1 := by
  change Module.length ℚ ℚ = 1
  simp only [Module.length_eq_one]

private theorem length_P : Module.length ℚ P = 2 := by
  change Module.length ℚ (ℚ × ℚ) = 2
  simp only [Module.length_prod, Module.length_eq_one]
  decide

private theorem length_A : Module.length ℚ A = 1 :=
  firstAxisEquiv.length_eq.trans length_Q

private def stage (i : EInt) : Submodule ℚ (ℚ × ℚ) :=
  if i < 0 then ⊥ else if i < 1 then A else ⊤

private theorem stage_mono {i j : EInt} (hij : i ≤ j) : stage i ≤ stage j := by
  by_cases hi : i < 0
  · simp [stage, hi]
  · by_cases hj : j < 0
    · exact False.elim (hi (lt_of_le_of_lt hij hj))
    · by_cases hi' : i < 1
      · by_cases hj' : j < 1 <;> simp [stage, hi, hj, hi', hj']
      · have hj' : ¬ j < 1 := fun h => hi' (lt_of_le_of_lt hij h)
        simp [stage, hi, hj, hi', hj']

private def F : CategoryTheory.Filtration P EInt where
  toMonoOver :=
    { obj i := by
        let inclusion : ModuleCat.of ℚ (stage i) ⟶ P := ModuleCat.ofHom (stage i).subtype
        have hmono : Mono inclusion := (ModuleCat.mono_iff_injective inclusion).2 (by
          change Function.Injective ((stage i).subtype)
          exact Submodule.subtype_injective (stage i))
        exact @MonoOver.mk C _ P (ModuleCat.of ℚ (stage i)) inclusion hmono
      map {i j} f := by
        let hij : stage i ≤ stage j := stage_mono (leOfHom f)
        refine MonoOver.homMk (ModuleCat.ofHom (Submodule.inclusion hij)) ?_
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        let x' : stage i := x
        change ((Submodule.inclusion hij x' : stage j) : ℚ × ℚ) = (x' : ℚ × ℚ)
        exact Submodule.coe_inclusion hij x'
      map_id _ := Subsingleton.elim _ _
      map_comp _ _ := Subsingleton.elim _ _ }

private def topEquiv : (⊤ : Submodule ℚ (ℚ × ℚ)) ≃ₗ[ℚ] (ℚ × ℚ) where
  toFun x := x.1
  invFun x := ⟨x, Submodule.mem_top⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem F_zero : IsZero (F.obj ((-1 : ℤ) : EInt)) := by
  change IsZero (ModuleCat.of ℚ (stage ((-1 : ℤ) : EInt)))
  have h : ((-1 : ℤ) : EInt) < 0 := by decide
  simpa only [stage, ite_eq_left h] using
    (ModuleCat.isZero_iff_subsingleton.mpr
      (inferInstance : Subsingleton (⊥ : Submodule ℚ (ℚ × ℚ))))

private theorem F_exhaustive : IsIso (F.ι.app ((1 : ℤ) : EInt)) := by
  change IsIso (ModuleCat.ofHom (stage ((1 : ℤ) : EInt)).subtype)
  have h : IsIso (ModuleCat.ofHom (⊤ : Submodule ℚ (ℚ × ℚ)).subtype) := by
    change IsIso topEquiv.toModuleIso.hom
    infer_instance
  have h₀ : ¬ WithBotTop.coe (1 : ℤ) < (0 : EInt) := by decide
  have h₁ : ¬ WithBotTop.coe (1 : ℤ) < (1 : EInt) := by decide
  have hs : stage (WithBotTop.coe (1 : ℤ)) = (⊤ : Submodule ℚ (ℚ × ℚ)) := by
    unfold stage
    exact (ite_eq_right h₀).trans (ite_eq_right h₁)
  exact (congrArg (fun M : Submodule ℚ (ℚ × ℚ) =>
    IsIso (ModuleCat.ofHom M.subtype : ModuleCat.of ℚ M ⟶ P)) hs).mpr h

private theorem F_length_zero : Module.length ℚ (F.obj ((0 : ℤ) : EInt)) = 1 := by
  change Module.length ℚ (stage ((0 : ℤ) : EInt)) = 1
  have h₀ : ¬ WithBotTop.coe (0 : ℤ) < (0 : EInt) := by decide
  have h₁ : WithBotTop.coe (0 : ℤ) < (1 : EInt) := by decide
  have hs : stage (WithBotTop.coe (0 : ℤ)) = A := by
    unfold stage
    exact (ite_eq_right h₀).trans (ite_eq_left h₁)
  exact (congrArg (fun M : Submodule ℚ (ℚ × ℚ) => Module.length ℚ M) hs).trans length_A

private theorem F_length_one : Module.length ℚ (F.obj ((1 : ℤ) : EInt)) = 2 := by
  let _ := F_exhaustive
  exact (asIso (F.ι.app ((1 : ℤ) : EInt))).toLinearEquiv.length_eq.trans length_P

private theorem F_length_neg_one : Module.length ℚ (F.obj ((-1 : ℤ) : EInt)) = 0 :=
  Module.length_eq_zero_iff.mpr (ModuleCat.isZero_iff_subsingleton.mp F_zero)

private theorem graded_zero_length :
    Module.length ℚ (cokernel (C := C) (F.moduleLengthStep 0)) = 1 := by
  let L : ℕ∞ := Module.length ℚ (cokernel (C := C) (F.moduleLengthStep 0))
  have h : Module.length ℚ (F.obj (WithBotTop.coe (0 : ℤ))) =
      Module.length ℚ (F.obj (WithBotTop.coe (-1 : ℤ))) + L :=
    F.moduleLengthStep_length 0
  exact (F_length_zero.symm.trans (h.trans
    ((congrArg (fun j : ℕ∞ => j + L) F_length_neg_one).trans (zero_add L)))).symm

private theorem graded_one_length :
    Module.length ℚ (cokernel (C := C) (F.moduleLengthStep 1)) = 1 := by
  let L : ℕ∞ := Module.length ℚ (cokernel (C := C) (F.moduleLengthStep 1))
  have hstage : Module.length ℚ (F.obj (WithBotTop.coe (1 : ℤ))) =
      Module.length ℚ (F.obj (WithBotTop.coe (0 : ℤ))) + L :=
    F.moduleLengthStep_length 1
  have h : (2 : ℕ∞) = 1 + L :=
    F_length_one.symm.trans (hstage.trans (congrArg (fun j : ℕ∞ => j + L) F_length_zero))
  have hfinite : L ≠ ⊤ :=
    (F.moduleLength_ne_top_iff 1 F_zero F_exhaustive).mp
      (by rw [length_P]; simp) 1 (by decide)
  have hn : (2 : ℕ∞).toNat = (1 : ℕ∞).toNat + L.toNat :=
    (congrArg ENat.toNat h).trans (ENat.toNat_add ENat.one_ne_top hfinite)
  change 2 = 1 + L.toNat at hn
  have hk : L.toNat = 1 := by omega
  exact (ENat.natCast_toNat hfinite).symm.trans
    ((congrArg (fun j : ℕ => (j : ℕ∞)) hk).trans ENat.natCast_one)

example : Module.length ℚ P = ∑ p ∈ Finset.range 2,
    Module.length ℚ (cokernel (C := C) (F.moduleLengthStep p)) :=
  F.moduleLength_eq_sum_cokernels 1 F_zero F_exhaustive

example : ∑ p ∈ Finset.range 2,
    (Module.length ℚ (cokernel (C := C) (F.moduleLengthStep p))).toNat = 2 := by
  norm_num [Finset.sum_range_succ, graded_zero_length, graded_one_length]

example : (Module.length ℚ P).toNat = ∑ p ∈ Finset.range 2,
    (Module.length ℚ (cokernel (C := C) (F.moduleLengthStep p))).toNat :=
  F.moduleLength_toNat_eq_sum 1 F_zero F_exhaustive
    ((F.moduleLength_ne_top_iff 1 F_zero F_exhaustive).mp (by rw [length_P]; simp))

example : ¬ IsIso (F.ι.app ((0 : ℤ) : EInt)) := by
  intro h
  let _ := h
  have he : Module.length ℚ (F.obj ((0 : ℤ) : EInt)) = Module.length ℚ P :=
    (asIso (F.ι.app ((0 : ℤ) : EInt))).toLinearEquiv.length_eq
  have hn : (1 : ℕ∞) = 2 := F_length_zero.symm.trans (he.trans length_P)
  exact (by decide : (1 : ℕ∞) ≠ 2) hn

private def rowX : ℕ → C
  | 0 => Q
  | 1 => P
  | _ + 2 => 0

private def rowD : ∀ n : ℕ, rowX (n + 1) ⟶ rowX n
  | 0 => projection
  | _ + 1 => 0

private def row : ChainComplex C ℕ :=
  ChainComplex.of rowX rowD (fun n => by
    cases n with
    | zero =>
      change (0 : (0 : C) ⟶ P) ≫ projection = 0
      exact zero_comp
    | succ n =>
      change (0 : rowX (n + 3) ⟶ rowX (n + 2)) ≫
        (0 : rowX (n + 2) ⟶ rowX (n + 1)) = 0
      exact zero_comp)

private theorem row_d_one_zero : row.d 1 0 = projection := by
  change ChainComplex.of.d rowX rowD (0 + 1) 0 = rowD 0
  exact ChainComplex.of_d rowX rowD 0

private theorem row_d_two_one : row.d 2 1 = 0 := by
  change ChainComplex.of.d rowX rowD (1 + 1) 1 = rowD 1
  exact ChainComplex.of_d rowX rowD 1

private def S₁ : ShortComplex C :=
  ShortComplex.mk (0 : (0 : C) ⟶ P) projection (by simp)

private def rowShortComplexOneIso : row.sc' 2 1 0 ≅ S₁ :=
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by
      change (𝟙 (0 : C)) ≫ (0 : (0 : C) ⟶ P) = row.d 2 1 ≫ 𝟙 P
      rw [row_d_two_one]
      exact (Category.id_comp (0 : (0 : C) ⟶ P)).trans
        (Category.comp_id (0 : (0 : C) ⟶ P)).symm)
    (by
      change (𝟙 P) ≫ projection = row.d 1 0 ≫ 𝟙 Q
      rw [row_d_one_zero]
      exact (Category.id_comp projection).trans (Category.comp_id projection).symm)

private def rowKernelData : S₁.HomologyData :=
  ShortComplex.HomologyData.ofIsLimitKernelFork S₁ rfl
    (KernelFork.ofι firstCoordinate (by apply ModuleCat.hom_ext; rfl))
    (ModuleCat.isLimitKernelFork firstCoordinate projection
      (by
        change Function.Exact (LinearMap.inl ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ)
        simp only [LinearMap.exact_iff, LinearMap.ker_snd])
      (by exact LinearMap.inl_injective))

private def rowHomologyOneIso : row.homology 1 ≅ Q :=
  row.homologyIsoSc' 2 1 0
    ((ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 2 1 from rfl))
    ((ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel 1 0 from rfl)) ≪≫
    ShortComplex.homologyMapIso rowShortComplexOneIso ≪≫ rowKernelData.left.homologyIso

private theorem rowHomologyZero : IsZero (row.homology 0) := by
  have hg : (row.sc' 1 0 0).g = 0 := by
    change row.d 0 0 = 0
    exact row.shape 0 0 (by decide)
  have hf : Epi (row.sc' 1 0 0).f := by
    change Epi (row.d 1 0)
    rw [row_d_one_zero]
    exact (ModuleCat.epi_iff_surjective projection).mpr LinearMap.snd_surjective
  have hex := ((row.sc' 1 0 0).exact_iff_epi hg).mpr hf
  exact ((row.exactAt_iff' 1 0 0
    ((ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 1 0 from rfl))
    ChainComplex.next_nat_zero).mpr hex).isZero_homology

private def K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ) where
  X p := if p = 0 then row else 0
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

private theorem term_bound (p q : ℕ) (h : 0 < p ∨ 1 < q) : IsZero ((K.X p).X q) := by
  by_cases hp : p = 0
  · subst p
    have hq : 1 < q := h.resolve_left (by omega)
    cases q with
    | zero => omega
    | succ q =>
      cases q with
      | zero => omega
      | succ q => simpa [K, row, rowX] using (isZero_zero C)
  · have hK : K.X p = (0 : ChainComplex C ℕ) := by
      change (if p = 0 then row else (0 : ChainComplex C ℕ)) = _
      exact ite_eq_right hp
    have hzero : IsZero ((0 : ChainComplex C ℕ).X q) :=
      (HomologicalComplex.eval C (ComplexShape.down ℕ) q).map_isZero
        (isZero_zero (ChainComplex C ℕ))
    exact (congrArg (fun J : ChainComplex C ℕ => IsZero (J.X q)) hK).mpr hzero

private theorem iterated_d_zero (p p' q : ℕ) :
    (K.verticalHomologyComplexOfShapes q).d p p' = 0 := by
  exact (K.verticalHomologyComplexOfShapes_d p p' q).trans
    (HomologicalComplex.homologyMap_zero (K.X p) (K.X p') q)

private def iteratedHomologyIso (p q : ℕ) :
    (K.verticalHomologyComplexOfShapes q).homology p ≅ (K.X p).homology q :=
  (ShortComplex.HomologyData.ofZeros ((K.verticalHomologyComplexOfShapes q).sc p)
    (iterated_d_zero _ _ q) (iterated_d_zero _ _ q)).left.homologyIso

private theorem iterated_zero : IsZero ((K.verticalHomologyComplexOfShapes 0).homology 0) :=
  rowHomologyZero.of_iso (iteratedHomologyIso 0 0)

private def iteratedOneIso : (K.verticalHomologyComplexOfShapes 1).homology 0 ≅ Q :=
  iteratedHomologyIso 0 1 ≪≫ rowHomologyOneIso

private theorem iterated_zero_length :
    Module.length ℚ ((K.verticalHomologyComplexOfShapes 0).homology 0) = 0 :=
  Module.length_eq_zero_iff.mpr (ModuleCat.isZero_iff_subsingleton.mp iterated_zero)

private theorem iterated_one_length :
    Module.length ℚ ((K.verticalHomologyComplexOfShapes 1).homology 0) = 1 :=
  iteratedOneIso.toLinearEquiv.length_eq.trans length_Q

private theorem iterated_finite (p : ℕ) (hp : p ≤ 0) (q : ℕ) (hq : q ≤ 1) :
    Module.length ℚ ((K.verticalHomologyComplexOfShapes q).homology p) ≠ ⊤ := by
  have hp' : p = 0 := by omega
  subst p
  have hq' : q = 0 ∨ q = 1 := by omega
  rcases hq' with rfl | rfl
  · rw [iterated_zero_length]
    simp
  · rw [iterated_one_length]
    simp

private def finiteData : HomologicalComplex.FiniteLengthHomologyData ℚ
    (K.total (ComplexShape.down ℕ)) :=
  K.boundedBicomplexFiniteLengthHomologyData 0 1 term_bound iterated_finite

private theorem euler_eq_neg_one :
    HomologicalComplex.finiteLengthEulerCharacteristic ℚ finiteData = -1 := by
  have h := K.boundedBicomplex_euler_eq_iterated 0 1 term_bound iterated_finite
  norm_num [Finset.sum_range_succ, iterated_zero_length, iterated_one_length] at h
  exact h

private theorem total_zero_length :
    Module.length ℚ ((K.total (ComplexShape.down ℕ)).homology 0) = 0 := by
  have hz := iterated_zero.of_iso (K.partialTotalSecondPageVerticalHorizontalHomologyIso 0 0)
  have hlen : Module.length ℚ
      (((K.partialTotalSpectralObject.spectralSequence
        CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat).page 2).X
          (0, 0)) = 0 :=
    Module.length_eq_zero_iff.mpr (ModuleCat.isZero_iff_subsingleton.mp hz)
  rw [K.horizontalTotalHomology_length_eq_stablePage 0]
  simpa using hlen

private theorem total_one_length :
    Module.length ℚ ((K.total (ComplexShape.down ℕ)).homology 1) = 1 := by
  have h := euler_eq_neg_one
  change (∑ j ∈ Finset.range 2, (-1 : ℤ) ^ j *
    (Module.length ℚ ((K.total (ComplexShape.down ℕ)).homology j)).toNat) = -1 at h
  let L : ℕ∞ := Module.length ℚ ((K.total (ComplexShape.down ℕ)).homology 1)
  have hsum : (∑ j ∈ Finset.range 2, (-1 : ℤ) ^ j *
      (Module.length ℚ ((K.total (ComplexShape.down ℕ)).homology j)).toNat) =
        (0 : ℤ) + (-1) * (L.toNat : ℤ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      total_zero_length, ENat.toNat_zero, Nat.cast_zero, mul_zero, pow_one, L]
  have hn : L.toNat = 1 := by
    have hscalar : (0 : ℤ) + (-1) * (L.toNat : ℤ) = -1 := hsum.symm.trans h
    omega
  have hfinite : L ≠ ⊤ := finiteData.length_ne_top 1 (by decide)
  exact (ENat.natCast_toNat hfinite).symm.trans
    ((congrArg (fun j : ℕ => (j : ℕ∞)) hn).trans ENat.natCast_one)

example : (K.X 0).d 1 0 = projection := row_d_one_zero

/-- The second-coordinate differential in the rational bicomplex is nonzero. -/
public theorem secondCoordinateProjection_ne_zero :
    (ModuleCat.ofHom (LinearMap.snd ℚ ℚ ℚ) :
      ModuleCat.of ℚ (ℚ × ℚ) ⟶ ModuleCat.of ℚ ℚ) ≠ 0 := by
  intro h
  have he := congrArg (fun f : P ⟶ Q => f.hom (0, 1)) h
  have hvalue : (1 : ℚ) = 0 := by
    change (LinearMap.snd ℚ ℚ ℚ) ((0 : ℚ), (1 : ℚ)) = (0 : ℚ) at he
    rw [LinearMap.snd_apply] at he
    exact he
  exact one_ne_zero hvalue

example : Module.length ℚ (row.homology 1) = 1 :=
  rowHomologyOneIso.toLinearEquiv.length_eq.trans length_Q

example : HomologicalComplex.finiteLengthEulerCharacteristic ℚ finiteData = -1 :=
  euler_eq_neg_one

example : HomologicalComplex.finiteLengthEulerCharacteristic ℚ finiteData ≠ 0 := by
  rw [euler_eq_neg_one]
  norm_num

example : HomologicalComplex.finiteLengthEulerCharacteristic ℚ finiteData ≠ 1 := by
  rw [euler_eq_neg_one]
  norm_num

example : Module.length ℚ ((K.total (ComplexShape.down ℕ)).homology 0) = 0 :=
  total_zero_length

example : Module.length ℚ ((K.total (ComplexShape.down ℕ)).homology 1) = 1 :=
  total_one_length

example : ¬ IsZero ((K.total (ComplexShape.down ℕ)).homology 1) := by
  intro h
  have hlen : Module.length ℚ ((K.total (ComplexShape.down ℕ)).homology 1) = 0 :=
    Module.length_eq_zero_iff.mpr (ModuleCat.isZero_iff_subsingleton.mp h)
  rw [total_one_length] at hlen
  exact one_ne_zero hlen

example : IsZero ((K.total (ComplexShape.down ℕ)).homology 2) :=
  finiteData.vanishes 2 (by decide)

end BoundedBicomplexRationalLengthEulerTests
