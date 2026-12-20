/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

/-!
# New cycles after reduction from integers to integers modulo nine

The short complex has zero incoming differential and outgoing multiplication by
three. Over the integers its cycles are zero. After reduction modulo nine the
element three is a nonzero cycle and hence a nonzero homology class. The actual
coefficient square commutes, so this distinguishes coefficient cycle preservation
from the epimorphism of mapped cycles onto mapped-layer homology.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace RowCycleIntegralModNineLoss

/-- The integral row has outgoing differential multiplication by three.

The short complex is \(\mathbb Z\xrightarrow{0}\mathbb Z
\xrightarrow{3}\mathbb Z\). -/
def integralRow : ShortComplex (ModuleCat ℤ) :=
  ShortComplex.moduleCatMk (0 : ℤ →ₗ[ℤ] ℤ)
    (LinearMap.mulLeft ℤ (3 : ℤ)) (by exact LinearMap.comp_zero _)

/-- The reduced row has the same literal differential modulo nine.

It is \(\mathbb Z/9\xrightarrow{0}\mathbb Z/9
\xrightarrow{3}\mathbb Z/9\), regarded as a complex of integer modules. -/
def reducedRow : ShortComplex (ModuleCat ℤ) :=
  ShortComplex.moduleCatMk (0 : ZMod 9 →ₗ[ℤ] ZMod 9)
    (LinearMap.mulLeft ℤ (3 : ZMod 9)) (by ext x; simp)

/-- Integer reduction is the native additive map, regarded as an integer-linear map.

The coefficient map is \(n\mapsto n\bmod 9\). -/
def reductionLinear : ℤ →ₗ[ℤ] ZMod 9 :=
  (Int.castAddHom (ZMod 9)).toIntLinearMap

/-- Reduction commutes with the literal multiplication-by-three differential.

The equation is \(\overline{3n}=3\overline n\). -/
theorem reduction_outgoing (n : ℤ) :
    reductionLinear (3 * n) = (3 : ZMod 9) * reductionLinear n := by
  change ((3 * n : ℤ) : ZMod 9) = (3 : ZMod 9) * (n : ZMod 9)
  simp only [Int.cast_mul, Int.cast_ofNat]

/-- The actual coefficient map gives a morphism between the two short complexes.

All three components are reduction modulo nine; its two squares are earned from
the zero incoming map and the preceding outgoing-differential equation. -/
def reductionSquare : integralRow ⟶ reducedRow :=
  ShortComplex.homMk (ModuleCat.ofHom reductionLinear) (ModuleCat.ofHom reductionLinear)
    (ModuleCat.ofHom reductionLinear)
    (by
      change ModuleCat.ofHom reductionLinear ≫ 0 = 0 ≫ ModuleCat.ofHom reductionLinear
      simp only [comp_zero, zero_comp])
    (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext_ring
      exact (reduction_outgoing (1 : ℤ)).symm)

/-- The element three is an actual cycle of the reduced outgoing map.

It satisfies \(3\cdot3=0\) in \(\mathbb Z/9\). -/
theorem three_cycle : reducedRow.g (3 : ZMod 9) = 0 := by
  change (3 : ZMod 9) * 3 = 0
  decide

/-- The reduced cycle three is nonzero.

Thus \(3\ne0\) in \(\mathbb Z/9\). -/
theorem three_ne_zero : (3 : ZMod 9) ≠ 0 := by decide

/-- Every integral cycle of multiplication by three is zero.

The equation \(3n=0\) in \(\mathbb Z\) forces \(n=0\). -/
theorem integral_cycle_zero (n : ℤ) (h : integralRow.g n = 0) : n = 0 := by
  change (3 : ℤ) * n = 0 at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

/-- The actual coefficient map on cycle objects misses the reduced cycle three.

There is no \(z\in Z(\mathbb Z,3)\) whose image has underlying value three. -/
theorem three_not_image_of_cycles :
    ¬ ∃ z : integralRow.cycles,
      reducedRow.iCycles (ShortComplex.cyclesMap reductionSquare z) = (3 : ZMod 9) := by
  rintro ⟨z, hz⟩
  have hc : integralRow.g (integralRow.iCycles z) = 0 := by
    simpa only [ModuleCat.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] using
      congrArg (fun f : integralRow.cycles ⟶ integralRow.X₃ => f z)
        integralRow.iCycles_g
  have hzero := integral_cycle_zero (integralRow.iCycles z) hc
  have hn := ShortComplex.cyclesMap_i reductionSquare
  have hv := congrArg (fun f : integralRow.cycles ⟶ reducedRow.X₂ => f z) hn
  change reducedRow.iCycles (ShortComplex.cyclesMap reductionSquare z) =
    reductionLinear (integralRow.iCycles z) at hv
  rw [hzero, map_zero] at hv
  exact three_ne_zero (hz.symm.trans hv)

/-- The native module-cycle chart gives the concrete cycle whose value is three.

The element is obtained from \(3\in\ker(3:\mathbb Z/9\to\mathbb Z/9)\)
by the inverse of the canonical module-cycle isomorphism. -/
noncomputable def threeCycle : reducedRow.cycles :=
  reducedRow.moduleCatCyclesIso.inv ⟨(3 : ZMod 9), three_cycle⟩

/-- The concrete reduced cycle has underlying value three.

Its inclusion into the middle term is exactly \(3\). -/
theorem threeCycle_value : reducedRow.iCycles threeCycle = (3 : ZMod 9) := by
  simpa only [threeCycle] using
    reducedRow.moduleCatCyclesIso_inv_iCycles_apply ⟨(3 : ZMod 9), three_cycle⟩

/-- The actual cycle map of the coefficient square is not an epimorphism.

If it were surjective, the reduced cycle three would have an integral preimage,
contradicting the literal multiplication-by-three calculation. -/
theorem reduction_cyclesMap_not_epi : ¬ Epi (ShortComplex.cyclesMap reductionSquare) := by
  intro h
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective _).mp h threeCycle
  apply three_not_image_of_cycles
  exact ⟨z, (congrArg reducedRow.iCycles hz).trans threeCycle_value⟩

/-- The reduced cycle three gives a nonzero native homology class.

The incoming differential is zero, so the native class map is an isomorphism and
cannot kill the nonzero cycle three. -/
theorem three_homologyClass_ne_zero : reducedRow.homologyπ threeCycle ≠ 0 := by
  haveI := reducedRow.isIso_homologyπ (by rfl : reducedRow.f = 0)
  have hinj := (ModuleCat.mono_iff_injective reducedRow.homologyπ).mp
    (inferInstance : Mono reducedRow.homologyπ)
  intro h
  have hz : threeCycle = 0 := hinj (h.trans (map_zero reducedRow.homologyπ.hom).symm)
  have hv := threeCycle_value
  rw [hz, map_zero] at hv
  exact three_ne_zero hv.symm

end RowCycleIntegralModNineLoss
