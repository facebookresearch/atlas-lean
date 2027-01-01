/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.EqualCharacteristicCoefficientModels
public import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.Algebra.Order.Archimedean.Submonoid
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Valuation.RankOne
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology

/-!
# Laurent-series fields over finite fields are nonarchimedean local fields

For a prime `p` and a finite field `k` of characteristic `p`, the Laurent-series
field `k((t))`, with the valuative relation of its `t`-adic valuation, is a
nonarchimedean local field.

Source: Fargues--Scholze, arXiv:2102.13459v4, Definition I.2.2 and Section II.1.
The native Laurent-series valuation and completeness results are reused from
pinned Mathlib.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.EqualCharacteristicFFModels

open MathlibExt.AlgebraicGeometry.EqualCharacteristicCoefficientModels
open Valued.integer
open scoped WithZero

-- The t-adic valuation has rank one.
private instance rankOne_valued (k : Type) [Field k] :
    (Valued.v : Valuation (CoefficientField k) ℤᵐ⁰).RankOne := by
  haveI : (Valued.v : Valuation (CoefficientField k) ℤᵐ⁰).IsNontrivial := by
    rw [LaurentSeries.valuation_def]
    infer_instance
  exact (Valuation.nonempty_rankOne_iff_mulArchimedean.mpr inferInstance).some

-- The integer ring is a domain, transported from power series.
private instance isDomain_integers (k : Type) [Field k] : IsDomain (Integers k) :=
  MulEquiv.isDomain _ (integerEquiv k).symm.toMulEquiv

-- The integer ring is a DVR, transported from power series.
private instance dvr_integers (k : Type) [Field k] : IsDiscreteValuationRing (Integers k) :=
  IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing (integerEquiv k)

-- The residue field is finite: it is isomorphic to the finite coefficient field.
private theorem finite_residue (k : Type) [Field k] [Finite k] :
    Finite (Valued.ResidueField (CoefficientField k)) :=
  let e := (IsLocalRing.ResidueField.mapEquiv (integerEquiv k)).symm.trans
    PowerSeries.residueFieldOfPowerSeries
  (e.toEquiv.finite_iff).mpr inferInstance

-- The Valued topology is the valuative topology for the t-adic relation.
private theorem valuativeTopology (k : Type) [Field k] :
    @IsValuativeTopology (CoefficientField k) _ (valuativeRelation k) _ := by
  let _ := valuativeRelation k
  exact IsValuativeTopology.of_mem_nhds_zero_iff_vle
    (Valued.v : Valuation (CoefficientField k) ℤᵐ⁰) (fun {s} ↦ Valued.mem_nhds_zero)

-- The statement keeps the `[Fintype k]` binder of the wanted statement; only `Finite k` is used.
set_option linter.unusedFintypeInType false in
/-- For a prime $p$ and a finite field $k$ of characteristic $p$, the Laurent-series field $k((t))$,
with the valuative relation of its $t$-adic valuation, is a nonarchimedean local field. -/
public theorem laurentSeriesLocalField
    (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Fintype k] :
    letI := valuativeRelation k
    IsNonarchimedeanLocalField (CoefficientField k) := by
  let _ := valuativeRelation k
  have _ := valuativeTopology k
  let _ := Valued.toNormedField (CoefficientField k) ℤᵐ⁰
  have _ : ProperSpace (CoefficientField k) :=
    properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField.mpr
      ⟨inferInstance, dvr_integers k, finite_residue k⟩
  have _ := (ValuativeRel.isNontrivial_iff_isNontrivial
    (Valued.v : Valuation (CoefficientField k) ℤᵐ⁰)).mpr inferInstance
  exact ⟨⟩

end WantedExt.AlgebraicGeometry.EqualCharacteristicFFModels
