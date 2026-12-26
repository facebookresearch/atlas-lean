/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.LocalRing.AdicCompleteDomain
import Mathlib.RingTheory.AdicCompletion.Topology
public import Mathlib.NumberTheory.Padics.PadicIntegers

/-- A finite domain algebra over `ℤ_[p]` is local; here the algebra is `ℤ_[p]` itself. -/
example (p : ℕ) [Fact p.Prime] : IsLocalRing ℤ_[p] :=
  IsLocalRing.of_isDomain_of_module_finite_of_isAdicComplete (R := ℤ_[p]) (S := ℤ_[p])

universe u v

/-- The local-ring criterion allows the base and algebra to be in independent universes. -/
example {R : Type u} {S : Type v} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S] : IsLocalRing S :=
  IsLocalRing.of_isDomain_of_module_finite_of_isAdicComplete (R := R) (S := S)

/-- The local-ring criterion applies across concrete universes. -/
example (p : ℕ) [Fact p.Prime] : IsLocalRing (ULift.{1} ℤ_[p]) := by
  let hcancel : IsCancelMulZero (ULift.{1} ℤ_[p]) :=
    Function.Injective.isCancelMulZero ULift.down ULift.down_injective rfl (fun _ _ ↦ rfl)
  let hdomain : IsDomain (ULift.{1} ℤ_[p]) :=
    { toIsCancelMulZero := hcancel, toNontrivial := inferInstance }
  exact
    IsLocalRing.of_isDomain_of_module_finite_of_isAdicComplete
      (R := ℤ_[p]) (S := ULift.{1} ℤ_[p])

/-- The local-ring criterion applies to a genuine higher-universe ring. -/
example (p : ℕ) [Fact p.Prime] : IsLocalRing (ULift.{1} ℤ_[p]) := by
  let e : ℤ_[p] ≃+* ULift.{1} ℤ_[p] := ULift.ringEquiv.symm
  letI : IsNoetherianRing (ULift.{1} ℤ_[p]) := isNoetherianRing_of_ringEquiv ℤ_[p] e
  letI : IsLocalRing (ULift.{1} ℤ_[p]) := e.isLocalRing
  let hcancel : IsCancelMulZero (ULift.{1} ℤ_[p]) :=
    Function.Injective.isCancelMulZero ULift.down ULift.down_injective rfl (fun _ _ => rfl)
  letI : IsDomain (ULift.{1} ℤ_[p]) :=
    { toIsCancelMulZero := hcancel, toNontrivial := inferInstance }
  let I : Ideal ℤ_[p] := IsLocalRing.maximalIdeal ℤ_[p]
  have hbase : IsAdicComplete I ℤ_[p] :=
    inferInstanceAs (IsAdicComplete (IsLocalRing.maximalIdeal ℤ_[p]) ℤ_[p])
  have hcomplete : IsAdicComplete (I.map e.toRingHom) (ULift.{1} ℤ_[p]) :=
    (IsAdicComplete.congr_ringEquiv I e).mpr hbase
  have hI : I.map e.toRingHom = IsLocalRing.maximalIdeal (ULift.{1} ℤ_[p]) :=
    IsLocalRing.map_ringEquiv_maximalIdeal e
  letI : IsAdicComplete (IsLocalRing.maximalIdeal (ULift.{1} ℤ_[p])) (ULift.{1} ℤ_[p]) :=
    hI ▸ hcomplete
  exact
    IsLocalRing.of_isDomain_of_module_finite_of_isAdicComplete
      (R := ULift.{1} ℤ_[p]) (S := ULift.{1} ℤ_[p])
