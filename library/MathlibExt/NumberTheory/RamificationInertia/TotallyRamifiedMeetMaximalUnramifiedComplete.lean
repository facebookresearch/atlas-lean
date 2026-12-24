/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.AdicCompletion.Basic
public import MathlibExt.NumberTheory.RamificationInertia.TotallyRamifiedMeetMaximalUnramified
public import MathlibExt.RingTheory.DiscreteValuationRing.IntegralClosureComplete
import MathlibExt.RingTheory.IntegralClosure.DVR

/-!
# Totally ramified extensions of complete fields meet the maximal unramified one in the base

Let `A` be a discrete valuation ring, complete for its maximal ideal, with fraction field `K`, and
`Ks` a separable closure of `K`. A finite, totally ramified intermediate field `L` of `Ks / K`
meets the maximal unramified subextension of `Ks / K` relative to `A` in `K`
(`IntermediateField.inf_maximalUnramifiedSubextension_eq_bot_of_isAdicComplete`).

This is the general
`IntermediateField.inf_maximalUnramifiedSubextension_eq_bot_of_ramificationIdx_eq_finrank`:
its hypotheses, that the integral closure of `A` in every finite intermediate field is a discrete
valuation ring and a finite `A`-module, hold here by
`integralClosure.finite_and_isDiscreteValuationRing_and_isAdicComplete_maximalIdeal`.

## Main results

* `IntermediateField.inf_maximalUnramifiedSubextension_eq_bot_of_isAdicComplete`.

## References

* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft
  (PDF of 2022-05-26): §1.4.1, proof of Lemma 1.84, p. 33.
-/

@[expose] public section

open IsLocalRing

namespace IntermediateField

variable {A K Ks : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A]
  [Field K] [Field Ks] [Algebra A K] [IsFractionRing A K]
  [Algebra K Ks] [IsSepClosure K Ks] [Algebra A Ks] [IsScalarTower A K Ks]

/-- **A totally ramified extension meets the maximal unramified extension in the base.** Let `A`
be a discrete valuation ring, complete for its maximal ideal, with fraction field `K`, and `Ks` a
separable closure of `K`. Let `L` be an intermediate field of `Ks / K` with `L / K` finite and
totally ramified: the ramification index over `A` of the maximal ideal of the integral closure of
`A` in `L`, a local ring by `IsIntegralClosure.isLocalRing_of_isAdicComplete`, is `[L : K]`. Then
`L` meets the maximal unramified subextension of `Ks / K` relative to `A` in `K`.

It follows from
`IntermediateField.inf_maximalUnramifiedSubextension_eq_bot_of_ramificationIdx_eq_finrank`, whose
hypotheses on the integral closures of `A` in the finite intermediate fields hold by
`integralClosure.finite_and_isDiscreteValuationRing_and_isAdicComplete_maximalIdeal`.

Source: J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft
(PDF of 2022-05-26), §1.4.1, proof of Lemma 1.84, p. 33, states for `L / K` Galois that `L` and
the maximal unramified extension of `K` inside `Ks` are linearly disjoint over `K`. The meet in
`K` for every finite totally ramified `L` is derived here. -/
theorem inf_maximalUnramifiedSubextension_eq_bot_of_isAdicComplete
    {L : IntermediateField K Ks} [FiniteDimensional K L]
    (hL : letI : IsLocalRing (integralClosure A L) :=
        IsIntegralClosure.isLocalRing_of_isAdicComplete A K L (integralClosure A L)
      (maximalIdeal (integralClosure A L)).ramificationIdx A = Module.finrank K L) :
    L ⊓ maximalUnramifiedSubextension A K Ks = ⊥ :=
  inf_maximalUnramifiedSubextension_eq_bot_of_ramificationIdx_eq_finrank
    (fun E _ => (integralClosure.finite_and_isDiscreteValuationRing_and_isAdicComplete_maximalIdeal
      A K E).2.choose)
    (fun E _ => (integralClosure.finite_and_isDiscreteValuationRing_and_isAdicComplete_maximalIdeal
      A K E).1)
    hL

end IntermediateField
