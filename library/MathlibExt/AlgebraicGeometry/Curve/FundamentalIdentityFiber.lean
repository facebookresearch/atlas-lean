/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_AlgebraicCurve_Place_sum_ramificationIndex_mul_inertiaDeg_fiberOver.lean`
and
`P2M/Sol/S_AlgebraicCurve_Place_sum_ramificationIndex_mul_inertiaDeg_fiberOver.lean`
(https://github.com/anthropics/fermats-last-theorem):
Compared with the source files at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`.
Copyright 2026 Anthropic, PBC
Licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0).
The upstream NOTICE also credits:
Mathlib — https://github.com/leanprover-community/mathlib4
Copyright (c) the respective Mathlib authors, as recorded in the headers of the
Mathlib source files.
Released under the Apache License, Version 2.0.
The source is machine-generated proof code built around a proof-extraction
framework; the statements and proofs are reused here with that machinery
removed and the names restated in Mathlib style.
-/

module

public import MathlibExt.AlgebraicGeometry.Curve.PlacesOverDVR
import Mathlib.RingTheory.RamificationInertia.Basic
import MathlibExt.AlgebraicGeometry.Curve.PlaceExtension

/-!
# The fundamental identity over a Dedekind base

This file proves the fundamental identity `∑ e(w | v) f(w | v) = [F' : F]` for the places `w` of a
finite separable extension `F'` lying over a place `v` of `F`, where the places over `v` are
described through the integral closure of the valuation ring of `v`.

## Main statement

* `AlgebraicCurve.Place.sum_ramificationIndex_mul_inertiaDeg_fiberOver`
-/

open IsDedekindDomain AlgebraicCurve AlgebraicCurve.Place

/-- The fundamental identity `∑ e(w | v) f(w | v) = [F' : F]` over the places of `F'` described
through the integral closure of the valuation ring of `v`. -/
public theorem _root_.AlgebraicCurve.Place.sum_ramificationIndex_mul_inertiaDeg_fiberOver
    {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
    [Algebra F F'] [IsScalarTower K F F'] [FiniteDimensional F F'] [Algebra.IsSeparable F F']
    (v : Place K F) :
    ∑ w ∈ v.fiberOver F',
        (w.ramificationIndex F : ℤ) * (w.inertiaDeg F : ℤ) = (Module.finrank F F' : ℤ) := by
  classical
  let p := IsLocalRing.maximalIdeal v.toValuationSubring
  let := Fintype.ofFinite (p.primesOver (integralClosureAt F' v))
  rw [← IsIntegralClosure.rank v.toValuationSubring F F' (integralClosureAt F' v),
    ← Ideal.sum_ramification_inertia_eq_finrank p (integralClosureAt F' v)]
  push_cast
  refine Finset.sum_bij (fun w hw =>
    let P := fiberCenter F' v ((mem_fiberOver v).mp hw)
    ⟨P.asIdeal, P.isPrime, fiberCenter_liesOver ((mem_fiberOver v).mp hw)⟩) ?_ ?_ ?_ ?_
  · exact fun _ _ => Finset.mem_univ _
  · intro w hw w' hw' h
    exact eq_of_fiberCenter_eq ((mem_fiberOver v).mp hw) ((mem_fiberOver v).mp hw')
      (HeightOneSpectrum.ext (congrArg Subtype.val h))
  · intro P _
    let Q : HeightOneSpectrum (integralClosureAt F' v) :=
      ⟨P.1, P.2.1, Ideal.ne_bot_of_mem_primesOver (maximalIdeal_ne_bot v) P.2⟩
    refine ⟨placeOfPrime Q, (mem_fiberOver v).mpr (restrict_placeOfPrime Q), ?_⟩
    exact Subtype.ext (congrArg HeightOneSpectrum.asIdeal (fiberCenter_placeOfPrime Q))
  · intro w hw
    have h := (mem_fiberOver v).mp hw
    have := fiberCenter_liesOver h
    rw [ramificationIndex_eq_ramificationIdx_fiberCenter v h,
      Ideal.ramificationIdx'_eq_ramificationIdx _ _ (maximalIdeal_ne_bot v),
      inertiaDeg_eq_inertiaDeg_fiberCenter v h]
