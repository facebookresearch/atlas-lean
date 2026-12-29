/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.OrbitSeries.ScalarQuotients

open MathlibExt.OrbitSeries

-- The two-coefficient bound also applies at exponent one and with a unit as second scalar.
example {k A : Type*} [Field k] [CommRing A] [IsDomain A] [Algebra k A] [IsNoetherianRing A]
    {H : ℕ → Submodule k A} (h : ScalarData H 1) (ind : iSupIndep H)
    (act : SetLike.GradedSMul H H) : PoleJet (hilbert H - hilbert H) 1 0 0 := by
  have hs : Sends (1 : A) 0 H H := by intro m v hv; simpa using hv
  exact h.negligible ind h.fin le_rfl act act h.one one_ne_zero hs h.one one_ne_zero hs
    fun _ _ => one_dvd _
