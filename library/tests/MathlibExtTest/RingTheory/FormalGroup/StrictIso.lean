/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.ZMod.Basic
import MathlibExt.RingTheory.FormalGroup.StrictIso

open FormalGroup

-- An importing module can recover the original law homomorphism from the ordinary isomorphism.
example {R : Type*} [CommRing R] {F G : FormalGroup R} (u : StrictIso F G) :
    u.toLawIso.toLawHom = u.toLawHom :=
  rfl

-- Transport the additive law by a genuinely nonlinear normalized coordinate in characteristic two.
example : ∃ (G : FormalGroup (ZMod 2)) (u : StrictIso 𝔾ₐ G),
    u.series.coeff 2 = 1 ∧ u.symm.series.coeff 1 = 1 ∧
      u.series.subst u.symm.series = PowerSeries.X ∧
      u.symm.series.subst u.series = PowerSeries.X := by
  let x : PowerSeries (ZMod 2) := PowerSeries.X
  have h₀ : PowerSeries.constantCoeff (x + x ^ 2) = 0 := by simp [x]
  have h₁ : PowerSeries.coeff 1 (x + x ^ 2) = 1 := by
    simp [x, PowerSeries.coeff_X_pow]
  obtain ⟨G, ⟨ψ, hψ⟩, _, _⟩ :=
    exists_lawIso_series_eq_of_isUnit_coeff_one (𝔾ₐ (R := ZMod 2)) (x + x ^ 2) h₀
      (h₁ ▸ isUnit_one)
  let u : StrictIso 𝔾ₐ G :=
    { toLawHom := ψ.toLawHom
      coeff_one := hψ ▸ h₁ }
  refine ⟨G, u, ?_, u.symm.coeff_one, u.subst_symm, u.symm_subst⟩
  change ψ.series.coeff 2 = 1
  rw [hψ]
  simp [x, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]

example {R : Type*} [CommRing R] {F G : FormalGroup R} (u : StrictIso F G) :
    PowerSeries.subst G.toPowerSeries u.symm.series =
      MvPowerSeries.subst ![LawHom.substX 0 u.symm.series, LawHom.substX 1 u.symm.series]
        F.toPowerSeries :=
  u.symm.comm
