/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Conservation of wave crests and transport of wavenumber

Mixed phase derivatives give a local conservation law for wave crests.

## i. Overview

Write `p = (x, t)` for position and time. The spatial derivative of the phase gives the
wavenumber `k`. Its negative time derivative gives the absolute angular frequency `ω`.
Symmetry of the second derivative makes these fields satisfy `∂ₜk + ∂ₓω = 0`.

For a local dispersion law `ω(p) = Ω(k(p), p)`, differentiating the frequency field
in space varies both the wavenumber and the explicit position argument. The first
contribution gives the laboratory-frame transport velocity. The second gives the
forcing in the wavenumber equation.

## ii. Key results

- `crest_conservation` proves the phase compatibility identity on an open set.
- `dispersion_chain_rule` distinguishes the two spatial derivatives in the dispersion law.
- `wavenumber_transport` combines both identities for a time-dependent medium.

## iii. Table of contents

- A. Phase derivatives and conservation of crests
- B. Local dispersion and transport

## iv. References

- [T. Halsne et al., *Ocean wave tracing v.1* (§2.1, Eqs. (3)–(8), pp. 6516–6517)][halsne2023ocean]
-/

namespace PhyslibExt.Waves.WaveCrests

open Filter Topology

/-! ## A. Phase derivatives and conservation of crests -/

/-- The local wavenumber is the position derivative of the phase at fixed time.

Source: [T. Halsne et al., *Ocean wave tracing v.1*
(§2.1, text following Eq. (3), p. 6516)][halsne2023ocean]. -/
@[expose] public noncomputable def wavenumber (θ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ θ p (1, 0)

/-- The absolute angular frequency is the negative time derivative of the phase at fixed
position in the laboratory frame.

Source: [T. Halsne et al., *Ocean wave tracing v.1*
(§2.1, text preceding Eq. (4), p. 6517)][halsne2023ocean]. -/
@[expose] public noncomputable def angularFrequency (θ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -fderiv ℝ θ p (0, 1)

private lemma phase_partial_hasFDerivAt {θ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hθ : ContDiffAt ℝ 2 θ p) (u : ℝ × ℝ) :
    HasFDerivAt (fun y => fderiv ℝ θ y u)
      ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ θ) p)) p := by
  have hd : DifferentiableAt ℝ (fderiv ℝ θ) p :=
    (hθ.fderiv_right (m := 1) (le_of_eq one_add_one_eq_two)).differentiableAt one_ne_zero
  exact (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp p hd.hasFDerivAt

/-- **Conservation of wave crests.** For a C² phase on an open position–time region,
the time derivative of the wavenumber cancels the spatial derivative of the absolute
angular frequency. This requires no dispersion law.

Source: [T. Halsne et al., *Ocean wave tracing v.1*
(§2.1, Eq. (4), p. 6517)][halsne2023ocean]. -/
public theorem crest_conservation {D : Set (ℝ × ℝ)} {θ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hD : IsOpen D) (hθ : ContDiffOn ℝ 2 θ D) (hp : p ∈ D) :
    fderiv ℝ (wavenumber θ) p (0, 1) + fderiv ℝ (angularFrequency θ) p (1, 0) = 0 := by
  have hθp := hθ.contDiffAt (hD.mem_nhds hp)
  have hk : HasFDerivAt (wavenumber θ) _ p := phase_partial_hasFDerivAt hθp (1, 0)
  have hω : HasFDerivAt (angularFrequency θ) _ p :=
    (phase_partial_hasFDerivAt hθp (0, 1)).neg
  rw [hk.fderiv, hω.fderiv]
  change fderiv ℝ (fderiv ℝ θ) p (0, 1) (1, 0) +
    -fderiv ℝ (fderiv ℝ θ) p (1, 0) (0, 1) = 0
  rw [(hθp.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0), add_neg_cancel]

/-! ## B. Local dispersion and transport -/

/-- Differentiating the field `ω(x,t) = Ω(k(x,t),x,t)` at fixed time gives
`∂ₓω = Ω_q ∂ₓk + Ω_x`. The last term holds the wavenumber argument fixed.

Source: [T. Halsne et al., *Ocean wave tracing v.1*
(§2.1, Eq. (5), p. 6517)][halsne2023ocean]. -/
public lemma dispersion_chain_rule {D : Set (ℝ × ℝ)} {k ω : ℝ × ℝ → ℝ} {Ω : ℝ × ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (hD : IsOpen D) (hk : DifferentiableAt ℝ k p)
    (hΩ : DifferentiableAt ℝ Ω (k p, p)) (hdisp : ∀ y ∈ D, ω y = Ω (k y, y)) (hp : p ∈ D) :
    fderiv ℝ ω p (1, 0) = fderiv ℝ Ω (k p, p) (1, 0, 0) * fderiv ℝ k p (1, 0) +
      fderiv ℝ Ω (k p, p) (0, 1, 0) := by
  have heq : ω =ᶠ[𝓝 p] Ω ∘ (fun y => (k y, y)) :=
    (hD.eventually_mem hp).mono fun y hy => hdisp y hy
  have hd := hk.hasFDerivAt.prodMk (hasFDerivAt_id p)
  have hcomp := hΩ.hasFDerivAt.comp p (f := fun y => (k y, y)) hd
  rw [heq.fderiv_eq, hcomp.fderiv]
  change fderiv ℝ Ω (k p, p) (fderiv ℝ k p (1, 0), 1, 0) = _
  have hdir (a : ℝ) : ((a, 1, 0) : ℝ × ℝ × ℝ) =
      a • ((1, 0, 0) : ℝ × ℝ × ℝ) + (0, 1, 0) := by
    ext <;> simp
  rw [hdir, map_add, map_smul, smul_eq_mul, mul_comm]

/-- **Transport of wavenumber.** If a C² phase obeys a dispersion law that is C¹ on
an open neighbourhood of the wavenumber graph, then `∂ₜk + Ω_q ∂ₓk = -Ω_x`.
The velocity `Ω_q` uses the absolute angular frequency in the laboratory frame.
The positive-wavenumber case follows directly. No division by `k` occurs, so the
identity also holds on any smooth branch admitting signed wavenumbers.

Source: [T. Halsne et al., *Ocean wave tracing v.1*
(§2.1, Eqs. (3)–(8), pp. 6516–6517)][halsne2023ocean]. The proof here keeps the
dispersion law general and allows explicit time dependence. -/
public theorem wavenumber_transport {D : Set (ℝ × ℝ)} {θ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ × ℝ)}
    {Ω : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hD : IsOpen D) (hθ : ContDiffOn ℝ 2 θ D)
    (hU : IsOpen U) (hΩ : ContDiffOn ℝ 1 Ω U)
    (hgraph : ∀ y ∈ D, (wavenumber θ y, y) ∈ U)
    (hdisp : ∀ y ∈ D, angularFrequency θ y = Ω (wavenumber θ y, y)) (hp : p ∈ D) :
    fderiv ℝ (wavenumber θ) p (0, 1) +
      fderiv ℝ Ω (wavenumber θ p, p) (1, 0, 0) * fderiv ℝ (wavenumber θ) p (1, 0) =
      -fderiv ℝ Ω (wavenumber θ p, p) (0, 1, 0) := by
  have hk : DifferentiableAt ℝ (wavenumber θ) p :=
    (phase_partial_hasFDerivAt (hθ.contDiffAt (hD.mem_nhds hp)) (1, 0)).differentiableAt
  have hΩp := (hΩ.contDiffAt (hU.mem_nhds (hgraph p hp))).differentiableAt one_ne_zero
  have h := crest_conservation hD hθ hp
  rw [dispersion_chain_rule hD hk hΩp hdisp hp, ← add_assoc] at h
  exact eq_neg_iff_add_eq_zero.mpr h

end PhyslibExt.Waves.WaveCrests
