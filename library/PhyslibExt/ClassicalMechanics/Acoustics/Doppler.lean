/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Tactic.Ring

/-!
# Two Doppler shifts

Compute the angular frequency of a plane wave in a stream and of sound from a moving source.

## i. Overview

For a plane wave we hold the laboratory position fixed and differentiate the phase after a
Galilean change of coordinates. For a point source we first recover emission time from arrival
time. The signs differ: the plane wave uses a negative time term, the emitter a positive one.

## ii. Key results

- `Acoustics.uniformStream_dopplerShift`: advection changes the signed frequency but leaves
  the wavevector unchanged.
- `Acoustics.approachingSource_dopplerShift`: at a fixed receiver the frequency is multiplied
  by the reciprocal of the slope of the arrival map.

## iii. Table of contents

- A. Uniform stream
- B. Approaching source

## iv. References

The two theorems give the derivations. Their docstrings retain the respective roadmap credits
and locators for the frame change and the retarded phase.
-/

public section

namespace Acoustics

open InnerProductSpace
open scoped RealInnerProductSpace

/-! ## A. Uniform stream -/

/-- **Doppler shift of a dispersion relation in a uniform stream.** In a homogeneous fluid with
constant laboratory velocity $U$, take a plane wave with nonzero wavevector $k$ in three dimensions.
Only the value $\Omega_0(k)$ of the chosen intrinsic dispersion branch enters. The fluid phase
$k\cdot x'-\Omega_0(k)t'$ gives the laboratory phase by substitution of $x'=x-tU$, $t'=t$.
Its spatial gradient is $k$ and the negative of its time derivative at fixed $x$ is the signed
angular frequency $\Omega_0(k)+U\cdot k$. The restriction `_hk` selects the waves in the statement;
the affine calculation does not need it. `HasGradientAt` and `HasDerivAt` assert existence, not
just values of the total functions `gradient` and `deriv`, which return zero on failure.

Derived here from phase invariance, without a restriction to any particular dispersion law.

Sources:
- [G. I. Ogilvie, *Astrophysical fluid dynamics* (arXiv:1604.03835v1, §3.1.1, (3.1)–(3.3),
  p. 10)][ogilvie2016astrophysical] (not read; unverified).
- [G. M. Webb, G. P. Zank, E. Kh. Kaghashvili and R. E. Ratkiewicz, *Magnetohydrodynamic waves
  in non-uniform flows I: a variational approach* (2005, §4, (4.17) and the lines after it,
  p. 795)][webb2005nonuniform] (not read; unverified). -/
theorem uniformStream_dopplerShift (U k : EuclideanSpace ℝ (Fin 3)) (_hk : k ≠ 0)
    (Ω₀ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    let θ' := fun (y : EuclideanSpace ℝ (Fin 3)) (s : ℝ) => ⟪k, y⟫ - Ω₀ k * s
    let θ := fun y (s : ℝ) => θ' (y - s • U) s
    HasGradientAt (fun y => θ y t) k x ∧ HasDerivAt (θ x) (-(Ω₀ k + ⟪U, k⟫)) t := by
  intro θ' θ
  have phase : θ = fun y s => ⟪k, y⟫ + (-(Ω₀ k + ⟪U, k⟫)) * s := by
    funext y s
    simp only [θ, θ', inner_sub_right, inner_smul_right, real_inner_comm U k]
    ring
  rw [phase]
  constructor
  · rw [hasGradientAt_iff_hasFDerivAt]
    exact (toDual ℝ _ k).hasFDerivAt.add_const _
  · simpa only [mul_one] using
      ((hasDerivAt_id' t).const_mul (-(Ω₀ k + ⟪U, k⟫))).const_add ⟪k, x⟫

/-! ## B. Approaching source -/

/-- **Doppler shift for an approaching sound source.** In a stationary homogeneous medium in
three dimensions with no dispersion, let sound travel at speed $c>0$. A point source of angular
frequency $\omega_0>0$ approaches a fixed receiver directly at constant speed $0<V<c$. During a
nonempty open interval $I$ of emission times the range is $d-V\tau>0$, with $d>0$. For direct
propagation without reflections the arrival time is $T(\tau)=\tau+(d-V\tau)/c$. On $T(I)$ the
received phase $\omega_0\tau_e(t)$, where $\tau_e$ inverts $T$ on $I$, has derivative
$\omega_0/(1-V/c)$.

`Function.invFunOn` chooses an arbitrary value off the image; openness of the emission interval
and the nonzero slope make that choice irrelevant. Division by zero in Lean gives zero, but both
denominators here are positive. `HasDerivAt` proves differentiability as well as the value.
The underscored assumptions retain the physical restrictions; the local derivative calculation
needs only openness, positive sound speed and the upper bound on source speed.

Derived here for the retarded phase, not for a pressure waveform.

Sources:
- [A. L. Gregory, S. Sinayoko, A. Agarwal and J. Lasenby, *An acoustic space-time and the
  Lorentz transformation in aeroacoustics* (arXiv:1403.7511v3, §3.4, pp. 16–17, (58)–(60)
  and the ratio after (60))][gregory2015acoustic] (not read; unverified).
- [W. Moebs, S. J. Ling and J. Sanny, *University Physics Volume 1* (OpenStax, version d0ed34a,
  §17.7, observer Y before (17.18) and (17.18))][moebs2016university] (not read; unverified).
- For the setting only: [Lord Rayleigh, *The Theory of Sound*, vol. II (2nd ed., 1896, §298,
  pp. 154–156, especially p. 156)][rayleigh1896soundII] (not read; unverified). -/
theorem approachingSource_dopplerShift {c ω₀ V d : ℝ} (hc : 0 < c) (_hω : 0 < ω₀)
    (_hV : 0 < V) (hVc : V < c) (_hd : 0 < d) {I : Set ℝ} (_hne : I.Nonempty)
    (hopen : IsOpen I) (_hinterval : I.OrdConnected) (_hR : ∀ τ ∈ I, 0 < d - V * τ) :
    let T := fun τ => τ + (d - V * τ) / c
    let τₑ := Function.invFunOn T I
    ∀ t ∈ T '' I, HasDerivAt (fun s => ω₀ * τₑ s) (ω₀ / (1 - V / c)) t := by
  intro T τₑ
  have hslope : 0 < 1 - V / c := by
    simpa only [lt_sub_iff_add_lt, zero_add] using (div_lt_one hc).mpr hVc
  have hT : T = fun τ => (1 - V / c) * τ + d / c := by
    funext τ
    dsimp only [T]
    ring
  have hinj : Set.InjOn T I := by
    intro a _ b _ hab
    rw [hT] at hab
    exact mul_left_cancel₀ hslope.ne' (add_right_cancel hab)
  rintro _ ⟨τ, hτ, rfl⟩
  have hder : HasStrictDerivAt T (1 - V / c) τ := by
    rw [hT]
    have h := ((hasStrictDerivAt_id τ).const_mul (1 - V / c)).add_const (d / c)
    rw [mul_one] at h
    exact h
  have hinv : HasStrictDerivAt τₑ (1 - V / c)⁻¹ (T τ) := by
    apply hder.to_local_left_inverse hslope.ne'
    filter_upwards [hopen.mem_nhds hτ] with s hs using hinj.leftInvOn_invFunOn hs
  rw [div_eq_mul_inv ω₀]
  exact hinv.hasDerivAt.const_mul ω₀

end Acoustics
