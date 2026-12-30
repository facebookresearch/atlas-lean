/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.Viscoelasticity.MaxwellBranch
public import PhyslibExt.Circuits.RMSAveragePower
import PhyslibExt.Circuits.PhasorElementLaws
import Mathlib.Tactic.Ring

/-!
# Maxwell moduli in oscillatory shear

Real harmonic histories determine the storage and loss moduli of a single Maxwell branch.

## i. Overview

With the $e^{i\omega t}$ convention, a peak phasor $V$ represents the real signal
$\operatorname{Re}(V e^{i\omega t})$. The strain phasor is the real amplitude $a$ and the
stress phasor is $aG^*(\omega)$. Both signals obey the branch law at all real times.

## ii. Key results

- `OscillatoryMaxwell.history_iff` relates the real branch law to the phasor equation.
- `OscillatoryMaxwell.response` gives both moduli and the two frequency limits.

## iii. Table of contents

- A. The real histories and their phasors
- B. Storage, loss and limiting response

## iv. References

The source locators for the harmonic convention, moduli and limits are given with
`OscillatoryMaxwell.response`.
-/

@[expose] public section

open Viscoelasticity Set Filter Topology
open Complex (I)
open PhyslibExt.Circuits.RMSAveragePower PhyslibExt.Circuits.PhasorElementLaws

namespace OscillatoryMaxwell

/-! ## A. The real histories and their phasors -/

private lemma peak_deriv (V : ℂ) (ω t : ℝ) :
    HasDerivAt (peakWaveform V ω) (peakWaveform (I * ω * V) ω t) t := by
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos_of_pos zero_lt_two).ne'
  have peak (Z : ℂ) : peakWaveform Z ω = fun s ↦ rmsWaveform Z ω s / Real.sqrt 2 := by
    funext s
    rw [rmsWaveform_eq_sqrt_two_mul_peakWaveform, mul_div_cancel_left₀ _ hs]
  rw [peak V, peak (I * ω * V)]
  exact (hasDerivAt_rmsWaveform V ω t).div_const _

/-- For a Maxwell branch, amplitude $a>0$ and frequency $\omega>0$, the real histories with
strain phasor $a$ and stress phasor $az$ admit rates satisfying the branch law at all times
exactly when $z(1+i\omega\tau)=\eta i\omega$, with viscosity $\eta$ and relaxation time $\tau$.

This uses `Viscoelasticity.MaxwellBranch.isHistory_iff_relaxation`,
`PhyslibExt.Circuits.RMSAveragePower.rmsWaveform_eq_sqrt_two_mul_peakWaveform`,
`PhyslibExt.Circuits.PhasorElementLaws.hasDerivAt_rmsWaveform` and
`PhyslibExt.Circuits.PhasorElementLaws.rmsWaveform_eq_iff`. -/
lemma history_iff (B : MaxwellBranch) {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) (z : ℂ) :
    (∃ ds de, B.IsHistory univ (peakWaveform (a * z) ω) ds (peakWaveform a ω) de) ↔
      z * (1 + I * ω * B.relaxationTime) = B.viscosity * I * ω := by
  let τ := B.relaxationTime
  let d := I * ω
  let S := (a : ℂ) * z
  have hp : 0 < τ := div_pos B.viscosity_pos B.modulus_pos
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos_of_pos zero_lt_two).ne'
  have hη : (B.modulus : ℂ) * τ = B.viscosity := by
    exact_mod_cast (show B.modulus * τ = B.viscosity from mul_div_cancel₀ _ B.modulus_pos.ne')
  calc
    _ ↔ ∀ t, peakWaveform (d * S) ω t + peakWaveform S ω t / τ =
        B.modulus * peakWaveform (d * a) ω t := by
      constructor
      · rintro ⟨ds, de, h⟩ t
        obtain ⟨hσ, hε, eq⟩ := (B.isHistory_iff_relaxation _ _ _ _ _).mp h t trivial
        rw [hσ.unique (peak_deriv S ω t), hε.unique (peak_deriv a ω t)] at eq
        exact eq
      · intro h
        refine ⟨peakWaveform (d * S) ω, peakWaveform (d * a) ω, ?_⟩
        exact (B.isHistory_iff_relaxation _ _ _ _ _).mpr fun t _ ↦
          ⟨peak_deriv S ω t, peak_deriv a ω t, h t⟩
    _ ↔ (τ : ℂ) * (d * S) + S = (τ : ℂ) * (B.modulus * (d * a)) := by
      rw [← rmsWaveform_eq_iff hω.ne', funext_iff]
      refine forall_congr' fun t ↦ ?_
      rw [rmsWaveform_eq_sqrt_two_mul_peakWaveform, rmsWaveform_eq_sqrt_two_mul_peakWaveform,
        mul_right_inj' hs, ← mul_right_inj' hp.ne', mul_add, mul_div_cancel₀ _ hp.ne']
      simp only [peakWaveform, add_mul, mul_assoc, Complex.add_re, Complex.re_ofReal_mul]
    _ ↔ _ := by
      have hA : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
      conv_rhs => rw [← mul_right_inj' hA, ← hη]
      dsimp only [S, d, τ]
      apply iff_of_eq
      congr 1 <;> ring

/-! ## B. Storage, loss and limiting response -/

private lemma denom_ne (ω τ : ℝ) : (1 : ℂ) + I * ω * τ ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [Complex.mul_re, Complex.mul_im] at this

private lemma moduli {E η τ ω : ℝ} {z : ℂ} (hη : E * τ = η)
    (hz : z * (1 + I * ω * τ) = η * I * ω) :
    z.re = E * (ω * τ) ^ 2 / (1 + (ω * τ) ^ 2) ∧
    z.im = E * (ω * τ) / (1 + (ω * τ) ^ 2) := by
  rw [(eq_div_iff (denom_ne ω τ)).mpr hz, ← hη]
  simp [Complex.div_re, Complex.div_im, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    pow_two]
  constructor <;> ring

private lemma high_frequency {E η τ : ℝ} (hp : 0 < τ) (hη : E * τ = η) (G : ℝ → ℂ)
    (h : ∀ ω : ℝ, 0 < ω → G ω * (1 + I * ω * τ) = η * I * ω) :
    Tendsto G atTop (𝓝 (E : ℂ)) := by
  have hn : (0 : ℂ) + I * τ ≠ 0 := by
    simpa only [zero_add] using mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne')
  have lim := (tendsto_const_nhds (x := (η : ℂ) * I)).div
    ((tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal.add_const (I * τ)) hn
  have ratio : (η : ℂ) * I / (0 + I * τ) = E := by
    rw [div_eq_iff hn, ← hη, Complex.ofReal_mul]
    ring
  simp only [Complex.ofReal_zero, ratio] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω hω
  have hw : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
  have scale : ((ω : ℂ)⁻¹ + I * τ) * ω = 1 + I * ω * τ := by
    rw [add_mul, inv_mul_cancel₀ hw]
    ring
  have hd : (ω : ℂ)⁻¹ + I * τ ≠ 0 := by
    intro he
    apply denom_ne ω τ
    rw [← scale, he, zero_mul]
  rw [Pi.div_apply, Complex.ofReal_inv, div_eq_iff hd]
  exact mul_right_cancel₀ hw (by rw [mul_assoc (G ω), scale, h ω hω])

/-- **Maxwell moduli in oscillatory shear.** Let a branch have spring modulus $E>0$,
viscosity $\eta>0$ and relaxation time $\tau=\eta/E$ as in
`Viscoelasticity.MaxwellBranch.relaxationTime`. Fix $a>0$. At every $\omega>0$, assume
that $\gamma(t)=a\operatorname{Re}(e^{i\omega t})$ and
$\sigma(t)=a\operatorname{Re}(G^*(\omega)e^{i\omega t})$ satisfy
`Viscoelasticity.MaxwellBranch.IsHistory` for all real times. These are the real signals
`PhyslibExt.Circuits.RMSAveragePower.peakWaveform` with phasors $a$ and $aG^*(\omega)$.

Then the storage modulus $\operatorname{Re} G^*(\omega)$ is $E(\omega\tau)^2/(1+(\omega\tau)^2)$
and the loss modulus $\operatorname{Im} G^*(\omega)$ is $E\omega\tau/(1+(\omega\tau)^2)$.
The complex viscosity $G^*(\omega)/(i\omega)$ tends to $\eta$ as $\omega\downarrow0$,
and $G^*(\omega)$ tends to $E$ as
$\omega\to+\infty$. The branch law is used in the form
`Viscoelasticity.MaxwellBranch.isHistory_iff_relaxation` via `history_iff`.

Source: [Y. He, L. Li, T. Taniguchi, R. Tuinier and T.-H. Fan, *Flow induced by an oscillating
sphere in probing complex viscosity of polymer solutions* (APS accepted manuscript via CHORUS,
§II.B, pp. 7–10, (5), (8)–(10), (17)–(18) and the surrounding text; §II.D(i), pp. 17–18,
text after (56); §III, p. 27, discussion of ω → 0)][he2020oscillating] (not read; unverified).

Source: [M. Yamamoto, H. Ando, S. Arima and K. Aramaki, *Rheological Properties of Wormlike
Micellar Solutions Being Available in Wide Temperature Range in Sucrose Palmitate Systems*
(§3.3, p. 307, (2)–(3), the text following (3) and (5))][yamamoto2009wormlike]
(not read; unverified).

Source: [A. Serra-Aguila, J. M. Puigoriol-Forcada, G. Reyes and J. Menacho, *Viscoelastic
models revisited: characteristics and interconversion formulas for generalized Kelvin–Voigt
and Maxwell models* (Postprint, §1.1.1, pp. 7–8, text before (8a) and (9a), and §1.2.1,
pp. 14–15, (32)–(37), for the harmonic stress convention and the loss term. Section 2.1,
p. 21, discussion of Fig. 8)][serraAguila2019viscoelastic] (not read; unverified). -/
theorem response (B : MaxwellBranch) (a : ℝ) (ha : 0 < a) (G : ℝ → ℂ)
    (h : ∀ ω : ℝ, 0 < ω → ∃ ds de,
      B.IsHistory univ (peakWaveform (a * G ω) ω) ds (peakWaveform a ω) de) :
    let τ := B.relaxationTime
    τ = B.viscosity / B.modulus ∧
    (∀ ω : ℝ, 0 < ω → (G ω).re = B.modulus * (ω * τ) ^ 2 / (1 + (ω * τ) ^ 2) ∧
      (G ω).im = B.modulus * (ω * τ) / (1 + (ω * τ) ^ 2)) ∧
    Tendsto (fun ω : ℝ ↦ G ω / (I * ω)) (𝓝[>] 0) (𝓝 (B.viscosity : ℂ)) ∧
    Tendsto G atTop (𝓝 (B.modulus : ℂ)) := by
  intro τ
  have hp : 0 < τ := div_pos B.viscosity_pos B.modulus_pos
  have hη : B.modulus * τ = B.viscosity := mul_div_cancel₀ _ B.modulus_pos.ne'
  have eq (ω : ℝ) (hω : 0 < ω) : G ω * (1 + I * ω * τ) = B.viscosity * I * ω :=
    (history_iff B ha hω _).mp (h ω hω)
  refine ⟨rfl, fun ω hω ↦ moduli hη (eq ω hω), ?_, high_frequency hp hη G eq⟩
  have hw : Tendsto (fun ω : ℝ ↦ ω) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have lim := (tendsto_const_nhds (x := (B.viscosity : ℂ))).div
    (((hw.ofReal.const_mul I).mul_const (τ : ℂ)).const_add 1) (denom_ne 0 τ)
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, add_zero, div_one] at lim
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin] with ω hω
  have hn := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (show 0 < ω from hω).ne')
  exact (div_eq_div_iff (denom_ne ω τ) hn).mpr (by rw [eq ω hω, mul_assoc])

end OscillatoryMaxwell
