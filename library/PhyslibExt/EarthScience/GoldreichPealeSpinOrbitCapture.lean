/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module


public import PhyslibExt.EarthScience.SpinOrbitHansen
public import PhyslibExt.EarthScience.SpinOrbitLimit
public import PhyslibExt.EarthScience.SpinOrbitUndamped
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Goldreich–Peale spin–orbit resonance capture

We prove the spin–orbit capture law for uniformly sampled incoming energy offsets.

## i. Overview

The Hansen expansions and the capture estimates are independent. A positive
Hansen coefficient and the moment inequalities give the positive frequency
required by the capture limit. The conditions on the resonance index and the
eccentricity specify the physical setting. The estimates for the differential
equation only use the resulting positive frequency, so the two corresponding
proof arguments are prefixed with underscores.

## ii. Key results

* `goldreich_peale_spin_orbit_resonance_capture` combines the two expansions,
  the weak-torque limit and the undamped zero-measure statement.

## iii. Table of contents

* A. Capture law

## iv. References

* ATLAS, *Goldreich–Peale spin–orbit resonance capture probability theorem*,
  all three clauses. The original source qualification is retained below.
-/

open Filter Set MeasureTheory EarthScience.SpinOrbit

namespace WantedExt.EarthScience.TidalDisruptionSpinOrbitObliquityWanted

/-! ## A. Capture law -/

/-- **Goldreich–Peale spin–orbit resonance capture probability theorem.**
For a satellite with $0 < A < B < C$, mean motion $n > 0$, eccentricity $0 \le e < 1$, resonance
$\dot\theta \approx pn$ with $2p$ a positive integer and $H(p, e) > 0$, where
$H(p, e) = \frac{1}{2\pi}\int_0^{2\pi}(a/r)^3\cos(2f - 2p\mathcal{M})\,d\mathcal{M}$, set
$\omega_0^2 = 3\frac{B - A}{C}n^2H(p, e)$; then $H(1, e) = 1 - \frac{5}{2}e^2 + O(e^4)$ and
$H(3/2, e) = \frac{7}{2}e + O(e^3)$. For the averaged equation
$\ddot\gamma + \frac{\omega_0^2}{2}\sin 2\gamma = -a_0 - b\dot\gamma$, call an energy offset
$\delta > 0$ captured if the solution with $\gamma(0) = -\pi/2$ and $\dot\gamma(0) = \sqrt{2\delta}$
stays bounded for $t \ge 0$, and let the capture probability be the fraction of captured
$\delta \in (0, \pi a_0 + 2b\omega_0]$. In the limit $a_0/\omega_0^2 \to 0$, $b/\omega_0 \to 0$ with
$a_0/(b\omega_0) = r > 0$ fixed, the capture probability tends to $1$ if $\pi a_0 \le 2b\omega_0$
and to $2/(1 + \pi a_0/(2b\omega_0))$ otherwise; with $b = 0$ and $a_0 > 0$ the captured
$\delta \in (0, \pi a_0]$ have measure zero.

Sources:
- P. Goldreich and S. J. Peale, Spin-orbit coupling in the solar system, *The Astronomical
  Journal* 71 (1966), pp. 425-438, [DOI:10.1086/109947](https://doi.org/10.1086/109947), credited
  for the capture probability, as presented in C. D. Murray and S. F. Dermott, *Solar System
  Dynamics*, Cambridge University Press (1999), Chapter 5 (Spin-Orbit Coupling), Section 5.5
  (Capture into resonance), pp. 189-224,
  [DOI:10.1017/cbo9781139174817](https://doi.org/10.1017/cbo9781139174817) (not read;
  unverified). -/
public theorem goldreich_peale_spin_orbit_resonance_capture
    (A B C n p e : ℝ) (hAB : A < B) (hBC : B < C) (hA : 0 < A) (hn : 0 < n)
    (_hp : ∃ k : ℕ, 0 < k ∧ 2 * p = k) (_he : 0 ≤ e ∧ e < 1) (hH : 0 < spinOrbitH p e) :
    (∃ K δ : ℝ, 0 < δ ∧ ∀ x ∈ Ioo 0 δ,
      |spinOrbitH 1 x - (1 - 5 / 2 * x ^ 2)| ≤ K * x ^ 4 ∧
      |spinOrbitH (3 / 2) x - 7 / 2 * x| ≤ K * x ^ 3) ∧
    (∀ r : ℝ, 0 < r →
      Tendsto (fun ε => captureFraction (Real.sqrt (3 * ((B - A) / C) * n ^ 2 * spinOrbitH p e))
          (ε * Real.sqrt (3 * ((B - A) / C) * n ^ 2 * spinOrbitH p e) ^ 2)
          (ε * Real.sqrt (3 * ((B - A) / C) * n ^ 2 * spinOrbitH p e) / r))
        (nhdsWithin 0 (Ioi 0))
        (nhds (if Real.pi * r ≤ 2 then 1 else 2 / (1 + Real.pi * r / 2)))) ∧
    (∀ a₀ : ℝ, 0 < a₀ →
      volume {δ | δ ∈ Ioc 0 (Real.pi * a₀) ∧
        IsCapturedAt (Real.sqrt (3 * ((B - A) / C) * n ^ 2 * spinOrbitH p e)) a₀ 0 δ} = 0) := by
  have hC := hA.trans (hAB.trans hBC)
  have hBA := sub_pos.mpr hAB
  have hω : 0 < Real.sqrt (3 * ((B - A) / C) * n ^ 2 * spinOrbitH p e) :=
    Real.sqrt_pos.mpr (by positivity)
  obtain ⟨K, hK⟩ := hansen_expansions
  exact ⟨⟨K, 1 / 2, by norm_num, hK⟩, fun _ hr => capture_limit hω hr,
    fun _ ha => capture_volume_zero _ ha⟩

end WantedExt.EarthScience.TidalDisruptionSpinOrbitObliquityWanted
