/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.EarthScience.TidalEquilibrium.Alignment
public import PhyslibExt.EarthScience.TidalEquilibrium.Census
public import PhyslibExt.EarthScience.TidalEquilibrium.Threshold

/-!
# Darwin–Counselman tidal equilibrium

Critical points, their number and their stability at fixed total angular momentum.

## i. Overview

On each level set we use the orbital angular momentum vector, spin difference and
eccentricity as coordinates. The critical equations leave a single positive scalar
unknown, the length of the orbital vector. Its equation has a unique turning point.
The exact energy difference distinguishes the two branches and rules out a strict
minimum at the turning point itself.

## ii. Key results

- `darwin_counselman_tidal_equilibrium_stability` combines circularity, synchronism,
  the three possible equilibrium counts and the local energy comparisons.
- `equilibrium_finite` also proves finiteness, so the zero case of the cardinality
  formula means the equilibrium set is empty.

## iii. Table of contents

- A. Tidal equilibria of a binary

## iv. References

- [P. Hut, *Stability of Tidal Equilibrium* (pp. 167–169, §§2–4)][hut1980tidal]
  gives the model, the normalized equilibrium equation and the stability test.
  The dimensional threshold here follows from the stated orbital constant,
  whose cube contains the square of the gravitational constant.
- The source notes on the original target below retain their qualifications.
-/

open Matrix PhyslibExt.EarthScience.TidalEquilibrium

namespace WantedExt.EarthScience.TidalDisruptionSpinOrbitObliquityWanted

/-! ## A. Tidal equilibria of a binary -/

/-- **Darwin–Counselman tidal-equilibrium existence and stability theorem.**
For $G > 0$, masses $m_1, m_2 > 0$ and moments $C_1, C_2 > 0$, with $C = C_1 + C_2$,
$M = m_1 + m_2$, $\mu_r = m_1 m_2/M$ and $h = \mu_r(GM)^{2/3}$, consider binary states with spins
$\omega_1, \omega_2$, unit orbit normal $\hat h$, semi-major axis $a > 0$ and eccentricity
$e^2 < 1$, the angular momentum $L = C_1\omega_1 + C_2\omega_2 + \mu_r\sqrt{GMa(1 - e^2)}\,\hat h$
and the energy $E = C_1|\omega_1|^2/2 + C_2|\omega_2|^2/2 - Gm_1m_2/(2a)$. A tidal equilibrium is a
critical point of $E$ on its level set of $L$. Then:
1. every tidal equilibrium is circular, aligned and synchronous: $e = 0$,
   $\omega_1 = \omega_2 = n\hat h$, $n = \sqrt{GM/a^3}$, with $Cn + hn^{-1/3} = |L|$;
2. on a level set $L = L_0 \ne 0$ equilibria exist iff
   $|L_0| \ge L_{\mathrm{crit}} = 4(Ch^3/27)^{1/4}$: exactly one at equality, two when strict;
3. an equilibrium is a strict local minimum of $E$ on the level set iff its orbital angular momentum
   exceeds three times its spin angular momentum, $hn^{-1/3} > 3Cn$; when $hn^{-1/3} < 3Cn$ it is a
   saddle (neither a local minimum nor a local maximum).

Sources:
- G. H. Darwin, On the precession of a viscous spheroid, and on the remote history of the Earth,
  *Philosophical Transactions of the Royal Society of London* 170 (1879), pp. 447-538,
  [DOI:10.1098/rstl.1879.0073](https://doi.org/10.1098/rstl.1879.0073), as presented in S. Tremaine,
  *Dynamics of Planetary Systems*, Princeton Series in Astrophysics, Princeton University Press
  (2023), Section 8.1 (The minimum-energy state), pp. 398-402 (not read; unverified).
- C. C. Counselman III, Outcomes of tidal evolution, *The Astrophysical Journal* 180 (1973), pp.
  307-314, [DOI:10.1086/151964](https://doi.org/10.1086/151964), credited for parts 1 and 2, as
  presented in S. Tremaine, *Dynamics of Planetary Systems*, Princeton Series in Astrophysics,
  Princeton University Press (2023), Section 8.1 (The minimum-energy state), pp. 398-402 (not read;
  unverified).
- P. Hut, Stability of tidal equilibrium, *Astronomy and Astrophysics* 92 (1980), pp. 167-170,
  credited for the stability criterion of part 3, as presented in S. Tremaine, *Dynamics of
  Planetary Systems*, Princeton Series in Astrophysics, Princeton University Press (2023),
  Section 8.1 (The minimum-energy state), pp. 398-402 (not read; unverified). -/
public theorem darwin_counselman_tidal_equilibrium_stability
    (G m₁ m₂ C₁ C₂ : ℝ) (hG : 0 < G) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hC₁ : 0 < C₁)
    (hC₂ : 0 < C₂) :
    (∀ x : TidalState, IsTidalEquilibrium G m₁ m₂ C₁ C₂ x →
      x.2.2.2.2 = 0 ∧
      x.1 = meanMotion (G * (m₁ + m₂)) x.2.2.2.1 • x.2.2.1 ∧
      x.2.1 = meanMotion (G * (m₁ + m₂)) x.2.2.2.1 • x.2.2.1 ∧
      (C₁ + C₂) * meanMotion (G * (m₁ + m₂)) x.2.2.2.1 +
          tidalH G m₁ m₂ * meanMotion (G * (m₁ + m₂)) x.2.2.2.1 ^ (-(1 : ℝ) / 3) =
        Real.sqrt (tidalAngMom G m₁ m₂ C₁ C₂ x ⬝ᵥ tidalAngMom G m₁ m₂ C₁ C₂ x)) ∧
    (∀ L₀ : Fin 3 → ℝ, L₀ ≠ 0 →
      {x | IsTidalEquilibrium G m₁ m₂ C₁ C₂ x ∧ tidalAngMom G m₁ m₂ C₁ C₂ x = L₀}.ncard =
        if Real.sqrt (L₀ ⬝ᵥ L₀) < 4 * ((C₁ + C₂) * tidalH G m₁ m₂ ^ 3 / 27) ^ ((1 : ℝ) / 4)
        then 0
        else if Real.sqrt (L₀ ⬝ᵥ L₀) =
            4 * ((C₁ + C₂) * tidalH G m₁ m₂ ^ 3 / 27) ^ ((1 : ℝ) / 4)
          then 1 else 2) ∧
    (∀ x : TidalState, IsTidalEquilibrium G m₁ m₂ C₁ C₂ x →
      ((∃ δ > 0, ∀ y : TidalState, TidalAdmissible y →
          tidalAngMom G m₁ m₂ C₁ C₂ y = tidalAngMom G m₁ m₂ C₁ C₂ x → y ≠ x →
          dist y x < δ → tidalEnergy G m₁ m₂ C₁ C₂ x < tidalEnergy G m₁ m₂ C₁ C₂ y) ↔
        3 * (C₁ + C₂) * meanMotion (G * (m₁ + m₂)) x.2.2.2.1 <
          tidalH G m₁ m₂ * meanMotion (G * (m₁ + m₂)) x.2.2.2.1 ^ (-(1 : ℝ) / 3)) ∧
      (tidalH G m₁ m₂ * meanMotion (G * (m₁ + m₂)) x.2.2.2.1 ^ (-(1 : ℝ) / 3) <
          3 * (C₁ + C₂) * meanMotion (G * (m₁ + m₂)) x.2.2.2.1 →
        ∀ δ > 0,
          (∃ y : TidalState, TidalAdmissible y ∧
            tidalAngMom G m₁ m₂ C₁ C₂ y = tidalAngMom G m₁ m₂ C₁ C₂ x ∧ dist y x < δ ∧
            tidalEnergy G m₁ m₂ C₁ C₂ y < tidalEnergy G m₁ m₂ C₁ C₂ x) ∧
          (∃ y : TidalState, TidalAdmissible y ∧
            tidalAngMom G m₁ m₂ C₁ C₂ y = tidalAngMom G m₁ m₂ C₁ C₂ x ∧ dist y x < δ ∧
            tidalEnergy G m₁ m₂ C₁ C₂ x < tidalEnergy G m₁ m₂ C₁ C₂ y))) := by
  exact ⟨fun _ hx => equilibrium_motion hG hm₁ hm₂ hC₁ hC₂ hx,
    fun _ hL => equilibrium_count hG hm₁ hm₂ hC₁ hC₂ hL,
    fun _ hx => equilibrium_stability hG hm₁ hm₂ hC₁ hC₂ hx⟩

end WantedExt.EarthScience.TidalDisruptionSpinOrbitObliquityWanted
