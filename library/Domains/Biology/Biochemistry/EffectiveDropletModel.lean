/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Effective droplet model with first-order reactions

## Main definitions

* `interfaceVolumeFraction`: the volume fraction of `B` just outside a droplet of a given radius.
* `outwardFlux`: the outward flux of `B` from a droplet.
* `rates`: the rates of change of the droplet radii and of the background volume fraction in the
  effective droplet model of a binary fluid with first-order reactions.
-/

@[expose] public section

namespace Domains.Biology.Biochemistry.EffectiveDropletModel

/-- **Volume fraction just outside a droplet.** In a binary fluid of species $A$ and $B$ with
surface tension $\gamma$ and coefficient $\beta$, which the page writes as $2/b$ for the
free-energy parameter $b$, the volume fraction of $B$ just outside a droplet of radius $R$ is
$\phi_+^B(R) = \gamma\beta/R$.

Reading a quotient whose denominator vanishes as $0$ is introduced here; it differs from the page's
formula only where that formula is undefined, at $R = 0$. The page takes $R > 0$ and
$\gamma\beta > 0$; the definition does not require them.

Source: as defined on the repository page `graph/roadmap/Biology/biochemistry/`
`spatial-biochemistry/condensates-and-phase-separation/`
`effective-droplet-model-with-first-order-reactions.md`, which credits [D. Zwicker, A. A. Hyman and
F. Jülicher, *Suppression of Ostwald ripening in active emulsions* (Section II, Eq. (6) (interface
volume fraction and $\beta$); Section III, the binary-fluid specialization with $\psi=1$, Eqs. (11)
and (13)–(14))][zwicker2015suppression] (not read; unverified). -/
noncomputable def interfaceVolumeFraction (γ β R : ℝ) : ℝ := γ * β / R

/-- **Outward flux of $B$ from a droplet.** In a binary fluid of species $A$ and $B$ in which $B$
has diffusivity $D_B$ and the background fluid has volume fraction $\phi_0^B$ of $B$, the outward
flux of $B$ from droplet $i$ of radius $R_i$ is

$$J_i = 4\pi R_i D_B\bigl(\phi_+^B(R_i) - \phi_0^B\bigr),$$

where $\phi_+^B(R_i)$ is the volume fraction of $B$ just outside the droplet, for the surface
tension $\gamma$ and the coefficient $\beta$.

Reading a quotient whose denominator vanishes as $0$ is introduced here; it differs from the page's
formula only where that formula is undefined, at $R_i = 0$. The page takes $R_i > 0$, $D_B > 0$ and
$\gamma\beta > 0$; the definition does not require them.

Source: as defined on the repository page `graph/roadmap/Biology/biochemistry/`
`spatial-biochemistry/condensates-and-phase-separation/`
`effective-droplet-model-with-first-order-reactions.md`, which credits [D. Zwicker, A. A. Hyman and
F. Jülicher, *Suppression of Ostwald ripening in active emulsions* (Section II, Eq. (6) (interface
volume fraction and $\beta$); Section III, the binary-fluid specialization with $\psi=1$, Eqs. (11)
and (13)–(14))][zwicker2015suppression] (not read; unverified). -/
noncomputable def outwardFlux (DB γ β R φ₀ : ℝ) : ℝ :=
  4 * Real.pi * R * DB * (interfaceVolumeFraction γ β R - φ₀)

/-- **Effective droplet model with first-order reactions.** Consider a binary fluid of volume
$V_s > 0$ in which $N$ droplets of the species $B$ have radii $R_1, \dots, R_N$ and the background
fluid has volume fraction $\phi_0^B$ of $B$. The reactions $A \to B$ and $B \to A$ are of first
order with rate constants $k_f$ and $k_b$, $D_B$ is the diffusivity of $B$, $\gamma$ is the surface
tension and $\beta$ is the coefficient that the page writes as $2/b$ for the free-energy parameter
$b$. With $J_i$ the outward flux of $B$ from droplet $i$, the model gives the rates of change of the
radii and of the background volume fraction:

$$
\begin{aligned}
\frac{dR_i}{dt} &= D_B\left(\frac{\phi_0^B}{R_i}-\frac{\gamma\beta}{R_i^2}\right)-\frac{k_b R_i}{3}
  && (i=1,\ldots,N),\\
\frac{d\phi_0^B}{dt} &= k_f(1-\phi_0^B)-k_b\phi_0^B+\frac{1}{V_s}\sum_{i=1}^N J_i.
\end{aligned}
$$

The first component of the value is the family of the rates of the radii, and the second is the
rate of $\phi_0^B$.

Reading a quotient whose denominator vanishes as $0$ is introduced here; it differs from the page's
formulas only where they are undefined, at $R_i = 0$. The page takes $N \ge 1$, $R_i > 0$,
$D_B > 0$, $k_f > 0$, $k_b > 0$ and $\gamma\beta > 0$; the definition does not require them.

Source: as defined on the repository page `graph/roadmap/Biology/biochemistry/`
`spatial-biochemistry/condensates-and-phase-separation/`
`effective-droplet-model-with-first-order-reactions.md`, which credits [D. Zwicker, A. A. Hyman and
F. Jülicher, *Suppression of Ostwald ripening in active emulsions* (Section II, Eq. (6) (interface
volume fraction and $\beta$); Section III, the binary-fluid specialization with $\psi=1$, Eqs. (11)
and (13)–(14))][zwicker2015suppression] (not read; unverified). -/
noncomputable def rates (Vs : {v : ℝ // 0 < v}) (DB γ β kf kb : ℝ) {N : ℕ} (R : Fin N → ℝ)
    (φ₀ : ℝ) : (Fin N → ℝ) × ℝ :=
  (fun i => DB * (φ₀ / R i - γ * β / R i ^ 2) - kb * R i / 3,
    kf * (1 - φ₀) - kb * φ₀ + 1 / (Vs : ℝ) * ∑ i, outwardFlux DB γ β (R i) φ₀)

end Domains.Biology.Biochemistry.EffectiveDropletModel
