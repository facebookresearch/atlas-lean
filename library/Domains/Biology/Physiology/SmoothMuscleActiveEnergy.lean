/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Active energy of a smooth-muscle contractile unit

A smooth-muscle contractile unit has two thin filaments and one thick filament, reference length
`L`, a constant filament overlap `Lm` and crossbridges spaced `h` apart on the thick filament;
`Nf` is the number of units per unit reference area and `Ef` the common stiffness of a
load-bearing crossbridge. The load-bearing crossbridges are those in the attached states `C` and
`D` of the latch-state model, and `nC` and `nD` are the fractions of all crossbridges that are in
the states `C` and `D`. This file defines:

* `stretch L uRs uCb`: the stretch `(L - uRs + uCb) / L` of the unit, for the relative sliding
  `uRs` of the filaments and the elastic elongation `uCb` of the crossbridges;
* `crossbridgeElongation Lm h Nf Ef nC nD Pf`: the elongation of the load-bearing crossbridges
  under the averaged first Piola–Kirchhoff stress `Pf`;
* `normalizedSliding L uRs`: the internal contraction variable `uRs / L`;
* `activeStiffness L Lm h Nf Ef`: the constant `L * Lm * Ef * Nf / (2 * h)`;
* `activeStress μa nC nD uBar lam` and `activeEnergy μa nC nD uBar lam`: the active stress and
  the energy stored in the contractile fibres, at stretch `lam` and contraction variable `uBar`.

It proves the two steps that relate them: with positive constants and `0 < nC + nD`, the stretch
and the crossbridge elongation give the active stress (`eq_activeStress_of_crossbridgeElongation`),
and the active energy is the integral of the active stress in the stretch from the slack stretch
`1 - uBar`, where it vanishes (`hasDerivAt_activeEnergy`,
`activeEnergy_eq_integral_activeStress`).

## Implementation notes

The stretch is written `lam`, since `λ` is reserved in Lean. The definitions accept every real
input, with Lean's convention that division by zero gives zero: `stretch` and `normalizedSliding`
are `0` when `L = 0`, `activeStiffness` is `0` when `h = 0`, and `crossbridgeElongation` is `0`
when `Nf = 0`, when `h = 0` or when `(nC + nD) * Lm * Ef = 0`; `activeStress` involves no
division and `activeEnergy` divides only by the constant `2`. When `L`, `Lm`, `h`, `Nf` and `Ef`
are positive and `0 < nC + nD`, the definitions are exactly the formulas of the model. The
fractions `nC` and `nD` and the contraction variable `uBar` are numbers held fixed, as in the
model's energy; the definitions take the fractions as arbitrary real inputs, and no bounds such as
`0 ≤ nC`, `0 ≤ nD` or `nC + nD ≤ 1` are enforced. The time evolution of the fractions is not
used. The energy is the antiderivative of the stress in the stretch normalized to vanish at the
slack stretch `1 - uBar`, which is what its closed form says.

## References

* [S.-I. Murtada, M. Kroon and G. A. Holzapfel, *Modeling the dispersion effects of contractile
  fibers in smooth muscles*][murtada2010dispersion] (not read; unverified)
-/

@[expose] public noncomputable section

namespace Domains.Biology.Physiology.SmoothMuscleActiveEnergy

/-- **Stretch of a contractile unit.** A unit of reference length $L$ whose filaments slide by
$u_{rs}$ relative to each other, taken positive for contraction, and whose crossbridges elongate
elastically by $u_{cb}$, taken positive for extension, has current length $l = L - 2r$ with
$2r = u_{rs} - u_{cb}$ and stretch

$$
\lambda_f = \frac{l}{L} = \frac{L - u_{rs} + u_{cb}}{L}.
$$

For $L = 0$ the value is $0$, by Lean's convention that division by zero gives zero.

Source: [S.-I. Murtada, M. Kroon and G. A. Holzapfel, *Modeling the dispersion effects of
contractile fibers in smooth muscles* (§3.1, eqs. (4)–(8), pp. 2066–2068) (not read;
unverified)][murtada2010dispersion]. -/
def stretch (L uRs uCb : ℝ) : ℝ :=
  (L - uRs + uCb) / L

/-- **Crossbridge elongation.** With filament overlap $L_m$, crossbridges spaced $h$ apart on the
thick filament, $N_f$ units per unit reference area, crossbridge stiffness $E_f$, and the
fractions $n_C$ and $n_D$ of all crossbridges that are in the attached states $C$ and $D$ (the
load-bearing ones), the elongation of the load-bearing crossbridges under the averaged first
Piola–Kirchhoff stress $P_f$ is

$$
u_{cb} = \frac{2 P_f / N_f}{(n_C + n_D) \dfrac{L_m}{h} E_f}.
$$

The function takes $n_C$ and $n_D$ as arbitrary real inputs; no bounds such as $0 \le n_C$,
$0 \le n_D$ or $n_C + n_D \le 1$ are enforced. The value is $0$ when $N_f = 0$, when $h = 0$ or
when $(n_C + n_D) L_m E_f = 0$, by Lean's convention that division by zero gives zero.

Source: [S.-I. Murtada, M. Kroon and G. A. Holzapfel, *Modeling the dispersion effects of
contractile fibers in smooth muscles* (§3.1, eqs. (4)–(8), pp. 2066–2068) (not read;
unverified)][murtada2010dispersion]. -/
def crossbridgeElongation (Lm h Nf Ef nC nD Pf : ℝ) : ℝ :=
  2 * Pf / Nf / ((nC + nD) * (Lm / h) * Ef)

/-- **Normalized sliding.** The internal contraction variable of a unit of reference length $L$
whose filaments slide by $u_{rs}$ is

$$
\overline{u}_{rs} = \frac{u_{rs}}{L}.
$$

For $L = 0$ the value is $0$, by Lean's convention that division by zero gives zero.

Source: [S.-I. Murtada, M. Kroon and G. A. Holzapfel, *Modeling the dispersion effects of
contractile fibers in smooth muscles* (§3.1, eqs. (4)–(8), pp. 2066–2068) (not read;
unverified)][murtada2010dispersion]. -/
def normalizedSliding (L uRs : ℝ) : ℝ :=
  uRs / L

/-- **Active stiffness constant.** For a unit of reference length $L$, filament overlap $L_m$,
crossbridge spacing $h$, $N_f$ units per unit reference area and crossbridge stiffness $E_f$,

$$
\mu_a = \frac{L L_m E_f N_f}{2h}.
$$

For $h = 0$ the value is $0$, by Lean's convention that division by zero gives zero.

Source: [S.-I. Murtada, M. Kroon and G. A. Holzapfel, *Modeling the dispersion effects of
contractile fibers in smooth muscles* (§3.1, eqs. (4)–(8), pp. 2066–2068) (not read;
unverified)][murtada2010dispersion]. -/
def activeStiffness (L Lm h Nf Ef : ℝ) : ℝ :=
  L * Lm * Ef * Nf / (2 * h)

/-- **Active stress of a contractile unit.** For the stiffness constant $\mu_a$, the fractions
$n_C$ and $n_D$ of all crossbridges that are in the attached states $C$ and $D$, the contraction
variable $\overline{u}_{rs}$ and the stretch $\lambda_f$,

$$
P_f = \mu_a (n_C + n_D) \bigl( \lambda_f + \overline{u}_{rs} - 1 \bigr).
$$

The formula involves no division and is used for every real input; in particular the function
takes $n_C$ and $n_D$ as arbitrary real inputs, and no bounds such as $0 \le n_C$, $0 \le n_D$
or $n_C + n_D \le 1$ are enforced.

Source: [S.-I. Murtada, M. Kroon and G. A. Holzapfel, *Modeling the dispersion effects of
contractile fibers in smooth muscles* (§3.1, eqs. (4)–(8), pp. 2066–2068) (not read;
unverified)][murtada2010dispersion]. -/
def activeStress (μa nC nD uBar lam : ℝ) : ℝ :=
  μa * (nC + nD) * (lam + uBar - 1)

/-- **Active energy of a contractile unit.** Let $\mu_a$ be the stiffness constant, which in the
model is $\mu_a = L L_m E_f N_f / (2h)$, let $n_C$ and $n_D$ be the fractions of all crossbridges
that are in the attached states $C$ and $D$, and let $\overline{u}_{rs}$ be the contraction
variable. With these held fixed, the energy stored in the contractile fibres at stretch
$\lambda_f$ is

$$
\Psi_a = \frac{\mu_a}{2} (n_C + n_D) \bigl( \lambda_f + \overline{u}_{rs} - 1 \bigr)^2.
$$

The formula divides only by the constant $2$ and is used for every real input; in particular the
function takes $n_C$ and $n_D$ as arbitrary real inputs, and no bounds such as $0 \le n_C$,
$0 \le n_D$ or $n_C + n_D \le 1$ are enforced.

Source: [S.-I. Murtada, M. Kroon and G. A. Holzapfel, *Modeling the dispersion effects of
contractile fibers in smooth muscles* (§3.1, eqs. (4)–(8), pp. 2066–2068) (not read;
unverified)][murtada2010dispersion]. -/
def activeEnergy (μa nC nD uBar lam : ℝ) : ℝ :=
  μa / 2 * (nC + nD) * (lam + uBar - 1) ^ 2

/-- **Active stress from the crossbridge elongation.** Let $L$, $L_m$, $h$, $N_f$ and $E_f$ be
positive, and let the fractions $n_C$ and $n_D$ of all crossbridges that are in the attached
states $C$ and $D$ satisfy $n_C + n_D > 0$. If the unit has stretch
$\lambda_f = (L - u_{rs} + u_{cb})/L$ and its load-bearing crossbridges elongate by
$u_{cb} = (2 P_f / N_f) / ((n_C + n_D) (L_m / h) E_f)$, then

$$
P_f = \mu_a (n_C + n_D) \bigl( \lambda_f + \overline{u}_{rs} - 1 \bigr), \qquad
\mu_a = \frac{L L_m E_f N_f}{2h}, \qquad \overline{u}_{rs} = \frac{u_{rs}}{L}.
$$

Source: [S.-I. Murtada, M. Kroon and G. A. Holzapfel, *Modeling the dispersion effects of
contractile fibers in smooth muscles* (§3.1, eqs. (4)–(8), pp. 2066–2068) (not read;
unverified)][murtada2010dispersion]. -/
theorem eq_activeStress_of_crossbridgeElongation {L Lm h Nf Ef nC nD uRs uCb Pf lam : ℝ}
    (hL : 0 < L) (hLm : 0 < Lm) (hh : 0 < h) (hNf : 0 < Nf) (hEf : 0 < Ef) (hn : 0 < nC + nD)
    (hlam : lam = stretch L uRs uCb) (hu : uCb = crossbridgeElongation Lm h Nf Ef nC nD Pf) :
    Pf = activeStress (activeStiffness L Lm h Nf Ef) nC nD (normalizedSliding L uRs) lam := by
  subst hlam hu
  have := hL.ne'
  have := hLm.ne'
  have := hh.ne'
  have := hNf.ne'
  have := hEf.ne'
  have := hn.ne'
  unfold stretch crossbridgeElongation activeStress activeStiffness normalizedSliding
  field_simp
  ring

/-- **The active stress is the derivative of the active energy.** With the stiffness constant
$\mu_a$, the fractions $n_C$ and $n_D$ and the contraction variable $\overline{u}_{rs}$ held fixed,
the derivative of $\Psi_a$ in the stretch is $P_f$:

$$
\frac{\partial \Psi_a}{\partial \lambda_f}
  = \mu_a (n_C + n_D) \bigl( \lambda_f + \overline{u}_{rs} - 1 \bigr).
$$

Source: [S.-I. Murtada, M. Kroon and G. A. Holzapfel, *Modeling the dispersion effects of
contractile fibers in smooth muscles* (§3.1, eqs. (4)–(8), pp. 2066–2068) (not read;
unverified)][murtada2010dispersion]. -/
theorem hasDerivAt_activeEnergy (μa nC nD uBar lam : ℝ) :
    HasDerivAt (activeEnergy μa nC nD uBar) (activeStress μa nC nD uBar lam) lam := by
  have h : HasDerivAt (fun x : ℝ ↦ (x + uBar - 1) ^ 2) (2 * (lam + uBar - 1)) lam := by
    simpa using (((hasDerivAt_id lam).add_const uBar).sub_const 1).fun_pow 2
  unfold activeEnergy activeStress
  convert HasDerivAt.const_mul (μa / 2 * (nC + nD)) h using 1
  ring

/-- **The active energy is the integral of the active stress.** With the stiffness constant
$\mu_a$, the fractions $n_C$ and $n_D$ and the contraction variable $\overline{u}_{rs}$ held fixed,
the energy stored in the contractile fibres is the integral of the active stress in the stretch,
normalized to vanish at the slack stretch $1 - \overline{u}_{rs}$:

$$
\Psi_a(\lambda_f) = \int_{1 - \overline{u}_{rs}}^{\lambda_f} P_f(\lambda) \, d\lambda
  = \frac{\mu_a}{2} (n_C + n_D) \bigl( \lambda_f + \overline{u}_{rs} - 1 \bigr)^2.
$$

Source: [S.-I. Murtada, M. Kroon and G. A. Holzapfel, *Modeling the dispersion effects of
contractile fibers in smooth muscles* (§3.1, eqs. (4)–(8), pp. 2066–2068) (not read;
unverified)][murtada2010dispersion]. -/
theorem activeEnergy_eq_integral_activeStress (μa nC nD uBar lam : ℝ) :
    activeEnergy μa nC nD uBar lam = ∫ x in (1 - uBar)..lam, activeStress μa nC nD uBar x := by
  have hc : Continuous (activeStress μa nC nD uBar) := by
    unfold activeStress
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_activeEnergy μa nC nD uBar x) (hc.intervalIntegrable _ _)]
  simp [activeEnergy]

end Domains.Biology.Physiology.SmoothMuscleActiveEnergy
