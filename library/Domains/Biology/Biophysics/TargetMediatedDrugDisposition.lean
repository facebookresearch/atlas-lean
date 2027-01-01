/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import MathlibExt.Analysis.ODE.InvariantRegions
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

/-!
# The basic target-mediated drug disposition model

The basic target-mediated drug disposition (TMDD) model follows the concentrations of free ligand
`L`, free target `R` and ligand–target complex `RL` in the central compartment:

`L' = k_f - k_on L R + k_off RL - k_e(L) L`,
`R' = k_in - k_out R - k_on L R + k_off RL`,
`RL' = k_on L R - k_off RL - k_e(RL) RL`.

The state is a vector `x : Fin 3 → ℝ` with `x 0 = L`, `x 1 = R` and `x 2 = RL`, and a solution on
a set `I` is a map `x : ℝ → Fin 3 → ℝ` with `HasDerivAt x (field p (x t)) t` for every `t ∈ I`.

## Main definitions

* `Rates`: the seven constants `k_f`, `k_on`, `k_off`, `k_e(L)`, `k_in`, `k_out`, `k_e(RL)`.
* `field`: the right-hand side of the system.
* `baseline`: the state `(0, k_in / k_out, 0)`.
* `IsDosedSolution`: the model with rate signs, pre-dose history and either a bolus or a constant
  infusion at time zero. Here the derivative at zero is from the right, allowing a bolus jump.
* `totalLigand` and `totalTarget`: `L + RL` and `R + RL`.

## Main results

* `field_baseline`: with `k_f = 0` and `k_out ≠ 0`, the baseline is an equilibrium.
* `hasDerivAt_totalLigand_totalTarget`: along a solution, `L + RL` has derivative
  `k_f - k_e(L) L - k_e(RL) RL` and `R + RL` has derivative `k_in - k_out R - k_e(RL) RL`.
* `nonneg_of_nonneg`: for nonnegative `k_f`, `k_on`, `k_off` and `k_in`, a solution on a convex set
  that is nonnegative at some time stays nonnegative at every later time of the set.
* `antitoneOn_totalLigand_of_bolus`: for `k_f = 0` and nonnegative `k_on`, `k_off`, `k_e(L)`,
  `k_in`, `k_out` and `k_e(RL)`, a solution on a convex set `I` that equals `(L₀, k_in / k_out, 0)`
  with `L₀ ≥ 0` at some `t₀ ∈ I` has `L + RL` non-increasing on the times of `I` after `t₀`.

## Implementation notes

The constants are fields of a structure, so that statements about the model take one argument
for them; no sign is built in, and each statement assumes the signs it needs. The source treats
them as rate constants, with `k_f = 0` for a bolus dose and `k_f = In_L / V_c > 0` for a
constant-rate infusion.

Nonnegativity is `MetaMathlibExt.orthant_invariant_of_boundary_nonneg`: the field is polynomial,
hence locally Lipschitz, and when `k_f`, `k_on`, `k_off` and `k_in` are nonnegative, each component
is nonnegative on its zero face of the nonnegative orthant (`L' = k_f + k_off RL` where `L = 0`,
`R' = k_in + k_off RL` where `R = 0`, and `RL' = k_on L R` where `RL = 0`).

## References

* L. A. Peletier and J. Gabrielsson, *Dynamics of target-mediated drug disposition:
  characteristic profiles and parameter identification*, Journal of Pharmacokinetics and
  Pharmacodynamics 39 (2012), no. 5, 429–451 (PMC3446204, the version read): system (1),
  steady state (2), totals (3), conservation laws (4), initial values (5), and Appendix 3.
-/

@[expose] public noncomputable section

open Set

namespace Domains.Biology.Biophysics.TargetMediatedDrugDisposition

/-- **Basic TMDD model: rate constants.** A structure of seven reals: `kf`, `kon`, `koff`, `keL`,
`kin`, `kout` and `keRL`, written `k_f`, `k_on`, `k_off`, `k_e(L)`, `k_in`, `k_out` and
`k_e(RL)` in system (1).

Source: introduced here, for the constants of system (1) of L. A. Peletier and J. Gabrielsson,
Journal of Pharmacokinetics and Pharmacodynamics 39 (2012), 429–451 (PMC3446204, the version
read), which are rate constants there, with `k_f = 0` for a bolus dose and `k_f = In_L / V_c > 0`
for a constant-rate infusion (Introduction, after (1) and after (4)). -/
structure Rates where
  /-- The constant `k_f`. -/
  kf : ℝ
  /-- The constant `k_on`. -/
  kon : ℝ
  /-- The constant `k_off`. -/
  koff : ℝ
  /-- The constant `k_e(L)`. -/
  keL : ℝ
  /-- The constant `k_in`. -/
  kin : ℝ
  /-- The constant `k_out`. -/
  kout : ℝ
  /-- The constant `k_e(RL)`. -/
  keRL : ℝ

/-- **Basic TMDD model: right-hand side.** For `p : Rates` and a state `x : Fin 3 → ℝ`,
with `L = x 0`, `R = x 1` and `RL = x 2`, `field p x` is
`(k_f - k_on L R + k_off RL - k_e(L) L, k_in - k_out R - k_on L R + k_off RL,
k_on L R - k_off RL - k_e(RL) RL)`.

Source: introduced here, for the right-hand side of system (1) of L. A. Peletier and
J. Gabrielsson, Journal of Pharmacokinetics and Pharmacodynamics 39 (2012), 429–451 (PMC3446204,
the version read), which is stated there for rate constants, with `k_f = 0` for a bolus dose and
`k_f > 0` for a constant-rate infusion (Introduction, after (1) and after (4)). -/
def field (p : Rates) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![p.kf - p.kon * x 0 * x 1 + p.koff * x 2 - p.keL * x 0,
    p.kin - p.kout * x 1 - p.kon * x 0 * x 1 + p.koff * x 2,
    p.kon * x 0 * x 1 - p.koff * x 2 - p.keRL * x 2]

/-- **Basic TMDD model: baseline.** For `p : Rates`, `baseline p = (0, k_in / k_out, 0)`,
with a quotient by zero read as `0`.

Source: introduced here, for the steady state `L = 0`, `R = R₀ = k_in / k_out`, `RL = 0` of (2)
of L. A. Peletier and J. Gabrielsson, Journal of Pharmacokinetics and Pharmacodynamics 39 (2012),
429–451 (PMC3446204, the version read), which is stated there for system (1) with `k_f = 0`
(Introduction). -/
def baseline (p : Rates) : Fin 3 → ℝ := ![0, p.kin / p.kout, 0]

/-- **Basic TMDD model with dosing.** Write `x t = (L, R, RL)` for the concentrations of free
ligand, free target and complex at time `t`. The six rates `kon`, `koff`, `keL`, `kin`, `kout`
and `keRL` are strictly positive. At negative times `x` equals the baseline `(0, kin / kout, 0)`.
Starting at time zero it satisfies
`L' = kf - kon L R + koff RL - keL L`, `R' = kin - kout R - kon L R + koff RL` and
`RL' = kon L R - koff RL - keRL RL`. Derivatives are taken within `[0, ∞)`, so only the right
derivative is prescribed at zero. The input determines the infusion rate and initial state:

* `Sum.inl D` (bolus): `kf = 0` and `x 0 = (D / Vc, kin / kout, 0)`.
* `Sum.inr InL` (constant infusion): `kf = InL / Vc > 0` and `x 0` is the baseline.

The bolus amount `D`, infusion input `InL` and central volume `Vc` are real, with division by
zero read as zero. The concentration interpretation uses positive volume and nonnegative dose.

Source: the ATLAS roadmap page *Basic TMDD model and its conservation laws* (Model), citing
Peletier and Gabrielsson (2012), (1)–(2) (not read; unverified). -/
def IsDosedSolution (p : Rates) (Vc : ℝ) (input : ℝ ⊕ ℝ) (x : ℝ → Fin 3 → ℝ) : Prop :=
  IsIntegralCurveOn x (fun _ => field p) (Ici 0) ∧
    (0 < p.kon ∧ 0 < p.koff ∧ 0 < p.keL ∧ 0 < p.kin ∧ 0 < p.kout ∧ 0 < p.keRL) ∧
    (∀ t < 0, x t = baseline p) ∧
    match input with
    | .inl D => p.kf = 0 ∧ x 0 = Function.update (baseline p) 0 (D / Vc)
    | .inr InL => p.kf = InL / Vc ∧ 0 < p.kf ∧ x 0 = baseline p

/-- **Basic TMDD model: total ligand.** For a state `x : Fin 3 → ℝ`, `totalLigand x = x 0 + x 2`.

Source: introduced here, for `L_tot = L + RL` of (3) of L. A. Peletier and J. Gabrielsson, Journal
of Pharmacokinetics and Pharmacodynamics 39 (2012), 429–451 (PMC3446204, the version read), which
is defined there for the concentrations `L`, `R`, `RL` of system (1) (Introduction). -/
def totalLigand (x : Fin 3 → ℝ) : ℝ := x 0 + x 2

/-- **Basic TMDD model: total target.** For a state `x : Fin 3 → ℝ`, `totalTarget x = x 1 + x 2`.

Source: introduced here, for `R_tot = R + RL` of (3) of L. A. Peletier and J. Gabrielsson, Journal
of Pharmacokinetics and Pharmacodynamics 39 (2012), 429–451 (PMC3446204, the version read), which
is defined there for the concentrations `L`, `R`, `RL` of system (1) (Introduction). -/
def totalTarget (x : Fin 3 → ℝ) : ℝ := x 1 + x 2

/-- **The baseline is an equilibrium without infusion.** For `p : Rates` with $k_f = 0$
and $k_{out} \ne 0$, `field p (baseline p) = 0`.

Source: L. A. Peletier and J. Gabrielsson, Journal of Pharmacokinetics and Pharmacodynamics 39
(2012), 429–451 (PMC3446204, the version read), Introduction, (2): for $k_f = 0$ the steady
state of system (1) is $L = 0$, $R = k_{in} / k_{out}$, $RL = 0$, stated there for the rate
constants of system (1). Derived here for any real constants with $k_f = 0$ and $k_{out} \ne 0$. -/
theorem field_baseline (p : Rates) (hkf : p.kf = 0) (hkout : p.kout ≠ 0) :
    field p (baseline p) = 0 := by
  funext i
  fin_cases i
  · simp [field, baseline, hkf]
  · simp [field, baseline]
    field_simp
    ring
  · simp [field, baseline]

/-- **Conservation laws of the TMDD model.** For `p : Rates`, if `x : ℝ → Fin 3 → ℝ` has
derivative `field p (x t)` at $t$, then, writing $x_i(s)$ for `x s i`, at $t$ the total ligand
$s \mapsto x_0(s) + x_2(s)$ has derivative $k_f - k_{e(L)} x_0(t) - k_{e(RL)} x_2(t)$ and the
total target $s \mapsto x_1(s) + x_2(s)$ has derivative
$k_{in} - k_{out} x_1(t) - k_{e(RL)} x_2(t)$.

Source: L. A. Peletier and J. Gabrielsson, Journal of Pharmacokinetics and Pharmacodynamics 39
(2012), 429–451 (PMC3446204, the version read), Introduction, the conservation laws (4), deduced
there from system (1) and stated for its rate constants and the concentrations $L$, $R$, $RL$.
Derived here for any real constants and any map `x` with derivative `field p (x t)` at $t$. -/
theorem hasDerivAt_totalLigand_totalTarget (p : Rates) {x : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hx : HasDerivAt x (field p (x t)) t) :
    HasDerivAt (fun s => totalLigand (x s)) (p.kf - p.keL * x t 0 - p.keRL * x t 2) t ∧
      HasDerivAt (fun s => totalTarget (x s)) (p.kin - p.kout * x t 1 - p.keRL * x t 2) t := by
  have h0 := hasDerivAt_pi.1 hx 0
  have h1 := hasDerivAt_pi.1 hx 1
  have h2 := hasDerivAt_pi.1 hx 2
  constructor
  · refine (h0.add h2).congr_deriv ?_
    simp [field]
    ring
  · refine (h1.add h2).congr_deriv ?_
    simp [field]
    ring

-- The field is smooth, being polynomial in the state.
private lemma contDiff_field (p : Rates) : ContDiff ℝ 1 (field p) := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · change ContDiff ℝ 1 fun x : Fin 3 → ℝ =>
      p.kf - p.kon * x 0 * x 1 + p.koff * x 2 - p.keL * x 0
    fun_prop
  · change ContDiff ℝ 1 fun x : Fin 3 → ℝ =>
      p.kin - p.kout * x 1 - p.kon * x 0 * x 1 + p.koff * x 2
    fun_prop
  · change ContDiff ℝ 1 fun x : Fin 3 → ℝ => p.kon * x 0 * x 1 - p.koff * x 2 - p.keRL * x 2
    fun_prop

-- On the face of the nonnegative orthant where a coordinate vanishes, that component of the field
-- is nonnegative.
private lemma field_nonneg_of_eq_zero (p : Rates) (hkf : 0 ≤ p.kf) (hkon : 0 ≤ p.kon)
    (hkoff : 0 ≤ p.koff) (hkin : 0 ≤ p.kin) (y : Fin 3 → ℝ) (hy : ∀ i, 0 ≤ y i) (i : Fin 3)
    (hi : y i = 0) : 0 ≤ field p y i := by
  have h0 := hy 0
  have h1 := hy 1
  have h2 := hy 2
  fin_cases i
  · change p.kf - p.kon * y 0 * y 1 + p.koff * y 2 - p.keL * y 0 ≥ 0
    change y 0 = 0 at hi
    rw [hi]
    nlinarith [mul_nonneg hkoff h2]
  · change p.kin - p.kout * y 1 - p.kon * y 0 * y 1 + p.koff * y 2 ≥ 0
    change y 1 = 0 at hi
    rw [hi]
    nlinarith [mul_nonneg hkoff h2]
  · change p.kon * y 0 * y 1 - p.koff * y 2 - p.keRL * y 2 ≥ 0
    change y 2 = 0 at hi
    rw [hi]
    nlinarith [mul_nonneg (mul_nonneg hkon h0) h1]

/-- **Nonnegativity in the TMDD model.** For `p : Rates` with $k_f$, $k_{on}$, $k_{off}$ and
$k_{in}$ nonnegative, let `x : ℝ → Fin 3 → ℝ` have derivative `field p (x t)` at every $t$ of a
convex set $I$. If every coordinate of $x(t_0)$ is nonnegative for some $t_0 \in I$, then every
coordinate of $x(t)$ is nonnegative for every $t \in I$ with $t_0 \le t$.

Source: derived here, from the forward invariance of the nonnegative orthant for locally Lipschitz
fields that are nonnegative on its faces. -/
theorem nonneg_of_nonneg (p : Rates) (hkf : 0 ≤ p.kf) (hkon : 0 ≤ p.kon) (hkoff : 0 ≤ p.koff)
    (hkin : 0 ≤ p.kin) {I : Set ℝ} (hI : Convex ℝ I) {x : ℝ → Fin 3 → ℝ}
    (hx : ∀ t ∈ I, HasDerivAt x (field p (x t)) t) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (h₀ : ∀ i, 0 ≤ x t₀ i) : ∀ t ∈ I, t₀ ≤ t → ∀ i, 0 ≤ x t i :=
  MetaMathlibExt.orthant_invariant_of_boundary_nonneg (contDiff_field p).locallyLipschitz
    (field_nonneg_of_eq_zero p hkf hkon hkoff hkin) hI hx ht₀ h₀

/-- **Total ligand after a bolus dose.** For `p : Rates` with $k_f = 0$ and $k_{on}$, $k_{off}$,
$k_{e(L)}$, $k_{in}$, $k_{out}$ and $k_{e(RL)}$ nonnegative, let `x : ℝ → Fin 3 → ℝ` have
derivative `field p (x t)` at every $t$ of a convex set $I$, and let
$x(t_0) = (L_0, k_{in} / k_{out}, 0)$, with a quotient by zero read as $0$, for some $t_0 \in I$
and $L_0 \ge 0$. Then, writing $x_i(t)$ for `x t i`, $t \mapsto x_0(t) + x_2(t)$ is antitone on
the times $t \in I$ with $t_0 \le t$.

Source: L. A. Peletier and J. Gabrielsson, Journal of Pharmacokinetics and Pharmacodynamics 39
(2012), 429–451 (PMC3446204, the version read), Appendix 3, proof of Lemma 2: "From the
conservation law (4) we deduce that $L_{tot}(t)$ is a decreasing function of $t$", stated there
for the rate constants of system (1) with $k_f = 0$ and the initial values $L(0) = L_0 = D / V_c$,
$R(0) = R_0$, $RL(0) = 0$ at time $0$ (Introduction, (5)). Derived here for nonnegative
constants, $L_0 \ge 0$, any convex set $I$ and any $t_0 \in I$, with the nonnegativity of $L$ and
$RL$ that it uses. -/
theorem antitoneOn_totalLigand_of_bolus (p : Rates) (hkf : p.kf = 0) (hkon : 0 ≤ p.kon)
    (hkoff : 0 ≤ p.koff) (hkeL : 0 ≤ p.keL) (hkin : 0 ≤ p.kin) (hkout : 0 ≤ p.kout)
    (hkeRL : 0 ≤ p.keRL) {I : Set ℝ} (hI : Convex ℝ I) {x : ℝ → Fin 3 → ℝ}
    (hx : ∀ t ∈ I, HasDerivAt x (field p (x t)) t) {t₀ L₀ : ℝ} (ht₀ : t₀ ∈ I) (hL₀ : 0 ≤ L₀)
    (hx₀ : x t₀ = ![L₀, p.kin / p.kout, 0]) :
    AntitoneOn (fun t => totalLigand (x t)) {t | t ∈ I ∧ t₀ ≤ t} := by
  have h₀ : ∀ i, 0 ≤ x t₀ i := by
    intro i
    rw [hx₀]
    fin_cases i
    · simpa using hL₀
    · simpa using div_nonneg hkin hkout
    · simp
  have hnn := nonneg_of_nonneg p hkf.ge hkon hkoff hkin hI hx ht₀ h₀
  have hJ : Convex ℝ {t | t ∈ I ∧ t₀ ≤ t} := hI.inter (convex_Ici t₀)
  have hd : ∀ t ∈ {t | t ∈ I ∧ t₀ ≤ t}, HasDerivAt (fun s => totalLigand (x s))
      (p.kf - p.keL * x t 0 - p.keRL * x t 2) t :=
    fun t ht => (hasDerivAt_totalLigand_totalTarget p (hx t ht.1)).1
  refine antitoneOn_of_deriv_nonpos hJ
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => ?_)
  have ht' := interior_subset ht
  rw [(hd t ht').deriv, hkf]
  have hL := hnn t ht'.1 ht'.2 0
  have hRL := hnn t ht'.1 ht'.2 2
  nlinarith [mul_nonneg hkeL hL, mul_nonneg hkeRL hRL]

end Domains.Biology.Biophysics.TargetMediatedDrugDisposition
