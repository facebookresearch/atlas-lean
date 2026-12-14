/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.Extr

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Critical antiviral inhibition in the target-cell-limited infection model

The target-cell-limited model of an acute viral infection under an antiviral that, from the
treatment time `t_tr` on, inhibits either the infection rate `β` or the viral replication rate
`p`, and its quasi-steady-state approximation. This module defines the parameters, the
within-host reproduction number `R`, the critical inhibition `η^c` that sets `R` algebraically to
`1` for `u > 0` under one inhibition, the runs of the quasi-steady-state system with a treatment
jump, and the effectiveness of a treatment, and proves the elementary facts about `R` and `η^c`
that these rest on. The statements about the viral peak are in
`WantedExt.Biology.Epidemiology.CriticalAntiviralInhibitionWanted`.

## Main definitions

* `Params`, `Params.criticalCells`: the four rates and the critical number `U_c = c δ / (β p)`
  of target cells.
* `Params.reproduction`, `Params.criticalInhibition`: the within-host reproduction number at a
  number of target cells under given inhibitions, and the critical inhibition.
* `Target`: whether the single inhibition acts on infection or on replication.
* `IsQssRun`, `IsTreatedRun`: solutions of the quasi-steady-state system, untreated before the
  treatment time and treated from it on.
* `IsEffective`: the treated virus peaks before the untreated virus does.

## Main results

* `Params.reproduction_target_lt_one_iff`, `Params.one_lt_reproduction_target_iff`: the
  reproduction number at a positive number of target cells is below, respectively above, `1` exactly
  when the inhibition is above, respectively below, the critical one.
* `peak_delay_le`: under the hypotheses of the theorem, a treated run that peaks after the treatment
  time does so within the delay `log R(t_tr) / (β (1 - η_β) V(t_tr))`, which tends to `0` as the
  inhibition tends to the critical one.

## References

* [P. Abuin et al., *Dynamical characterization of antiviral effects in COVID-19* (§2, §3,
  Appendix A.2)][abuin2021antiviral].
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.CriticalAntiviralInhibition

open Set

/-- Parameters of the target-cell-limited infection model: the infection rate `β`, the death
rate `δ` of infected cells, the viral replication rate `p` and the viral clearance rate `c`, all
positive.

Source: [P. Abuin et al., *Dynamical characterization of antiviral effects in COVID-19*
(Eqs. (2.1)–(2.2))][abuin2021antiviral]. -/
structure Params where
  /-- Infection rate of target cells by free virus. -/
  beta : ℝ
  /-- Death rate of infected cells. -/
  delta : ℝ
  /-- Viral replication rate of infected cells. -/
  p : ℝ
  /-- Clearance rate of free virus. -/
  c : ℝ
  /-- The infection rate is positive. -/
  beta_pos : 0 < beta
  /-- The death rate of infected cells is positive. -/
  delta_pos : 0 < delta
  /-- The replication rate is positive. -/
  p_pos : 0 < p
  /-- The clearance rate is positive. -/
  c_pos : 0 < c

namespace Params

variable (P : Params)

/-- `U_c = c δ / (β p)`, the critical number of target cells: in the reduced (quasi-steady-state)
model, an untreated virus `V > 0` grows while the target cells are above it and decays below it.

Source: [P. Abuin et al., *Dynamical characterization of antiviral effects in COVID-19*
(Definition 3)][abuin2021antiviral]. -/
noncomputable def criticalCells : ℝ := P.c * P.delta / (P.beta * P.p)

/-- `R = u p (1 - η_p) β (1 - η_β) / (c δ)`, the within-host reproduction number at the number
`u` of target cells under the inhibition `etaB` of infection and `etaP` of replication. For
`u ≥ 0` and inhibition fractions in `[0, 1]`, with the state held fixed, this is the expected number
of infected cells produced by one infected cell over its life span in the model; outside this range
the expression is only algebraic.

Source: [P. Abuin et al., *Dynamical characterization of antiviral effects in COVID-19*
(Definition 2, Eq. (3.1))][abuin2021antiviral]. -/
noncomputable def reproduction (etaB etaP u : ℝ) : ℝ :=
  u * (P.p * (1 - etaP)) * (P.beta * (1 - etaB)) / (P.c * P.delta)

/-- `η^c = 1 - c δ / (u β p)`, the critical inhibition at the number `u > 0` of target cells: the
inhibition, of infection or of replication alike, that sets the within-host reproduction number
algebraically to `1`.

Source: [P. Abuin et al., *Dynamical characterization of antiviral effects in COVID-19*
(Eqs. (3.2)–(3.3))][abuin2021antiviral]. -/
noncomputable def criticalInhibition (u : ℝ) : ℝ := 1 - P.c * P.delta / (u * P.beta * P.p)

end Params

/-- The process an antiviral inhibits: the infection of target cells, which scales `β` by
`1 - η`, or the replication of the virus, which scales `p` by `1 - η`. The source treats one
inhibition at a time.

Source: [P. Abuin et al., *Dynamical characterization of antiviral effects in COVID-19*
(Theorem 3.1)][abuin2021antiviral]. -/
inductive Target where
  /-- The treatment inhibits infection: `η_β = η` and `η_p = 0`. -/
  | infection
  /-- The treatment inhibits replication: `η_p = η` and `η_β = 0`. -/
  | replication

namespace Target

/-- The inhibition `η_β` of infection that a treatment of strength `eta` on the target applies. -/
def etaB : Target → ℝ → ℝ
  | infection, eta => eta
  | replication, _ => 0

/-- The inhibition `η_p` of replication that a treatment of strength `eta` on the target
applies. -/
def etaP : Target → ℝ → ℝ
  | infection, _ => 0
  | replication, eta => eta

end Target

/-- `IsQssRun P etaB etaP tTr U V` says that `(U, V)` solves, on `[0, ∞)`, the quasi-steady-state
approximation of the target-cell-limited model: the virus is in quasi-steady state with the
infected cells, `I = c V / (p (1 - η_p(t)))` where `η_p(t) ≠ 1`, and the equations reduce to
`U' = -β (1 - η_β(t)) U V` and `V' = (R(t) - 1) δ V`, with `R(t)` the within-host reproduction
number at `U(t)` under the inhibitions in force. The inhibitions are `0` before the treatment
time `tTr` and the constants `etaB` and `etaP` from `tTr` on. The derivatives are taken within
`[0, tTr]` and within `[tTr, ∞)`, so they are one-sided at `0` and at `tTr`, where the right-hand
sides jump.

Source: [P. Abuin et al., *Dynamical characterization of antiviral effects in COVID-19*
(Eqs. (2.1)–(2.2), Appendix A.2)][abuin2021antiviral]; the source prints the quasi-steady
relation as `I ≈ (c/p) V`, and the factor `1 - η_p` carries it over to an inhibition of
replication. -/
def IsQssRun (P : Params) (etaB etaP tTr : ℝ) (U V : ℝ → ℝ) : Prop :=
  (∀ t ∈ Icc 0 tTr,
      HasDerivWithinAt U (-P.beta * U t * V t) (Icc 0 tTr) t ∧
      HasDerivWithinAt V ((P.reproduction 0 0 (U t) - 1) * P.delta * V t) (Icc 0 tTr) t) ∧
    ∀ t ∈ Ici tTr,
      HasDerivWithinAt U (-(P.beta * (1 - etaB)) * U t * V t) (Ici tTr) t ∧
      HasDerivWithinAt V ((P.reproduction etaB etaP (U t) - 1) * P.delta * V t) (Ici tTr) t

/-- `IsTreatedRun P U₀ V₀ target eta tTr U V` says that `(U, V)` is the quasi-steady-state run
that agrees at the treatment time `tTr` with the untreated run `(U₀, V₀)` and carries, from
`tTr` on, the single inhibition `eta` on the process `target`.

Source: [P. Abuin et al., *Dynamical characterization of antiviral effects in COVID-19*
(Eq. (2.2), Theorem 3.1)][abuin2021antiviral]. -/
def IsTreatedRun (P : Params) (U₀ V₀ : ℝ → ℝ) (target : Target) (eta tTr : ℝ)
    (U V : ℝ → ℝ) : Prop :=
  IsQssRun P (target.etaB eta) (target.etaP eta) tTr U V ∧ U tTr = U₀ tTr ∧ V tTr = V₀ tTr

/-- A virus curve `V` is effective against the untreated peak time `tHat` if it peaks, that is
attains its maximum over `[0, ∞)`, at a time `t ≥ 0` before `tHat`.

Source: [P. Abuin et al., *Dynamical characterization of antiviral effects in COVID-19*
(Definition 4)][abuin2021antiviral]. -/
def IsEffective (V : ℝ → ℝ) (tHat : ℝ) : Prop :=
  ∃ t ∈ Ici (0 : ℝ), IsMaxOn V (Ici 0) t ∧ t < tHat

namespace Params

variable {P : Params}

/-- The reproduction number at a positive number `u` of target cells under one inhibition of
strength `eta` is `1` exactly at the critical inhibition. -/
theorem reproduction_target_eq_one_iff (target : Target) {u : ℝ} (hu : 0 < u) (eta : ℝ) :
    P.reproduction (target.etaB eta) (target.etaP eta) u = 1 ↔ eta = P.criticalInhibition u := by
  have h1 := P.beta_pos
  have h2 := P.delta_pos
  have h3 := P.p_pos
  have h4 := P.c_pos
  have hcd : P.c * P.delta ≠ 0 := by positivity
  have hub : u * P.beta * P.p ≠ 0 := by positivity
  cases target <;>
  · simp only [reproduction, criticalInhibition, Target.etaB, Target.etaP]
    constructor <;> intro h
    · field_simp at h ⊢
      nlinarith
    · subst h
      field_simp
      ring

/-- Under one inhibition of strength `eta`, the within-host reproduction number at `u` target
cells is `u (1 - η) β p / (c δ)`, whichever process is inhibited. -/
theorem reproduction_target_eq (target : Target) (eta u : ℝ) :
    P.reproduction (target.etaB eta) (target.etaP eta) u =
      u * (1 - eta) * (P.beta * P.p) / (P.c * P.delta) := by
  cases target <;> simp only [reproduction, Target.etaB, Target.etaP] <;> ring

/-- The critical inhibition at a positive number of target cells is below `1`. -/
theorem criticalInhibition_lt_one {u : ℝ} (hu : 0 < u) : P.criticalInhibition u < 1 := by
  have := P.beta_pos
  have := P.delta_pos
  have := P.p_pos
  have := P.c_pos
  unfold criticalInhibition
  have : 0 < P.c * P.delta / (u * P.beta * P.p) := by positivity
  linarith

/-- The within-host reproduction number at `u > 0` target cells under one inhibition of strength
`eta` is below `1` exactly when the inhibition exceeds the critical one. -/
theorem reproduction_target_lt_one_iff (target : Target) {u : ℝ} (hu : 0 < u) (eta : ℝ) :
    P.reproduction (target.etaB eta) (target.etaP eta) u < 1 ↔ P.criticalInhibition u < eta := by
  have := P.beta_pos
  have := P.delta_pos
  have := P.p_pos
  have := P.c_pos
  rw [reproduction_target_eq, criticalInhibition, div_lt_one (by positivity),
    sub_lt_comm, lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

/-- The within-host reproduction number at `u > 0` target cells under one inhibition of strength
`eta` is above `1` exactly when the inhibition is below the critical one. -/
theorem one_lt_reproduction_target_iff (target : Target) {u : ℝ} (hu : 0 < u) (eta : ℝ) :
    1 < P.reproduction (target.etaB eta) (target.etaP eta) u ↔ eta < P.criticalInhibition u := by
  have := P.beta_pos
  have := P.delta_pos
  have := P.p_pos
  have := P.c_pos
  rw [reproduction_target_eq, criticalInhibition, one_lt_div (by positivity),
    lt_sub_comm, div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

/-- Under one inhibition of strength `eta`, the within-host reproduction number at `u` target
cells is `(1 - η) / (1 - η^c)`, where `η^c` is the critical inhibition at `u`. -/
theorem reproduction_target_eq_div (target : Target) {u : ℝ} (hu : 0 < u) (eta : ℝ) :
    P.reproduction (target.etaB eta) (target.etaP eta) u =
      (1 - eta) / (1 - P.criticalInhibition u) := by
  have := P.beta_pos
  have := P.delta_pos
  have := P.p_pos
  have := P.c_pos
  rw [reproduction_target_eq, criticalInhibition]
  field_simp
  ring

/-- The critical inhibition increases with the positive number of target cells, so it decreases as
treatment is delayed and the target cells are consumed. -/
theorem criticalInhibition_strictMonoOn : StrictMonoOn P.criticalInhibition (Ioi 0) := by
  intro a ha b hb hab
  have ha : 0 < a := ha
  have hb : 0 < b := hb
  have := P.beta_pos
  have := P.delta_pos
  have := P.p_pos
  have := P.c_pos
  unfold criticalInhibition
  have : P.c * P.delta / (b * P.beta * P.p) < P.c * P.delta / (a * P.beta * P.p) := by
    apply div_lt_div_of_pos_left (by positivity) (by positivity)
    nlinarith [mul_pos P.beta_pos P.p_pos]
  linarith

end Params

/-- **A treated peak comes soon after the treatment time when the inhibition is nearly
critical.** Let `(U, V)` be a run of the quasi-steady-state system from the treatment time `tTr`
on, with the inhibitions `etaB < 1` of infection and `etaP` of replication, whose target cells
and virus stay positive. If the virus attains at `tPeak > tTr` its maximum over `[tTr, ∞)`, then
`β (1 - η_β) V(t_tr) (t_peak - t_tr) ≤ log R(t_tr)`, with `R(t_tr)` the within-host reproduction
number at `U(t_tr)` under the inhibitions; under one inhibition `η` it is
`(1 - η) / (1 - η^c)` (`reproduction_target_eq_div`).

Source: derived here from the quasi-steady-state equations of
[P. Abuin et al., *Dynamical characterization of antiviral effects in COVID-19*
(Appendix A.2)][abuin2021antiviral]. -/
theorem peak_delay_le (P : Params) {etaB etaP tTr tPeak : ℝ} {U V : ℝ → ℝ} (hetaB : etaB < 1)
    (hrun : IsQssRun P etaB etaP tTr U V) (hU : ∀ t, tTr ≤ t → 0 < U t)
    (hV : ∀ t, tTr ≤ t → 0 < V t) (hpeak : tTr < tPeak) (hmax : IsMaxOn V (Ici tTr) tPeak) :
    P.beta * (1 - etaB) * V tTr * (tPeak - tTr) ≤ Real.log (P.reproduction etaB etaP (U tTr)) := by
  obtain ⟨-, hafter⟩ := hrun
  have hδ := P.delta_pos
  have hκ : 0 < P.beta * (1 - etaB) := mul_pos P.beta_pos (by linarith)
  set a : ℝ := (P.p * (1 - etaP)) * (P.beta * (1 - etaB)) / (P.c * P.delta) with ha
  have hR : ∀ u, P.reproduction etaB etaP u = u * a := by
    intro u
    simp only [Params.reproduction, ha]
    ring
  have hdU : ∀ t ∈ Ioo tTr tPeak,
      HasDerivAt U (-(P.beta * (1 - etaB)) * U t * V t) t := fun t ht =>
    ((hafter t ht.1.le).1).hasDerivAt (Ici_mem_nhds ht.1)
  have hdV : ∀ t ∈ Ioo tTr tPeak,
      HasDerivAt V ((P.reproduction etaB etaP (U t) - 1) * P.delta * V t) t := fun t ht =>
    ((hafter t ht.1.le).2).hasDerivAt (Ici_mem_nhds ht.1)
  have hcU : ContinuousOn U (Icc tTr tPeak) := fun t ht =>
    ((hafter t ht.1).1.continuousWithinAt).mono (fun s hs => hs.1)
  have hcV : ContinuousOn V (Icc tTr tPeak) := fun t ht =>
    ((hafter t ht.1).2.continuousWithinAt).mono (fun s hs => hs.1)
  have hdVp : HasDerivAt V ((P.reproduction etaB etaP (U tPeak) - 1) * P.delta * V tPeak)
      tPeak := (hafter tPeak hpeak.le).2.hasDerivAt (Ici_mem_nhds hpeak)
  have hzero := (hmax.isLocalMax (Ici_mem_nhds hpeak)).hasDerivAt_eq_zero hdVp
  have hR1 : P.reproduction etaB etaP (U tPeak) = 1 := by
    have hVp := hV tPeak hpeak.le
    rcases mul_eq_zero.1 hzero with h | h
    · rcases mul_eq_zero.1 h with h | h
      · linarith
      · exact absurd h hδ.ne'
    · exact absurd h hVp.ne'
  have ha_pos : 0 < a := by
    have h1 := hR1
    rw [hR] at h1
    have hUp := hU tPeak hpeak.le
    by_contra hneg
    have hneg := not_lt.1 hneg
    nlinarith
  have hUanti : AntitoneOn U (Icc tTr tPeak) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hcU
      (f' := fun t => -(P.beta * (1 - etaB)) * U t * V t) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact (hdU t ht).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have h1 := hU t ht.1.le
      have h2 := hV t ht.1.le
      have : 0 < P.beta * (1 - etaB) * U t * V t := by positivity
      linarith
  have hVmono : MonotoneOn V (Icc tTr tPeak) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hcV
      (f' := fun t => (P.reproduction etaB etaP (U t) - 1) * P.delta * V t) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact (hdV t ht).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have h1 : U tPeak ≤ U t := hUanti ⟨ht.1.le, ht.2.le⟩ ⟨hpeak.le, le_rfl⟩ ht.2.le
      have h2 : 1 ≤ P.reproduction etaB etaP (U t) := by
        rw [hR]
        rw [hR] at hR1
        nlinarith
      have h3 := hV t ht.1.le
      have : 0 ≤ (P.reproduction etaB etaP (U t) - 1) * P.delta * V t := by
        apply mul_nonneg (mul_nonneg (by linarith) hδ.le) h3.le
      exact this
  -- Gronwall comparison
  set v₀ := V tTr with hv₀
  set g : ℝ → ℝ := fun t => U t * Real.exp (P.beta * (1 - etaB) * v₀ * (t - tTr)) with hg
  have hgd : ∀ t ∈ Ioo tTr tPeak, HasDerivAt g
      ((-(P.beta * (1 - etaB)) * U t * V t) * Real.exp (P.beta * (1 - etaB) * v₀ * (t - tTr)) +
        U t * (Real.exp (P.beta * (1 - etaB) * v₀ * (t - tTr)) *
          (P.beta * (1 - etaB) * v₀ * 1))) t := by
    intro t ht
    have h1 : HasDerivAt (fun t => P.beta * (1 - etaB) * v₀ * (t - tTr))
        (P.beta * (1 - etaB) * v₀ * 1) t :=
      ((hasDerivAt_id t).sub_const tTr).const_mul _
    exact (hdU t ht).mul (HasDerivAt.exp h1)
  have hgc : ContinuousOn g (Icc tTr tPeak) := by
    refine hcU.mul ?_
    exact (by fun_prop : Continuous fun t : ℝ =>
      Real.exp (P.beta * (1 - etaB) * v₀ * (t - tTr))).continuousOn
  have hganti : AntitoneOn g (Icc tTr tPeak) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hgc
      (f' := fun t => (-(P.beta * (1 - etaB)) * U t * V t) *
        Real.exp (P.beta * (1 - etaB) * v₀ * (t - tTr)) +
        U t * (Real.exp (P.beta * (1 - etaB) * v₀ * (t - tTr)) *
          (P.beta * (1 - etaB) * v₀ * 1))) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact (hgd t ht).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have h1 : v₀ ≤ V t := hVmono ⟨le_rfl, hpeak.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1.le
      have h2 := hU t ht.1.le
      have h3 := Real.exp_pos (P.beta * (1 - etaB) * v₀ * (t - tTr))
      have : P.beta * (1 - etaB) * U t * Real.exp (P.beta * (1 - etaB) * v₀ * (t - tTr)) *
          (v₀ - V t) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      nlinarith
  have hgle : g tPeak ≤ g tTr := hganti ⟨le_rfl, hpeak.le⟩ ⟨hpeak.le, le_rfl⟩ hpeak.le
  have hexp : Real.exp (P.beta * (1 - etaB) * v₀ * (tPeak - tTr)) ≤
      P.reproduction etaB etaP (U tTr) := by
    have hUp := hU tPeak hpeak.le
    rw [hR]
    rw [hR] at hR1
    simp only [hg, sub_self, mul_zero, Real.exp_zero, mul_one] at hgle
    have hE := Real.exp_pos (P.beta * (1 - etaB) * v₀ * (tPeak - tTr))
    nlinarith
  have hpos : 0 < P.reproduction etaB etaP (U tTr) := by
    rw [hR]; exact mul_pos (hU tTr le_rfl) ha_pos
  have := (Real.le_log_iff_exp_le hpos).2 hexp
  linarith

end Domains.Biology.Epidemiology.CriticalAntiviralInhibition
