/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Domains.Biology.Epidemiology.VaccinationPriority
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vaccination effort and terminal burden

M. J. Penn and C. A. Donnelly, *Optimality of Maximal-Effort Vaccination*, Bulletin of
Mathematical Biology 85 (2023), doi:10.1007/s11538-023-01179-8, §§2–4 and Appendix A.
The control is the rate of first vaccinations in each group. Groups, initial conditions and
vaccine benefits are fixed when comparing policies. The endpoint counts removals according
to vaccination status **when infected**, not status at removal. The six balance laws below
are in integral form, so changing a rate at a null set does not alter the trajectory.
Cumulative doses are `VaccinationPriority.doses`, and the capacity, supply and group-size
constraints of problem (6) are `VaccinationPriority.Feasible`, both from the companion module
`Domains.Biology.Epidemiology.VaccinationPriority`.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.VaccinationEffort

open Filter MeasureTheory Set
open VaccinationPriority (doses)
open scoped Topology

/-- A finite-group model has group sizes `N`, initial masses `S₀, I₀`, four contact coefficients
`betaUU, betaUV, betaVU, betaVV` and two removal rates `muU, muV`. In `betaUV g j`, the first
status is that of the recipient in group `g` and the second is that of the source in group `j`.
`Model.Valid` imposes normalization and local effectiveness on these data. -/
structure Model (ι : Type*) where
  size : ι → ℝ
  initialS : ι → ℝ
  initialI : ι → ℝ
  betaUU : ι → ι → ℝ
  betaUV : ι → ι → ℝ
  betaVU : ι → ι → ℝ
  betaVV : ι → ι → ℝ
  muU : ι → ℝ
  muV : ι → ℝ

/-- The six masses `(S, I, R, Sᵛ, Iᵛ, Rᵛ)` of one group at one time. `S` and `Sᵛ`
distinguish current vaccination status; the infected and removed pairs distinguish vaccination
status **when infected**. Vaccination after infection does not reclassify a removal. -/
structure Mass where
  s : ℝ
  i : ℝ
  r : ℝ
  sv : ℝ
  iv : ℝ
  rv : ℝ

variable {ι : Type*} [Fintype ι]

/-- Group sizes sum to one: `∑ g, size g = 1`. In each group, `initialS, initialI ≥ 0`,
`initialS + initialI = size`, and `0 < muU ≤ muV`. For every ordered pair of groups, local
effectiveness means `0 ≤ betaVV ≤ betaUV ≤ betaUU` and `betaVV ≤ betaVU ≤ betaUU`;
there is no required order between `betaUV` and `betaVU`. -/
structure Model.Valid (m : Model ι) : Prop where
  normalized : ∑ g, m.size g = 1
  initial : ∀ g, 0 ≤ m.initialS g ∧ 0 ≤ m.initialI g ∧ m.initialS g + m.initialI g = m.size g
  protection : ∀ g j, 0 ≤ m.betaVV g j ∧ m.betaVV g j ≤ m.betaUV g j ∧
    m.betaVV g j ≤ m.betaVU g j ∧ m.betaUV g j ≤ m.betaUU g j ∧ m.betaVU g j ≤ m.betaUU g j
  removal : ∀ g, 0 < m.muU g ∧ m.muU g ≤ m.muV g

/-- Random assignment of first doses within a group gives the susceptible flow
`rate · susceptible / remaining`, where `remaining = N − W(t)` is the unvaccinated mass.
At exhaustion (`remaining = 0`) the value is zero, as stipulated in §2.1. -/
noncomputable def susceptibleDoses (rate susceptible remaining : ℝ) : ℝ :=
  rate * susceptible / remaining

/-- Equation (4): in a group of size `N`, cumulative standard per-susceptible effort
`w` produces the cumulative **dose count** `standardDoses N w = N · (1 − exp(−w))`.
The count is not the instantaneous per-susceptible rate. -/
noncomputable def standardDoses (size integratedHazard : ℝ) : ℝ :=
  size * (1 - Real.exp (-integratedHazard))

/-- If cumulative standard effort `w` has derivative `u` at `t`, then the
cumulative count `W(s) = standardDoses N (w s)` has derivative `(N − W(t)) · u` at `t`
(equation (4)). This identity does not divide by the remaining population. -/
theorem hasDerivAt_standardDoses (size : ℝ) {w : ℝ → ℝ} {u t : ℝ} (hw : HasDerivAt w u t) :
    HasDerivAt (fun s => standardDoses size (w s)) ((size - standardDoses size (w t)) * u) t := by
  have h := ((hw.neg.exp.const_sub 1).const_mul size)
  convert h using 1 <;> dsimp [standardDoses]
  ring

/-- `Balance x f a` means that for every `t ≥ 0` the flow `f` is integrable on `[0,t]`
and `x(t) = a + ∫₀ᵗ f(s) ds`. Thus `a` is the initial mass and the balance is unaffected by
changes to the flow on a null set. -/
def Balance (x f : ℝ → ℝ) (initial : ℝ) : Prop :=
  ∀ t ≥ 0, IntervalIntegrable f volume 0 t ∧ x t = initial + ∫ s in (0 : ℝ)..t, f s

/-- A state is physical if each of `S, I, R, Sᵛ, Iᵛ, Rᵛ` is at least zero. -/
def Mass.Nonnegative (x : Mass) : Prop :=
  0 ≤ x.s ∧ 0 ≤ x.i ∧ 0 ≤ x.r ∧ 0 ≤ x.sv ∧ 0 ≤ x.iv ∧ 0 ≤ x.rv

/-- Integral balance laws (1)–(2). In each group `g`, write `a` and `b` for the
flows of new infections into the unvaccinated and vaccinated cohorts, respectively:
`a = S · ∑ⱼ (betaUU g j · Iⱼ + betaUV g j · Iᵛⱼ)` and
`b = Sᵛ · ∑ⱼ (betaVU g j · Iⱼ + betaVV g j · Iᵛⱼ)`. Let `v = u · S / (N − ∫₀ᵗ u)`,
with `v = 0` at exhaustion, and let `r = muU · I`, `z = muV · Iᵛ` be the two removal flows.

For each `t ≥ 0`, all six masses are nonnegative and their values are
`S = initialS + ∫₀ᵗ (−a − v)`, `I = initialI + ∫₀ᵗ (a − r)`, `R = ∫₀ᵗ r`,
`Sᵛ = ∫₀ᵗ (−b + v)`, `Iᵛ = ∫₀ᵗ (b − z)`, and `Rᵛ = ∫₀ᵗ z`.
Each integrand is interval-integrable. The initial state is `(initialS, initialI, 0, 0, 0, 0)`. -/
def Model.Solves (m : Model ι) (u : ι → ℝ → ℝ) (x : ℝ → ι → Mass) : Prop :=
  ∀ g,
    let a := fun t => (∑ j, (m.betaUU g j * (x t j).i + m.betaUV g j * (x t j).iv)) * (x t g).s
    let b := fun t => (∑ j, (m.betaVU g j * (x t j).i + m.betaVV g j * (x t j).iv)) * (x t g).sv
    let v := fun t => susceptibleDoses (u g t) (x t g).s (m.size g - doses (u g) t)
    let r := fun t => m.muU g * (x t g).i
    let z := fun t => m.muV g * (x t g).iv
    (∀ t ≥ 0, (x t g).Nonnegative) ∧
    Balance (fun t => (x t g).s) (fun t => -a t - v t) (m.initialS g) ∧
    Balance (fun t => (x t g).i) (fun t => a t - r t) (m.initialI g) ∧
    Balance (fun t => (x t g).r) r 0 ∧
    Balance (fun t => (x t g).sv) (fun t => -b t + v t) 0 ∧
    Balance (fun t => (x t g).iv) (fun t => b t - z t) 0 ∧
    Balance (fun t => (x t g).rv) z 0

/-- A policy record contains group rates `rate g t`, a six-compartment `path t g`, and
three groupwise terminal values: `removed`, `removedV`, and `finalDoses`. Under `Admissible`,
these are the limits of `R`, `Rᵛ` and cumulative doses, respectively, as `t → ∞`. -/
structure Program (ι : Type*) where
  rate : ι → ℝ → ℝ
  path : ℝ → ι → Mass
  removed : ι → ℝ
  removedV : ι → ℝ
  finalDoses : ι → ℝ

/-- Class `C` (§3.1). Each group rate `u` is Lebesgue integrable on `ℝ` and satisfies
`|u(t)| ≤ K` for some group-specific bound `K` and every real `t`. For every `t ≥ 0`,
`u(t) ≥ 0` and `W(t) = VaccinationPriority.doses u t = ∫₀ᵗ u ≤ size`. The recorded path solves
the six physical balance laws; every other solution for those rates agrees with it on `[0,∞)`.
In each group, `R(t)`, `Rᵛ(t)` and `W(t)` tend to `removed`, `removedV` and `finalDoses`,
respectively, as `t → ∞`. Class `C` does not impose the aggregate resource bounds of
problem (6). -/
structure Admissible (m : Model ι) (P : Program ι) : Prop where
  integrable : ∀ g, Integrable (P.rate g)
  bounded : ∀ g, ∃ K : ℝ, ∀ t, |P.rate g t| ≤ K
  nonneg : ∀ g t, 0 ≤ t → 0 ≤ P.rate g t
  groupCap : ∀ g t, 0 ≤ t → doses (P.rate g) t ≤ m.size g
  solves : m.Solves P.rate P.path
  unique : ∀ x, m.Solves P.rate x → EqOn x P.path (Ici 0)
  limitU : ∀ g, Tendsto (fun t => (P.path t g).r) atTop (𝓝 (P.removed g))
  limitV : ∀ g, Tendsto (fun t => (P.path t g).rv) atTop (𝓝 (P.removedV g))
  limitDoses : ∀ g, Tendsto (doses (P.rate g)) atTop (𝓝 (P.finalDoses g))

/-- A program `P` is feasible for problem (6) if it is `Admissible` and its rates satisfy
the resource constraints `VaccinationPriority.Feasible m.size A B P.rate`: for every `t ≥ 0`,
`∑ g, P.rate g t ≤ A(t)` (delivery capacity) and `∑ g, ∫₀ᵗ P.rate g ≤ B(t)` (available
supply). That structure also asks, in each group and for every `t ≥ 0`, for integrability on
`[0,t]`, `P.rate g t ≥ 0` and `∫₀ᵗ P.rate g ≤ size g`; `Admissible` already imposes the last
two, and integrability on all of `ℝ`. -/
structure Feasible (m : Model ι) (A B : ℝ → ℝ) (P : Program ι) : Prop
    extends Admissible m P where
  resources : VaccinationPriority.Feasible m.size A B P.rate

/-- Group weights `p_g = weight g ≥ 0` and severity multipliers `κ_g = severity g ∈ [0,1]`.
A terminal removal contributes `p_g` if infection preceded vaccination and `p_g · κ_g` otherwise. -/
structure Weights (ι : Type*) where
  weight : ι → ℝ
  severity : ι → ℝ
  weight_nonneg : ∀ g, 0 ≤ weight g
  severity_mem : ∀ g, severity g ∈ Icc 0 1

/-- Equation (6): `burden w P = ∑ g, w.weight g · (P.removed g + w.severity g · P.removedV g)`.
For an admissible program the two counts are the limits of removals after infection before and
after vaccination, respectively. With all weights and multipliers one, the sum counts all
infections. It does not measure finite-time prevalence or finite-time deaths. -/
noncomputable def burden (w : Weights ι) (P : Program ι) : ℝ :=
  ∑ g, w.weight g * (P.removed g + w.severity g * P.removedV g)

/-- Suppose that in every group `Q.removed ≤ P.removed` and
`Q.removed + Q.removedV ≤ P.removed + P.removedV`. Then `burden w Q ≤ burden w P` for all
nonnegative group weights and all severity multipliers `κ ∈ [0,1]`. Indeed, `R + κ Rᵛ` equals
`(1 − κ) R + κ (R + Rᵛ)`; there is no need to assume `Q.removedV ≤ P.removedV`.
This is the weighting step of Proposition A.2.1, not the dynamical comparison itself. -/
theorem burden_le_of_terminal_comparison (w : Weights ι) {P Q : Program ι}
    (hU : ∀ g, Q.removed g ≤ P.removed g)
    (hAll : ∀ g, Q.removed g + Q.removedV g ≤ P.removed g + P.removedV g) :
    burden w Q ≤ burden w P := by
  apply Finset.sum_le_sum
  intro g _
  apply mul_le_mul_of_nonneg_left _ (w.weight_nonneg g)
  have h₁ := mul_le_mul_of_nonneg_left (hU g) (sub_nonneg.mpr (w.severity_mem g).2)
  have h₂ := mul_le_mul_of_nonneg_left (hAll g) (w.severity_mem g).1
  linarith only [h₁, h₂]

/-- `Dominates Q P` means that **Q dominates P**: in every group `g` and at every
`t ≥ 0`, `∫₀ᵗ P.rate g ≤ ∫₀ᵗ Q.rate g`. This compares cumulative first doses, not instantaneous
rates; an inequality between aggregate totals alone is insufficient. -/
def Dominates (Q P : Program ι) : Prop :=
  ∀ g t, 0 ≤ t → doses (P.rate g) t ≤ doses (Q.rate g) t

/-- Theorem 2's implicit maximal-effort rule. On `[0,∞)`, delivery capacity `A` and
supply `B` are nonnegative, and `B` is nondecreasing and differentiable within that half-line.
The rate `χ` is bounded there and integrable on every `[0,t]`. Write `X(t) = ∫₀ᵗ χ`. For each
`t ≥ 0`, `χ(t) = A(t)` if `X(t) < B(t)` and `χ(t) = min(A(t), B′(t))` otherwise, including
at equality. `B′` is the derivative within `[0,∞)`. The test integrates actual effort `χ`,
not delivery capacity `A`; no integrability of `χ` on the entire half-line is required. -/
structure Effort (A B χ : ℝ → ℝ) : Prop where
  capacity_nonneg : ∀ t ≥ 0, 0 ≤ A t
  supply_nonneg : ∀ t ≥ 0, 0 ≤ B t
  supply_mono : MonotoneOn B (Ici 0)
  supply_diff : DifferentiableOn ℝ B (Ici 0)
  localIntegral : ∀ t ≥ 0, IntervalIntegrable χ volume 0 t
  bounded : ∃ K : ℝ, ∀ t ≥ 0, |χ t| ≤ K
  rule : ∀ t ≥ 0, χ t = if doses χ t < B t then A t
    else min (A t) (derivWithin B (Ici 0) t)

/-- If `Effort A B χ` holds and `t ≥ 0`, then `χ(t) ≤ A(t)`: below available
supply the rate equals capacity, and at or above supply it is `min(A(t), B′(t))`. -/
theorem Effort.le_capacity {A B χ : ℝ → ℝ} (h : Effort A B χ) {t : ℝ} (ht : 0 ≤ t) :
    χ t ≤ A t := by
  rw [h.rule t ht]
  split
  · exact le_rfl
  · exact min_le_left _ _

/-- For a valid model of total size one, a program `P` feasible for
capacity `A` and supply `B`, and a maximal effort `χ` satisfying `Effort A B χ`, every `t ≥ 0`
satisfies `∑ g, ∫₀ᵗ P.rate g ≤ min(∫₀ᵗ χ, 1)` (Appendix A.5). The supply bound controls doses
at the last contact with supply; the rate bound controls the subsequent increment. -/
theorem Feasible.total_le_fullEffort {m : Model ι} (hm : m.Valid) {P : Program ι}
    {A B χ : ℝ → ℝ} (hP : Feasible m A B P) (h : Effort A B χ) {t : ℝ} (ht : 0 ≤ t) :
    ∑ g, doses (P.rate g) t ≤ min (doses χ t) 1 := by
  apply le_min _ ((Finset.sum_le_sum fun g _ => hP.groupCap g t ht).trans hm.normalized.le)
  let D := {s ∈ Icc 0 t | B s ≤ doses χ s}
  have hX : ContinuousOn (doses χ) (Icc 0 t) := by
    change ContinuousOn (fun b => ∫ x in (0 : ℝ)..b, χ x) (Icc 0 t)
    simpa only [uIcc_of_le ht] using
      intervalIntegral.continuousOn_primitive_interval' (h.localIntegral t ht) left_mem_uIcc
  have hD : IsCompact D := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_le (h.supply_diff.continuousOn.mono fun _ hs => hs.1) hX)
    (fun _ hs => hs.1)
  obtain ⟨s, hs, hmax⟩ := (hD.insert 0).exists_isGreatest (insert_nonempty 0 D)
  have hsI : s ∈ Icc 0 t := by
    rcases hs with e | hmem
    · simpa only [e] using (show (0 : ℝ) ∈ Icc 0 t from ⟨le_rfl, ht⟩)
    · exact hmem.1
  have hstart : ∑ g, doses (P.rate g) s ≤ doses χ s := by
    rcases hs with e | hmem
    · simp [e, doses]
    · exact (hP.resources.supply s hsI.1).trans hmem.2
  have hχ : IntervalIntegrable χ volume s t := (h.localIntegral t ht).mono_set (by
    rw [uIcc_of_le ht, uIcc_of_le hsI.2]; exact Icc_subset_Icc hsI.1 le_rfl)
  have hrate : Integrable (fun r => ∑ g, P.rate g r) :=
    integrable_finsetSum _ fun g _ => hP.integrable g
  have hinc := intervalIntegral.integral_mono_on_of_le_Ioo hsI.2
    hrate.intervalIntegrable hχ (fun r hr => show (∑ g, P.rate g r) ≤ χ r from by
      have hr₀ := hsI.1.trans hr.1.le
      have hrB : doses χ r < B r := lt_of_not_ge fun hBr =>
        hr.1.not_ge (hmax (mem_insert_of_mem _ (show r ∈ D from ⟨⟨hr₀, hr.2.le⟩, hBr⟩)))
      rw [h.rule r hr₀, ite_eq_left hrB]
      exact hP.resources.rate r hr₀)
  have bridge (r : ℝ) : doses (fun z => ∑ g, P.rate g z) r = ∑ g, doses (P.rate g) r :=
    intervalIntegral.integral_finsetSum fun g _ => (hP.integrable g).intervalIntegrable
  rw [← bridge] at hstart ⊢
  unfold doses at hstart ⊢
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := s) hrate.intervalIntegrable
    hrate.intervalIntegrable, ← intervalIntegral.integral_add_adjacent_intervals
      (h.localIntegral s hsI.1) hχ]
  exact add_le_add hstart hinc

/-- If `Effort A B χ`, `0 ≤ τ ≤ t`, and `target ≤ ∫₀^τ χ`, then
`min(∫₀ᵗ χ, target) = target`. The capped curve stays at its target after a hit; the result
does not assume that a target approached only asymptotically is reached in finite time. -/
theorem Effort.capped_eq_after {A B χ : ℝ → ℝ} (h : Effort A B χ) {target τ t : ℝ}
    (hτ : 0 ≤ τ) (ht : τ ≤ t) (hit : target ≤ doses χ τ) :
    min (doses χ t) target = target := by
  apply min_eq_right
  apply hit.trans
  have hi : IntervalIntegrable χ volume τ t := (h.localIntegral t (hτ.trans ht)).mono_set (by
    rw [uIcc_of_le ht, uIcc_of_le (hτ.trans ht)]; exact Icc_subset_Icc hτ le_rfl)
  have hnon := intervalIntegral.integral_nonneg (μ := volume) (f := χ) ht fun s hs => by
    rw [h.rule s (hτ.trans hs.1)]
    split
    · exact h.capacity_nonneg s (hτ.trans hs.1)
    · exact le_min (h.capacity_nonneg s (hτ.trans hs.1)) h.supply_mono.derivWithin_nonneg
  unfold doses
  rw [← intervalIntegral.integral_add_adjacent_intervals (h.localIntegral τ hτ) hi]
  exact le_add_of_nonneg_right hnon

/-- If `P` and `Q` are admissible for the same model and `Q` dominates
`P` in cumulative doses at every nonnegative time, then `P.finalDoses g ≤ Q.finalDoses g` for
every group `g`, by passage to the two limits at infinity. -/
theorem Dominates.finalDoses_le {m : Model ι} {P Q : Program ι} (h : Dominates Q P)
    (hP : Admissible m P) (hQ : Admissible m Q) (g : ι) : P.finalDoses g ≤ Q.finalDoses g :=
  le_of_tendsto_of_tendsto (hP.limitDoses g) (hQ.limitDoses g)
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => h g t ht)

/-- `Optimal m A B J P` means `P` is feasible under capacity `A` and supply `B`, and
`J(P) ≤ J(Q)` for every program `Q` feasible under those same constraints. -/
def Optimal (m : Model ι) (A B : ℝ → ℝ) (J : Program ι → ℝ) (P : Program ι) : Prop :=
  Feasible m A B P ∧ IsMinOn J {Q | Feasible m A B Q} P

/-- Let `J(V) = burden w V + F(V.finalDoses)` for any function `F`
of the terminal group-dose vector. If `P` minimizes `J` over feasible programs, `Q` is feasible
under the same constraints, `Q.finalDoses = P.finalDoses` and `burden w Q ≤ burden w P`,
then `Q` also minimizes `J`. Equal aggregate totals alone need not give the same cost. -/
theorem optimal_of_same_finalDoses {m : Model ι} {A B : ℝ → ℝ} (w : Weights ι)
    (F : (ι → ℝ) → ℝ) {P Q : Program ι}
    (hP : Optimal m A B (fun V => burden w V + F V.finalDoses) P)
    (hQ : Feasible m A B Q) (hd : Q.finalDoses = P.finalDoses) (hb : burden w Q ≤ burden w P) :
    Optimal m A B (fun V => burden w V + F V.finalDoses) Q := by
  refine ⟨hQ, isMinOn_iff.mpr fun V hV => ?_⟩
  change burden w Q + F Q.finalDoses ≤ burden w V + F V.finalDoses
  rw [hd]
  exact (add_le_add_left hb _).trans (isMinOn_iff.mp hP.2 V hV)

/-! ### A small, vulnerable group

M. J. Penn and C. A. Donnelly, *Asymptotic analysis of optimal vaccination policies*, Bulletin of
Mathematical Biology 85 (2023), article 15, doi:10.1007/s11538-022-01114-3, §§2–3 and
Appendices A–B, use the model above unchanged (§2.1). Their analysis of a small, vulnerable
group shrinks one group with its initial data, keeps every other datum fixed, and weights that
group by `1 / ε` (equations (22)–(24) and (30)). -/

omit [Fintype ι] in
/-- The rate conditions of the small-group analysis: those of `Model.Valid` without its
normalization and initial data. For every ordered pair of groups, local effectiveness
`0 ≤ betaVV ≤ betaUV ≤ betaUU` and `betaVV ≤ betaVU ≤ betaUU`; in each group
`0 < muU ≤ muV`. The source's constraint (18) states only the comparisons for a vaccinated
source, `betaUV ≤ betaUU` and `betaVV ≤ betaVU`, and `muU ≤ muV`, and refers to the companion
model for details. The proofs of its Theorems 1 and 2 (equations (A163) and (B218)–(B223)) also
use those for a vaccinated recipient, `betaVU ≤ betaUU` and `betaVV ≤ betaUV`.

Source: M. J. Penn and C. A. Donnelly, *Asymptotic analysis of optimal vaccination policies*,
Bulletin of Mathematical Biology 85 (2023), article 15, doi:10.1007/s11538-022-01114-3, §2.1,
equation (18), and Appendices A–B, equations (A163) and (B218)–(B223); M. J. Penn and
C. A. Donnelly, *Optimality of Maximal-Effort Vaccination*, Bulletin of Mathematical Biology 85
(2023), doi:10.1007/s11538-023-01179-8, for the model. -/
structure Model.Rates (m : Model ι) : Prop where
  protection : ∀ g j, 0 ≤ m.betaVV g j ∧ m.betaVV g j ≤ m.betaUV g j ∧
    m.betaVV g j ≤ m.betaVU g j ∧ m.betaUV g j ≤ m.betaUU g j ∧ m.betaVU g j ≤ m.betaUU g j
  removal : ∀ g, 0 < m.muU g ∧ m.muU g ≤ m.muV g

/-- A valid model satisfies the rate conditions of the small-group analysis.

Source: derived here. -/
theorem Model.Valid.rates {m : Model ι} (h : m.Valid) : m.Rates :=
  ⟨h.protection, h.removal⟩

omit [Fintype ι] in
/-- The small-group family of (30) and (22): group `v` of `m` gets size `ε`, initial susceptible
mass `σ ε` and initial infected mass `(1 - σ) ε`. Every other size and initial mass, and every
contact coefficient and removal rate, is that of `m`, so does not depend on `ε`. The group sizes
need not sum to one: with the other sizes fixed, the members of the family cannot all keep the
normalization (19), so it is not imposed.

Source: M. J. Penn and C. A. Donnelly, *Asymptotic analysis of optimal vaccination policies*,
Bulletin of Mathematical Biology 85 (2023), article 15, doi:10.1007/s11538-022-01114-3, equations
(22) and (30), and Appendix A, equation (A1). -/
def Model.smallGroup [DecidableEq ι] (m : Model ι) (v : ι) (σ ε : ℝ) : Model ι :=
  { m with
    size := Function.update m.size v ε
    initialS := Function.update m.initialS v (σ * ε)
    initialI := Function.update m.initialI v ((1 - σ) * ε) }

section SmallGroup

omit [Fintype ι]

variable [DecidableEq ι] (m : Model ι) (v : ι) (σ ε : ℝ)

/-- Group sizes in the small-group family: `ε` for group `v`, unchanged for the others.
An instance of `Function.update_apply`. -/
@[simp] theorem Model.smallGroup_size (g : ι) :
    (m.smallGroup v σ ε).size g = if g = v then ε else m.size g := by
  simp [Model.smallGroup, Function.update_apply]

/-- Initial susceptible masses in the small-group family: `σ ε` for group `v`, unchanged for the
others. An instance of `Function.update_apply`. -/
@[simp] theorem Model.smallGroup_initialS (g : ι) :
    (m.smallGroup v σ ε).initialS g = if g = v then σ * ε else m.initialS g := by
  simp [Model.smallGroup, Function.update_apply]

/-- Initial infected masses in the small-group family: `(1 - σ) ε` for group `v`, unchanged for the
others. An instance of `Function.update_apply`. -/
@[simp] theorem Model.smallGroup_initialI (g : ι) :
    (m.smallGroup v σ ε).initialI g = if g = v then (1 - σ) * ε else m.initialI g := by
  simp [Model.smallGroup, Function.update_apply]

@[simp] theorem Model.smallGroup_betaUU : (m.smallGroup v σ ε).betaUU = m.betaUU := rfl

@[simp] theorem Model.smallGroup_betaUV : (m.smallGroup v σ ε).betaUV = m.betaUV := rfl

@[simp] theorem Model.smallGroup_betaVU : (m.smallGroup v σ ε).betaVU = m.betaVU := rfl

@[simp] theorem Model.smallGroup_betaVV : (m.smallGroup v σ ε).betaVV = m.betaVV := rfl

@[simp] theorem Model.smallGroup_muU : (m.smallGroup v σ ε).muU = m.muU := rfl

@[simp] theorem Model.smallGroup_muV : (m.smallGroup v σ ε).muV = m.muV := rfl

/-- Shrinking a group changes no rate, so it keeps the rate conditions.

Source: M. J. Penn and C. A. Donnelly, *Asymptotic analysis of optimal vaccination policies*,
Bulletin of Mathematical Biology 85 (2023), article 15, doi:10.1007/s11538-022-01114-3, equation
(30): all other parameter values are independent of `ε`. -/
theorem Model.Rates.smallGroup {m : Model ι} (h : m.Rates) : (m.smallGroup v σ ε).Rates :=
  ⟨h.protection, h.removal⟩

/-- The shrunken group's initial masses add up to its size `ε`, for every `σ`.

Source: M. J. Penn and C. A. Donnelly, *Asymptotic analysis of optimal vaccination policies*,
Bulletin of Mathematical Biology 85 (2023), article 15, doi:10.1007/s11538-022-01114-3, equations
(14) and (30). -/
theorem Model.smallGroup_initial_add :
    (m.smallGroup v σ ε).initialS v + (m.smallGroup v σ ε).initialI v =
      (m.smallGroup v σ ε).size v := by
  rw [Model.smallGroup_initialS, Model.smallGroup_initialI, Model.smallGroup_size]
  simp only [↓reduceIte]
  ring

end SmallGroup

omit [Fintype ι] in
/-- The terminal recovered counts of a program, as the nonnegative final sizes of
equation (21): `removed` and `removedV`, truncated at zero. For an admissible program both are
limits of nonnegative masses, so the truncation changes nothing
(`Admissible.finalSize_unvaccinated`, `Admissible.finalSize_breakthrough`).

Source: M. J. Penn and C. A. Donnelly, *Asymptotic analysis of optimal vaccination policies*,
Bulletin of Mathematical Biology 85 (2023), article 15, doi:10.1007/s11538-022-01114-3, equation
(21). -/
noncomputable def Program.finalSize (P : Program ι) (g : ι) : VaccinationPriority.FinalSize :=
  ⟨(P.removed g).toNNReal, (P.removedV g).toNNReal⟩

/-- For an admissible program the unvaccinated final size is the limit `removed` itself.

Source: derived here. -/
theorem Admissible.finalSize_unvaccinated {m : Model ι} {P : Program ι} (hP : Admissible m P)
    (g : ι) : ((P.finalSize g).unvaccinated : ℝ) = P.removed g := by
  refine Real.coe_toNNReal _ (ge_of_tendsto (hP.limitU g) ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact ((hP.solves g).1 t ht).2.2.1

/-- For an admissible program the breakthrough final size is the limit `removedV` itself.

Source: derived here. -/
theorem Admissible.finalSize_breakthrough {m : Model ι} {P : Program ι} (hP : Admissible m P)
    (g : ι) : ((P.finalSize g).breakthrough : ℝ) = P.removedV g := by
  refine Real.coe_toNNReal _ (ge_of_tendsto (hP.limitV g) ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact ((hP.solves g).1 t ht).2.2.2.2.2

end Domains.Biology.Epidemiology.VaccinationEffort
