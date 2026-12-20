/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MathlibExt.Analysis.Normed.Algebra.MatrixExponentialIntertwining
import MathlibExt.Analysis.ODE.BarrierDissipation
import MathlibExt.Analysis.ODE.CompactIntervalDuhamel
import MathlibExt.Analysis.ODE.PolyhedralInvariant
import MathlibExt.Analysis.ODE.LocalExponentialStability
import MathlibExt.LinearAlgebra.Matrix.RouthHurwitzFinThree

/-!
# Competitive exclusion in a two-variant SIRS model

See `competitive_exclusion` for forward well-posedness, the reproduction threshold, and local
stability of the disease-free, single-variant, and coexistence equilibria.
-/

@[expose] public section

namespace WantedExt.Biology.SIRSCompetitiveExclusionWanted

open Filter
open scoped Topology

/-- Parameters of the two-variant SIRS model: the recruitment rate $\Lambda$ (`lambda`), the
death rates $d_S$, $d_{I_i}$ and $d_R$ (`dS`, `dI i`, `dR`), the transmission rates $\beta_i$
(`beta i`), recovery rates $\gamma_i$ (`gamma i`), detection rates $\rho_i$ (`rho i`) and the
waning rate $\delta$ (`delta`), for the variants $i = 1, 2$. The two variants are indexed by
`Fin 2`, with index `0` representing variant 1. The structure imposes no sign constraints. -/
structure Params where
  lambda : ℝ
  dS : ℝ
  dI : Fin 2 → ℝ
  dR : ℝ
  beta : Fin 2 → ℝ
  gamma : Fin 2 → ℝ
  rho : Fin 2 → ℝ
  delta : ℝ

/-- Coordinates `0`, `1`, `2`, `3` are respectively `S`, `I₁`, `I₂`, `R`. -/
abbrev State := Fin 4 → ℝ

/-- The nonnegative feasible region. -/
def stateSpace : Set State := {x | ∀ k, 0 ≤ x k}

/-- Total removal rate from infection with variant `i`. -/
noncomputable def removal (p : Params) (i : Fin 2) : ℝ :=
  p.gamma i + p.rho i + p.dI i

/-- The two-variant SIRS vector field, with one shared immune class and no co-infection: in
the notation of `Params`, at the state $(S, I_1, I_2, R)$ it is
$S' = \Lambda - \beta_1 S I_1 - \beta_2 S I_2 - d_S S + \delta R$,
$I_i' = \beta_i S I_i - (\gamma_i + \rho_i + d_{I_i}) I_i$ for $i = 1, 2$, and
$R' = (\gamma_1 + \rho_1) I_1 + (\gamma_2 + \rho_2) I_2 - (d_R + \delta) R$. -/
noncomputable def field (p : Params) (x : State) : State :=
  ![p.lambda - p.beta 0 * x 0 * x 1 - p.beta 1 * x 0 * x 2 - p.dS * x 0 + p.delta * x 3,
    p.beta 0 * x 0 * x 1 - removal p 0 * x 1,
    p.beta 1 * x 0 * x 2 - removal p 1 * x 2,
    (p.gamma 0 + p.rho 0) * x 1 + (p.gamma 1 + p.rho 1) * x 2 -
      (p.dR + p.delta) * x 3]

/-- The variant-specific reproduction number
$R_{0i} = \frac{\beta_i}{\gamma_i + \rho_i + d_{I_i}} \cdot \frac{\Lambda}{d_S}$, in the notation
of `Params`. -/
noncomputable def reproductionNumber (p : Params) (i : Fin 2) : ℝ :=
  p.beta i / removal p i * (p.lambda / p.dS)

/-- New-infection Jacobian on the two infected compartments at the disease-free state. -/
noncomputable def infectionMatrix (p : Params) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal (fun i => p.beta i * (p.lambda / p.dS))

/-- Removal Jacobian on the two infected compartments. -/
noncomputable def removalMatrix (p : Params) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal (removal p)

/-- The existing next-generation-matrix reproduction number for the concrete model. -/
noncomputable def R0 (p : Params) : ℝ :=
  MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0
    (infectionMatrix p) (removalMatrix p)

/-- The disease-free equilibrium $(S, I_1, I_2, R) = (\Lambda / d_S, 0, 0, 0)$. -/
noncomputable def diseaseFree (p : Params) : State := ![p.lambda / p.dS, 0, 0, 0]

/-- The single-variant equilibrium, including its algebraic continuation below threshold. -/
noncomputable def endemic (p : Params) (i : Fin 2) : State :=
  let S := removal p i / p.beta i
  let I := (p.lambda - p.dS * S) /
    (removal p i - p.delta * (p.gamma i + p.rho i) / (p.dR + p.delta))
  ![S, if i = 0 then I else 0, if i = 1 then I else 0,
    (p.gamma i + p.rho i) * I / (p.dR + p.delta)]

/-- A forward integral curve; at time zero the derivative is taken within `[0, ∞)`. -/
def IsSolution (p : Params) (x : ℝ → State) : Prop :=
  IsIntegralCurveOn x (fun _ => field p) (Set.Ici 0)

/-- Lyapunov stability relative to feasible initial states. -/
def IsLyapunovStable (p : Params) (e : State) : Prop :=
  ∀ ε > 0, ∃ r > 0, ∀ x : ℝ → State, IsSolution p x → x 0 ∈ stateSpace →
    dist (x 0) e < r → ∀ t, 0 ≤ t → dist (x t) e < ε

/-- A feasible equilibrium that is Lyapunov stable and attracts all sufficiently close
feasible initial states. Forward solution existence is stated separately below. -/
def IsAsymptoticallyStable (p : Params) (e : State) : Prop :=
  e ∈ stateSpace ∧ field p e = 0 ∧ IsLyapunovStable p e ∧
    ∃ r > 0, ∀ x : ℝ → State, IsSolution p x → x 0 ∈ stateSpace →
      dist (x 0) e < r → Tendsto x atTop (𝓝 e)

/-- Arbitrarily close strictly interior initial states have trajectories escaping a fixed
neighborhood of the equilibrium. -/
def IsUnstableTowardInterior (p : Params) (e : State) : Prop :=
  ∃ ε > 0, ∀ r > 0, ∃ (x : ℝ → State) (t : ℝ),
    IsSolution p x ∧ (∀ k, 0 < x 0 k) ∧ dist (x 0) e < r ∧
      0 ≤ t ∧ ε ≤ dist (x t) e

/-- Each base point in `B` is Lyapunov stable, and every sufficiently close feasible trajectory
converges to a point of the limit set `K`. Attraction is transverse: the limit need not be the
base point around which the initial neighborhood was taken. -/
def IsTransversallyAsymptoticallyStable (p : Params) (B K : Set State) : Prop :=
  ∀ e ∈ B, IsLyapunovStable p e ∧
    ∃ r > 0, ∀ x : ℝ → State, IsSolution p x → x 0 ∈ stateSpace →
      dist (x 0) e < r → ∃ q ∈ K, Tendsto x atTop (𝓝 q)

open Set Matrix
open scoped Matrix ENNReal
open MathlibExt.Analysis.ODE
open MathlibExt.Analysis.ODE.BarrierDissipation (hasDerivAt_extend)

private structure Admissible (p : Params) : Prop where
  recruitment : 0 < p.lambda
  susceptibleDeath : 0 < p.dS
  infectedDeath : ∀ i, 0 < p.dI i
  immuneDeath : 0 < p.dR
  transmission : ∀ i, 0 < p.beta i
  recovery : ∀ i, 0 ≤ p.gamma i
  detection : ∀ i, 0 ≤ p.rho i
  waning : 0 ≤ p.delta

private noncomputable def recoveredRate (p : Params) (i : Fin 2) : ℝ :=
  p.gamma i + p.rho i

private noncomputable def immuneLoss (p : Params) : ℝ := p.dR + p.delta

private noncomputable def threshold (p : Params) (i : Fin 2) : ℝ :=
  removal p i / p.beta i

private noncomputable def netRemoval (p : Params) (i : Fin 2) : ℝ :=
  removal p i - p.delta * recoveredRate p i / immuneLoss p

private noncomputable def endemicInfection (p : Params) (i : Fin 2) : ℝ :=
  (p.lambda - p.dS * threshold p i) / netRemoval p i

private lemma recoveredRate_nonneg {p : Params} (hp : Admissible p) (i : Fin 2) :
    0 ≤ recoveredRate p i := add_nonneg (hp.recovery i) (hp.detection i)

private lemma removal_pos {p : Params} (hp : Admissible p) (i : Fin 2) :
    0 < removal p i := add_pos_of_nonneg_of_pos (recoveredRate_nonneg hp i) (hp.infectedDeath i)

private lemma immuneLoss_pos {p : Params} (hp : Admissible p) :
    0 < immuneLoss p := add_pos_of_pos_of_nonneg hp.immuneDeath hp.waning

private lemma threshold_pos {p : Params} (hp : Admissible p) (i : Fin 2) :
    0 < threshold p i := div_pos (removal_pos hp i) (hp.transmission i)

private lemma beta_mul_threshold {p : Params} (hp : Admissible p) (i : Fin 2) :
    p.beta i * threshold p i = removal p i := by
  unfold threshold
  field_simp [(hp.transmission i).ne']

private lemma netRemoval_pos {p : Params} (hp : Admissible p) (i : Fin 2) :
    0 < netRemoval p i := by
  have he : netRemoval p i = p.dI i + p.dR * recoveredRate p i / immuneLoss p := by
    have hk : p.dR + p.delta ≠ 0 := (immuneLoss_pos hp).ne'
    unfold netRemoval immuneLoss removal recoveredRate
    field_simp [hk]
    ring
  rw [he]
  exact add_pos_of_pos_of_nonneg (hp.infectedDeath i)
    (div_nonneg (mul_nonneg hp.immuneDeath.le (recoveredRate_nonneg hp i))
      (immuneLoss_pos hp).le)

private lemma reproduction_eq {p : Params} (hp : Admissible p) (i : Fin 2) :
    reproductionNumber p i = (p.lambda / p.dS) / threshold p i := by
  unfold reproductionNumber threshold
  field_simp [(removal_pos hp i).ne', (hp.transmission i).ne', hp.susceptibleDeath.ne']

private lemma reproduction_cmp {p : Params} (hp : Admissible p) (i j : Fin 2) :
    reproductionNumber p i < reproductionNumber p j ↔ threshold p j < threshold p i := by
  rw [reproduction_eq hp, reproduction_eq hp, div_lt_div_iff₀ (threshold_pos hp i)
    (threshold_pos hp j)]
  have h := div_pos hp.recruitment hp.susceptibleDeath
  exact ⟨fun ht => lt_of_not_ge fun hh => ht.not_ge (mul_le_mul_of_nonneg_left hh h.le),
    fun ht => mul_lt_mul_of_pos_left ht h⟩

private lemma endemic_form (p : Params) (i : Fin 2) :
    endemic p i = ![threshold p i, if i = 0 then endemicInfection p i else 0,
      if i = 1 then endemicInfection p i else 0,
      recoveredRate p i * endemicInfection p i / immuneLoss p] := rfl

private lemma endemic_mul_netRemoval {p : Params} (hp : Admissible p) (i : Fin 2) :
    netRemoval p i * endemicInfection p i = p.lambda - p.dS * threshold p i := by
  unfold endemicInfection
  field_simp [(netRemoval_pos hp i).ne']

private lemma endemicInfection_sign {p : Params} (hp : Admissible p) (i : Fin 2) :
    (0 ≤ endemicInfection p i ↔ 1 ≤ reproductionNumber p i) ∧
      (0 < endemicInfection p i ↔ 1 < reproductionNumber p i) := by
  rw [reproduction_eq hp, le_div_iff₀ (threshold_pos hp i),
    lt_div_iff₀ (threshold_pos hp i), one_mul, le_div_iff₀ hp.susceptibleDeath,
    lt_div_iff₀ hp.susceptibleDeath, endemicInfection]
  simp only [le_div_iff₀ (netRemoval_pos hp i), lt_div_iff₀ (netRemoval_pos hp i), zero_mul]
  constructor <;> constructor <;> intro h <;> linarith

private lemma diseaseFree_equilibrium {p : Params} (hp : Admissible p) :
    diseaseFree p ∈ stateSpace ∧ field p (diseaseFree p) = 0 := by
  constructor
  · intro k
    fin_cases k <;> simp [diseaseFree, div_nonneg hp.recruitment.le hp.susceptibleDeath.le]
  · ext k
    fin_cases k <;> simp [diseaseFree, field]
    field_simp [hp.susceptibleDeath.ne']
    ring

private lemma endemic_equilibrium {p : Params} (hp : Admissible p) (i : Fin 2) :
    field p (endemic p i) = 0 ∧
      (endemic p i ∈ stateSpace ↔ 1 ≤ reproductionNumber p i) ∧
      (reproductionNumber p i = 1 → endemic p i = diseaseFree p) := by
  have hR := immuneLoss_pos hp
  have hnet := endemic_mul_netRemoval hp i
  have hImm : immuneLoss p * (recoveredRate p i * endemicInfection p i / immuneLoss p) =
      recoveredRate p i * endemicInfection p i := by field_simp [hR.ne']
  have hS : p.lambda - removal p i * endemicInfection p i - p.dS * threshold p i +
      p.delta * (recoveredRate p i * endemicInfection p i / immuneLoss p) = 0 := by
    unfold netRemoval at hnet
    linear_combination -hnet
  have hlast : (p.gamma i + p.rho i) * endemicInfection p i -
      (p.dR + p.delta) * (recoveredRate p i * endemicInfection p i / immuneLoss p) = 0 := by
    change recoveredRate p i * endemicInfection p i -
      immuneLoss p * (recoveredRate p i * endemicInfection p i / immuneLoss p) = 0
    rw [hImm, sub_self]
  refine ⟨?_, ?_, ?_⟩
  · ext k
    fin_cases i <;> fin_cases k
    all_goals first
      | solve | simp [field, endemic_form, beta_mul_threshold hp]
      | simpa [field, endemic_form, beta_mul_threshold hp] using hS
      | simpa [field, endemic_form] using hlast
  · rw [← (endemicInfection_sign hp i).1]
    constructor
    · intro h
      fin_cases i
      · simpa [endemic_form] using h 1
      · simpa [endemic_form] using h 2
    · intro h k
      have hrec := div_nonneg (mul_nonneg (recoveredRate_nonneg hp i) h) hR.le
      have hth := (threshold_pos hp i).le
      fin_cases i <;> fin_cases k <;> simp_all [endemic_form]
  · intro h
    have hs : p.lambda / p.dS = threshold p i := by
      rw [reproduction_eq hp, div_eq_iff (threshold_pos hp i).ne', one_mul] at h
      exact h
    have hI : endemicInfection p i = 0 := by
      rw [endemicInfection, ← hs, mul_comm p.dS, div_mul_cancel₀ _ hp.susceptibleDeath.ne',
        sub_self, zero_div]
    ext k
    fin_cases k <;> simp [endemic_form, diseaseFree, hs, hI]

private lemma infection_eq_at_equilibrium {p : Params} {e : State} (he : field p e = 0) :
    (p.beta 0 * e 0 - removal p 0) * e 1 = 0 ∧
      (p.beta 1 * e 0 - removal p 1) * e 2 = 0 := by
  constructor
  · have h := congrFun he 1
    simp [field] at h
    linear_combination h
  · have h := congrFun he 2
    simp [field] at h
    linear_combination h

private lemma susceptible_eq_of_infection {p : Params} (hp : Admissible p)
    {e : State} (he : field p e = 0) :
    (e 1 ≠ 0 → e 0 = threshold p 0) ∧ (e 2 ≠ 0 → e 0 = threshold p 1) := by
  obtain ⟨h₀, h₁⟩ := infection_eq_at_equilibrium he
  constructor
  · intro h
    rw [threshold, eq_div_iff (hp.transmission 0).ne']
    linear_combination sub_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_right h)
  · intro h
    rw [threshold, eq_div_iff (hp.transmission 1).ne']
    linear_combination sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_right h)

private lemma coexistence_reproduction_eq {p : Params} (hp : Admissible p) {e : State}
    (he : field p e = 0) (h₀ : 0 < e 1) (h₁ : 0 < e 2) :
    reproductionNumber p 0 = reproductionNumber p 1 := by
  obtain ⟨hs₀, hs₁⟩ := susceptible_eq_of_infection hp he
  rw [reproduction_eq hp, reproduction_eq hp, ← hs₀ h₀.ne', ← hs₁ h₁.ne']

private lemma equilibrium_balance {p : Params} (hp : Admissible p) {e : State}
    (he : field p e = 0) :
    p.lambda - p.dS * e 0 = netRemoval p 0 * e 1 + netRemoval p 1 * e 2 := by
  obtain ⟨h₀, h₁⟩ := infection_eq_at_equilibrium he
  have hS := congrFun he 0
  have hR := congrFun he 3
  simp only [field, Matrix.cons_val_zero, Matrix.cons_val_three, Pi.zero_apply] at hS hR
  change recoveredRate p 0 * e 1 + recoveredRate p 1 * e 2 - immuneLoss p * e 3 = 0 at hR
  unfold netRemoval
  apply (mul_right_cancel₀ (immuneLoss_pos hp).ne')
  field_simp [(immuneLoss_pos hp).ne']
  linear_combination immuneLoss p * (hS + h₀ + h₁) + p.delta * hR

private lemma diseaseFree_unique {p : Params} (hp : Admissible p)
    (hbelow : ∀ i, reproductionNumber p i < 1) {e : State} (hs : e ∈ stateSpace)
    (he : field p e = 0) : e = diseaseFree p := by
  have hb := equilibrium_balance hp he
  have hsle : e 0 ≤ p.lambda / p.dS := by
    apply (le_div_iff₀ hp.susceptibleDeath).2
    have h₀ := mul_nonneg (netRemoval_pos hp 0).le (hs 1)
    have h₁ := mul_nonneg (netRemoval_pos hp 1).le (hs 2)
    nlinarith
  have hlarge (i : Fin 2) : p.lambda / p.dS < threshold p i := by
    have h := hbelow i
    rwa [reproduction_eq hp, div_lt_iff₀ (threshold_pos hp i), one_mul] at h
  obtain ⟨hs₀, hs₁⟩ := susceptible_eq_of_infection hp he
  have h₀ : e 1 = 0 := not_not.mp fun h => (hlarge 0).not_ge ((hs₀ h).symm.trans_le hsle)
  have h₁ : e 2 = 0 := not_not.mp fun h => (hlarge 1).not_ge ((hs₁ h).symm.trans_le hsle)
  have hR := congrFun he 3
  simp [field, h₀, h₁] at hR
  have h₃ : e 3 = 0 := hR.resolve_left (immuneLoss_pos hp).ne'
  have hS : e 0 = p.lambda / p.dS := by
    rw [eq_div_iff hp.susceptibleDeath.ne']
    simp [h₀, h₁] at hb
    linarith
  ext k
  fin_cases k <;> simp [diseaseFree, hS, h₀, h₁, h₃]

private lemma field_locallyLipschitz (p : Params) : LocallyLipschitz (field p) := by
  have h : ContDiff ℝ 1 (field p) := by
    rw [contDiff_pi]
    intro k
    fin_cases k
    · change ContDiff ℝ 1 (fun x : State =>
        p.lambda - p.beta 0 * x 0 * x 1 - p.beta 1 * x 0 * x 2 - p.dS * x 0 + p.delta * x 3)
      fun_prop
    · change ContDiff ℝ 1 (fun x : State => p.beta 0 * x 0 * x 1 - removal p 0 * x 1)
      fun_prop
    · change ContDiff ℝ 1 (fun x : State => p.beta 1 * x 0 * x 2 - removal p 1 * x 2)
      fun_prop
    · change ContDiff ℝ 1 (fun x : State => recoveredRate p 0 * x 1 + recoveredRate p 1 * x 2 -
        immuneLoss p * x 3)
      fun_prop
  exact h.locallyLipschitz

-- The total population satisfies a linear upper bound on each positive trajectory.
private noncomputable def total (x : State) : ℝ := ∑ k, x k

private noncomputable def populationForm : Option (Fin 4) → State →L[ℝ] ℝ
  | none => ∑ k, ContinuousLinearMap.proj k
  | some k => -ContinuousLinearMap.proj k

private def populationBound (M : ℝ) : Option (Fin 4) → ℝ
  | none => M
  | some _ => 0

private lemma mem_population {x : State} {M : ℝ} :
    x ∈ polyhedron populationForm (populationBound M) ↔ x ∈ stateSpace ∧ total x ≤ M := by
  constructor
  · intro h
    refine ⟨fun k => neg_nonpos.mp (h (some k)), ?_⟩
    simpa [populationForm, populationBound, total, sum_apply] using h none
  · rintro ⟨h, hM⟩ (_ | k)
    · simpa [populationForm, populationBound, total, sum_apply] using hM
    · exact neg_nonpos.mpr (h k)

private lemma population_bounded (M : ℝ) :
    Bornology.IsBounded (polyhedron populationForm (populationBound M)) := by
  apply (Metric.isBounded_Icc (0 : State) (fun _ => M)).subset
  intro x hx
  obtain ⟨hn, hM⟩ := mem_population.mp hx
  exact ⟨hn, fun k => (Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ k)).trans hM⟩

private lemma population_boundary {p : Params} (hp : Admissible p) {d M : ℝ}
    (hDS : d ≤ p.dS) (hDI : ∀ i, d ≤ p.dI i) (hDR : d ≤ p.dR) (hM : p.lambda ≤ d * M) :
    ∀ x ∈ polyhedron populationForm (populationBound M), ∀ k,
      populationForm k x = populationBound M k → populationForm k (field p x) ≤ 0 := by
  intro x hx k hk
  obtain ⟨hn, -⟩ := mem_population.mp hx
  cases k with
  | none =>
    simp only [populationForm, populationBound, sum_apply,
      ContinuousLinearMap.proj_apply] at hk ⊢
    have h₀ := mul_le_mul_of_nonneg_right hDS (hn 0)
    have h₁ := mul_le_mul_of_nonneg_right (hDI 0) (hn 1)
    have h₂ := mul_le_mul_of_nonneg_right (hDI 1) (hn 2)
    have h₃ := mul_le_mul_of_nonneg_right hDR (hn 3)
    simp only [Fin.sum_univ_four] at hk ⊢
    simp [field, removal]
    nlinarith [congrArg (d * ·) hk]
  | some k =>
    simp only [populationForm, populationBound, neg_apply,
      ContinuousLinearMap.proj_apply, neg_eq_zero, neg_nonpos] at hk ⊢
    have h₀ := recoveredRate_nonneg hp 0
    have h₁ := recoveredRate_nonneg hp 1
    fin_cases k
    · change x 0 = 0 at hk
      simpa [field, hk] using (add_nonneg hp.recruitment.le (mul_nonneg hp.waning (hn 3)))
    · change x 1 = 0 at hk
      simp [field, hk]
    · change x 2 = 0 at hk
      simp [field, hk]
    · change x 3 = 0 at hk
      simpa [field, hk, recoveredRate] using
        add_nonneg (mul_nonneg h₀ (hn 1)) (mul_nonneg h₁ (hn 2))

private lemma exists_population {p : Params} (hp : Admissible p) {x₀ : State}
    (h₀ : x₀ ∈ stateSpace) :
    ∃ M, x₀ ∈ polyhedron populationForm (populationBound M) ∧
      ∀ x ∈ polyhedron populationForm (populationBound M), ∀ k,
        populationForm k x = populationBound M k → populationForm k (field p x) ≤ 0 := by
  let d := min (min p.dS p.dR) (min (p.dI 0) (p.dI 1))
  have hd : 0 < d := lt_min (lt_min hp.susceptibleDeath hp.immuneDeath)
    (lt_min (hp.infectedDeath 0) (hp.infectedDeath 1))
  let M := max (total x₀) (p.lambda / d)
  refine ⟨M, mem_population.mpr ⟨h₀, le_max_left _ _⟩,
    population_boundary hp (d := d) ((min_le_left _ _).trans (min_le_left _ _)) ?_
      ((min_le_left _ _).trans (min_le_right _ _)) ?_⟩
  · intro i
    fin_cases i
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  · have h := (div_le_iff₀ hd).mp (le_max_right (total x₀) (p.lambda / d))
    rwa [mul_comm] at h

private noncomputable def extendSolution (p : Params) (x : ℝ → State) (t : ℝ) : State :=
  if 0 ≤ t then x t else x 0 + t • field p (x 0)

private lemma extendSolution_of_nonneg (p : Params) (x : ℝ → State) {t : ℝ} (ht : 0 ≤ t) :
    extendSolution p x t = x t := ite_eq_left ht

private lemma extendSolution_deriv {p : Params} {x : ℝ → State} (hx : IsSolution p x)
    (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (extendSolution p x) (field p (extendSolution p x t)) t := by
  rw [extendSolution_of_nonneg p x ht]
  exact hasDerivAt_extend hx ht

private lemma solution_invariant {p : Params} (hp : Admissible p) {x : ℝ → State}
    (hx : IsSolution p x) (h₀ : x 0 ∈ stateSpace) (t : ℝ) (ht : 0 ≤ t) :
    x t ∈ stateSpace := by
  obtain ⟨M, hM, hb⟩ := exists_population hp h₀
  exact (mem_population.mp (mapsTo_polyhedron (field_locallyLipschitz p) hb
    (fun s hs => (hx s hs.1).mono Icc_subset_Ici_self) hM ⟨ht, le_rfl⟩)).1

private lemma solution_unique {p : Params} (hp : Admissible p) {x y : ℝ → State}
    (hx : IsSolution p x) (hy : IsSolution p y) (h₀ : x 0 ∈ stateSpace) (hxy : x 0 = y 0) :
    EqOn x y (Ici 0) := by
  obtain ⟨M, hM, hb⟩ := exists_population hp h₀
  have heq := eqOn_Ici_of_polyhedron (field_locallyLipschitz p) (population_bounded M) hb
    (extendSolution_deriv hx) (extendSolution_deriv hy)
    (by simpa [extendSolution] using hM) (by simpa [extendSolution] using hxy)
  intro t ht
  simpa [extendSolution, show 0 ≤ t from ht] using heq ht

private lemma solution_exists {p : Params} (hp : Admissible p) {x₀ : State}
    (h₀ : x₀ ∈ stateSpace) :
    ∃ x : ℝ → State, x 0 = x₀ ∧ IsSolution p x ∧
      ∀ y : ℝ → State, IsSolution p y → y 0 = x₀ → EqOn y x (Ici 0) := by
  obtain ⟨M, hM, hb⟩ := exists_population hp h₀
  obtain ⟨x, hx₀, hx⟩ := exists_forward_solution_polyhedron
    (field_locallyLipschitz p) (population_bounded M) hb 0 hM
  have hsol : IsSolution p x := fun t ht => (hx t ht).2.hasDerivWithinAt
  exact ⟨x, hx₀, hsol, fun y hy hy₀ => solution_unique hp hy hsol
    (hy₀ ▸ h₀) (hy₀.trans hx₀.symm)⟩

private lemma reproduction_max {p : Params} (hp : Admissible p) :
    R0 p = max (reproductionNumber p 0) (reproductionNumber p 1) := by
  have hdiag : ((infectionMatrix p * (removalMatrix p)⁻¹).map (algebraMap ℝ ℂ)) =
      diagonal (fun i => (reproductionNumber p i : ℂ)) := by
    have hinv : (removalMatrix p)⁻¹ = diagonal (fun i => (removal p i)⁻¹) := by
      apply Matrix.inv_eq_left_inv
      rw [removalMatrix, Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst j
        simp [(removal_pos hp i).ne']
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    rw [infectionMatrix, hinv, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      simp [reproductionNumber, div_eq_mul_inv, mul_right_comm]
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hrange : range (fun i : Fin 2 => (reproductionNumber p i : ℂ)) =
      {(reproductionNumber p 0 : ℂ), (reproductionNumber p 1 : ℂ)} := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · simp only [mem_insert_iff, mem_singleton_iff, mem_range]
      rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have hn (i : Fin 2) : 0 ≤ reproductionNumber p i := by
    rw [reproduction_eq hp]
    exact (div_pos (div_pos hp.recruitment hp.susceptibleDeath) (threshold_pos hp i)).le
  rw [R0, MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0, hdiag, spectralRadius,
    quasispectrum_eq_spectrum_union_zero, spectrum_diagonal, hrange, Set.insert_union,
    Set.union_singleton, iSup_insert, iSup_insert, iSup_singleton]
  simp [ENNReal.toReal_max, abs_of_nonneg (hn 0), abs_of_nonneg (hn 1)]

private def infectedCoordinate (i : Fin 2) : Fin 4 := i.castSucc.succ

private lemma infectedCoordinate_deriv {p : Params} {x : ℝ → State}
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (field p (x t)) t) (i : Fin 2) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun s => x s (infectedCoordinate i))
      ((p.beta i * x t 0 - removal p i) * x t (infectedCoordinate i)) t := by
  have hd := hasDerivAt_pi.mp (hx t ht) (infectedCoordinate i)
  refine hd.congr_deriv ?_
  fin_cases i <;> simp [infectedCoordinate, field, sub_mul]

private lemma unstable_of_invasion {p : Params} (hp : Admissible p) {e : State}
    (he : e ∈ stateSpace) {i : Fin 2} (hI : e (infectedCoordinate i) = 0)
    (hinv : threshold p i < e 0) : IsUnstableTowardInterior p e := by
  let ε := (e 0 - threshold p i) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hinv)
  let c := p.beta i * ε
  have hc : 0 < c := mul_pos (hp.transmission i) hε
  refine ⟨ε, hε, fun r hr => ?_⟩
  let x₀ : State := fun k => e k + r / 2
  have h₀ (k : Fin 4) : 0 < x₀ k := add_pos_of_nonneg_of_pos (he k) (half_pos hr)
  obtain ⟨x, hx₀, hx, -⟩ := solution_exists hp (fun k => (h₀ k).le)
  let y := extendSolution p x
  have hy t (ht : 0 ≤ t) : y t = x t := extendSolution_of_nonneg p x ht
  have hdist : dist (x 0) e < r := by
    rw [hx₀, dist_eq_norm]
    apply lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (half_pos hr).le).2 ?_) (half_lt_self hr)
    intro k
    simp [x₀, Real.norm_eq_abs, abs_of_pos hr]
  have hpos : 0 < y 0 (infectedCoordinate i) := by rw [hy 0 le_rfl, hx₀]; exact h₀ _
  have hescape : ∃ t, 0 ≤ t ∧ ε ≤ dist (x t) e := by
    by_contra! hn
    have hb t (ht : 0 ≤ t) (k : Fin 4) : |y t k - e k| < ε := by
      have hd := norm_le_pi_norm (y t - e) k
      rw [hy t ht] at hd
      simpa [hy t ht, Real.norm_eq_abs] using hd.trans_lt (by simpa [dist_eq_norm] using hn t ht)
    have hline t (ht : 0 ≤ t) : c ≤ p.beta i * y t 0 - removal p i := by
      have ht' : threshold p i + ε ≤ y t 0 := by
        have hh := (abs_lt.mp (hb t ht 0)).1
        dsimp [ε] at hh ⊢
        linarith
      have hm := mul_le_mul_of_nonneg_left ht' (hp.transmission i).le
      rw [mul_add, beta_mul_threshold hp] at hm
      dsimp [c]
      linarith
    have hgrowth t (ht : 0 ≤ t) :
        (y 0 (infectedCoordinate i)) * Real.exp (c * t) ≤ y t (infectedCoordinate i) :=
      mul_exp_le_of_hasDerivAt (infectedCoordinate_deriv (extendSolution_deriv hx) i)
        hpos (fun s hs h => mul_le_mul_of_nonneg_right (hline s hs) h.le) ht
    have hlim : Tendsto (fun t : ℝ => y 0 (infectedCoordinate i) * Real.exp (c * t))
        atTop atTop := by
      simpa [Function.comp_def, mul_comm] using
        (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc)).atTop_mul_const hpos
    obtain ⟨t, ht, hlarge⟩ := ((eventually_ge_atTop (0 : ℝ)).and
      (hlim (eventually_gt_atTop ε))).exists
    have hh := (abs_lt.mp (hb t ht (infectedCoordinate i))).2
    rw [hI, sub_zero] at hh
    exact (not_lt_of_ge (hgrowth t ht)) (hh.trans hlarge)
  obtain ⟨t, ht, hes⟩ := hescape
  exact ⟨x, t, hx, fun k => hx₀.symm ▸ h₀ k, hdist, ht, hes⟩

private lemma diseaseFree_unstable {p : Params} (hp : Admissible p)
    (h : 1 < max (reproductionNumber p 0) (reproductionNumber p 1)) :
    ¬ IsLyapunovStable p (diseaseFree p) := by
  have hi : ∃ i, 1 < reproductionNumber p i := by
    rcases lt_max_iff.mp h with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  obtain ⟨i, hi⟩ := hi
  have hth : threshold p i < diseaseFree p 0 := by
    simpa [reproduction_eq hp, one_lt_div (threshold_pos hp i), diseaseFree] using hi
  have hz : diseaseFree p (infectedCoordinate i) = 0 := by
    fin_cases i <;> simp [diseaseFree, infectedCoordinate]
  obtain ⟨ε, hε, h⟩ := unstable_of_invasion hp (diseaseFree_equilibrium hp).1 hz hth
  intro hstab
  obtain ⟨r, hr, hs⟩ := hstab ε hε
  obtain ⟨x, t, hx, hpos, hnear, ht, hfar⟩ := h r hr
  exact (not_lt_of_ge hfar) (hs x hx (fun k => (hpos k).le) hnear t ht)

private lemma endemic_unstable {p : Params} (hp : Admissible p) {i j : Fin 2}
    (hij : i ≠ j) (hj : 1 < reproductionNumber p j)
    (hji : reproductionNumber p j < reproductionNumber p i) :
    IsUnstableTowardInterior p (endemic p j) := by
  have hth : threshold p i < threshold p j := (reproduction_cmp hp j i).mp hji
  apply unstable_of_invasion hp ((endemic_equilibrium hp j).2.1.mpr hj.le) (i := i)
  · fin_cases i <;> fin_cases j <;> simp_all [infectedCoordinate, endemic_form]
  · simpa [endemic_form] using hth

private lemma threshold_eq_of_reproduction_eq {p : Params} (hp : Admissible p)
    (h : reproductionNumber p 0 = reproductionNumber p 1) : threshold p 0 = threshold p 1 := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with hlt | hlt
  · exact (ne_of_gt ((reproduction_cmp hp 1 0).mpr hlt)) h
  · exact (ne_of_lt ((reproduction_cmp hp 0 1).mpr hlt)) h

private lemma coexistence_segment {p : Params} (hp : Admissible p)
    (hth : threshold p 0 = threshold p 1) (h₀ : 0 < endemicInfection p 0)
    (h₁ : 0 < endemicInfection p 1) :
    endemic p 0 ≠ endemic p 1 ∧
    (∀ e ∈ segment ℝ (endemic p 0) (endemic p 1), e ∈ stateSpace ∧ field p e = 0) ∧
    (∀ e ∈ openSegment ℝ (endemic p 0) (endemic p 1), 0 < e 1 ∧ 0 < e 2) ∧
    (∀ x : ℝ → State, IsSolution p x → x 0 ∈ segment ℝ (endemic p 0) (endemic p 1) →
      ∀ t, 0 ≤ t → x t = x 0) := by
  have heq : ∀ e ∈ segment ℝ (endemic p 0) (endemic p 1), e ∈ stateSpace ∧ field p e = 0 := by
    rintro e ⟨a, b, ha, hb, hab, rfl⟩
    have h₀s := ((endemic_equilibrium hp 0).2.1.mpr ((endemicInfection_sign hp 0).1.mp h₀.le))
    have h₁s := ((endemic_equilibrium hp 1).2.1.mpr ((endemicInfection_sign hp 1).1.mp h₁.le))
    refine ⟨fun k => add_nonneg (mul_nonneg ha (h₀s k)) (mul_nonneg hb (h₁s k)), ?_⟩
    have hS : (a • endemic p 0 + b • endemic p 1) 0 = threshold p 0 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, endemic_form, cons_val_zero, ← hth]
      rw [← add_mul, hab, one_mul]
    have hF : field p (a • endemic p 0 + b • endemic p 1) =
        a • field p (endemic p 0) + b • field p (endemic p 1) := by
      ext k
      fin_cases k <;>
        simp only [field, hS] <;>
        simp [endemic_form, ← hth]
      · linear_combination (p.dS * threshold p 0 - p.lambda) * hab
      all_goals ring
    rw [hF, (endemic_equilibrium hp 0).1, (endemic_equilibrium hp 1).1]
    simp
  refine ⟨?_, heq, ?_, ?_⟩
  · intro h
    exact h₀.ne' (by simpa [endemic_form] using congrFun h 1)
  · rintro e ⟨a, b, ha, hb, -, rfl⟩
    simpa [endemic_form] using And.intro (mul_pos ha h₀) (mul_pos hb h₁)
  · intro x hx hmem t ht
    have hs : IsSolution p (fun _ => x 0) := by
      intro u _
      change HasDerivWithinAt (fun _ : ℝ => x 0) (field p (x 0)) (Ici 0) u
      rw [(heq _ hmem).2]
      exact hasDerivWithinAt_const _ _ _
    exact solution_unique hp hx hs (heq _ hmem).1 rfl ht

private noncomputable def jacobian (p : Params) (e : State) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-(p.dS + p.beta 0 * e 1 + p.beta 1 * e 2), -(p.beta 0 * e 0), -(p.beta 1 * e 0), p.delta;
     p.beta 0 * e 1, p.beta 0 * e 0 - removal p 0, 0, 0;
     p.beta 1 * e 2, 0, p.beta 1 * e 0 - removal p 1, 0;
     0, recoveredRate p 0, recoveredRate p 1, -immuneLoss p]

private lemma field_hasFDerivAt (p : Params) (e : State) :
    HasFDerivAt (field p) (LinearMap.toContinuousLinearMap (toLin' (jacobian p e))) e := by
  have h (i : Fin 4) := hasFDerivAt_apply (𝕜 := ℝ) i e
  have h₀ := ((h 0).const_mul (p.beta 0)).mul (h 1)
  have h₁ := ((h 0).const_mul (p.beta 1)).mul (h 2)
  rw [hasFDerivAt_pi']
  intro i
  fin_cases i
  · change HasFDerivAt (fun z : State => p.lambda - p.beta 0 * z 0 * z 1 -
      p.beta 1 * z 0 * z 2 - p.dS * z 0 + p.delta * z 3) _ e
    convert (((h₀.const_sub p.lambda).sub h₁).sub
      ((h 0).const_mul p.dS)).add ((h 3).const_mul p.delta) using 1
    ext v
    simp [jacobian, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_four]
    ring
  · change HasFDerivAt (fun z : State => p.beta 0 * z 0 * z 1 - removal p 0 * z 1) _ e
    convert h₀.sub ((h 1).const_mul (removal p 0)) using 1
    ext v
    simp [jacobian, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_four]
    ring
  · change HasFDerivAt (fun z : State => p.beta 1 * z 0 * z 2 - removal p 1 * z 2) _ e
    convert h₁.sub ((h 2).const_mul (removal p 1)) using 1
    ext v
    simp [jacobian, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_four]
    ring
  · change HasFDerivAt (fun z : State => recoveredRate p 0 * z 1 +
      recoveredRate p 1 * z 2 - immuneLoss p * z 3) _ e
    convert (((h 1).const_mul (recoveredRate p 0)).add
      ((h 2).const_mul (recoveredRate p 1))).sub ((h 3).const_mul (immuneLoss p)) using 1
    ext v
    simp [jacobian, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_four]
    ring

private noncomputable def transverseMatrix (D a b k δ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-D, -1, δ; a, 0, 0; -b, 0, -k]

private lemma transverse_hurwitz {D a b k δ : ℝ} (hD : 0 < D) (ha : 0 < a)
    (hb : 0 ≤ b) (hk : 0 < k) (hδ : 0 ≤ δ) : (transverseMatrix D a b k δ).IsHurwitz := by
  let A := transverseMatrix D a b k δ
  obtain ⟨h₂, h₁, h₀⟩ := Matrix.charpoly_coeff_fin_three A
  apply (Matrix.isHurwitz_iff_charpoly_coeff_fin_three A).2
  rw [h₂, h₁, h₀]
  have h₂' : -A.trace = D + k := by simp [A, transverseMatrix, Matrix.trace_fin_three, add_comm]
  have h₀' : -A.det = a * k := by simp [A, transverseMatrix, Matrix.det_fin_three, mul_comm]
  have h₁' : A 0 0 * A 1 1 - A 0 1 * A 1 0 +
      (A 0 0 * A 2 2 - A 0 2 * A 2 0) + (A 1 1 * A 2 2 - A 1 2 * A 2 1) =
        a + (D * k + δ * b) := by simp [A, transverseMatrix]
  rw [h₂', h₀', h₁']
  have h : (D + k) * (a + (D * k + δ * b)) - a * k =
      D * a + (D + k) * (D * k + δ * b) := by ring
  have hh : 0 < D * a + (D + k) * (D * k + δ * b) := by positivity
  exact ⟨add_pos hD hk, mul_pos ha hk, by linarith⟩

private lemma mem_spectrum_iff_vector {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) :
    μ ∈ spectrum ℂ A ↔ ∃ v : Fin n → ℂ, v ≠ 0 ∧ A *ᵥ v = μ • v := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    exact ⟨v, hv.2, by simpa [Module.End.mem_eigenspace_iff] using hv.1⟩
  · rintro ⟨v, hn, hv⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨by simpa [Module.End.mem_eigenspace_iff] using hv, hn⟩

private lemma mul_eq_eigenvalue_zero {μ v : ℂ} {r : ℝ}
    (hμ : 0 ≤ μ.re) (hr : r < 0) (h : (r : ℂ) * v = μ * v) : v = 0 := by
  apply (mul_eq_zero.mp (show ((r : ℂ) - μ) * v = 0 by rw [sub_mul, h, sub_self])).resolve_left
  intro he
  have hre := congrArg Complex.re (sub_eq_zero.mp he)
  simp at hre
  linarith

-- Any eigenvector with nonnegative spectral real part has zero coordinates for absent variants.
-- The remaining coordinates project to the three-dimensional Hurwitz system when infection is
-- present, and satisfy scalar eigenvalue equations when both variants are absent.
private lemma jacobian_hurwitz {p : Params} (hp : Admissible p) {e : State}
    (he : e ∈ stateSpace)
    (h₀ : (e 1 = 0 ∧ p.beta 0 * e 0 - removal p 0 < 0) ∨
      (0 < e 1 ∧ p.beta 0 * e 0 = removal p 0))
    (h₁ : (e 2 = 0 ∧ p.beta 1 * e 0 - removal p 1 < 0) ∨
      (0 < e 2 ∧ p.beta 1 * e 0 = removal p 1))
    (habsent : e 1 = 0 ∨ e 2 = 0) : (jacobian p e).IsHurwitz := by
  intro μ hμ
  by_contra! hμr
  obtain ⟨v, hv, heig⟩ := (mem_spectrum_iff_vector _ _).1 hμ
  let D := p.dS + p.beta 0 * e 1 + p.beta 1 * e 2
  let a₀ := p.beta 0 * e 1
  let a₁ := p.beta 1 * e 2
  let k := immuneLoss p
  let c₀ := netRemoval p 0
  let c₁ := netRemoval p 1
  let g₀ := recoveredRate p 0
  let g₁ := recoveredRate p 1
  let a := c₀ * a₀ + c₁ * a₁
  let b := (g₀ * a₀ + g₁ * a₁) / k
  have hD : 0 < D := by
    dsimp [D]
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg hp.susceptibleDeath (mul_nonneg (hp.transmission 0).le (he 1)))
      (mul_nonneg (hp.transmission 1).le (he 2))
  have hk : 0 < k := immuneLoss_pos hp
  have hA₀ : 0 ≤ a₀ := mul_nonneg (hp.transmission 0).le (he 1)
  have hA₁ : 0 ≤ a₁ := mul_nonneg (hp.transmission 1).le (he 2)
  have hC₀ : 0 < c₀ := netRemoval_pos hp 0
  have hC₁ : 0 < c₁ := netRemoval_pos hp 1
  have hG₀ : 0 ≤ g₀ := recoveredRate_nonneg hp 0
  have hG₁ : 0 ≤ g₁ := recoveredRate_nonneg hp 1
  have hv₀ : -(D : ℂ) * v 0 - (p.beta 0 * e 0 : ℝ) * v 1 -
      (p.beta 1 * e 0 : ℝ) * v 2 + (p.delta : ℂ) * v 3 = μ * v 0 := by
    simpa [jacobian, D, Matrix.mulVec, dotProduct, Fin.sum_univ_four, sub_eq_add_neg,
      neg_mul] using congrFun heig 0
  have hv₁ : (a₀ : ℂ) * v 0 + (p.beta 0 * e 0 - removal p 0 : ℝ) * v 1 = μ * v 1 := by
    simpa [jacobian, a₀, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun heig 1
  have hv₂ : (a₁ : ℂ) * v 0 + (p.beta 1 * e 0 - removal p 1 : ℝ) * v 2 = μ * v 2 := by
    simpa [jacobian, a₁, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun heig 2
  have hv₃ : (g₀ : ℂ) * v 1 + (g₁ : ℂ) * v 2 - (k : ℂ) * v 3 = μ * v 3 := by
    simpa [jacobian, k, g₀, g₁, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      sub_eq_add_neg, neg_mul] using congrFun heig 3
  have hz₀ (hz : e 1 = 0) : v 1 = 0 := by
    rcases h₀ with h | h
    · exact mul_eq_eigenvalue_zero hμr h.2 (by simpa [a₀, hz] using hv₁)
    · exact (h.1.ne' hz).elim
  have hz₁ (hz : e 2 = 0) : v 2 = 0 := by
    rcases h₁ with h | h
    · exact mul_eq_eigenvalue_zero hμr h.2 (by simpa [a₁, hz] using hv₂)
    · exact (h.1.ne' hz).elim
  rcases eq_or_lt_of_le (show 0 ≤ a from add_nonneg (mul_nonneg hC₀.le hA₀)
    (mul_nonneg hC₁.le hA₁)) with ha | ha
  · have hzero₀ : e 1 = 0 := by
      dsimp [a, a₀, a₁] at ha
      rcases (add_eq_zero_iff_of_nonneg (mul_nonneg hC₀.le hA₀)
        (mul_nonneg hC₁.le hA₁)).1 ha.symm with ⟨hh, -⟩
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hC₀.ne')).resolve_left
        (hp.transmission 0).ne'
    have hzero₁ : e 2 = 0 := by
      dsimp [a, a₀, a₁] at ha
      rcases (add_eq_zero_iff_of_nonneg (mul_nonneg hC₀.le hA₀)
        (mul_nonneg hC₁.le hA₁)).1 ha.symm with ⟨-, hh⟩
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hC₁.ne')).resolve_left
        (hp.transmission 1).ne'
    have h₁z := hz₀ hzero₀
    have h₂z := hz₁ hzero₁
    have h₃z := mul_eq_eigenvalue_zero hμr (neg_lt_zero.mpr hk)
      (by simpa [h₁z, h₂z, neg_mul] using hv₃)
    have h₀z := mul_eq_eigenvalue_zero hμr (neg_lt_zero.mpr hD)
      (by simpa [h₁z, h₂z, h₃z] using hv₀)
    apply hv
    ext j
    fin_cases j <;> assumption
  · let u : ℂ := (c₀ : ℂ) * v 1 + (c₁ : ℂ) * v 2
    let w : ℂ := v 3 - ((g₀ : ℂ) * v 1 + (g₁ : ℂ) * v 2) / k
    have he₀ : (p.beta 0 * e 0 : ℝ) * v 1 = (removal p 0 : ℂ) * v 1 := by
      rcases h₀ with h | h
      · rw [hz₀ h.1]; simp
      · rw [h.2]
    have he₁ : (p.beta 1 * e 0 : ℝ) * v 2 = (removal p 1 : ℂ) * v 2 := by
      rcases h₁ with h | h
      · rw [hz₁ h.1]; simp
      · rw [h.2]
    have hv₁' : (a₀ : ℂ) * v 0 = μ * v 1 := by
      push_cast at hv₁ he₀
      linear_combination hv₁ - he₀
    have hv₂' : (a₁ : ℂ) * v 0 = μ * v 2 := by
      push_cast at hv₂ he₁
      linear_combination hv₂ - he₁
    have hP₀ : -(D : ℂ) * v 0 - u + (p.delta : ℂ) * w = μ * v 0 := by
      dsimp [u, w, c₀, c₁, netRemoval]
      change -(D : ℂ) * v 0 -
        ((removal p 0 - p.delta * g₀ / k : ℝ) * v 1 +
         (removal p 1 - p.delta * g₁ / k : ℝ) * v 2) +
        (p.delta : ℂ) * (v 3 - ((g₀ : ℂ) * v 1 + (g₁ : ℂ) * v 2) / k) = μ * v 0
      push_cast at hv₀ he₀ he₁ ⊢
      linear_combination hv₀ + he₀ + he₁
    have hP₁ : (a : ℂ) * v 0 = μ * u := by
      dsimp [a, u]
      push_cast
      linear_combination (c₀ : ℂ) * hv₁' + (c₁ : ℂ) * hv₂'
    have hP₂ : -(b : ℂ) * v 0 - (k : ℂ) * w = μ * w := by
      have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
      dsimp [b, w]
      push_cast
      field_simp
      linear_combination (k : ℂ) * hv₃ - (g₀ : ℂ) * hv₁' - (g₁ : ℂ) * hv₂'
    let z : Fin 3 → ℂ := ![v 0, u, w]
    have hz : z ≠ 0 := by
      intro h
      have hx : v 0 = 0 := congrFun h 0
      have hu : u = 0 := congrFun h 1
      have hw : w = 0 := congrFun h 2
      have hc₀ : (c₀ : ℂ) ≠ 0 := by exact_mod_cast hC₀.ne'
      have hc₁ : (c₁ : ℂ) ≠ 0 := by exact_mod_cast hC₁.ne'
      have hvs : v 1 = 0 ∧ v 2 = 0 := by
        rcases habsent with h | h
        · have h' := hz₀ h
          exact ⟨h', (mul_eq_zero.mp (by simpa [u, h'] using hu)).resolve_left hc₁⟩
        · have h' := hz₁ h
          exact ⟨(mul_eq_zero.mp (by simpa [u, h'] using hu)).resolve_left hc₀, h'⟩
      have hR : v 3 = 0 := by simpa [w, hvs.1, hvs.2] using hw
      apply hv
      ext j
      fin_cases j
      · exact hx
      · exact hvs.1
      · exact hvs.2
      · exact hR
    have htrans : ((transverseMatrix D a b k p.delta).map (algebraMap ℝ ℂ)) *ᵥ z = μ • z := by
      ext j
      fin_cases j
      · simpa [transverseMatrix, z, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          sub_eq_add_neg, neg_mul] using hP₀
      · simpa [transverseMatrix, z, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hP₁
      · simpa [transverseMatrix, z, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          sub_eq_add_neg, neg_mul] using hP₂
    have hb : 0 ≤ b := div_nonneg (add_nonneg (mul_nonneg hG₀ hA₀) (mul_nonneg hG₁ hA₁)) hk.le
    exact (transverse_hurwitz hD ha hb hk hp.waning μ
      ((mem_spectrum_iff_vector _ _).2 ⟨z, hz, htrans⟩)).not_ge hμr

private lemma stable_of_hurwitz {p : Params} {e : State} (he : e ∈ stateSpace)
    (hF : field p e = 0) (hJ : (jacobian p e).IsHurwitz) : IsAsymptoticallyStable p e := by
  obtain ⟨r, C, α, hr, hC, hα, hd⟩ :=
    LinearizedStability.globalSolution_decay_of_hasFDerivAt hF (field_hasFDerivAt p e) hJ
  have hdec (x : ℝ → State) (hx : IsSolution p x) (h₀ : dist (x 0) e < r) :
      ∀ t, 0 ≤ t → dist (x t) e ≤ C * Real.exp (-(α * t)) * dist (x 0) e := by
    intro t ht
    have h := hd (extendSolution p x) (extendSolution_deriv hx)
      (by simpa [extendSolution, dist_eq_norm] using h₀) t ht
    simpa [extendSolution, ht, dist_eq_norm] using h
  refine ⟨he, hF, ?_, r, hr, ?_⟩
  · intro ε hε
    refine ⟨min r (ε / C), lt_min hr (div_pos hε hC), fun x hx _ h₀ t ht => ?_⟩
    have hexp : Real.exp (-(α * t)) ≤ 1 := Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hα.le ht))
    calc
      dist (x t) e ≤ C * Real.exp (-(α * t)) * dist (x 0) e :=
        hdec x hx (h₀.trans_le (min_le_left _ _)) t ht
      _ ≤ C * 1 * dist (x 0) e := by gcongr
      _ < ε := by
        rw [mul_one, mul_comm, ← lt_div_iff₀ hC]
        exact h₀.trans_le (min_le_right _ _)
  · intro x hx _ h₀
    have hlim : Tendsto (fun t : ℝ => Real.exp (-(α * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hα))
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      ((eventually_ge_atTop (0 : ℝ)).mono (hdec x hx h₀))
    simpa using (hlim.const_mul C).mul_const (dist (x 0) e)

private lemma diseaseFree_stable {p : Params} (hp : Admissible p)
    (hbelow : ∀ i, reproductionNumber p i < 1) :
    IsAsymptoticallyStable p (diseaseFree p) := by
  have hrate (i : Fin 2) : p.beta i * (p.lambda / p.dS) - removal p i < 0 := by
    have h := hbelow i
    rw [reproduction_eq hp, div_lt_iff₀ (threshold_pos hp i), one_mul] at h
    exact sub_neg.mpr (by
      rw [← beta_mul_threshold hp i]
      exact mul_lt_mul_of_pos_left h (hp.transmission i))
  exact stable_of_hurwitz (diseaseFree_equilibrium hp).1 (diseaseFree_equilibrium hp).2
    (jacobian_hurwitz hp (diseaseFree_equilibrium hp).1
      (Or.inl ⟨rfl, hrate 0⟩) (Or.inl ⟨rfl, hrate 1⟩) (Or.inl rfl))

private lemma endemic_stable {p : Params} (hp : Admissible p) {i j : Fin 2} (hij : i ≠ j)
    (hi : 1 < reproductionNumber p i) (hji : reproductionNumber p j < reproductionNumber p i) :
    IsAsymptoticallyStable p (endemic p i) := by
  have hpos := (endemicInfection_sign hp i).2.mpr hi
  have hrate : p.beta j * threshold p i - removal p j < 0 := by
    rw [sub_neg, ← beta_mul_threshold hp j]
    exact mul_lt_mul_of_pos_left ((reproduction_cmp hp j i).mp hji) (hp.transmission j)
  have he := ((endemic_equilibrium hp i).2.1.mpr hi.le)
  apply stable_of_hurwitz he (endemic_equilibrium hp i).1
  apply jacobian_hurwitz hp he
  · fin_cases i <;> fin_cases j <;> simp_all [endemic_form, beta_mul_threshold hp]
  · fin_cases i <;> fin_cases j <;> simp_all [endemic_form, beta_mul_threshold hp]
  · fin_cases i <;> simp [endemic_form]

private noncomputable def matrixOperator {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) :=
  LinearMap.toContinuousLinearMap (toLin' A)

private lemma matrixOperator_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin n → ℝ) : matrixOperator A v = A *ᵥ v := Matrix.toLin'_apply _ _

private lemma continuous_matrixOperator (m n : ℕ) : Continuous
    (matrixOperator : Matrix (Fin m) (Fin n) ℝ → (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)) := by
  let L : Matrix (Fin m) (Fin n) ℝ ≃ₗ[ℝ] ((Fin n → ℝ) →L[ℝ] (Fin m → ℝ)) :=
    toLin'.trans LinearMap.toContinuousLinearMap
  exact L.toLinearMap.continuous_of_finiteDimensional

-- The Duhamel estimate uses the largest exponentially weighted norm on a finite interval.
private lemma transverse_decay_prefix {A : Matrix (Fin 3) (Fin 3) ℝ} {C α : ℝ}
    (hC : 0 < C) (hα : 0 < α)
    (hE : ∀ t, 0 ≤ t → ∀ v, ‖(NormedSpace.exp (t • matrixOperator A)) v‖ ≤
      C * Real.exp (-(2 * α * t)) * ‖v‖)
    {y w : ℝ → Fin 3 → ℝ} (hw : ContinuousOn w (Ici 0))
    (hy : ∀ t, 0 ≤ t → HasDerivAt y (matrixOperator A (y t) + w t) t)
    {t : ℝ} (ht : 0 ≤ t)
    (hsmall : ∀ s ∈ Icc 0 t, ‖w s‖ ≤ (α / (2 * C)) * ‖y s‖) :
    ‖y t‖ ≤ 2 * C * ‖y 0‖ * Real.exp (-(α * t)) := by
  have hyc : ContinuousOn y (Ici 0) := fun s hs => (hy s hs).continuousAt.continuousWithinAt
  have hdu := (variation_of_constants_on_Icc (matrixOperator A)
    (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) ht w (hw.mono Icc_subset_Ici_self) (y 0)).2.2.1
    y rfl (fun _ s hs => by simpa using (hy s hs.1).hasDerivWithinAt (s := Icc 0 t))
  let weight (s : ℝ) := Real.exp (α * s) * ‖y s‖
  have hc : ContinuousOn weight (Icc 0 t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hyc.mono Icc_subset_Ici_self).norm
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht) hc
  let W := weight u
  have hW : 0 ≤ W := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hwgt (s : ℝ) (hs : s ∈ Icc 0 t) : ‖y s‖ ≤ W * Real.exp (-(α * s)) := by
    have h := hmax hs
    change Real.exp (α * s) * ‖y s‖ ≤ W at h
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact h
  let B (s : ℝ) := W / 2 * Real.exp (-(α * u)) * Real.exp (-(α * (u - s)))
  let B' (s : ℝ) := α * (W / 2 * Real.exp (-(α * u)) * Real.exp (-(α * (u - s))))
  have hB (s : ℝ) : HasDerivAt B (B' s) s := by
    have h := ((((hasDerivAt_id s).const_sub u).const_mul α).neg.exp).const_mul
      (W / 2 * Real.exp (-(α * u)))
    exact h.congr_deriv (by dsimp [B']; ring)
  have hBc : Continuous B' := by dsimp [B']; fun_prop
  have hint : ‖∫ s in (0 : ℝ)..u, (NormedSpace.exp ((u - s) • matrixOperator A)) (w s)‖ ≤
      W / 2 * Real.exp (-(α * u)) := by
    have hbound : ∀ s ∈ Ioc 0 u,
        ‖(NormedSpace.exp ((u - s) • matrixOperator A)) (w s)‖ ≤ B' s := by
      intro s hs
      have hst : s ∈ Icc 0 t := ⟨hs.1.le, hs.2.trans hu.2⟩
      calc
        _ ≤ C * Real.exp (-(2 * α * (u - s))) * ‖w s‖ :=
          hE _ (sub_nonneg.mpr hs.2) _
        _ ≤ C * Real.exp (-(2 * α * (u - s))) *
            (α / (2 * C) * (W * Real.exp (-(α * s)))) := by
          gcongr
          exact hsmall s hst |>.trans (mul_le_mul_of_nonneg_left (hwgt s hst) (by positivity))
        _ = B' s := by
          have hexp : Real.exp (-(2 * α * (u - s))) * Real.exp (-(α * s)) =
              Real.exp (-(α * u)) * Real.exp (-(α * (u - s))) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1
            ring
          dsimp [B']
          rw [show C * Real.exp (-(2 * α * (u - s))) * (α / (2 * C) *
              (W * Real.exp (-(α * s)))) = α * (W / 2) *
                (Real.exp (-(2 * α * (u - s))) * Real.exp (-(α * s))) by
            field_simp [hC.ne']]
          rw [hexp]
          ring
    have hI := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) hu.1
      (Eventually.of_forall hbound) (hBc.intervalIntegrable 0 u)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hB s)
      (hBc.intervalIntegrable 0 u)] at hI
    have hnon : 0 ≤ B 0 := by dsimp [B]; positivity
    have hBu : B u = W / 2 * Real.exp (-(α * u)) := by simp [B]
    exact hI.trans (by rw [hBu]; linarith)
  have hY : ‖y u‖ ≤ (C * ‖y 0‖ + W / 2) * Real.exp (-(α * u)) := by
    have hx : Real.exp (-(2 * α * u)) ≤ Real.exp (-(α * u)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg hα.le hu.1]
    have heq := hdu hu
    simp only [sub_zero, ContinuousLinearMap.id_apply] at heq
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    calc
      _ ≤ C * Real.exp (-(2 * α * u)) * ‖y 0‖ + W / 2 * Real.exp (-(α * u)) :=
        add_le_add (hE u hu.1 _) hint
      _ ≤ C * Real.exp (-(α * u)) * ‖y 0‖ + W / 2 * Real.exp (-(α * u)) := by gcongr
      _ = _ := by ring
  have hW' : W ≤ 2 * C * ‖y 0‖ := by
    have h := mul_le_mul_of_nonneg_left hY (Real.exp_pos (α * u)).le
    change W ≤ _ at h
    rw [mul_comm (Real.exp (α * u)), mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      mul_one] at h
    linarith
  exact (hwgt t ⟨ht, le_rfl⟩).trans
    (mul_le_mul_of_nonneg_right hW' (Real.exp_pos _).le)

private lemma motion_bound {x x' : ℝ → State} {B α s t : ℝ}
    (hB : 0 ≤ B) (hα : 0 < α) (hs : 0 ≤ s) (hst : s ≤ t)
    (hx : ∀ r, 0 ≤ r → HasDerivAt x (x' r) r)
    (hb : ∀ r ∈ Ico s t, ‖x' r‖ ≤ B * Real.exp (-(α * r))) :
    dist (x t) (x s) ≤ (B / α) * Real.exp (-(α * s)) := by
  let F (r : ℝ) := (B / α) * (Real.exp (-(α * s)) - Real.exp (-(α * r)))
  have hF (r : ℝ) : HasDerivAt F (B * Real.exp (-(α * r))) r := by
    have h := ((((hasDerivAt_id r).const_mul α).neg.exp).const_sub
      (Real.exp (-(α * s)))).const_mul (B / α)
    exact h.congr_deriv (by simp only [id_eq, Pi.neg_apply]; field_simp)
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun r => x r - x s) (f' := x') (B := F)
    (fun r hr => ((hx r (hs.trans hr.1)).sub_const (x s)).continuousAt.continuousWithinAt)
    (fun r hr => ((hx r (hs.trans hr.1)).sub_const (x s)).hasDerivWithinAt)
    (by simp [F]) hF hb (right_mem_Icc.mpr hst)
  rw [dist_eq_norm]
  exact h.trans (by
    dsimp [F]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_pos _).le) (div_nonneg hB hα.le))

-- When the field factors through the transverse coordinates, their exponential decay
-- bounds the total distance travelled and yields convergence on the equilibrium fiber.
private lemma transverse_stability {f : State → State} {e : State}
    (P : State →L[ℝ] (Fin 3 → ℝ)) (L : State → (Fin 3 → ℝ) →L[ℝ] State)
    (hL : Continuous L) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : A.IsHurwitz) (hPL : P.comp (L e) = matrixOperator A)
    (hf : ∀ z, f z = L z (P (z - e))) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧ ∀ x : ℝ → State,
      (∀ t, 0 ≤ t → HasDerivAt x (f (x t)) t) → dist (x 0) e < r →
      (∀ t, 0 ≤ t → dist (x t) e ≤ K * dist (x 0) e) ∧
      ∃ q, P (q - e) = 0 ∧ Tendsto x atTop (𝓝 q) := by
  obtain ⟨C, a, hC, ha, hEA⟩ := hA.exists_norm_exp_smul_mulVec_le
  let α := a / 2
  have hα : 0 < α := half_pos ha
  have hE (t : ℝ) (ht : 0 ≤ t) (v : Fin 3 → ℝ) :
      ‖(NormedSpace.exp (t • matrixOperator A)) v‖ ≤
        C * Real.exp (-(2 * α * t)) * ‖v‖ := by
    have heq : 2 * α * t = a * t := by dsimp [α]; ring
    rw [heq]
    simpa only [matrixOperator, Matrix.exp_to_clm] using hEA t ht v
  let M := ‖L e‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  let compP := ContinuousLinearMap.compL ℝ (Fin 3 → ℝ) State (Fin 3 → ℝ) P
  have hcont : Continuous (fun z => ‖P.comp (L z) - matrixOperator A‖) :=
    (compP.continuous.comp hL |>.sub continuous_const).norm
  have hzero : ‖P.comp (L e) - matrixOperator A‖ < α / (2 * C) := by
    rw [hPL, sub_self, norm_zero]
    positivity
  have hclose : ∀ᶠ z in 𝓝 e, ‖P.comp (L z) - matrixOperator A‖ < α / (2 * C) :=
    hcont.continuousAt.eventually (gt_mem_nhds hzero)
  have hbounded : ∀ᶠ z in 𝓝 e, ‖L z‖ < M :=
    hL.norm.continuousAt.eventually (gt_mem_nhds (by dsimp [M]; linarith))
  obtain ⟨ρ, hρ, hnear⟩ := Metric.eventually_nhds_iff.mp (hclose.and hbounded)
  let K := 1 + M * (2 * C * ‖P‖) / α
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨ρ / (2 * K), K, by positivity, hK, fun x hx hinit => ?_⟩
  let y : ℝ → Fin 3 → ℝ := fun t => P (x t - e)
  let w : ℝ → Fin 3 → ℝ := fun t => (P.comp (L (x t)) - matrixOperator A) (y t)
  have hxc : ContinuousOn x (Ici 0) := fun s hs => (hx s hs).continuousAt.continuousWithinAt
  have hyc : ContinuousOn y (Ici 0) := P.continuous.comp_continuousOn (hxc.sub continuousOn_const)
  have hw : ContinuousOn w (Ici 0) := by
    exact ((compP.continuous.comp_continuousOn (hL.comp_continuousOn hxc)).sub
      continuousOn_const).clm_apply hyc
  have hy (t : ℝ) (ht : 0 ≤ t) : HasDerivAt y (matrixOperator A (y t) + w t) t := by
    have h := P.hasFDerivAt.comp_hasDerivAt t ((hx t ht).sub_const e)
    change HasDerivAt (fun s => P (x s - e)) _ t
    refine h.congr_deriv ?_
    rw [hf]
    simp [w, y, ContinuousLinearMap.comp_apply]
  have hlocal (t : ℝ) (ht : 0 ≤ t) (hstay : ∀ s ∈ Icc 0 t, dist (x s) e < ρ) :
      ‖y t‖ ≤ 2 * C * ‖y 0‖ * Real.exp (-(α * t)) :=
    transverse_decay_prefix hC hα hE hw hy ht fun s hs =>
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hnear (hstay s hs)).1.le (norm_nonneg _))
  let B := M * (2 * C * ‖y 0‖)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hspeed (t : ℝ) (ht : 0 ≤ t) (hstay : ∀ s ∈ Icc 0 t, dist (x s) e < ρ) :
      ‖f (x t)‖ ≤ B * Real.exp (-(α * t)) := by
    rw [hf]
    calc
      _ ≤ ‖L (x t)‖ * ‖y t‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ M * (2 * C * ‖y 0‖ * Real.exp (-(α * t))) := by
        gcongr
        · exact (hnear (hstay t ⟨ht, le_rfl⟩)).2.le
        · exact hlocal t ht hstay
      _ = _ := by dsimp [B]; ring
  have hnear0 : K * dist (x 0) e < ρ / 2 := by
    have hh := (lt_div_iff₀ (show 0 < 2 * K by positivity)).mp hinit
    linarith
  have hdist (t : ℝ) (ht : 0 ≤ t) (hstay : ∀ s ∈ Ico 0 t, dist (x s) e < ρ) :
      dist (x t) e ≤ K * dist (x 0) e := by
    have hmove := motion_bound hB hα (s := 0) le_rfl ht hx
      (fun s hs => hspeed s hs.1 (fun r hr => hstay r ⟨hr.1, hr.2.trans_lt hs.2⟩))
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at hmove
    have hP₀ : ‖y 0‖ ≤ ‖P‖ * dist (x 0) e := by
      rw [dist_eq_norm]
      exact ContinuousLinearMap.le_opNorm _ _
    refine (dist_triangle (x t) (x 0) e).trans ((add_le_add hmove le_rfl).trans ?_)
    calc
      B / α + dist (x 0) e ≤ M * (2 * C * (‖P‖ * dist (x 0) e)) / α + dist (x 0) e := by
        dsimp [B]
        gcongr
      _ = _ := by dsimp [K]; ring
  have hstay (t : ℝ) (ht : 0 ≤ t) : dist (x t) e ≤ ρ / 2 := by
    let S := {s : ℝ | dist (x s) e ≤ ρ / 2}
    have hc : ContinuousOn (fun s => dist (x s) e) (Icc 0 t) :=
      continuous_dist.comp_continuousOn ((hxc.mono Icc_subset_Ici_self).prodMk continuousOn_const)
    have hclosed : IsClosed (S ∩ Icc 0 t) := by
      simpa only [S, ← Set.Iic_def, Set.preimage_ofPred_eq, Set.inter_comm] using
        hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := ρ / 2))
    have hinit' : 0 ∈ S :=
      (hdist 0 le_rfl (fun s hs => (hs.2.not_ge hs.1).elim)).trans hnear0.le
    apply (hclosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset hinit' ?_) (right_mem_Icc.mpr ht)
    intro u hu hprev
    have hu' : dist (x u) e < ρ / 2 :=
      (hdist u hu.1 (fun s hs =>
        (show dist (x s) e ≤ ρ / 2 from hprev ⟨hs.1, hs.2.le⟩).trans_lt (half_lt_self hρ))).trans_lt
        hnear0
    have hn : ∀ᶠ s in 𝓝 u, dist (x s) e < ρ / 2 :=
      ((hx u hu.1).continuousAt.dist continuousAt_const).eventually (gt_mem_nhds hu')
    exact mem_nhdsWithin_of_mem_nhds (hn.mono fun _ hs => hs.le)
  have hstay' (s : ℝ) (hs : 0 ≤ s) : dist (x s) e < ρ :=
    (hstay s hs).trans_lt (half_lt_self hρ)
  have hmove (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
      dist (x t) (x s) ≤ (B / α) * Real.exp (-(α * s)) :=
    motion_bound hB hα hs hst hx fun r hr =>
      hspeed r (hs.trans hr.1) (fun z hz => hstay' z hz.1)
  refine ⟨fun t ht => hdist t ht (fun s hs => hstay' s hs.1), ?_⟩
  have hlim : Tendsto (fun t : ℝ => Real.exp (-(α * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hα))
  have hCauchy : CauchySeq x := by
    apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
    apply tendsto_order.2
    refine ⟨fun ε hε => Eventually.of_forall (fun _ => hε.trans_le dist_nonneg), ?_⟩
    intro ε hε
    have htail : Tendsto (fun t : ℝ => (B / α) * Real.exp (-(α * t))) atTop (𝓝 0) := by
      simpa using hlim.const_mul (B / α)
    obtain ⟨T, hT⟩ := eventually_atTop.mp
      ((htail.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop (0 : ℝ)))
    refine eventually_atTop.mpr ⟨(T, T), ?_⟩
    rintro ⟨s, t⟩ hst
    rcases le_total s t with h | h
    · rw [dist_comm]
      exact (hmove s t (hT s hst.1).2 h).trans_lt (hT s hst.1).1
    · exact (hmove t s (hT t hst.2).2 h).trans_lt (hT t hst.2).1
  obtain ⟨q, hq⟩ := cauchy_map_iff_exists_tendsto.mp hCauchy
  have hqP := (P.continuous.tendsto (q - e)).comp (hq.sub tendsto_const_nhds)
  refine ⟨q, tendsto_nhds_unique hqP ?_, hq⟩
  have htend : Tendsto (fun t => ‖y t‖) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ((eventually_ge_atTop (0 : ℝ)).mono (fun t ht => hlocal t ht (fun s hs => hstay' s hs.1)))
    simpa using hlim.const_mul (2 * C * ‖y 0‖)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr htend

-- These coordinates record the susceptible displacement, the weighted infection displacement,
-- and the displacement of the immune class from its instantaneous balance.
private noncomputable def projectionMatrix (p : Params) : Matrix (Fin 3) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
     0, netRemoval p 0, netRemoval p 1, 0;
     0, -(recoveredRate p 0 / immuneLoss p), -(recoveredRate p 1 / immuneLoss p), 1]

private noncomputable def motionMatrix (p : Params) (x : State) : Matrix (Fin 4) (Fin 3) ℝ :=
  !![-(p.dS + p.beta 0 * x 1 + p.beta 1 * x 2), -1, p.delta;
     p.beta 0 * x 1, 0, 0;
     p.beta 1 * x 2, 0, 0;
     0, 0, -immuneLoss p]

private lemma continuous_motionMatrix (p : Params) : Continuous (motionMatrix p) := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, motionMatrix] <;> fun_prop

private lemma motion_factor {p : Params} (hp : Admissible p) {e : State}
    (he : field p e = 0) (h₀ : p.beta 0 * e 0 = removal p 0)
    (h₁ : p.beta 1 * e 0 = removal p 1) (z : State) :
    field p z =
      matrixOperator (motionMatrix p z) (matrixOperator (projectionMatrix p) (z - e)) := by
  have hS := congrFun he 0
  have hR := congrFun he 3
  simp only [field, cons_val_zero, Pi.zero_apply, h₀, h₁] at hS
  change recoveredRate p 0 * e 1 + recoveredRate p 1 * e 2 - immuneLoss p * e 3 = 0 at hR
  rw [matrixOperator_apply, matrixOperator_apply]
  ext j
  fin_cases j
  · change field p z 0 = (motionMatrix p z *ᵥ (projectionMatrix p *ᵥ (z - e))) 0
    have h : p.lambda - p.beta 0 * z 0 * z 1 - p.beta 1 * z 0 * z 2 - p.dS * z 0 +
        p.delta * z 3 = -(p.dS + p.beta 0 * z 1 + p.beta 1 * z 2) * (z 0 - e 0) -
        (netRemoval p 0 * (z 1 - e 1) + netRemoval p 1 * (z 2 - e 2)) +
        p.delta * (-(recoveredRate p 0 / immuneLoss p) * (z 1 - e 1) +
          -(recoveredRate p 1 / immuneLoss p) * (z 2 - e 2) + (z 3 - e 3)) := by
      unfold netRemoval
      linear_combination hS - z 1 * h₀ - z 2 * h₁
    simpa [field, motionMatrix, projectionMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Fin.sum_univ_four, sub_eq_add_neg, neg_mul] using h
  · change field p z 1 = (motionMatrix p z *ᵥ (projectionMatrix p *ᵥ (z - e))) 1
    have h : p.beta 0 * z 0 * z 1 - removal p 0 * z 1 = p.beta 0 * z 1 * (z 0 - e 0) := by
      linear_combination z 1 * h₀
    simpa [field, motionMatrix, projectionMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Fin.sum_univ_four] using h
  · change field p z 2 = (motionMatrix p z *ᵥ (projectionMatrix p *ᵥ (z - e))) 2
    have h : p.beta 1 * z 0 * z 2 - removal p 1 * z 2 = p.beta 1 * z 2 * (z 0 - e 0) := by
      linear_combination z 2 * h₁
    simpa [field, motionMatrix, projectionMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Fin.sum_univ_four] using h
  · change field p z 3 = (motionMatrix p z *ᵥ (projectionMatrix p *ᵥ (z - e))) 3
    have h : recoveredRate p 0 * z 1 + recoveredRate p 1 * z 2 - immuneLoss p * z 3 =
        -immuneLoss p * (-(recoveredRate p 0 / immuneLoss p) * (z 1 - e 1) +
          -(recoveredRate p 1 / immuneLoss p) * (z 2 - e 2) + (z 3 - e 3)) := by
      field_simp [(immuneLoss_pos hp).ne']
      linear_combination hR
    simpa [field, motionMatrix, projectionMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Fin.sum_univ_four, recoveredRate, immuneLoss] using h

private lemma projection_motion (p : Params) (e : State) :
    (matrixOperator (projectionMatrix p)).comp (matrixOperator (motionMatrix p e)) =
      matrixOperator (transverseMatrix (p.dS + p.beta 0 * e 1 + p.beta 1 * e 2)
        (netRemoval p 0 * (p.beta 0 * e 1) + netRemoval p 1 * (p.beta 1 * e 2))
        ((recoveredRate p 0 * (p.beta 0 * e 1) + recoveredRate p 1 * (p.beta 1 * e 2)) /
          immuneLoss p)
        (immuneLoss p) p.delta) := by
  ext v j
  simp only [ContinuousLinearMap.comp_apply, matrixOperator_apply]
  rw [Matrix.mulVec_mulVec]
  have h : projectionMatrix p * motionMatrix p e =
      transverseMatrix (p.dS + p.beta 0 * e 1 + p.beta 1 * e 2)
        (netRemoval p 0 * (p.beta 0 * e 1) + netRemoval p 1 * (p.beta 1 * e 2))
        ((recoveredRate p 0 * (p.beta 0 * e 1) + recoveredRate p 1 * (p.beta 1 * e 2)) /
          immuneLoss p) (immuneLoss p) p.delta := by
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [projectionMatrix, motionMatrix, transverseMatrix, Matrix.mul_apply,
        Fin.sum_univ_four, div_eq_mul_inv, mul_assoc]
    ring
  rw [h]

private lemma mem_segment_of_projection {p : Params} (hp : Admissible p)
    (hth : threshold p 0 = threshold p 1) (hI₀ : 0 < endemicInfection p 0)
    (hI₁ : 0 < endemicInfection p 1) {e q : State} (he : field p e = 0)
    (heS : e 0 = threshold p 0) (hq : q ∈ stateSpace)
    (hP : matrixOperator (projectionMatrix p) (q - e) = 0) :
    q ∈ segment ℝ (endemic p 0) (endemic p 1) := by
  rw [map_sub, sub_eq_zero] at hP
  have hS : q 0 = threshold p 0 := by
    have h := congrFun hP 0
    simpa [matrixOperator_apply, projectionMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      heS] using h
  have hI : netRemoval p 0 * q 1 + netRemoval p 1 * q 2 =
      p.lambda - p.dS * threshold p 0 := by
    have h := congrFun hP 1
    simpa [matrixOperator_apply, projectionMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      ← equilibrium_balance hp he, heS] using h
  have hR : q 3 = (recoveredRate p 0 * q 1 + recoveredRate p 1 * q 2) / immuneLoss p := by
    have h := congrFun hP 2
    have hLin : -(recoveredRate p 0 / immuneLoss p) * q 1 -
        (recoveredRate p 1 / immuneLoss p) * q 2 + q 3 =
        -(recoveredRate p 0 / immuneLoss p) * e 1 -
        (recoveredRate p 1 / immuneLoss p) * e 2 + e 3 := by
      simpa [matrixOperator_apply, projectionMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        sub_eq_add_neg, neg_mul] using h
    have hzero := congrFun he 3
    change recoveredRate p 0 * e 1 + recoveredRate p 1 * e 2 - immuneLoss p * e 3 = 0 at hzero
    field_simp [(immuneLoss_pos hp).ne'] at hLin ⊢
    linear_combination hLin - hzero
  let a := q 1 / endemicInfection p 0
  let b := q 2 / endemicInfection p 1
  have ha : a * endemicInfection p 0 = q 1 := div_mul_cancel₀ _ hI₀.ne'
  have hb : b * endemicInfection p 1 = q 2 := div_mul_cancel₀ _ hI₁.ne'
  have hN₀ := endemic_mul_netRemoval hp 0
  have hN₁ := endemic_mul_netRemoval hp 1
  have hN : 0 < p.lambda - p.dS * threshold p 0 := by
    rw [← hN₀]
    exact mul_pos (netRemoval_pos hp 0) hI₀
  have hab : a + b = 1 := by
    apply mul_right_cancel₀ hN.ne'
    calc
      (a + b) * (p.lambda - p.dS * threshold p 0) =
          a * (netRemoval p 0 * endemicInfection p 0) +
          b * (netRemoval p 1 * endemicInfection p 1) := by rw [hN₀, hN₁, ← hth, add_mul]
      _ = netRemoval p 0 * q 1 + netRemoval p 1 * q 2 := by
        linear_combination netRemoval p 0 * ha + netRemoval p 1 * hb
      _ = 1 * (p.lambda - p.dS * threshold p 0) := by rw [one_mul, hI]
  refine ⟨a, b, div_nonneg (hq 1) hI₀.le, div_nonneg (hq 2) hI₁.le, hab, ?_⟩
  ext j
  fin_cases j
  · change a * threshold p 0 + b * threshold p 1 = q 0
    rw [← hth, hS, ← add_mul, hab, one_mul]
  · simpa [endemic_form] using ha
  · simpa [endemic_form] using hb
  · change a * (recoveredRate p 0 * endemicInfection p 0 / immuneLoss p) +
      b * (recoveredRate p 1 * endemicInfection p 1 / immuneLoss p) = q 3
    rw [hR]
    field_simp [(immuneLoss_pos hp).ne']
    linear_combination recoveredRate p 0 * ha + recoveredRate p 1 * hb

private lemma coexistence_stable {p : Params} (hp : Admissible p)
    (hth : threshold p 0 = threshold p 1) (hI₀ : 0 < endemicInfection p 0)
    (hI₁ : 0 < endemicInfection p 1)
    (heq : ∀ e ∈ segment ℝ (endemic p 0) (endemic p 1), e ∈ stateSpace ∧ field p e = 0)
    (hpos : ∀ e ∈ openSegment ℝ (endemic p 0) (endemic p 1), 0 < e 1 ∧ 0 < e 2) :
    IsTransversallyAsymptoticallyStable p (openSegment ℝ (endemic p 0) (endemic p 1))
      (segment ℝ (endemic p 0) (endemic p 1)) := by
  intro e he
  obtain ⟨_, hF⟩ := heq e (openSegment_subset_segment ℝ _ _ he)
  obtain ⟨h₀, h₁⟩ := hpos e he
  obtain ⟨hs₀, hs₁⟩ := susceptible_eq_of_infection hp hF
  have hrate₀ : p.beta 0 * e 0 = removal p 0 := by rw [hs₀ h₀.ne', beta_mul_threshold hp]
  have hrate₁ : p.beta 1 * e 0 = removal p 1 := by rw [hs₁ h₁.ne', beta_mul_threshold hp]
  have ha₀ := mul_pos (hp.transmission 0) h₀
  have ha₁ := mul_pos (hp.transmission 1) h₁
  have hD := add_pos (add_pos hp.susceptibleDeath ha₀) ha₁
  have ha := add_pos (mul_pos (netRemoval_pos hp 0) ha₀) (mul_pos (netRemoval_pos hp 1) ha₁)
  have hb := div_nonneg (add_nonneg (mul_nonneg (recoveredRate_nonneg hp 0) ha₀.le)
    (mul_nonneg (recoveredRate_nonneg hp 1) ha₁.le)) (immuneLoss_pos hp).le
  obtain ⟨r, K, hr, hK, hrK⟩ := transverse_stability
    (matrixOperator (projectionMatrix p)) (fun z => matrixOperator (motionMatrix p z))
    ((continuous_matrixOperator 4 3).comp (continuous_motionMatrix p)) _
    (transverse_hurwitz hD ha hb (immuneLoss_pos hp) hp.waning) (projection_motion p e)
    (motion_factor hp hF hrate₀ hrate₁)
  have hresult (x : ℝ → State) (hx : IsSolution p x) (h : dist (x 0) e < r) :
      (∀ t, 0 ≤ t → dist (x t) e ≤ K * dist (x 0) e) ∧
      ∃ q, matrixOperator (projectionMatrix p) (q - e) = 0 ∧ Tendsto x atTop (𝓝 q) := by
    have h' : dist (extendSolution p x 0) e < r := by simpa [extendSolution] using h
    obtain ⟨hbd, q, hq, ht⟩ := hrK _ (extendSolution_deriv hx) h'
    refine ⟨fun t ht => ?_, q, hq, ht.congr' ?_⟩
    · simpa [extendSolution, ht] using hbd t ht
    · exact (eventually_ge_atTop (0 : ℝ)).mono (fun _ ht => extendSolution_of_nonneg p x ht)
  constructor
  · intro ε hε
    refine ⟨min r (ε / K), lt_min hr (div_pos hε hK), fun x hx _ h₀ t ht => ?_⟩
    have hsmall := (lt_div_iff₀ hK).mp (h₀.trans_le (min_le_right r (ε / K)))
    exact (hresult x hx (h₀.trans_le (min_le_left _ _))).1 t ht |>.trans_lt
      (by simpa [mul_comm] using hsmall)
  · refine ⟨r, hr, fun x hx hx₀ hnear => ?_⟩
    obtain ⟨q, hq, hlim⟩ := (hresult x hx hnear).2
    have hqS : q ∈ stateSpace := by
      intro i
      have ht := (continuous_apply i).continuousAt.tendsto.comp hlim
      exact le_of_tendsto_of_tendsto tendsto_const_nhds ht
        ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => solution_invariant hp hx hx₀ t ht i)
    exact ⟨q, mem_segment_of_projection hp hth hI₀ hI₁ hF (hs₀ h₀.ne') hqS hq, hlim⟩

/-- **Competitive exclusion in the two-variant SIRS model.** With positive recruitment,
natural removal and transmission rates and nonnegative recovery, isolation and waning rates,
the nonnegative orthant is positively invariant and has unique forward solutions. The concrete
next-generation reproduction number equals the maximum of the two variant numbers. Each
single-variant equilibrium is feasible exactly at or above its own threshold and coincides
with the disease-free equilibrium at threshold.

Below the maximum threshold the disease-free equilibrium is the only feasible equilibrium
and is locally asymptotically stable; above it the disease-free equilibrium is unstable.
For either ordering of the variants, if the larger reproduction number exceeds one and the
smaller is below one, only the dominant endemic equilibrium is feasible and it is locally
asymptotically stable. If both exceed one, both endemic equilibria are feasible, the dominant
one is locally asymptotically stable, and the other is unstable toward interior initial states.
If the two numbers are equal and exceed one, the endemic endpoints span an equilibrium segment
whose open segment has both infections positive. Trajectories on the closed segment are
stationary (neutral tangential behavior); each open-segment point is Lyapunov stable and
attracts nearby feasible trajectories to a point of the closed segment. Transversal stability
is asserted only at open-segment base points. Any feasible equilibrium with both infections
positive requires equal variant reproduction numbers. The immune coordinate may be zero when
recovery and isolation vanish. No stability claim is made at a reproduction number equal to one.

Source: A. S. Ciupeanu, M. Varughese, W. C. Roda, D. Han, Q. Cheng and M. Y. Li,
"Mathematical modeling of the dynamics of COVID-19 variants of concern: asymptotic and
finite-time perspectives", Infectious Disease Modelling 7(4) (2022), 581–596, model (1),
Equations 3–6 and Theorem 1, https://doi.org/10.1016/j.idm.2022.08.004, PMCID PMC9454204.
Related source: V. Andreasen, J. Lin and S. A. Levin, "The dynamics of cocirculating influenza
strains conferring partial cross-immunity", Journal of Mathematical Biology 35 (1997), 825–842,
https://doi.org/10.1007/s002850050079. -/
public theorem competitive_exclusion (p : Params)
    (hLambda : 0 < p.lambda) (hDS : 0 < p.dS) (hDI : ∀ i, 0 < p.dI i)
    (hDR : 0 < p.dR) (hBeta : ∀ i, 0 < p.beta i)
    (hGamma : ∀ i, 0 ≤ p.gamma i) (hRho : ∀ i, 0 ≤ p.rho i) (hDelta : 0 ≤ p.delta) :
    (∀ x₀ ∈ stateSpace, ∃ x : ℝ → State, x 0 = x₀ ∧ IsSolution p x ∧
      ∀ y : ℝ → State, IsSolution p y → y 0 = x₀ → Set.EqOn y x (Set.Ici 0)) ∧
    (∀ x : ℝ → State, IsSolution p x → x 0 ∈ stateSpace →
      ∀ t, 0 ≤ t → x t ∈ stateSpace) ∧
    R0 p = max (reproductionNumber p 0) (reproductionNumber p 1) ∧
    (diseaseFree p ∈ stateSpace ∧ field p (diseaseFree p) = 0) ∧
    (∀ i, field p (endemic p i) = 0 ∧
      (endemic p i ∈ stateSpace ↔ 1 ≤ reproductionNumber p i) ∧
      (reproductionNumber p i = 1 → endemic p i = diseaseFree p)) ∧
    (R0 p < 1 → IsAsymptoticallyStable p (diseaseFree p) ∧
      ∀ e ∈ stateSpace, field p e = 0 → e = diseaseFree p) ∧
    (1 < R0 p → ¬ IsLyapunovStable p (diseaseFree p)) ∧
    (∀ i j : Fin 2, i ≠ j → reproductionNumber p j < 1 →
      1 < reproductionNumber p i →
        IsAsymptoticallyStable p (endemic p i) ∧ endemic p j ∉ stateSpace) ∧
    (∀ i j : Fin 2, i ≠ j → 1 < reproductionNumber p j →
      reproductionNumber p j < reproductionNumber p i →
        endemic p i ∈ stateSpace ∧ endemic p j ∈ stateSpace ∧
          IsAsymptoticallyStable p (endemic p i) ∧
          IsUnstableTowardInterior p (endemic p j)) ∧
    (reproductionNumber p 0 = reproductionNumber p 1 → 1 < reproductionNumber p 0 →
      let K := segment ℝ (endemic p 0) (endemic p 1)
      endemic p 0 ≠ endemic p 1 ∧
        (∀ e ∈ K, e ∈ stateSpace ∧ field p e = 0) ∧
        (∀ e ∈ openSegment ℝ (endemic p 0) (endemic p 1), 0 < e 1 ∧ 0 < e 2) ∧
        (∀ x : ℝ → State, IsSolution p x → x 0 ∈ K →
          ∀ t, 0 ≤ t → x t = x 0) ∧
        IsTransversallyAsymptoticallyStable p
          (openSegment ℝ (endemic p 0) (endemic p 1)) K) ∧
    (∀ e ∈ stateSpace, field p e = 0 → 0 < e 1 → 0 < e 2 →
      reproductionNumber p 0 = reproductionNumber p 1)
    := by
  have hp : Admissible p := ⟨hLambda, hDS, hDI, hDR, hBeta, hGamma, hRho, hDelta⟩
  have hmax := reproduction_max hp
  refine ⟨fun _ h => solution_exists hp h, fun _ => solution_invariant hp, hmax,
    diseaseFree_equilibrium hp, endemic_equilibrium hp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hb : ∀ i, reproductionNumber p i < 1 := by
      rw [hmax, max_lt_iff] at h
      intro i
      fin_cases i
      · exact h.1
      · exact h.2
    exact ⟨diseaseFree_stable hp hb, fun _ hs he => diseaseFree_unique hp hb hs he⟩
  · rw [hmax]
    exact diseaseFree_unstable hp
  · intro i j hij hj hi
    exact ⟨endemic_stable hp hij hi (hj.trans hi),
      fun h => hj.not_ge ((endemic_equilibrium hp j).2.1.mp h)⟩
  · intro i j hij hj hji
    have hi := hj.trans hji
    exact ⟨(endemic_equilibrium hp i).2.1.mpr hi.le,
      (endemic_equilibrium hp j).2.1.mpr hj.le, endemic_stable hp hij hi hji,
      endemic_unstable hp hij hj hji⟩
  · intro hr h₀
    have ht := threshold_eq_of_reproduction_eq hp hr
    have h₁ : 1 < reproductionNumber p 1 := hr ▸ h₀
    obtain ⟨hne, heq, hpos, hstat⟩ := coexistence_segment hp ht
      ((endemicInfection_sign hp 0).2.mpr h₀) ((endemicInfection_sign hp 1).2.mpr h₁)
    exact ⟨hne, heq, hpos, hstat, coexistence_stable hp ht
      ((endemicInfection_sign hp 0).2.mpr h₀) ((endemicInfection_sign hp 1).2.mpr h₁) heq hpos⟩
  · intro e _ he h₀ h₁
    exact coexistence_reproduction_eq hp he h₀ h₁

end WantedExt.Biology.SIRSCompetitiveExclusionWanted
