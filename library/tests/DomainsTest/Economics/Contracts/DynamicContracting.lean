/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Contracts.DynamicContracting

/-!
# Tests for the orthogonalized dynamic contracting model

`pageEnv` instantiates every field of `Environment`, so the regularity assumptions are
consistent: types uniform on `[0, 1]`, every real an admissible action and decision, a uniform
signal, and a gross payoff supplied by the caller. Over it:

* the orthogonalization is the identity, `ψ` inverts it, and `ψ` falls back to the lower
  endpoint off the interval;
* the three round trips hold in every environment;
* the information timing is pinned: the decision of a period is computed from the *reports*
  and not from the types, the type of period `1` is computed from period `0`'s action and
  decision, and the signal kernel of period `1` is evaluated at period `1`'s own type and
  action;
* a constant gross payoff with no payment gives every strategy the same expected payoff, so
  that mechanism is incentive compatible;
* for `T = 1`, fewer deviations are tested in the benchmark; the reverse implication is not tested.
-/

namespace Domains.Economics.DynamicContracting

open MeasureTheory Set

set_option autoImplicit false

/-! ### A concrete environment -/

instance unitIntervalProb : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩

/-- Types uniform on `[0, 1]`, every real an admissible action and decision, a uniform signal,
and the gross payoff `u`. -/
noncomputable def pageEnv (T n : ℕ)
    (u : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) →
      (Fin (T + 1) → Fin n → ℝ) → ℝ)
    (hu : ∀ s x, ContDiff ℝ 1
      (fun p : (Fin (T + 1) → ℝ) × (Fin (T + 1) → ℝ) => u p.1 p.2 s x)) :
    Environment T n where
  lo := fun _ => 0
  hi := fun _ => 1
  act := fun _ => univ
  sig := fun _ => univ
  dec := fun _ => univ
  G := fun _ θ _ _ _ => θ
  f := fun _ θ a => θ + a
  sigLaw := fun _ => ProbabilityTheory.Kernel.const ℝ (volume.restrict (Icc 0 1))
  density := fun _ _ _ _ _ => 1
  grossPayoff := u
  lo_lt_hi := fun _ => by norm_num
  act_isOpen := fun _ => isOpen_univ
  act_ordConnected := fun _ => ordConnected_univ
  act_nonempty := fun _ => univ_nonempty
  G_contDiffOn := fun _ _ _ _ => contDiffOn_id
  G_contDiffOn_hist := fun _ => contDiff_fst.contDiffOn
  hasDerivWithinAt_G := fun _ θ _ _ _ _ => (hasDerivAt_id θ).hasDerivWithinAt
  density_pos := fun _ _ _ _ _ _ => one_pos
  G_lo := fun _ _ _ _ => rfl
  G_hi := fun _ _ _ _ => rfl
  f_contDiffOn := fun _ => by
    have h1 : ContDiff ℝ 1 (Prod.fst : ℝ × ℝ → ℝ) := contDiff_fst
    have h2 : ContDiff ℝ 1 (Prod.snd : ℝ × ℝ → ℝ) := contDiff_snd
    exact (ContDiff.add h1 h2).contDiffOn
  grossPayoff_contDiffOn := fun s x => (hu s x).contDiffOn
  sigLaw_isMarkovKernel := fun _ => by infer_instance
  sigLaw_nullSingleton := fun _ _ => by
    rw [ProbabilityTheory.Kernel.const_apply]
    infer_instance
  sigLaw_sig := fun _ _ => by simp

/-- The payoff that is constant at `c`. -/
noncomputable def constPayoff (T n : ℕ) (c : ℝ) :
    (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) →
      (Fin (T + 1) → Fin n → ℝ) → ℝ :=
  fun _ _ _ _ => c

theorem constPayoff_contDiff (T n : ℕ) (c : ℝ) (s : Fin (T + 1) → ℝ)
    (x : Fin (T + 1) → Fin n → ℝ) :
    ContDiff ℝ 1
      (fun p : (Fin (T + 1) → ℝ) × (Fin (T + 1) → ℝ) => constPayoff T n c p.1 p.2 s x) :=
  contDiff_const

/-- The one-period environment with the constant payoff `c`. -/
noncomputable def constEnv (c : ℝ) : Environment 0 1 :=
  pageEnv 0 1 (constPayoff 0 1 c) (constPayoff_contDiff 0 1 c)

/-- Its type interval is `[0, 1]`. -/
example (c : ℝ) : (constEnv c).types 0 = Icc (0 : ℝ) 1 := rfl

/-- Its orthogonalization is the identity. -/
example (c θ : ℝ) (h₁ h₂ : Fin 0 → ℝ) (h₃ : Fin 0 → Fin 1 → ℝ) :
    (constEnv c).orth 0 θ h₁ h₂ h₃ = θ := rfl

/-- So `ψ` is the identity on `[0, 1]`. -/
example (c : ℝ) {e : ℝ} (he : e ∈ unitInterval) (h₁ h₂ : Fin 0 → ℝ) (h₃ : Fin 0 → Fin 1 → ℝ) :
    (constEnv c).typeOf 0 e h₁ h₂ h₃ = e :=
  (constEnv c).orth_typeOf 0 he h₁ h₂ h₃

/-- Off the interval `ψ` falls back to the lower endpoint, so it is total. -/
example (c : ℝ) (h₁ h₂ : Fin 0 → ℝ) (h₃ : Fin 0 → Fin 1 → ℝ) :
    (constEnv c).typeOf 0 2 h₁ h₂ h₃ = 0 := by
  have hno : ¬ ∃ θ ∈ (constEnv c).types 0, (constEnv c).orth 0 θ h₁ h₂ h₃ = 2 := by
    rintro ⟨θ, hθ, hval⟩
    have hθ2 : θ = 2 := hval
    subst hθ2
    have hhi : (constEnv c).hi 0 = 1 := rfl
    rw [Environment.types, hhi] at hθ
    exact absurd hθ.2 (by norm_num)
  unfold Environment.typeOf
  split
  · rename_i h
    exact absurd h hno
  · rfl

/-! ### The round trips hold in every environment -/

/-- `ψ` lands in the type interval. -/
example {T n : ℕ} (env : Environment T n) (t : Fin (T + 1)) (e : ℝ)
    (θp ap : Fin t.val → ℝ) (xp : Fin t.val → Fin n → ℝ) :
    env.typeOf t e θp ap xp ∈ env.types t :=
  env.typeOf_mem t e θp ap xp

/-- On `[0, 1]`, the orthogonalization recovers the value `ψ` was given. -/
example {T n : ℕ} (env : Environment T n) (t : Fin (T + 1)) {e : ℝ} (he : e ∈ unitInterval)
    (θp ap : Fin t.val → ℝ) (xp : Fin t.val → Fin n → ℝ) :
    env.orth t (env.typeOf t e θp ap xp) θp ap xp = e :=
  env.orth_typeOf t he θp ap xp

/-- `ψ` recovers the type it came from, so the type with a given orthogonalized value is
unique — this is where the positive density earns its place. -/
example {T n : ℕ} (env : Environment T n) (t : Fin (T + 1)) {θ : ℝ} (hθ : θ ∈ env.types t)
    (θp ap : Fin t.val → ℝ) (xp : Fin t.val → Fin n → ℝ) :
    env.typeOf t (env.orth t θ θp ap xp) θp ap xp = θ :=
  env.typeOf_orth t hθ θp ap xp

/-! ### The information timing -/

section Timing

variable (env : Environment 1 1) (mech : DirectMechanism 1 1) (strat : AgentStrategy 1)
  (e : Fin 2 → ℝ)

/-- **The decision of period `0` is computed from the report, not from the type.** Swapping the
reports for the types in `histories` would break this. -/
example (s : Fin 1 → ℝ) :
    (env.histories mech strat e 1 s).2.2.1 (Fin.last 0) =
      mech.decision 0 (Fin.snoc Fin.elim0 (strat.report 0
        (fun i => e ⟨i.val, by omega⟩) (fun i => s i.castSucc))) s := by
  rfl

/-- **The type of period `0` is `ψ` of its own orthogonalized type**, with the empty
histories. -/
example (s : Fin 1 → ℝ) :
    (env.histories mech strat e 1 s).2.2.2 (Fin.last 0) =
      env.typeOf 0 (e 0) Fin.elim0 Fin.elim0 Fin.elim0 := by
  rfl

/-- **The type of period `1` is computed from period `0`'s action and decision**, in that
order: `ψ 1` receives the earlier types, then the earlier actions, then the earlier decisions.
Swapping the past-action and past-decision arguments would break this. -/
example (s : Fin 2 → ℝ) :
    (env.histories mech strat e 2 s).2.2.2 (Fin.last 1) =
      env.typeOf 1 (e 1)
        (env.histories mech strat e 1 (fun i => s i.castSucc)).2.2.2
        (env.histories mech strat e 1 (fun i => s i.castSucc)).2.1
        (env.histories mech strat e 1 (fun i => s i.castSucc)).2.2.1 := by
  rfl

/-- **The signal kernel of period `1` is evaluated at period `1`'s own type and action.**
Using period `0`'s instead would break this. -/
example :
    env.signalLaw mech strat e 2 =
      (env.signalLaw mech strat e 1).bind (fun s =>
        (env.sigLaw 1 (env.f 1
            (env.typeOf 1 (e 1)
              (env.histories mech strat e 1 s).2.2.2
              (env.histories mech strat e 1 s).2.1
              (env.histories mech strat e 1 s).2.2.1)
            (strat.action 1 (fun i => e ⟨i.val, by omega⟩) s))).map (Fin.snoc s)) := by
  rfl

end Timing

/-! ### A computed expected payoff, and an incentive-compatible mechanism -/

/-- The mechanism that decides `0`, recommends `0` and charges nothing. -/
def zeroMech (T n : ℕ) : DirectMechanism T n where
  decision := fun _ _ _ => fun _ => 0
  action := fun _ _ _ => 0
  payment := fun _ _ => 0

/-- The mechanism that decides `0`, recommends `0` and charges `1`. -/
def unitFeeMech (T n : ℕ) : DirectMechanism T n where
  decision := fun _ _ _ => fun _ => 0
  action := fun _ _ _ => 0
  payment := fun _ _ => 1

/-- The one-period signal law is a probability measure: the empty history is a point mass,
and the kernel pushes the uniform law forward. -/
instance signalLaw_constEnv_isProbabilityMeasure (strat : AgentStrategy 0) (e : Fin 1 → ℝ)
    (mech : DirectMechanism 0 1) :
    IsProbabilityMeasure ((constEnv 0).signalLaw mech strat e 1) := by
  show IsProbabilityMeasure ((Measure.dirac Fin.elim0).bind _)
  rw [Measure.dirac_bind Subsingleton.measurable]
  rw [dite_eq_left_of_eq_true (eq_true (by norm_num : (0 : ℕ) < 0 + 1))]
  have : IsProbabilityMeasure
      (((constEnv 0).sigLaw ⟨0, by norm_num⟩) ((constEnv 0).f ⟨0, by norm_num⟩
        ((constEnv 0).typeOf ⟨0, by norm_num⟩ (e ⟨0, by norm_num⟩)
          ((constEnv 0).histories mech strat e 0 Fin.elim0).2.2.2
          ((constEnv 0).histories mech strat e 0 Fin.elim0).2.1
          ((constEnv 0).histories mech strat e 0 Fin.elim0).2.2.1)
        (strat.action ⟨0, by norm_num⟩ (fun i => e ⟨i.val, by omega⟩) Fin.elim0))) := by
    have hmk := (constEnv 0).sigLaw_isMarkovKernel ⟨0, by norm_num⟩
    infer_instance
  infer_instance

/-- **A payoff computed to a number.** With a zero gross payoff and a payment of `1`, every
strategy earns `-1`: the sign of the payment, and the fact that both measures are probability
measures, are both pinned. -/
theorem expectedPayoff_unitFee (e₀ : ℝ) (strat : AgentStrategy 0) :
    (constEnv 0).expectedPayoff (unitFeeMech 0 1) strat e₀ = -1 := by
  have h : (constEnv 0).expectedPayoff (unitFeeMech 0 1) strat e₀ =
      ∫ _e' : Fin 0 → ℝ, (∫ _s, (-1 : ℝ)
        ∂((constEnv 0).signalLaw (unitFeeMech 0 1) strat (Fin.cons e₀ Fin.elim0) 1))
        ∂(orthLawTail 0) := by
    unfold Environment.expectedPayoff
    congr 1
    funext e'
    congr 1
    · funext s
      simp [constEnv, pageEnv, constPayoff, unitFeeMech]
  rw [h, integral_const, integral_const]
  have h0 : (orthLawTail 0).real univ = 1 := by
    simp [orthLawTail, Cslib.Algorithms.Lean.FloatingPoint.StochasticRounding.seeds,
      measureReal_def]
  have h1 : ((constEnv 0).signalLaw (unitFeeMech 0 1) strat
      (Fin.cons e₀ (Fin.elim0 : Fin 0 → ℝ)) 1).real univ = 1 := by
    simp [measureReal_def, measure_univ]
  rw [h1, h0]
  norm_num

/-- **The initial type is period `0`'s, not the last period's.** At two periods
`Fin.cons e₀ e'` and `Fin.snoc e' e₀` can differ, and the expected payoff uses the first: its
integrand computes period `0`'s type from `e₀`. -/
example (env : Environment 1 1) (mech : DirectMechanism 1 1) (strat : AgentStrategy 1)
    (e₀ : ℝ) (e' : Fin 1 → ℝ) (s : Fin 2 → ℝ) :
    env.typePath mech strat (Fin.cons e₀ e') s 0 =
      env.typeOf 0 e₀ Fin.elim0 Fin.elim0 Fin.elim0 := rfl

/-- And the expected payoff is the integral of exactly that integrand, against the later
types and the signals, so the ordering above is the one it uses. -/
example (env : Environment 1 1) (mech : DirectMechanism 1 1) (strat : AgentStrategy 1)
    (e₀ : ℝ) :
    env.expectedPayoff mech strat e₀ =
      ∫ e', (∫ s, (env.grossPayoff (env.typePath mech strat (Fin.cons e₀ e') s)
            (env.actionPath mech strat (Fin.cons e₀ e') s) s
            (env.decisionPath mech strat (Fin.cons e₀ e') s) -
          mech.payment (env.reportPath mech strat (Fin.cons e₀ e') s) s)
        ∂(env.signalLaw mech strat (Fin.cons e₀ e') 2)) ∂(orthLawTail 1) := rfl

/-- With a zero gross payoff and no payment, every strategy earns `0`. -/
theorem expectedPayoff_constEnv (e₀ : ℝ) (strat : AgentStrategy 0) :
    (constEnv 0).expectedPayoff (zeroMech 0 1) strat e₀ = 0 := by
  unfold Environment.expectedPayoff
  simp only [constEnv, pageEnv, constPayoff, zeroMech, sub_zero, integral_zero]

/-- That payoff is integrable, for every strategy. -/
theorem hasIntegrablePayoff_constEnv (e₀ : ℝ) (strat : AgentStrategy 0) :
    (constEnv 0).HasIntegrablePayoff (zeroMech 0 1) strat e₀ where
  inner := by
    filter_upwards with e'
    simp [constEnv, pageEnv, constPayoff, zeroMech]
  outer := by
    simp [constEnv, pageEnv, constPayoff, zeroMech]

/-- Its positive part has a finite expectation, for every strategy. -/
theorem hasFinitePositivePart_constEnv (e₀ : ℝ) (strat : AgentStrategy 0) :
    (constEnv 0).HasFinitePositivePart (zeroMech 0 1) strat e₀ := by
  simp [Environment.HasFinitePositivePart, constEnv, pageEnv, constPayoff, zeroMech]

/-- So that mechanism is incentive compatible: the truthful payoff is integrable, no strategy
has an infinite expected gain, and none beats truth-telling when every strategy earns the same. -/
theorem isIncentiveCompatible_constEnv :
    (constEnv 0).IsIncentiveCompatible (zeroMech 0 1) := by
  intro e₀ _
  refine ⟨hasIntegrablePayoff_constEnv e₀ _, fun strat _ =>
    ⟨hasFinitePositivePart_constEnv e₀ strat, fun _ => ?_⟩⟩
  rw [expectedPayoff_constEnv, expectedPayoff_constEnv]

/-! ### Admissibility is satisfiable -/

/-- The zero mechanism is well formed in `pageEnv`, whose action and decision sets are
everything. -/
theorem isWellFormed_zeroMech (c : ℝ) :
    (constEnv c).IsWellFormed (zeroMech 0 1) where
  decision_mem := fun _ _ _ => mem_univ _
  action_mem := fun _ _ _ => mem_univ _
  decision_measurable := fun _ => measurable_const
  action_measurable := fun _ => measurable_const
  payment_measurable := measurable_const

/-- **The truthful strategy is admissible** there: its report is the agent's own
orthogonalized type, which lies in `[0, 1]` whenever her observations do. -/
theorem isAdmissible_truthful (c : ℝ) :
    (constEnv c).IsAdmissible (truthful (zeroMech 0 1)) where
  report_mem := fun _ _ _ he => he _
  action_mem := fun _ _ _ => mem_univ _
  report_measurable := fun _ => (measurable_pi_apply _).comp measurable_fst
  action_measurable := fun _ => measurable_const

/-! ### The truthful strategy and the benchmark set -/

/-- The truthful strategy reports the period's own orthogonalized type. -/
example {T n : ℕ} (mech : DirectMechanism T n) (t : Fin (T + 1))
    (e : Fin (t.val + 1) → ℝ) (s : Fin t.val → ℝ) :
    (truthful mech).report t e s = e (Fin.last t.val) := rfl

/-- It takes the recommended action. -/
example {T n : ℕ} (mech : DirectMechanism T n) (t : Fin (T + 1))
    (e : Fin (t.val + 1) → ℝ) (s : Fin t.val → ℝ) :
    (truthful mech).action t e s = mech.action t e s := rfl

/-- It is a benchmark strategy. -/
example {T n : ℕ} (mech : DirectMechanism T n) : IsBenchmarkStrategy (truthful mech) :=
  isBenchmarkStrategy_truthful mech

/-- A strategy that always reports `0`. -/
def zeroReport (T : ℕ) : AgentStrategy T where
  report := fun _ _ _ => 0
  action := fun _ _ _ => 0

/-- With two periods this is not a benchmark strategy: in period `1` it reports `0` rather than
the agent's own orthogonalized type. For `T = 1` the benchmark tests fewer deviations; this
example does not test the reverse implication for incentive compatibility. -/
theorem not_isBenchmarkStrategy_zeroReport : ¬ IsBenchmarkStrategy (zeroReport 1) := by
  intro h
  have := h 1 (by decide) (fun _ => 1) (fun _ => 0)
  norm_num [zeroReport] at this

/-- Incentive compatibility implies its benchmark form. -/
example {T n : ℕ} {env : Environment T n} {mech : DirectMechanism T n}
    (h : env.IsIncentiveCompatible mech) : env.IsBenchmarkIncentiveCompatible mech :=
  h.benchmark

/-- Implementability implies its benchmark form. -/
example {T n : ℕ} {env : Environment T n} {mech : DirectMechanism T n}
    (h : env.IsImplementable mech) : env.IsBenchmarkImplementable mech :=
  h.benchmark

/-! ### Axiom audit -/

#print axioms Environment
#print axioms Environment.orth
#print axioms Environment.typeOf
#print axioms Environment.typeOf_mem
#print axioms Environment.orth_typeOf
#print axioms Environment.typeOf_orth
#print axioms Environment.exists_orth_eq
#print axioms Environment.G_continuousOn
#print axioms Environment.G_strictMonoOn
#print axioms DirectMechanism
#print axioms AgentStrategy
#print axioms truthful
#print axioms Environment.histories
#print axioms Environment.signalLaw
#print axioms orthLaw
#print axioms orthLawTail
#print axioms Environment.expectedPayoff
#print axioms Environment.IsWellFormed
#print axioms Environment.IsAdmissible
#print axioms Environment.HasIntegrablePayoff
#print axioms Environment.IsIncentiveCompatible
#print axioms Environment.IsImplementable
#print axioms IsBenchmarkStrategy
#print axioms Environment.IsBenchmarkIncentiveCompatible
#print axioms Environment.IsBenchmarkImplementable
#print axioms isBenchmarkStrategy_truthful
#print axioms not_isBenchmarkStrategy_zeroReport
#print axioms pageEnv
#print axioms expectedPayoff_constEnv
#print axioms expectedPayoff_unitFee
#print axioms hasIntegrablePayoff_constEnv
#print axioms Environment.HasFinitePositivePart
#print axioms hasFinitePositivePart_constEnv
#print axioms isIncentiveCompatible_constEnv
#print axioms isWellFormed_zeroMech
#print axioms isAdmissible_truthful

end Domains.Economics.DynamicContracting
