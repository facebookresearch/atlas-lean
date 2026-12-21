/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.MDP.ValueIteration
public import MathlibExt.GameTheory.MechanismDesign.VCG
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.Integral
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi

@[expose] public section

namespace MathlibExt.GameTheory.DynamicPivotWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.GameTheory.MechanismDesign

abbrev State {ι : Type*} (Θ : ι → Type*) := ∀ i, Θ i

abbrev OthersState {ι : Type*} (Θ : ι → Type*) (i : ι) := ∀ j : {j // j ≠ i}, Θ j.1

def restrictState {ι : Type*} {Θ : ι → Type*} (i : ι) (s : State Θ) :
    OthersState Θ i := fun j => s j.1

/-- The history of length `t`: the actual states, reported states and allocations of periods
`0, …, t - 1`, in order. -/
abbrev History (S A : Type*) (t : ℕ) := Fin t → S × S × A

/-- A policy chooses, in each period `t`, a random pair (report profile, allocation) by a Markov
kernel from the length-`t` history of actual states, reports and allocations and the actual
current state. -/
structure AllocationPolicy (S A : Type*) [MeasurableSpace S] [MeasurableSpace A] where
  kernel : ∀ t, Kernel (History S A t × S) (S × A)
  markov : ∀ t, IsMarkovKernel (kernel t)

instance policy_markov {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (π : AllocationPolicy S A) (t : ℕ) : IsMarkovKernel (π.kernel t) := π.markov t

def nextHistory {S A : Type*} (t : ℕ)
    (x : ((History S A t × S) × (S × A)) × S) : History S A (t + 1) × S :=
  (Fin.snoc x.1.1.1 (x.1.1.2, x.1.2.1, x.1.2.2), x.2)

theorem measurable_nextHistory {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (t : ℕ) : Measurable (nextHistory (S := S) (A := A) t) := by
  apply Measurable.prodMk _ measurable_snd
  apply Measurable.of_eval
  intro k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · simp only [Fin.snoc_last]
    fun_prop
  · simp only [Fin.snoc_castSucc]
    fun_prop

/-- One period of play under the policy `π`: from the history and the actual current state, draw
a report profile and an allocation from `π`, draw the next actual state from `K` at the current
actual state and the chosen allocation, and append (actual state, report profile, allocation) to
the history. -/
noncomputable def nextKernel {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (K : Kernel (S × A) S) (π : AllocationPolicy S A) (t : ℕ) :
    Kernel (History S A t × S) (History S A (t + 1) × S) :=
  ((Kernel.id.prod (K.comap (fun x : (History S A t × S) × (S × A) =>
      (x.1.2, x.2.2)) (by fun_prop))).map (nextHistory t)) ∘ₖ
    (Kernel.id.prod (π.kernel t))

instance nextKernel_markov {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (K : Kernel (S × A) S) [IsMarkovKernel K] (π : AllocationPolicy S A) (t : ℕ) :
    IsMarkovKernel (nextKernel K π t) := by
  unfold nextKernel
  have := Kernel.IsMarkovKernel.map
    (Kernel.id.prod (K.comap (fun x : (History S A t × S) × (S × A) =>
      (x.1.2, x.2.2)) (by fun_prop))) (measurable_nextHistory t)
  infer_instance

/-- From a length-`t` history and the actual current state, the law of the actual state, report
profile and allocation `n` periods later under the policy `π`. -/
noncomputable def periodLaw {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (K : Kernel (S × A) S) (π : AllocationPolicy S A) :
    (n t : ℕ) → Kernel (History S A t × S) (S × S × A)
  | 0, t => (Kernel.id.prod (π.kernel t)).map
      (fun x : (History S A t × S) × (S × A) => (x.1.2, x.2.1, x.2.2))
  | n + 1, t => periodLaw K π n (t + 1) ∘ₖ nextKernel K π t

instance periodLaw_markov {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (K : Kernel (S × A) S) [IsMarkovKernel K] (π : AllocationPolicy S A) (n t : ℕ) :
    IsMarkovKernel (periodLaw K π n t) := by
  induction n generalizing t with
  | zero =>
    exact Kernel.IsMarkovKernel.map _ (by fun_prop)
  | succ n ih =>
    change IsMarkovKernel (periodLaw K π n (t + 1) ∘ₖ nextKernel K π t)
    have := ih (t + 1)
    infer_instance

noncomputable def expectedFlow {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (K : Kernel (S × A) S) (π : AllocationPolicy S A) (u : S → S → A → ℝ)
    (n t : ℕ) (h : History S A t) (s : S) : ℝ :=
  ∫ x, u x.1 x.2.1 x.2.2 ∂periodLaw K π n t (h, s)

noncomputable def discountedUtility {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (K : Kernel (S × A) S) (δ : ℝ) (π : AllocationPolicy S A) (u : S → S → A → ℝ)
    (t : ℕ) (h : History S A t) (s : S) : ℝ :=
  ∑' n : ℕ, δ ^ n * expectedFlow K π u n t h s

noncomputable def initialLaw {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (K : Kernel (S × A) S) (π : AllocationPolicy S A) (μ : Measure S) (n : ℕ) :
    Measure (S × S × A) :=
  (μ.map (fun s => ((Fin.elim0 : History S A 0), s))).bind (periodLaw K π n 0)

/-- Value flows have uniformly bounded expected absolute values: one constant `C ≥ 0` bounds
`E|v_i|` (and `v_i` is integrable) for every agent `i`, every period `n` and every allocation
policy, when the initial actual state is drawn from `μ`. The bound concerns expectations, not
values at each state. -/
def BoundedExpectedFlows {ι S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (K : Kernel (S × A) S) (v : ι → S → A → ℝ) (μ : Measure S) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (π : AllocationPolicy S A) n i,
    Integrable (fun x : S × S × A => v i x.1 x.2.2) (initialLaw K π μ n) ∧
      (∫ x, |v i x.1 x.2.2| ∂initialLaw K π μ n) ≤ C

noncomputable def optimalWelfare {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (K : Kernel (S × A) S) (δ : ℝ) (w : S → A → ℝ) (s : S) : ℝ :=
  sSup {x | ∃ π : AllocationPolicy S A,
    x = discountedUtility K δ π (fun s _ a => w s a) 0 Fin.elim0 s}

noncomputable def stationaryPolicy {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (α : S → A) (hα : Measurable α) : AllocationPolicy S A where
  kernel _ := Kernel.deterministic (fun x => (x.2, α x.2))
    (measurable_snd.prodMk (hα.comp measurable_snd))
  markov _ := inferInstance

/-- A reporting strategy of agent `i` chooses, in each period, a random report of its state by a
Markov kernel from the past public reports and allocations, its own past states and its current
state. -/
structure ReportingStrategy {ι A : Type*} (Θ : ι → Type*)
    [∀ i, MeasurableSpace (Θ i)] [MeasurableSpace A] (i : ι) where
  kernel : ∀ t, Kernel ((Fin t → State Θ × A) × (Fin t → Θ i) × Θ i) (Θ i)
  markov : ∀ t, IsMarkovKernel (kernel t)

noncomputable def truthful {ι A : Type*} {Θ : ι → Type*}
    [∀ i, MeasurableSpace (Θ i)] [MeasurableSpace A] (i : ι) :
    ReportingStrategy (A := A) Θ i where
  kernel _ := Kernel.deterministic (fun x => x.2.2) (by fun_prop)
  markov _ := inferInstance

def privateView {ι A : Type*} {Θ : ι → Type*} (i : ι) (t : ℕ)
    (x : History (State Θ) A t × State Θ) :
    (Fin t → State Θ × A) × (Fin t → Θ i) × Θ i :=
  ((fun k => ((x.1 k).2.1, (x.1 k).2.2)), (fun k => (x.1 k).1 i), x.2 i)

/-- The allocation policy when agent `i` reports by the strategy `σ` from its own information,
every other agent reports its actual current state, and the allocation rule `α` is applied to
the report profile. -/
noncomputable def reportingPolicy {ι A : Type*} {Θ : ι → Type*} [DecidableEq ι]
    [∀ i, MeasurableSpace (Θ i)] [MeasurableSpace A]
    (α : State Θ → A) (hα : Measurable α) (i : ι)
    (σ : ReportingStrategy (A := A) Θ i) : AllocationPolicy (State Θ) A where
  kernel t := (Kernel.id.prod ((σ.kernel t).comap (privateView i t) (by
    unfold privateView
    fun_prop))).map (fun x =>
      let r := Function.update x.1.2 i x.2
      (r, α r))
  markov t := by
    have : IsMarkovKernel (σ.kernel t) := σ.markov t
    apply Kernel.IsMarkovKernel.map
    apply Measurable.prodMk _ (hα.comp _)
    all_goals
      apply Measurable.of_eval
      intro j
      by_cases hj : j = i
      · subst j
        simp only [Function.update_self]
        fun_prop
      · simp only [Function.update_of_ne hj]
        fun_prop

noncomputable def qWelfare {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (K : Kernel (S × A) S) (δ : ℝ) (w : S → A → ℝ) (W : S → ℝ)
    (s : S) (a : A) : ℝ := w s a + δ * ∫ s', W s' ∂K (s, a)

/-- Agent `i`'s payment at the report profile `s`: the others' welfare at the allocation
`αWithout i` chosen without `i` minus their welfare at `α s`, plus `δ` times the difference of
the expected values of `WWithout i` at the others' next state after those two allocations. -/
noncomputable def pivotPayment {ι A : Type*} {Θ : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, MeasurableSpace (Θ i)] [MeasurableSpace A]
    (v : ∀ i, Θ i → A → ℝ) (N : ∀ i, Kernel (OthersState Θ i × A) (OthersState Θ i))
    (δ : ℝ) (α : State Θ → A) (αWithout : ∀ i, OthersState Θ i → A)
    (WWithout : ∀ i, OthersState Θ i → ℝ) (s : State Θ) (i : ι) : ℝ :=
  let z := restrictState i s
  let b := αWithout i z
  VCG.othersWelfare (fun j => v j (s j)) i b -
    VCG.othersWelfare (fun j => v j (s j)) i (α s) + δ *
      ((∫ z', WWithout i z' ∂N i (z, b)) -
        ∫ z', WWithout i z' ∂N i (z, α s))

/-- **Dynamic pivot mechanism** (Bergemann and Valimaki, *The Dynamic Pivot Mechanism*,
Econometrica, 2010; Parkes and Singh, *An MDP-Based Approach to Online Mechanism Design*,
2003; Parkes, *Online Mechanisms*, in *Algorithmic Game Theory*, 2007).

There are finitely many agents, a finite nonempty set of allocations, a discount factor
`0 < δ < 1`, and nonempty standard Borel private state spaces. Priors and
allocation-dependent Markov kernels are fixed, common-knowledge data. The product equations
express independence. Expected absolute value flows are uniformly
bounded over periods and policies for the independent prior and for each starting profile;
the bound may depend on that profile. Valuations need not be uniformly bounded over states.
Measurability is the usual condition needed to define the stochastic model and its integrals.

Optimal welfare is the supremum of expected discounted welfare over full-information
behavioral policies. Efficient stationary policies attain it and solve the integral Bellman
equations.

Payments use reports, while transitions and value flows use actual states. At every history
and actual current profile, truthfulness against truthful opponents is optimal among all
measurable behavioral reporting strategies, and its utility is marginal welfare. Permanent
opt-out runs the efficient policy for the remaining agents and charges no payment. Its own
value stream need not be zero; participation compares against that stream. -/
theorem_wanted dynamicPivot_periodicExPost
    {ι A : Type*} {Θ : ι → Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [∀ i, MeasurableSpace (Θ i)] [∀ i, StandardBorelSpace (Θ i)] [∀ i, Nonempty (Θ i)]
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (v : ∀ i, Θ i → A → ℝ) (hv : ∀ i, Measurable (fun x : Θ i × A => v i x.1 x.2))
    (F : ∀ i, Kernel (Θ i × A) (Θ i)) [∀ i, IsMarkovKernel (F i)]
    (K : Kernel (State Θ × A) (State Θ)) [IsMarkovKernel K]
    (hK : ∀ s a, K (s, a) = Measure.pi (fun i => F i (s i, a)))
    (N : ∀ i, Kernel (OthersState Θ i × A) (OthersState Θ i))
    [∀ i, IsMarkovKernel (N i)]
    (hN : ∀ i z a, N i (z, a) = Measure.pi (fun j : {j // j ≠ i} => F j.1 (z j, a)))
    (prior : ∀ i, ProbabilityMeasure (Θ i))
    (hboundedPrior : BoundedExpectedFlows K (fun i s a => v i (s i) a)
      (Measure.pi (fun i => (prior i : Measure (Θ i)))))
    (hbounded : ∀ s, BoundedExpectedFlows K (fun i s a => v i (s i) a) (Measure.dirac s)) :
    let w := fun s a => VCG.welfare (fun i => v i (s i)) a
    let wWithout := fun i (z : OthersState Θ i) a => VCG.welfare (fun j => v j.1 (z j)) a
    let W := optimalWelfare K δ w
    let WWithout := fun i => optimalWelfare (N i) δ (wWithout i)
    Measurable W ∧ (∀ i, Measurable (WWithout i)) ∧
    (∀ s a, Integrable W (K (s, a))) ∧
    (∀ i z a, Integrable (WWithout i) (N i (z, a))) ∧
    ∃ (α : State Θ → A) (hα : Measurable α)
      (αWithout : ∀ i, OthersState Θ i → A) (hαWithout : ∀ i, Measurable (αWithout i)),
    let p := pivotPayment v N δ α αWithout WWithout
    let u := fun i s r a => v i (s i) a - p r i
    let out := fun i s => αWithout i (restrictState i s)
    let outFlow := fun i s (_ : State Θ) a => v i (s i) a
    (∀ s, W s = qWelfare K δ w W s (α s) ∧
      ∀ a, qWelfare K δ w W s a ≤ W s) ∧
    (∀ i z, WWithout i z = qWelfare (N i) δ (wWithout i) (WWithout i) z (αWithout i z) ∧
      ∀ a, qWelfare (N i) δ (wWithout i) (WWithout i) z a ≤ WWithout i z) ∧
    (∀ s, discountedUtility K δ (stationaryPolicy α hα) (fun s _ a => w s a)
      0 Fin.elim0 s = W s) ∧
    (∀ i z, discountedUtility (N i) δ (stationaryPolicy (αWithout i) (hαWithout i))
      (fun z _ a => wWithout i z a) 0 Fin.elim0 z = WWithout i z) ∧
    (∀ s i, 0 ≤ p s i) ∧
    (∀ i t h s (σ : ReportingStrategy (A := A) Θ i),
      (∀ n, Integrable (fun x : State Θ × State Θ × A => u i x.1 x.2.1 x.2.2)
        (periodLaw K (reportingPolicy α hα i σ) n t (h, s))) ∧
      Summable (fun n => δ ^ n * expectedFlow K (reportingPolicy α hα i σ)
        (fun s r a => |u i s r a|) n t h s)) ∧
    (∀ i t h s, discountedUtility K δ (reportingPolicy α hα i (truthful i)) (u i) t h s =
      W s - WWithout i (restrictState i s)) ∧
    (∀ i t h s (σ : ReportingStrategy (A := A) Θ i),
      discountedUtility K δ (reportingPolicy α hα i σ) (u i) t h s ≤
        discountedUtility K δ (reportingPolicy α hα i (truthful i)) (u i) t h s) ∧
    (∀ i t h s, discountedUtility K δ
      (stationaryPolicy (out i) ((hαWithout i).comp (by
        apply Measurable.of_eval
        intro j
        exact measurable_pi_apply j.1))) (outFlow i) t h s ≤
      discountedUtility K δ (reportingPolicy α hα i (truthful i)) (u i) t h s)

end MathlibExt.GameTheory.DynamicPivotWanted
