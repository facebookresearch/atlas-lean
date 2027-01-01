/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.Probability.Independence.InfinitePi

/-!
# The law of a marked jump history

A *marked jump history* is a sequence of jumps `ω n = (τ n, e n)`, each a waiting time and a mark.
For a countable state space `S`, a mark space `E`, rates `r : S → ℝ`, mark laws
`m : S → Measure E` and a transition rule `step : S → E → S`, this file constructs the law
`pathLaw r m step x` of the history started at `x`: out of a state `y`, the next waiting time is
exponential of rate `r y`, the next mark has law `m y` and is independent of it, and the mark `e`
moves the state to `step y e`. Marks may leave the state unchanged and may carry more information
than the state.

This is the jump chain and holding time construction of
`MathlibExt.Probability.Process.ContinuousTimeMarkovChain.JumpHold` with marks. Here the sample
points are the histories themselves, not the randomness that drives them.

## Main definitions

* `chain`, `jumpTime`, `jumpCount`, `path`: the states visited along a history, the times of its
  jumps, the number of jumps by a time and the state at a time.
* `stepLaw`, `pathLaw`: the law of one jump and the law of a history.
* `cons`, `splice`, `delay`: a history preceded by one jump, a history continued by another one
  after `n` jumps, and a history seen from a time before its first jump.

## Main results

* `lintegral_pathLaw`, `pathLaw_apply`: decomposition at the first jump.
* `lintegral_pathLaw_splice`, `pathLaw_apply_splice`: decomposition at the `n`-th jump.
* `ae_pathLaw_forall`: what holds almost surely for one jump out of every state holds almost surely
  along the whole history.
* `ae_tendsto_jumpTime`: under a drift condition, almost surely the jump times tend to infinity.
* `pathLaw_delay`: memorylessness before the first jump.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory.MarkedJump

variable {S E : Type*}

/-! ### Histories -/

/-- **States visited along a history.** For a transition rule `step`, a state `x` and a history
`ω`, the state after `n` jumps from `x`: it is `x` for `n = 0`, and the mark `e` of the next jump
moves the state `y` to `step y e`. -/
def chain (step : S → E → S) (x : S) (ω : ℕ → ℝ × E) : ℕ → S
  | 0 => x
  | n + 1 => step (chain step x ω n) (ω n).2

/-- **Jump times.** The time of the `n`-th jump of a history: the sum of its first `n` waiting
times, `0` for `n = 0`. -/
def jumpTime (ω : ℕ → ℝ × E) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, (ω i).1

/-- **Number of jumps by a time.** The least `n` such that the `(n + 1)`-st jump of the history
`ω` comes after time `t`, and `0` if no jump comes after `t`. For positive waiting times whose sums
tend to infinity and `0 ≤ t`, it is the number of jumps at or before `t`. -/
noncomputable def jumpCount (ω : ℕ → ℝ × E) (t : ℝ) : ℕ := by
  classical
  exact if h : ∃ n, t < jumpTime ω (n + 1) then Nat.find h else 0

/-- **State at a time.** The state after the first `jumpCount ω t` jumps of the history `ω` started
at `x`. For positive waiting times the value at a jump time is the state after the jump. -/
noncomputable def path (step : S → E → S) (x : S) (ω : ℕ → ℝ × E) (t : ℝ) : S :=
  chain step x ω (jumpCount ω t)

/-- **Continuing a history after `n` jumps.** The first `n` jumps of `ω` followed by all the jumps
of `ω'`. -/
def splice (n : ℕ) (ω ω' : ℕ → ℝ × E) (i : ℕ) : ℝ × E := if i < n then ω i else ω' (i - n)

/-- **Adding a first jump.** The jump `j` followed by all the jumps of `ω`. -/
def cons (j : ℝ × E) (ω : ℕ → ℝ × E) : ℕ → ℝ × E
  | 0 => j
  | n + 1 => ω n

section Deterministic

variable (step : S → E → S) (x : S) (ω ω' : ℕ → ℝ × E)

theorem jumpTime_zero : jumpTime ω 0 = 0 := by simp [jumpTime]

theorem jumpTime_succ (n : ℕ) : jumpTime ω (n + 1) = jumpTime ω n + (ω n).1 := by
  simp [jumpTime, Finset.sum_range_succ]

theorem jumpTime_cons_succ (j : ℝ × E) (n : ℕ) :
    jumpTime (cons j ω) (n + 1) = j.1 + jumpTime ω n := by
  simp only [jumpTime, Finset.sum_range_succ', cons]
  ring

theorem jumpTime_splice_of_le {n m : ℕ} (h : m ≤ n) :
    jumpTime (splice n ω ω') m = jumpTime ω m := by
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [splice, ite_eq_left (by have := Finset.mem_range.mp hi; omega)]

theorem jumpTime_splice_add (n m : ℕ) :
    jumpTime (splice n ω ω') (n + m) = jumpTime ω n + jumpTime ω' m := by
  induction m with
  | zero => rw [add_zero, jumpTime_splice_of_le _ _ le_rfl, jumpTime_zero, add_zero]
  | succ m ih => rw [← add_assoc, jumpTime_succ, ih, jumpTime_succ]; simp [splice, add_assoc]

theorem chain_splice_of_le {n m : ℕ} (h : m ≤ n) :
    chain step x (splice n ω ω') m = chain step x ω m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [chain, ih (by omega), chain, splice, ite_eq_left (by omega)]

theorem chain_splice_add (n m : ℕ) :
    chain step x (splice n ω ω') (n + m) = chain step (chain step x ω n) ω' m := by
  induction m with
  | zero => exact chain_splice_of_le step x ω ω' le_rfl
  | succ m ih => rw [← add_assoc, chain, ih, chain]; simp [splice]

theorem splice_zero : splice 0 ω ω' = ω' := by
  funext i
  simp [splice]

theorem splice_succ (n : ℕ) : splice (n + 1) ω ω' = splice n ω (cons (ω n) ω') := by
  funext i
  rcases lt_trichotomy i n with h | rfl | h
  · simp [splice, h, Nat.lt_succ_of_lt h]
  · simp [splice, cons]
  · obtain ⟨k, rfl⟩ : ∃ k, i = n + 1 + k := ⟨i - (n + 1), by omega⟩
    have h1 : ¬ n + 1 + k < n := by omega
    have h2 : n + 1 + k - n = k + 1 := by omega
    have h3 : ¬ n + 1 + k ≤ n := by omega
    simp [splice, h1, h2, h3, cons]

theorem splice_splice (n : ℕ) (ω'' : ℕ → ℝ × E) :
    splice (n + 1) (splice n ω ω') ω'' = splice n ω (cons (ω' 0) ω'') := by
  rw [splice_succ]
  funext i
  by_cases h : i < n <;> simp [splice, h]

end Deterministic

section Measurability

variable [MeasurableSpace E]

theorem measurable_jumpTime (n : ℕ) : Measurable fun ω : ℕ → ℝ × E => jumpTime ω n := by
  unfold jumpTime
  fun_prop

theorem measurable_cons : Measurable fun p : (ℝ × E) × (ℕ → ℝ × E) => cons p.1 p.2 := by
  refine measurable_pi_iff.mpr fun n => ?_
  cases n with
  | zero => exact measurable_fst
  | succ n => exact (measurable_pi_apply n).comp measurable_snd

theorem measurable_splice (n : ℕ) :
    Measurable fun p : (ℕ → ℝ × E) × (ℕ → ℝ × E) => splice n p.1 p.2 := by
  refine measurable_pi_iff.mpr fun i => ?_
  by_cases h : i < n
  · simp only [splice, h, ite_true]
    fun_prop
  · simp only [splice, h, ite_false]
    fun_prop

omit [MeasurableSpace E] in
theorem jumpCount_eq_iff (ω : ℕ → ℝ × E) (t : ℝ) (n : ℕ) :
    jumpCount ω t = n ↔ (t < jumpTime ω (n + 1) ∧ ∀ m < n, jumpTime ω (m + 1) ≤ t) ∨
      (n = 0 ∧ ∀ m, jumpTime ω (m + 1) ≤ t) := by
  classical
  unfold jumpCount
  split_ifs with h
  · rw [Nat.find_eq_iff]
    simp only [not_lt]
    constructor
    · exact fun h' => Or.inl h'
    · rintro (h' | ⟨rfl, h'⟩)
      · exact h'
      · obtain ⟨m, hm⟩ := h
        exact absurd (h' m) (not_le.mpr hm)
  · simp only [not_exists, not_lt] at h
    constructor
    · rintro rfl
      exact Or.inr ⟨rfl, h⟩
    · rintro (h' | ⟨rfl, _⟩)
      · exact absurd h'.1 (not_lt.mpr (h n))
      · rfl

theorem measurable_jumpCount (t : ℝ) : Measurable fun ω : ℕ → ℝ × E => jumpCount ω t := by
  refine measurable_to_countable' fun n => ?_
  have : (fun ω : ℕ → ℝ × E => jumpCount ω t) ⁻¹' {n} =
      ({ω | t < jumpTime ω (n + 1)} ∩ ⋂ m ∈ Set.Iio n, {ω | jumpTime ω (m + 1) ≤ t}) ∪
        ({_ω | n = 0} ∩ ⋂ m, {ω | jumpTime ω (m + 1) ≤ t}) := by
    ext ω
    simp [jumpCount_eq_iff]
  rw [this]
  refine ((measurableSet_lt measurable_const (measurable_jumpTime _)).inter
    (MeasurableSet.biInter (Set.to_countable _) fun m _ =>
      measurableSet_le (measurable_jumpTime _) measurable_const)).union
    ((MeasurableSet.const _).inter (MeasurableSet.iInter fun m =>
      measurableSet_le (measurable_jumpTime _) measurable_const))

variable [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] {step : S → E → S}

theorem measurable_chain (hstep : ∀ x, Measurable (step x)) (x : S) (n : ℕ) :
    Measurable fun ω : ℕ → ℝ × E => chain step x ω n := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have h : Measurable fun p : S × E => step p.1 p.2 := measurable_from_prod_countable_right hstep
    exact h.comp (ih.prodMk ((measurable_pi_apply n).snd))

theorem measurable_path (hstep : ∀ x, Measurable (step x)) (x : S) (t : ℝ) :
    Measurable fun ω : ℕ → ℝ × E => path step x ω t := by
  have h : Measurable fun p : ℕ × (ℕ → ℝ × E) => chain step x p.2 p.1 :=
    measurable_from_prod_countable_right fun n => measurable_chain hstep x n
  exact h.comp ((measurable_jumpCount t).prodMk measurable_id)

end Measurability

/-! ### The law of a history -/

section Law

/-- **Law of one jump.** Out of the state `x`, the waiting time is exponential of rate `r x` and
the mark has law `m x`; under the product measure they are independent. -/
noncomputable def stepLaw [MeasurableSpace E] (r : S → ℝ) (m : S → Measure E) (x : S) :
    Measure (ℝ × E) :=
  (expMeasure (r x)).prod (m x)

/-- The states visited from `x` when `ξ n y` is the jump number `n` out of the state `y`. -/
private def driveState (step : S → E → S) (x : S) (ξ : ℕ → S → ℝ × E) : ℕ → S
  | 0 => x
  | n + 1 => step (driveState step x ξ n) (ξ n (driveState step x ξ n)).2

/-- The history from `x` when `ξ n y` is the jump number `n` out of the state `y`. -/
private def drive (step : S → E → S) (x : S) (ξ : ℕ → S → ℝ × E) (n : ℕ) : ℝ × E :=
  ξ n (driveState step x ξ n)

private lemma driveState_succ' (step : S → E → S) (x : S) (ξ : ℕ → S → ℝ × E) (n : ℕ) :
    driveState step x ξ (n + 1) =
      driveState step (step x (ξ 0 x).2) (fun i => ξ (i + 1)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [driveState, ih, driveState]

private lemma drive_eq_cons (step : S → E → S) (x : S) (ξ : ℕ → S → ℝ × E) :
    drive step x ξ = cons (ξ 0 x) (drive step (step x (ξ 0 x).2) fun i => ξ (i + 1)) := by
  funext n
  cases n with
  | zero => rfl
  | succ n => rw [drive, driveState_succ']; rfl

variable [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] [MeasurableSpace E]

private lemma measurable_driveState {step : S → E → S} (hstep : ∀ x, Measurable (step x)) (x : S)
    (n : ℕ) : Measurable fun ξ : ℕ → S → ℝ × E => driveState step x ξ n := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have h : Measurable fun p : S × (ℕ → S → ℝ × E) => step p.1 (p.2 n p.1).2 :=
      measurable_from_prod_countable_right fun y =>
        (hstep y).comp ((measurable_pi_apply y).comp (measurable_pi_apply n)).snd
    exact h.comp (ih.prodMk measurable_id)

private lemma measurable_drive {step : S → E → S} (hstep : ∀ x, Measurable (step x)) (x : S) :
    Measurable (drive step x) := by
  refine measurable_pi_iff.mpr fun n => ?_
  have h : Measurable fun p : S × (ℕ → S → ℝ × E) => p.2 n p.1 :=
    measurable_from_prod_countable_right fun y =>
      (measurable_pi_apply y).comp (measurable_pi_apply n)
  exact h.comp ((measurable_driveState hstep x n).prodMk measurable_id)

/-- **Law of a marked jump history.** For a countable state space `S` with measurable singletons,
rates `r`, mark laws `m` and a transition rule `step`, the law of the history started at `x`, as a
kernel in `x`: it is the image of independent jumps `ξ n y`, for `n : ℕ` and `y : S`, with laws
`stepLaw r m y`, under the map that takes at the jump number `n` the jump `ξ n y` out of the
current state `y`. It is meant for positive rates, probability measures `m y` and measurable maps
`step y`; then it is a Markov kernel (`isMarkovKernel_pathLaw`). -/
@[no_expose] noncomputable def pathLaw (r : S → ℝ) (m : S → Measure E) (step : S → E → S) :
    Kernel S (ℕ → ℝ × E) :=
  Kernel.ofFunOfCountable fun x =>
    (Measure.infinitePi fun _ : ℕ => Measure.infinitePi (stepLaw r m)).map (drive step x)

omit [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] in
theorem isProbabilityMeasure_stepLaw {r : S → ℝ} (hr : ∀ x, 0 < r x) (m : S → Measure E)
    [∀ x, IsProbabilityMeasure (m x)] (x : S) : IsProbabilityMeasure (stepLaw r m x) := by
  have := isProbabilityMeasure_expMeasure (hr x)
  unfold stepLaw
  infer_instance

/-- The integral over a sequence of independent variables with the same law, split into its first
variable and the others. -/
private lemma lintegral_infinitePi_succ {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {G : X × (ℕ → X) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ξ, G (ξ 0, fun i => ξ (i + 1)) ∂(Measure.infinitePi fun _ : ℕ => μ) =
      ∫⁻ a, ∫⁻ ξ, G (a, ξ) ∂(Measure.infinitePi fun _ : ℕ => μ) ∂μ := by
  have hind : IndepFun (fun ξ : ℕ → X => ξ 0) (fun ξ i => ξ (i + 1))
      (Measure.infinitePi fun _ : ℕ => μ) := by
    have h := (iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ x => x)
      fun _ => measurable_id).indepFun_set {0} (Set.Ici 1) (by simp) (by fun_prop)
    exact h.comp (φ := fun f : ({0} : Set ℕ) → X => f ⟨0, rfl⟩)
      (ψ := fun (f : Set.Ici 1 → X) (i : ℕ) => f ⟨i + 1, Nat.le_add_left 1 i⟩)
      (by fun_prop) (by fun_prop)
  have hmap : (Measure.infinitePi fun _ : ℕ => μ).map (fun ξ => (ξ 0, fun i => ξ (i + 1))) =
      μ.prod (Measure.infinitePi fun _ : ℕ => μ) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (Measurable.aemeasurable (by fun_prop))
      (Measurable.aemeasurable (by fun_prop))).1 hind,
      Measure.infinitePi_map_eval, Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => μ)
        (f := fun j => j + 1) (add_left_injective 1)]
  rw [← lintegral_prod _ hG.aemeasurable, ← hmap, lintegral_map hG (by fun_prop)]

variable {r : S → ℝ} {m : S → Measure E} {step : S → E → S} [∀ x, IsProbabilityMeasure (m x)]

theorem isMarkovKernel_pathLaw (hr : ∀ x, 0 < r x) (hstep : ∀ x, Measurable (step x)) :
    IsMarkovKernel (pathLaw r m step) := by
  have := isProbabilityMeasure_stepLaw hr m
  exact ⟨fun x => (Measure.isProbabilityMeasure_map_iff
    (measurable_drive hstep x).aemeasurable).2 inferInstance⟩

/-- **Decomposition at the first jump.** Let `S` be countable with measurable singletons, every
rate `r x` positive, every `m x` a probability measure and every map `step x` measurable. The
history started at `x` is a first jump `j` with law `stepLaw r m x`, followed by a history with the
law of the one started at `step x j.2`: for every measurable `F ≥ 0`,
`∫⁻ ω, F ω` over the histories from `x` is the iterated integral of `F (cons j ω)`. -/
theorem lintegral_pathLaw (hr : ∀ x, 0 < r x) (hstep : ∀ x, Measurable (step x)) (x : S)
    {F : (ℕ → ℝ × E) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F ω ∂pathLaw r m step x =
      ∫⁻ j, ∫⁻ ω, F (cons j ω) ∂pathLaw r m step (step x j.2) ∂stepLaw r m x := by
  have := isProbabilityMeasure_stepLaw hr m
  have := isMarkovKernel_pathLaw (m := m) hr hstep
  set μ := Measure.infinitePi (stepLaw r m) with hμ
  have hlaw : ∀ y, pathLaw r m step y = (Measure.infinitePi fun _ : ℕ => μ).map (drive step y) :=
    fun y => rfl
  have hmeas : Measurable fun p : (S → ℝ × E) × (ℕ → S → ℝ × E) =>
      F (cons (p.1 x) (drive step (step x (p.1 x).2) p.2)) := by
    refine hF.comp (measurable_cons.comp (Measurable.prodMk (by fun_prop) ?_))
    have h : Measurable fun p : S × (ℕ → S → ℝ × E) => drive step p.1 p.2 :=
      measurable_from_prod_countable_right fun y => measurable_drive hstep y
    exact h.comp (((hstep x).comp (by fun_prop)).prodMk measurable_snd)
  have hinner : Measurable fun j : ℝ × E =>
      ∫⁻ ω, F (cons j ω) ∂pathLaw r m step (step x j.2) := by
    have h : Measurable fun p : (ℝ × E) × S => ∫⁻ ω, F (cons p.1 ω) ∂pathLaw r m step p.2 :=
      measurable_from_prod_countable_left fun y =>
        Measurable.lintegral_prod_right' (ν := pathLaw r m step y)
          (f := fun p : (ℝ × E) × (ℕ → ℝ × E) => F (cons p.1 p.2)) (hF.comp measurable_cons)
    exact h.comp (measurable_id.prodMk ((hstep x).comp measurable_snd))
  rw [hlaw, lintegral_map hF (measurable_drive hstep x)]
  simp_rw [drive_eq_cons step x]
  rw [lintegral_infinitePi_succ μ hmeas, ← Measure.infinitePi_map_eval (stepLaw r m) x, ← hμ,
    lintegral_map hinner (by fun_prop)]
  refine lintegral_congr fun a => ?_
  rw [hlaw, lintegral_map (f := fun ω => F (cons (a x) ω))
    (hF.comp (measurable_cons.comp measurable_prodMk_left)) (measurable_drive hstep _)]

private lemma measurable_lintegral_pathLaw (hr : ∀ x, 0 < r x) (hstep : ∀ x, Measurable (step x))
    {F : (ℕ → ℝ × E) → (ℕ → ℝ × E) → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    Measurable fun p : S × (ℕ → ℝ × E) => ∫⁻ ω, F p.2 ω ∂pathLaw r m step p.1 := by
  have := isMarkovKernel_pathLaw (m := m) hr hstep
  exact measurable_from_prod_countable_right fun y =>
    Measurable.lintegral_prod_right' (ν := pathLaw r m step y)
      (f := fun p : (ℕ → ℝ × E) × (ℕ → ℝ × E) => F p.1 p.2) hF

theorem lintegral_pathLaw_eval_zero (hr : ∀ x, 0 < r x) (hstep : ∀ x, Measurable (step x)) (x : S)
    {F : ℝ × E → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (ω 0) ∂pathLaw r m step x = ∫⁻ j, F j ∂stepLaw r m x := by
  have := isMarkovKernel_pathLaw (m := m) hr hstep
  rw [lintegral_pathLaw hr hstep x (F := fun ω => F (ω 0)) (hF.comp (measurable_pi_apply 0))]
  simp [cons]

/-- **Decomposition at the `n`-th jump.** Let `S` be countable with measurable singletons, every
rate `r x` positive, every `m x` a probability measure and every map `step x` measurable. Given the
first `n` jumps of the history `ω` started at `x`, the jumps after them have the law of the history
started at the state `chain step x ω n` reached after these `n` jumps: for every measurable
`F ≥ 0`, the integral of `F` over the histories from `x` is the iterated integral of
`F (splice n ω ω')`. -/
theorem lintegral_pathLaw_splice (hr : ∀ x, 0 < r x) (hstep : ∀ x, Measurable (step x)) (x : S)
    (n : ℕ) {F : (ℕ → ℝ × E) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F ω ∂pathLaw r m step x =
      ∫⁻ ω, ∫⁻ ω', F (splice n ω ω') ∂pathLaw r m step (chain step x ω n)
        ∂pathLaw r m step x := by
  have := isMarkovKernel_pathLaw (m := m) hr hstep
  induction n generalizing F with
  | zero => simp [splice_zero, chain]
  | succ n ih =>
    have hG : Measurable fun ω => ∫⁻ ω', F (splice (n + 1) ω ω')
        ∂pathLaw r m step (chain step x ω (n + 1)) :=
      (measurable_lintegral_pathLaw (F := fun ω ω' => F (splice (n + 1) ω ω')) hr hstep
        (hF.comp (measurable_splice (n + 1)))).comp
        ((measurable_chain hstep x (n + 1)).prodMk measurable_id)
    rw [ih hF, ih hG]
    refine lintegral_congr fun ω => ?_
    set y := chain step x ω n with hy
    have hH : Measurable fun j : ℝ × E => ∫⁻ ω', F (splice n ω (cons j ω'))
        ∂pathLaw r m step (step y j.2) := by
      have h : Measurable fun p : (ℝ × E) × S =>
          ∫⁻ ω', F (splice n ω (cons p.1 ω')) ∂pathLaw r m step p.2 :=
        measurable_from_prod_countable_left fun z =>
          Measurable.lintegral_prod_right' (ν := pathLaw r m step z)
            (f := fun p : (ℝ × E) × (ℕ → ℝ × E) => F (splice n ω (cons p.1 p.2)))
            (hF.comp ((measurable_splice n).comp (measurable_const.prodMk measurable_cons)))
      exact h.comp (measurable_id.prodMk ((hstep y).comp measurable_snd))
    rw [lintegral_pathLaw hr hstep y (F := fun ω' => F (splice n ω ω'))
        (hF.comp ((measurable_splice n).comp measurable_prodMk_left)),
      ← lintegral_pathLaw_eval_zero hr hstep y hH]
    refine lintegral_congr fun ω' => ?_
    rw [chain_splice_add, ← hy]
    simp_rw [splice_splice]
    rfl

/-- **Probability of an event, decomposed at the first jump.** Let `S` be countable with measurable
singletons, every rate `r x` positive, every `m x` a probability measure and every map `step x`
measurable. The probability of a measurable event `A` for the history started at `x` is the
integral over the first jump `j`, of law `stepLaw r m x`, of the probability that `j` followed by
the history started at `step x j.2` lies in `A`. -/
theorem pathLaw_apply (hr : ∀ x, 0 < r x) (hstep : ∀ x, Measurable (step x)) (x : S)
    {A : Set (ℕ → ℝ × E)} (hA : MeasurableSet A) :
    pathLaw r m step x A =
      ∫⁻ j, pathLaw r m step (step x j.2) {ω | cons j ω ∈ A} ∂stepLaw r m x := by
  rw [← lintegral_indicator_one hA, lintegral_pathLaw hr hstep x (measurable_one.indicator hA)]
  exact lintegral_congr fun j => lintegral_indicator_one (s := {ω | cons j ω ∈ A})
    (hA.preimage (measurable_cons.comp measurable_prodMk_left))

/-- **Probability of an event, decomposed at the `n`-th jump.** Let `S` be countable with
measurable singletons, every rate `r x` positive, every `m x` a probability measure and every map
`step x` measurable. The probability of a measurable event `A` for the history started at `x` is
the mean over `ω` from `x` of the probability that the first `n` jumps of `ω`, followed by the
history started at `chain step x ω n`, lie in `A`. -/
theorem pathLaw_apply_splice (hr : ∀ x, 0 < r x) (hstep : ∀ x, Measurable (step x)) (x : S)
    (n : ℕ) {A : Set (ℕ → ℝ × E)} (hA : MeasurableSet A) :
    pathLaw r m step x A =
      ∫⁻ ω, pathLaw r m step (chain step x ω n) {ω' | splice n ω ω' ∈ A}
        ∂pathLaw r m step x := by
  rw [← lintegral_indicator_one hA,
    lintegral_pathLaw_splice hr hstep x n (measurable_one.indicator hA)]
  exact lintegral_congr fun ω => lintegral_indicator_one (s := {ω' | splice n ω ω' ∈ A})
    (hA.preimage ((measurable_splice n).comp measurable_prodMk_left))

/-- **Law of the first jump.** Let `S` be countable with measurable singletons, every rate `r x`
positive, every `m x` a probability measure and every map `step x` measurable. The first jump of the
history started at `x` has law `stepLaw r m x`. -/
theorem pathLaw_eval_zero (hr : ∀ x, 0 < r x) (hstep : ∀ x, Measurable (step x)) (x : S)
    {A : Set (ℝ × E)} (hA : MeasurableSet A) :
    pathLaw r m step x {ω | ω 0 ∈ A} = stepLaw r m x A := by
  rw [← lintegral_indicator_one hA, ← lintegral_pathLaw_eval_zero hr hstep x
    (measurable_one.indicator hA)]
  exact (lintegral_indicator_one (s := {ω : ℕ → ℝ × E | ω 0 ∈ A})
    (hA.preimage (measurable_pi_apply 0))).symm

/-- **Law of the first two jumps.** Let `S` be countable with measurable singletons, every rate
`r x` positive, every `m x` a probability measure and every map `step x` measurable. For the history
started at `x`, given the first jump `j`, the second one has law `stepLaw r m (step x j.2)`. -/
theorem pathLaw_eval_zero_one (hr : ∀ x, 0 < r x) (hstep : ∀ x, Measurable (step x)) (x : S)
    {A B : Set (ℝ × E)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    pathLaw r m step x {ω | ω 0 ∈ A ∧ ω 1 ∈ B} =
      ∫⁻ j in A, stepLaw r m (step x j.2) B ∂stepLaw r m x := by
  have h : MeasurableSet {ω : ℕ → ℝ × E | ω 0 ∈ A ∧ ω 1 ∈ B} :=
    (hA.preimage (measurable_pi_apply 0)).inter (hB.preimage (measurable_pi_apply 1))
  rw [pathLaw_apply hr hstep x h, ← lintegral_indicator hA]
  refine lintegral_congr fun j => ?_
  by_cases hj : j ∈ A
  · rw [Set.indicator_of_mem hj, ← pathLaw_eval_zero hr hstep _ hB]
    exact congrArg _ (Set.ext fun ω => and_iff_right hj)
  · rw [Set.indicator_of_notMem hj]
    refine (congrArg _ (Set.ext fun ω => ?_)).trans measure_empty
    exact iff_of_false (fun h => hj h.1) (Set.notMem_empty _)

/-- **Almost sure properties of all jumps.** Let `S` be countable with measurable singletons, every
rate `r x` positive, every `m x` a probability measure and every map `step x` measurable. If for
every state `x` the measurable property `p x j` holds for almost every jump `j` out of `x`, then
along almost every history it holds at every jump, with the state before that jump. -/
theorem ae_pathLaw_forall (hr : ∀ x, 0 < r x) (hstep : ∀ x, Measurable (step x))
    {p : S → ℝ × E → Prop} (hp : ∀ x, MeasurableSet {j | p x j})
    (h : ∀ x, ∀ᵐ j ∂stepLaw r m x, p x j) (x : S) :
    ∀ᵐ ω ∂pathLaw r m step x, ∀ n, p (chain step x ω n) (ω n) := by
  refine ae_all_iff.mpr fun n => ?_
  have hset : MeasurableSet {q : S × (ℝ × E) | p q.1 q.2} := by
    have : {q : S × (ℝ × E) | p q.1 q.2} = ⋃ y, {y} ×ˢ {j | p y j} := by
      ext ⟨y, j⟩
      simp
    rw [this]
    exact MeasurableSet.iUnion fun y => (measurableSet_singleton y).prod (hp y)
  have hN : MeasurableSet {ω : ℕ → ℝ × E | ¬ p (chain step x ω n) (ω n)} :=
    (hset.preimage ((measurable_chain hstep x n).prodMk (measurable_pi_apply n))).compl
  rw [ae_iff, pathLaw_apply_splice hr hstep x n hN]
  refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun ω => ?_)
  have h1 : {ω' : ℕ → ℝ × E | splice n ω ω' ∈
      {ω : ℕ → ℝ × E | ¬ p (chain step x ω n) (ω n)}} =
      {ω' | ω' 0 ∈ {j | p (chain step x ω n) j}ᶜ} := by
    ext ω'
    have h2 : splice n ω ω' n = ω' 0 := by simp [splice]
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
    rw [chain_splice_of_le step x ω ω' le_rfl, h2]
  change pathLaw r m step (chain step x ω n) _ = 0
  rw [h1, pathLaw_eval_zero hr hstep _ (hp _).compl]
  exact ae_iff.mp (h _)

end Law

/-! ### Waiting times -/

section Waiting

private lemma measurable_exponentialPDF (r : ℝ) : Measurable (exponentialPDF r) :=
  (measurable_exponentialPDFReal r).ennreal_ofReal

private lemma lintegral_expMeasure (r : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ t, f t ∂expMeasure r = ∫⁻ t, exponentialPDF r t * f t := by
  have h : expMeasure r = volume.withDensity (exponentialPDF r) := rfl
  rw [h, lintegral_withDensity_eq_lintegral_mul _ (measurable_exponentialPDF r) hf]
  rfl

private lemma ae_ne_zero_volume : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 0 := by
  rw [ae_iff]
  simp

private lemma ae_pos_expMeasure (r : ℝ) : ∀ᵐ t ∂expMeasure r, 0 < t := by
  have h : {t : ℝ | ¬ 0 < t} = Set.Iic 0 := by
    ext
    simp
  rw [ae_iff, h, ← lintegral_indicator_one measurableSet_Iic,
    lintegral_expMeasure r (measurable_one.indicator measurableSet_Iic)]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [ae_ne_zero_volume] with t ht
  rcases lt_or_gt_of_ne ht with h | h
  · simp [exponentialPDF_of_neg h]
  · simp [not_le.mpr h]

/-- The Laplace transform of an exponential law. -/
private lemma lintegral_exp_neg_mul_expMeasure {r θ : ℝ} (hr : 0 < r) (hθ : 0 ≤ θ) :
    ∫⁻ t, ENNReal.ofReal (Real.exp (-(θ * t))) ∂expMeasure r = ENNReal.ofReal (r / (r + θ)) := by
  have hrθ : 0 < r + θ := by positivity
  rw [lintegral_expMeasure r (by fun_prop)]
  have h : ∀ t, exponentialPDF r t * ENNReal.ofReal (Real.exp (-(θ * t))) =
      ENNReal.ofReal (r / (r + θ)) * exponentialPDF (r + θ) t := by
    intro t
    rcases lt_or_ge t 0 with ht | ht
    · simp [exponentialPDF_of_neg ht]
    · rw [exponentialPDF_of_nonneg ht, exponentialPDF_of_nonneg ht,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [mul_assoc, ← Real.exp_add, ← neg_add, ← add_mul]
      field_simp
  simp_rw [h]
  rw [lintegral_const_mul _ (measurable_exponentialPDF _), lintegral_exponentialPDF_eq_one hrθ,
    mul_one]

/-- An exponential law is memoryless. -/
private lemma lintegral_expMeasure_memoryless (r : ℝ) {v : ℝ} (hv : 0 ≤ v) {h : ℝ → ℝ≥0∞}
    (hh : Measurable h) :
    ∫⁻ t, (Set.Ioi v).indicator (fun t => h (t - v)) t ∂expMeasure r =
      ENNReal.ofReal (Real.exp (-(r * v))) * ∫⁻ t, h t ∂expMeasure r := by
  have hh' : Measurable fun t => h (t - v) := hh.comp (by fun_prop)
  rw [lintegral_expMeasure r (hh'.indicator measurableSet_Ioi), lintegral_expMeasure r hh,
    ← lintegral_add_right_eq_self _ v,
    ← lintegral_const_mul (f := fun t => exponentialPDF r t * h t) _
      ((measurable_exponentialPDF r).mul hh)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_ne_zero_volume] with t ht
  rcases lt_or_gt_of_ne ht with h | h
  · rw [exponentialPDF_of_neg h, Set.indicator_of_notMem (by simpa using h.le)]
    simp
  · rw [exponentialPDF_of_nonneg h.le, exponentialPDF_of_nonneg (by positivity),
      Set.indicator_of_mem (by simpa using h), add_sub_cancel_right, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 2
    rw [mul_add, neg_add, Real.exp_add]
    ring

section Paths

variable [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] [MeasurableSpace E]
  {r : S → ℝ} {m : S → Measure E} {step : S → E → S} [∀ x, IsProbabilityMeasure (m x)]

omit [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] in
theorem ae_stepLaw_pos (r : S → ℝ) (m : S → Measure E) [∀ x, IsProbabilityMeasure (m x)] (x : S) :
    ∀ᵐ j ∂stepLaw r m x, 0 < j.1 :=
  (measurePreserving_fst (μ := expMeasure (r x)) (ν := m x)).quasiMeasurePreserving.ae
    (ae_pos_expMeasure (r x))

/-- **Waiting times are positive.** Let `S` be countable with measurable singletons, every rate
`r x` positive, every `m x` a probability measure and every map `step x` measurable. Almost surely
every waiting time of the history started at `x` is positive. -/
theorem ae_pathLaw_pos (hr : ∀ x, 0 < r x) (hstep : ∀ x, Measurable (step x)) (x : S) :
    ∀ᵐ ω ∂pathLaw r m step x, ∀ n, 0 < (ω n).1 :=
  ae_pathLaw_forall hr hstep (p := fun _ j => 0 < j.1)
    (fun _ => measurableSet_lt measurable_const measurable_fst) (ae_stepLaw_pos r m) x

omit [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] in
theorem lintegral_stepLaw (r : S → ℝ) (x : S) {F : ℝ × E → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ j, F j ∂stepLaw r m x = ∫⁻ e, ∫⁻ t, F (t, e) ∂expMeasure (r x) ∂m x := by
  have : SFinite (expMeasure (r x)) := by
    unfold expMeasure gammaMeasure
    infer_instance
  exact lintegral_prod_symm _ hF.aemeasurable

/-- **Jump times have no atoms.** Let `S` be countable with measurable singletons, every rate `r x`
positive, every `m x` a probability measure and every map `step x` measurable. For the history
started at `x`, for every `n` and every real `c`, the `(n + 1)`-st jump comes exactly at time `c`
with probability `0`. -/
theorem pathLaw_jumpTime_eq (hr : ∀ x, 0 < r x) (hstep : ∀ x, Measurable (step x)) (x : S)
    (n : ℕ) (c : ℝ) : pathLaw r m step x {ω | jumpTime ω (n + 1) = c} = 0 := by
  induction n generalizing x c with
  | zero =>
    have h : {ω : ℕ → ℝ × E | jumpTime ω (0 + 1) = c} = {ω | ω 0 ∈ {j | j.1 = c}} := by
      ext ω
      simp [jumpTime]
    have hs : {j : ℝ × E | j.1 = c} = {c} ×ˢ Set.univ := by
      ext
      simp
    have : NullSingletonClass (expMeasure (r x)) := by
      unfold expMeasure gammaMeasure
      infer_instance
    rw [h, pathLaw_eval_zero hr hstep x (A := {j | j.1 = c})
      (measurable_fst (measurableSet_singleton c)), hs, stepLaw, Measure.prod_prod,
      measure_singleton, zero_mul]
  | succ n ih =>
    rw [pathLaw_apply hr hstep x (A := {ω | jumpTime ω (n + 1 + 1) = c})
      ((measurable_jumpTime _) (measurableSet_singleton c))]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun j => ?_)
    have h : {ω : ℕ → ℝ × E | cons j ω ∈ {ω : ℕ → ℝ × E | jumpTime ω (n + 1 + 1) = c}} =
        {ω | jumpTime ω (n + 1) = c - j.1} := by
      ext ω
      simp only [Set.mem_ofPred_eq, jumpTime_cons_succ]
      constructor <;> intro h <;> linarith
    change pathLaw r m step (step x j.2) _ = 0
    rw [h]
    exact ih _ _

/-- **Non-explosion under a drift condition.** Let `S` be countable with measurable singletons,
every rate `r x` positive, every `m x` a probability measure and every map `step x` measurable.
Suppose that for some `θ > 0` and some `V : S → [0, ∞)`, at every state `x`,

$$r(x)\,\Bigl(1 + \int V(\mathrm{step}(x, e))\,m_x(de)\Bigr) \le (r(x) + \theta)\,V(x);$$

that is, the rate of the next jump plus the mean rate of change of `V` is at most `θ V`. Then almost
surely the jump times of the history started at `x` tend to infinity. -/
theorem ae_tendsto_jumpTime (hr : ∀ x, 0 < r x) (hstep : ∀ x, Measurable (step x))
    {V : S → ℝ≥0∞} {θ : ℝ} (hθ : 0 < θ) (hV : ∀ x, V x ≠ ∞)
    (hdrift : ∀ x, ENNReal.ofReal (r x) * (1 + ∫⁻ e, V (step x e) ∂m x) ≤
      ENNReal.ofReal (r x + θ) * V x) (x : S) :
    ∀ᵐ ω ∂pathLaw r m step x, Tendsto (jumpTime ω) atTop atTop := by
  have := isMarkovKernel_pathLaw (m := m) hr hstep
  set f : ℕ → (ℕ → ℝ × E) → ℝ≥0∞ :=
    fun i ω => ENNReal.ofReal (Real.exp (-(θ * jumpTime ω (i + 1)))) with hf
  have hfm : ∀ i, Measurable (f i) := fun i =>
    ((((measurable_jumpTime (i + 1)).const_mul θ).neg).exp).ennreal_ofReal
  have key : ∀ n x, ∫⁻ ω, ∑ i ∈ Finset.range n, f i ω ∂pathLaw r m step x ≤ V x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro x
      have hrθ : 0 < r x + θ := add_pos (hr x) hθ
      have hVm : Measurable fun e => V (step x e) := (Measurable.of_discrete).comp (hstep x)
      rw [lintegral_pathLaw hr hstep x (Finset.measurable_sum _ fun i _ => hfm i)]
      have h1 : ∀ (j : ℝ × E) ω, ∑ i ∈ Finset.range (n + 1), f i (cons j ω) =
          ENNReal.ofReal (Real.exp (-(θ * j.1))) * (1 + ∑ i ∈ Finset.range n, f i ω) := by
        intro j ω
        have h2 : ∀ i, f i (cons j ω) = ENNReal.ofReal (Real.exp (-(θ * j.1))) *
            ENNReal.ofReal (Real.exp (-(θ * jumpTime ω i))) := by
          intro i
          rw [hf, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          dsimp only
          rw [jumpTime_cons_succ]
          congr 2
          ring
        simp_rw [h2]
        rw [Finset.sum_range_succ', mul_add, add_comm, ← Finset.mul_sum]
        simp [jumpTime_zero, hf]
      simp_rw [h1]
      calc ∫⁻ j, ∫⁻ ω, ENNReal.ofReal (Real.exp (-(θ * j.1))) *
              (1 + ∑ i ∈ Finset.range n, f i ω) ∂pathLaw r m step (step x j.2) ∂stepLaw r m x
          ≤ ∫⁻ j, ENNReal.ofReal (Real.exp (-(θ * j.1))) * (1 + V (step x j.2))
              ∂stepLaw r m x := by
            refine lintegral_mono fun j => ?_
            have hm : Measurable fun ω => 1 + ∑ i ∈ Finset.range n, f i ω :=
              measurable_const.add (Finset.measurable_sum _ fun i _ => hfm i)
            rw [lintegral_const_mul _ hm, lintegral_add_left measurable_const, lintegral_const,
              measure_univ, mul_one]
            gcongr
            exact ih _
        _ = ENNReal.ofReal (r x / (r x + θ)) * (1 + ∫⁻ e, V (step x e) ∂m x) := by
            have := isProbabilityMeasure_expMeasure (hr x)
            rw [stepLaw, lintegral_prod_mul (f := fun t => ENNReal.ofReal (Real.exp (-(θ * t))))
              (g := fun e => 1 + V (step x e)) (by fun_prop) (by fun_prop),
              lintegral_exp_neg_mul_expMeasure (hr x) hθ.le, lintegral_add_left measurable_const,
              lintegral_const, measure_univ, mul_one]
        _ ≤ V x := by
            rw [ENNReal.ofReal_div_of_pos hrθ, ENNReal.div_eq_inv_mul, mul_assoc]
            rw [ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.mpr hrθ).ne' ENNReal.ofReal_ne_top]
            exact hdrift x
  have hsum : ∫⁻ ω, ∑' i, f i ω ∂pathLaw r m step x ≤ V x := by
    rw [lintegral_tsum fun i => (hfm i).aemeasurable]
    refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
    rw [← lintegral_finsetSum _ fun i _ => hfm i]
    exact key n x
  filter_upwards [ae_lt_top (Measurable.tsum hfm) (ne_top_of_le_ne_top (hV x) hsum)]
    with ω hω
  have h0 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have h1 : Tendsto (fun i => Real.exp (-(θ * jumpTime ω (i + 1)))) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0
    simpa [Function.comp_def, hf, ENNReal.toReal_ofReal (Real.exp_pos _).le] using this
  have h2 := tendsto_neg_atBot_iff.mp (Real.tendsto_exp_comp_nhds_zero.mp h1)
  exact (tendsto_add_atTop_iff_nat 1).mp ((tendsto_const_mul_atTop_of_pos hθ).mp h2)

end Paths

end Waiting

/-! ### Memorylessness -/

section Delay

variable (step : S → E → S) (x : S)

/-- **A history seen from a later time.** The history `ω` with its first waiting time shortened by
`v`: what is seen from time `v` when the first jump comes after `v`. -/
def delay (v : ℝ) (ω : ℕ → ℝ × E) : ℕ → ℝ × E := cons ((ω 0).1 - v, (ω 0).2) fun i => ω (i + 1)

theorem jumpTime_delay_succ (v : ℝ) (ω : ℕ → ℝ × E) (n : ℕ) :
    jumpTime (delay v ω) (n + 1) = jumpTime ω (n + 1) - v := by
  rw [delay, jumpTime_cons_succ]
  simp only [jumpTime, Finset.sum_range_succ']
  ring

theorem chain_delay (v : ℝ) (ω : ℕ → ℝ × E) (n : ℕ) :
    chain step x (delay v ω) n = chain step x ω n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [chain, ih, chain]
    cases n <;> rfl

theorem jumpTime_le_jumpTime {ω : ℕ → ℝ × E} (hω : ∀ n, 0 < (ω n).1) {k n : ℕ} (h : k ≤ n) :
    jumpTime ω k ≤ jumpTime ω n :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun i _ _ => (hω i).le

/-- **Counting jumps.** Along a history with positive waiting times and jump times tending to
infinity, for `0 ≤ t`, there are `n` jumps by time `t` if and only if the `n`-th jump time is at
most `t` and the next one is larger than `t`. -/
theorem jumpCount_eq_iff_of_pos {ω : ℕ → ℝ × E} (hω : ∀ n, 0 < (ω n).1)
    (hT : Tendsto (jumpTime ω) atTop atTop) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    jumpCount ω t = n ↔ jumpTime ω n ≤ t ∧ t < jumpTime ω (n + 1) := by
  rw [jumpCount_eq_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨rfl, h⟩)
    · refine ⟨?_, h1⟩
      cases n with
      | zero => rwa [jumpTime_zero]
      | succ n => exact h2 n n.lt_succ_self
    · obtain ⟨m, hm⟩ := (((tendsto_add_atTop_iff_nat 1).mpr hT).eventually_gt_atTop t).exists
      exact absurd (h m) (not_le.mpr hm)
  · rintro ⟨h1, h2⟩
    exact Or.inl ⟨h2, fun m hm => (jumpTime_le_jumpTime hω hm).trans h1⟩

theorem path_eq_chain {ω : ℕ → ℝ × E} (hω : ∀ n, 0 < (ω n).1) {t : ℝ} {n : ℕ}
    (h1 : jumpTime ω n ≤ t) (h2 : t < jumpTime ω (n + 1)) :
    path step x ω t = chain step x ω n := by
  rw [path, (jumpCount_eq_iff ω t n).mpr
    (Or.inl ⟨h2, fun m hm => (jumpTime_le_jumpTime hω hm).trans h1⟩)]

end Delay

section Memoryless

variable [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] [MeasurableSpace E]
  {r : S → ℝ} {m : S → Measure E} {step : S → E → S} [∀ x, IsProbabilityMeasure (m x)]

theorem measurable_delay (v : ℝ) : Measurable (delay (E := E) v) :=
  measurable_cons.comp (Measurable.prodMk (by fun_prop) (by fun_prop))

/-- **Memorylessness.** Let `S` be countable with measurable singletons, every rate `r x` positive,
every `m x` a probability measure and every map `step x` measurable, and let `0 ≤ v`. For the
history started at `x`, the first jump comes after time `v` with probability `exp (-(r x * v))`,
and given this the history seen from time `v` has the same law as the whole history: for every
measurable event `A`, the probability that the first jump comes after `v` and that the history seen
from `v` lies in `A` is `exp (-(r x * v))` times the probability of `A`. -/
theorem pathLaw_delay (hr : ∀ x, 0 < r x) (hstep : ∀ x, Measurable (step x)) (x : S)
    {v : ℝ} (hv : 0 ≤ v) {A : Set (ℕ → ℝ × E)} (hA : MeasurableSet A) :
    pathLaw r m step x {ω | v < (ω 0).1 ∧ delay v ω ∈ A} =
      ENNReal.ofReal (Real.exp (-(r x * v))) * pathLaw r m step x A := by
  have := isMarkovKernel_pathLaw (m := m) hr hstep
  set H : ℝ × E → ℝ≥0∞ := fun j => pathLaw r m step (step x j.2) {ω | cons j ω ∈ A} with hH
  have hHm : Measurable H := by
    have h : Measurable fun p : (ℝ × E) × S => pathLaw r m step p.2 {ω | cons p.1 ω ∈ A} :=
      measurable_from_prod_countable_left fun y =>
        measurable_measure_prodMk_left (ν := pathLaw r m step y)
          (s := {p : (ℝ × E) × (ℕ → ℝ × E) | cons p.1 p.2 ∈ A}) (hA.preimage measurable_cons)
    exact h.comp (measurable_id.prodMk ((hstep x).comp measurable_snd))
  have h0 : MeasurableSet {ω : ℕ → ℝ × E | v < (ω 0).1} :=
    measurableSet_lt measurable_const (measurable_pi_apply 0).fst
  have hm : MeasurableSet {ω : ℕ → ℝ × E | v < (ω 0).1 ∧ delay v ω ∈ A} :=
    h0.inter (hA.preimage (measurable_delay v))
  rw [pathLaw_apply hr hstep x hm]
  have h1 : ∀ j : ℝ × E, pathLaw r m step (step x j.2)
      {ω | cons j ω ∈ {ω : ℕ → ℝ × E | v < (ω 0).1 ∧ delay v ω ∈ A}} =
      (Set.Ioi v).indicator (fun t => H (t - v, j.2)) j.1 := by
    intro j
    by_cases hj : v < j.1
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hj)]
      refine congrArg _ (Set.ext fun ω => ?_)
      exact and_iff_right hj
    · rw [Set.indicator_of_notMem (mt Set.mem_Ioi.mp hj)]
      refine (congrArg _ (Set.ext fun ω => ?_)).trans measure_empty
      exact iff_of_false (fun h => hj h.1) (Set.notMem_empty _)
  simp_rw [h1]
  have h2 : Measurable fun j : ℝ × E => (Set.Ioi v).indicator (fun t => H (t - v, j.2)) j.1 := by
    refine Measurable.ite (measurableSet_lt measurable_const measurable_fst) ?_ measurable_const
    exact hHm.comp (by fun_prop)
  rw [lintegral_stepLaw r x h2]
  have h3 : ∀ e, ∫⁻ t, (Set.Ioi v).indicator (fun t => H (t - v, e)) t ∂expMeasure (r x) =
      ENNReal.ofReal (Real.exp (-(r x * v))) * ∫⁻ t, H (t, e) ∂expMeasure (r x) := fun e =>
    lintegral_expMeasure_memoryless (r x) hv (h := fun t => H (t, e)) (hHm.comp (by fun_prop))
  have := isProbabilityMeasure_expMeasure (hr x)
  dsimp only
  simp_rw [h3]
  rw [lintegral_const_mul _ (hHm.lintegral_prod_left'), ← lintegral_stepLaw r x hHm,
    ← pathLaw_apply hr hstep x hA]

end Memoryless

end ProbabilityTheory.MarkedJump
