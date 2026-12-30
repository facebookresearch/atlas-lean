/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.AncestralMarkedSteps
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# The marked trajectory of the killed ancestral selection graph
-/

@[expose] public section

namespace WantedExt.Biology.KilledAncestralSelectionGraphWanted

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
open WantedExt.Biology.MoranGraphicalRepresentationWanted (Channel)

noncomputable section

variable (σ ϑ : ℝ≥0) (ν : Fin 2 → ℝ≥0)

open Preorder

/-- Successive holding durations with the identity of every event. Line labels at a jump
are the indices before the jump. After pruning or merging, close the gap at the removed
index (the larger one in a merge). On branching, append the new line at the end. -/
abbrev MarkedStream := ℕ → ℝ × Mark

/-- Retain the duration and the resulting count at every event. -/
def forgetMarks (ω : MarkedStream) : JumpStream := fun i => ((ω i).1, (ω i).2.target)

@[fun_prop] lemma measurable_forgetMarks : Measurable forgetMarks := by
  have ht : Measurable Mark.target := Measurable.of_discrete
  unfold forgetMarks
  fun_prop

/-- For any nonnegative parameters, draw the next step after events `0` through `j`
from `markedStep` at the target of the last label. -/
def nextKernel (j : ℕ) :
    Kernel (↥(Finset.Iic j) → ℝ × Mark) (ℝ × Mark) where
  toFun h := markedStep σ ϑ ν (h ⟨j, Finset.mem_Iic.mpr le_rfl⟩).2.target
  measurable' := (Measurable.of_discrete (f := markedStep σ ϑ ν)).comp
    ((Measurable.of_discrete (f := Mark.target)).comp (measurable_pi_apply _).snd)

instance instMarkovNextKernel (j : ℕ) : IsMarkovKernel (nextKernel σ ϑ ν j) :=
  ⟨fun _ => instProbabilityMarkedStep ..⟩

/-- For any sample size `n` and nonnegative parameters, `Kernel.trajMeasure` starts the
labelled graph with `markedStep` at `some n` and iterates `nextKernel`, including idle marks
after absorption. -/
def markedLaw (n : ℕ) : Measure MarkedStream :=
  Kernel.trajMeasure (X := fun _ => ℝ × Mark) (markedStep σ ϑ ν (some n)) (nextKernel σ ϑ ν)

instance instProbabilityMarkedLaw (n : ℕ) : IsProbabilityMeasure (markedLaw σ ϑ ν n) := by
  unfold markedLaw
  infer_instance

/-- For any sample size `n` and nonnegative parameters, the first duration and label
under `markedLaw` have law `markedStep` at `some n`, by `Kernel.traj_map_frestrictLe`. -/
theorem markedLaw_initial (n : ℕ) :
    (markedLaw σ ϑ ν n).map (fun ω => ω 0) = markedStep σ ϑ ν (some n) := by
  let ev : (↥(Finset.Iic 0) → ℝ × Mark) → ℝ × Mark := fun x => x ⟨0, by simp⟩
  have he : Measurable ev := measurable_pi_apply _
  change (markedLaw σ ϑ ν n).map (ev ∘ frestrictLe (π := fun _ => ℝ × Mark) 0) = _
  rw [← Measure.map_map he (by fun_prop), markedLaw, Kernel.trajMeasure,
    Measure.map_comp _ _ (by fun_prop), Kernel.traj_map_frestrictLe,
    Kernel.partialTraj_self, Measure.id_comp, Measure.map_map he (by fun_prop)]
  exact Measure.map_id

/-- Read the state just before jump `j` from the preceding `j` labelled events. -/
def current (n : ℕ) : {j : ℕ} → (Fin j → ℝ × Mark) → State
  | 0, _ => some n
  | j + 1, h => (h (Fin.last j)).2.target

lemma current_eq (n j : ℕ) (ω : MarkedStream) :
    current n (fun i : Fin j => ω i) = embeddedState n (forgetMarks ω) j := by
  cases j <;> rfl

/-- For any sample size `n` and nonnegative parameters, integrate a measurable
`ℝ≥0∞`-valued function of the first `j` labelled steps and the next step by integrating
the last argument against `markedStep` at the current state first. For nonempty histories
this uses `Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure`. -/
theorem lintegral_markedLaw (n j : ℕ) {f : (Fin j → ℝ × Mark) × (ℝ × Mark) → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ ω, f (fun i : Fin j => ω i, ω j) ∂markedLaw σ ϑ ν n) =
      ∫⁻ ω, ∫⁻ z, f (fun i : Fin j => ω i, z)
        ∂markedStep σ ϑ ν (current n (fun i : Fin j => ω i)) ∂markedLaw σ ϑ ν n := by
  cases j with
  | zero =>
    have hempty (ω : MarkedStream) : (fun i : Fin 0 => ω i) = Fin.elim0 := by
      funext i
      exact Fin.elim0 i
    simp_rw [hempty, current]
    rw [lintegral_const, measure_univ, mul_one, ← markedLaw_initial σ ϑ ν n,
      lintegral_map (by fun_prop) (by fun_prop)]
  | succ j =>
    let hist : (↥(Finset.Iic j) → ℝ × Mark) → (Fin (j+1) → ℝ × Mark) :=
      fun h i => h ⟨i.val, Finset.mem_Iic.mpr (Nat.le_of_lt_succ i.isLt)⟩
    have hh : Measurable hist := by unfold hist; fun_prop
    let g := fun z : (↥(Finset.Iic j) → ℝ × Mark) × (ℝ × Mark) => f (hist z.1, z.2)
    have hg : Measurable g := by unfold g; fun_prop
    have eq := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ => ℝ × Mark) (μ₀ := markedStep σ ϑ ν (some n)) (κ := nextKernel σ ϑ ν)
      (a := j)
    have e := congrArg (fun μ => ∫⁻ x, g x ∂μ) eq.symm
    rw [lintegral_map hg (by fun_prop), Measure.lintegral_compProd hg,
      lintegral_map (hg.lintegral_kernel_prod_right' (κ := nextKernel σ ϑ ν j))
        (by fun_prop)] at e
    exact e

/-- For any sample size `n` and nonnegative parameters, the joint probability of a
measurable event in the first `j` labelled steps and a measurable next-step event is the
integral of its `markedStep` probability over the history event, by `lintegral_markedLaw`. -/
theorem markedLaw_history (n j : ℕ) {A : Set (Fin j → ℝ × Mark)} (hA : MeasurableSet A)
    {B : Set (ℝ × Mark)} (hB : MeasurableSet B) :
    markedLaw σ ϑ ν n {ω | (fun i : Fin j => ω i) ∈ A ∧ ω j ∈ B} =
      ∫⁻ ω in {ω | (fun i : Fin j => ω i) ∈ A},
        markedStep σ ϑ ν (current n (fun i : Fin j => ω i)) B ∂markedLaw σ ϑ ν n := by
  let past (ω : MarkedStream) := fun i : Fin j => ω i
  have hp : Measurable past := by unfold past; fun_prop
  have h := lintegral_markedLaw σ ϑ ν n j
    (measurable_const (a := (1 : ℝ≥0∞)) |>.indicator (hA.prod hB))
  rw [lintegral_indicator_const_comp
    (show Measurable (fun ω : MarkedStream => (past ω, ω j)) by fun_prop)
    (hA.prod hB), one_mul] at h
  refine h.trans ?_
  refine Eq.trans ?_ (lintegral_indicator (hA.preimage hp) (fun ω =>
    markedStep σ ϑ ν (current n (past ω)) B))
  apply lintegral_congr
  intro ω
  by_cases ha : past ω ∈ A
  · rw [Set.indicator_of_mem (show ω ∈ past ⁻¹' A from ha)]
    have he : (fun z => (A ×ˢ B).indicator (fun _ => (1 : ℝ≥0∞)) (past ω, z)) =
        B.indicator 1 := by
      ext z
      by_cases hz : z ∈ B <;> simp [ha, hz]
    rw [he, lintegral_indicator_one hB]
  · rw [Set.indicator_of_notMem (show ω ∉ past ⁻¹' A from ha)]
    simp [Set.indicator, show (fun i : Fin j => ω i.val) ∉ A from ha]

/-- For any sample size `n` and nonnegative parameters, let `A` be a measurable set of `j`
labelled steps all ending at count `k` with positive total rate. For a measurable
time window `s` and channel `e`, `markedLaw_history` gives the probability of `A` and the next step
in `s × {e}` as the product of the probability of `A`, the exponential mass of `s`, and the
channel's rate divided by the total. This separates coalescence from each possible pruning. -/
theorem markedLaw_event (n j : ℕ) {k : ℕ} (hr : totalRate σ ϑ ν k ≠ 0)
    {A : Set (Fin j → ℝ × Mark)} (hA : MeasurableSet A)
    (hk : ∀ h ∈ A, current n h = some k) (e : Channel k) {s : Set ℝ} (hs : MeasurableSet s) :
    markedLaw σ ϑ ν n {ω | (fun i : Fin j => ω i) ∈ A ∧
      ω j ∈ s ×ˢ {Mark.event k e}} =
    expMeasure (totalRate σ ϑ ν k) s *
      ((ancestralChannelRate σ ϑ ν k e : ℝ≥0∞) / totalRate σ ϑ ν k) *
      markedLaw σ ϑ ν n {ω | (fun i : Fin j => ω i) ∈ A} := by
  rw [markedLaw_history σ ϑ ν n j hA (hs.prod (measurableSet_singleton _)),
    ← setLIntegral_const]
  refine setLIntegral_congr_fun (hA.preimage (by fun_prop)) fun ω hω => ?_
  rw [hk _ hω, markedStep_event σ ϑ ν hr]

/-- For any sample size and nonnegative parameters, push `markedLaw` forward by
`forgetMarks` to obtain the count stream law. -/
def jumpLaw (n : ℕ) : Measure JumpStream := (markedLaw σ ϑ ν n).map forgetMarks

instance instProbabilityJumpLaw (n : ℕ) : IsProbabilityMeasure (jumpLaw σ ϑ ν n) :=
  (Measure.isProbabilityMeasure_map_iff measurable_forgetMarks.aemeasurable).mpr inferInstance

@[fun_prop] lemma measurable_embeddedState (n j : ℕ) :
    Measurable (fun ω => embeddedState n ω j) := by
  cases j with
  | zero => exact measurable_const
  | succ j => exact measurable_snd.comp (measurable_pi_apply j)

@[fun_prop] lemma measurable_jumpTime (j : ℕ) : Measurable (fun ω => jumpTime ω j) := by
  unfold jumpTime
  fun_prop

/-- For any sample size, nonnegative parameters, and measurable events in the first `j`
count steps and in step `j`, projecting `markedLaw_history` integrates the `stepLaw` mass
of the next event over the history event. -/
theorem jumpLaw_history (n j : ℕ) (A : Set (Fin j → ℝ × State)) (hA : MeasurableSet A)
    (B : Set (ℝ × State)) (hB : MeasurableSet B) :
    jumpLaw σ ϑ ν n {ω | (fun i : Fin j => ω i) ∈ A ∧ ω j ∈ B} =
      ∫⁻ ω in {ω | (fun i : Fin j => ω i) ∈ A},
        stepLaw σ ϑ ν (embeddedState n ω j) B ∂jumpLaw σ ϑ ν n := by
  have ha := hA.preimage (show Measurable (fun ω : JumpStream => fun i : Fin j => ω i)
    by fun_prop)
  have hb := hB.preimage (show Measurable (fun ω : JumpStream => ω j) by fun_prop)
  have hm : Measurable (fun x => stepLaw σ ϑ ν x B) := measurable_of_countable _
  have hab : MeasurableSet {ω : JumpStream | (fun i : Fin j => ω i) ∈ A ∧ ω j ∈ B} :=
    ha.inter hb
  have ha' : MeasurableSet {ω : JumpStream | (fun i : Fin j => ω i) ∈ A} := ha
  rw [jumpLaw, Measure.map_apply measurable_forgetMarks hab,
    setLIntegral_map ha' (show Measurable (fun ω => stepLaw σ ϑ ν (embeddedState n ω j) B) from
      hm.comp (measurable_embeddedState n j)) measurable_forgetMarks]
  let p := Prod.map (id : ℝ → ℝ) Mark.target
  have hp : Measurable p := by unfold p; fun_prop
  refine (markedLaw_history σ ϑ ν n j (hA.preimage
    (show Measurable (fun h : Fin j → ℝ × Mark => fun i => p (h i)) by fun_prop))
    (hB.preimage hp)).trans ?_
  refine lintegral_congr fun ω => ?_
  rw [current_eq, ← map_markedStep, Measure.map_apply hp hB]

lemma jumpLaw_positive (n : ℕ) :
    ∀ᵐ ω ∂jumpLaw σ ϑ ν n, ∀ j, 0 < (ω j).1 := by
  rw [ae_all_iff]
  intro j
  rw [jumpLaw, ae_map_iff measurable_forgetMarks.aemeasurable
    (measurableSet_lt measurable_const (by fun_prop)), ae_iff]
  let B := {z : ℝ × Mark | ¬ 0 < z.1}
  have hB : MeasurableSet B := (measurableSet_lt measurable_const measurable_fst).compl
  have he := markedLaw_history σ ϑ ν n j MeasurableSet.univ hB
  have hz (x : State) : markedStep σ ϑ ν x B = 0 := ae_iff.mp (positive_duration σ ϑ ν x)
  simp only [hz, lintegral_zero] at he
  simpa [B, forgetMarks] using he

private def pastCount (n : ℕ) : {j : ℕ} → (Fin j → ℝ × State) → State
  | 0, _ => some n
  | j + 1, h => (h (Fin.last j)).2

lemma jumpLaw_stays (n : ℕ) (x : State) (hx : x = some 0 ∨ x = none) :
    ∀ᵐ ω ∂jumpLaw σ ϑ ν n, ∀ j, embeddedState n ω j = x → embeddedState n ω (j + 1) = x := by
  rw [ae_all_iff]
  intro j
  let A := {h : Fin j → ℝ × State | pastCount n h = x}
  let B := {z : ℝ × State | z.2 ≠ x}
  have hA : MeasurableSet A := by
    have hm : Measurable (pastCount n (j := j)) := by
      cases j with
      | zero => exact measurable_const
      | succ j => exact measurable_snd.comp (measurable_pi_apply _)
    exact hm (measurableSet_singleton x)
  have hB : MeasurableSet B := (measurable_snd (measurableSet_singleton x)).compl
  have hzero : stepLaw σ ϑ ν x B = 0 := by
    have he : stepLaw σ ϑ ν x = (expMeasure 1).prod (Measure.dirac x) := by
      rcases hx with rfl | rfl <;> simp [stepLaw, totalRate_eq]
    rw [he, Measure.prod_apply hB]
    simp [B]
  have hp (ω : JumpStream) : (fun i : Fin j => ω i) ∈ A ↔ embeddedState n ω j = x := by
    cases j <;> rfl
  rw [ae_iff]
  simp only [not_imp]
  have he := jumpLaw_history σ ϑ ν n j A hA B hB
  simp only [hp] at he
  refine he.trans ?_
  have hs : MeasurableSet {ω : JumpStream | embeddedState n ω j = x} :=
    (measurable_embeddedState n j) (measurableSet_singleton x)
  refine Eq.trans (setLIntegral_congr_fun hs (g := fun _ => 0) ?_) lintegral_zero
  intro ω hω
  change stepLaw σ ϑ ν (embeddedState n ω j) B = 0
  rw [show embeddedState n ω j = x from hω, hzero]

end
end WantedExt.Biology.KilledAncestralSelectionGraphWanted
