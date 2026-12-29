/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Process.HittingTime
public import MathlibExt.Probability.SubmartingaleConvergence
import Mathlib.Tactic

/-!
# Lyapunov criteria above a level

Criteria for a real adapted process `Y` in discrete time, from a Lyapunov process `V` that does
not increase in conditional mean over one step while `Y` stays above a level `s`. The one-step
condition is stated in integrated form: `∫_B V (n + 1) ≤ ∫_B V n` for every set `B` measurable at
time `n` and contained in `{s < Y n}`. Stopping `V` at the first time after `T` at which `Y ≤ s`
(`stoppedFrom`, Mathlib's `stoppedProcess` at a `hittingAfter` time) turns it into a supermartingale
for the shifted filtration (`supermartingale_indicator_stoppedFrom`). This gives:

* `measure_tendsto_atTop_eq_zero`: if `V ≥ 0` tends to infinity with `Y`, then `Y n → ∞` with
  probability zero;
* `measure_inter_exists_le_le`: if `0 ≤ V ≤ C` and `V ≥ λ₀ > 0` whenever `Y ≤ s`, the probability
  of returning to `(-∞, s]` after time `T`, on a set measurable at time `T`, is at most
  `λ₀⁻¹ ∫ V T` over that set;
* `measure_forall_mem_Ioo_eq_zero`: a nonnegative process whose drift is bounded below in a strip,
  with noise of conditional mean zero and bounded conditional second moment there, stays in the
  strip forever with probability zero.

These are the supermartingale arguments behind recurrence and transience criteria of Lamperti
type for processes with asymptotically zero drift. Stopping at single steps, rather than over
blocks of several steps, means that the one-step condition is only ever used above the level.

## References

* [E. Adam, *Criterion for unlimited growth of critical multidimensional stochastic models*
  (proof of Theorem 2.1)][adam2016unlimited]
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace MathlibExt.Probability.LyapunovAboveLevel

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

-- The event that `Y (T + j) > s` for every `j < m`.
def AboveUpTo (Y : ℕ → Ω → ℝ) (s : ℝ) (T m : ℕ) : Set Ω := {ω | ∀ j < m, s < Y (T + j) ω}

-- The process `m ↦ V (T + m)` stopped at the first `m` with `Y (T + m) ≤ s`: Mathlib's
-- `stoppedProcess` of `fun m => V (T + m)` at the hitting time
-- `hittingAfter (fun j => Y (T + j)) (Iic s) 0`. Its value at `m` is `V (T + min m τ)`, where
-- `τ` is that first time (`τ = ⊤` if there is none).
noncomputable def stoppedFrom (V Y : ℕ → Ω → ℝ) (s : ℝ) (T : ℕ) : ℕ → Ω → ℝ :=
  stoppedProcess (fun m => V (T + m)) (hittingAfter (fun j => Y (T + j)) (Iic s) 0)

private lemma stoppedFrom_zero (V Y : ℕ → Ω → ℝ) (s : ℝ) (T : ℕ) :
    stoppedFrom V Y s T 0 = V T := by
  funext ω
  simp [stoppedFrom, stoppedProcess]

open scoped Classical in
private lemma stoppedFrom_succ (V Y : ℕ → Ω → ℝ) (s : ℝ) (T m : ℕ) (ω : Ω) :
    stoppedFrom V Y s T (m + 1) ω =
      if ω ∈ AboveUpTo Y s T (m + 1) then V (T + (m + 1)) ω else stoppedFrom V Y s T m ω := by
  split_ifs with h
  · have hle : ((m + 1 : ℕ) : WithTop ℕ) ≤ hittingAfter (fun j => Y (T + j)) (Iic s) 0 ω := by
      by_contra hlt
      push Not at hlt
      obtain ⟨j, hj, hjs⟩ := hittingAfter_lt_iff.1 hlt
      exact absurd (h j hj.2) (not_lt.2 (mem_Iic.1 hjs))
    change V (T + (min ((m + 1 : ℕ) : WithTop ℕ) _).untopA) ω = _
    rw [min_eq_left hle]
    rfl
  · simp only [AboveUpTo, mem_ofPred_eq, not_forall, not_lt] at h
    obtain ⟨j, hj, hjs⟩ := h
    have hle : hittingAfter (fun j => Y (T + j)) (Iic s) 0 ω ≤ (j : WithTop ℕ) :=
      hittingAfter_le_of_mem (Nat.zero_le j) (mem_Iic.2 hjs)
    have h1 : min ((m + 1 : ℕ) : WithTop ℕ) (hittingAfter (fun j => Y (T + j)) (Iic s) 0 ω) =
        hittingAfter (fun j => Y (T + j)) (Iic s) 0 ω :=
      min_eq_right (hle.trans (by exact_mod_cast hj.le))
    have h2 : min ((m : ℕ) : WithTop ℕ) (hittingAfter (fun j => Y (T + j)) (Iic s) 0 ω) =
        hittingAfter (fun j => Y (T + j)) (Iic s) 0 ω :=
      min_eq_right (hle.trans (by exact_mod_cast Nat.lt_succ_iff.1 hj))
    change V (T + (min ((m + 1 : ℕ) : WithTop ℕ) _).untopA) ω =
      V (T + (min ((m : ℕ) : WithTop ℕ) _).untopA) ω
    rw [h1, h2]

private lemma aboveUpTo_succ_subset (Y : ℕ → Ω → ℝ) (s : ℝ) (T m : ℕ) :
    AboveUpTo Y s T (m + 1) ⊆ AboveUpTo Y s T m :=
  fun _ hω j hj => hω j (by omega)

private lemma aboveUpTo_succ_subset_lt (Y : ℕ → Ω → ℝ) (s : ℝ) (T m : ℕ) :
    AboveUpTo Y s T (m + 1) ⊆ {ω | s < Y (T + m) ω} :=
  fun _ hω => hω m (by omega)

/-- `AboveUpTo Y s T (m + 1)` is measurable at time `T + m` when `Y` is adapted. -/
private lemma measurableSet_aboveUpTo (ℱ : Filtration ℕ m0) {Y : ℕ → Ω → ℝ}
    (hY : StronglyAdapted ℱ Y) (s : ℝ) (T m : ℕ) :
    MeasurableSet[ℱ (T + m)] (AboveUpTo Y s T (m + 1)) := by
  have : AboveUpTo Y s T (m + 1) = ⋂ j ∈ Finset.range (m + 1), {ω | s < Y (T + j) ω} := by
    ext ω; simp [AboveUpTo]
  rw [this]
  refine Finset.measurableSet_biInter _ fun j hj => ?_
  have hj' : T + j ≤ T + m := by simp at hj; omega
  exact ℱ.mono hj' _ ((hY (T + j)).measurable measurableSet_Ioi)

-- While `Y` has stayed above the level, the stopped process is the process itself:
-- `stoppedFrom V Y s T m ω = V (T + m) ω` on `AboveUpTo Y s T m`.
lemma stoppedFrom_eq_of_mem (V Y : ℕ → Ω → ℝ) (s : ℝ) (T : ℕ) :
    ∀ m ω, ω ∈ AboveUpTo Y s T m → stoppedFrom V Y s T m ω = V (T + m) ω
  | 0, ω, _ => by simp [stoppedFrom_zero]
  | m + 1, ω, h => by classical rw [stoppedFrom_succ, ite_eq_left h]

-- Once the level has been crossed, the stopped process does not move:
-- `stoppedFrom V Y s T (m + 1) ω = stoppedFrom V Y s T m ω` off `AboveUpTo Y s T (m + 1)`.
lemma stoppedFrom_succ_eq_of_not_mem (V Y : ℕ → Ω → ℝ) (s : ℝ) (T m : ℕ) (ω : Ω)
    (h : ω ∉ AboveUpTo Y s T (m + 1)) :
    stoppedFrom V Y s T (m + 1) ω = stoppedFrom V Y s T m ω := by
  classical rw [stoppedFrom_succ, ite_eq_right h]

/-- The stopped value at a time where the level was crossed: if `Y (T + j) ≤ s` for some
`j ≤ m`, then `stoppedFrom V Y s T m ω = V (T + j') ω` for some `j' ≤ m` with
`Y (T + j') ω ≤ s`. -/
private lemma stoppedFrom_eq_of_exists_le (V Y : ℕ → Ω → ℝ) (s : ℝ) (T : ℕ) :
    ∀ m ω, (∃ j ≤ m, Y (T + j) ω ≤ s) →
      ∃ j ≤ m, Y (T + j) ω ≤ s ∧ stoppedFrom V Y s T m ω = V (T + j) ω
  | 0, ω, ⟨j, hj, hY⟩ => by
      obtain rfl : j = 0 := by omega
      exact ⟨0, le_rfl, hY, by simp [stoppedFrom_zero]⟩
  | m + 1, ω, ⟨j, hj, hY⟩ => by
      by_cases hmem : ω ∈ AboveUpTo Y s T (m + 1)
      · -- then the crossing is at `m + 1`
        have hj' : j = m + 1 := by
          by_contra hne
          exact absurd (hmem j (by omega)) (not_lt.2 hY)
        subst hj'
        exact ⟨m + 1, le_rfl, hY, stoppedFrom_eq_of_mem V Y s T (m + 1) ω hmem⟩
      · obtain ⟨j₀, hj₀, hY₀⟩ : ∃ j₀ < m + 1, Y (T + j₀) ω ≤ s := by
          simp only [AboveUpTo, mem_ofPred_eq, not_forall, not_lt] at hmem
          obtain ⟨j₀, hj₀, h⟩ := hmem
          exact ⟨j₀, hj₀, h⟩
        obtain ⟨j', hj', hY', heq⟩ :=
          stoppedFrom_eq_of_exists_le V Y s T m ω ⟨j₀, by omega, hY₀⟩
        exact ⟨j', by omega, hY', by rw [stoppedFrom_succ_eq_of_not_mem V Y s T m ω hmem, heq]⟩

/-- The stopped process is adapted to the shifted filtration: `stoppedFrom V Y s T m` is
strongly measurable at time `T + m` when `V` and `Y` are adapted. -/
private lemma stronglyMeasurable_stoppedFrom (ℱ : Filtration ℕ m0) {V Y : ℕ → Ω → ℝ}
    (hY : StronglyAdapted ℱ Y) (hV : StronglyAdapted ℱ V) (s : ℝ) (T : ℕ) :
    ∀ m, StronglyMeasurable[ℱ (T + m)] (stoppedFrom V Y s T m)
  | 0 => by simpa [stoppedFrom_zero] using hV T
  | m + 1 => by
      have hA := measurableSet_aboveUpTo ℱ hY s T m
      have h1 : StronglyMeasurable[ℱ (T + (m + 1))] (V (T + (m + 1))) := hV _
      have h2 : StronglyMeasurable[ℱ (T + (m + 1))] (stoppedFrom V Y s T m) :=
        (stronglyMeasurable_stoppedFrom ℱ hY hV s T m).mono (ℱ.mono (by omega))
      classical
      have e : stoppedFrom V Y s T (m + 1) = fun ω =>
          if ω ∈ AboveUpTo Y s T (m + 1) then V (T + (m + 1)) ω else stoppedFrom V Y s T m ω :=
        funext fun ω => stoppedFrom_succ V Y s T m ω
      rw [e]
      exact StronglyMeasurable.ite (p := fun ω => ω ∈ AboveUpTo Y s T (m + 1))
        (ℱ.mono (by omega) _ hA) h1 h2

-- The filtration `ℱ (T + m)` indexed by `m`.
def shiftFiltration (ℱ : Filtration ℕ m0) (T : ℕ) : Filtration ℕ m0 where
  seq m := ℱ (T + m)
  mono' _ _ h := ℱ.mono (by omega)
  le' m := ℱ.le (T + m)

/-- One step of the stopped process: on a set `C` measurable at time `T + m`, on which the
process is integrable, the stopped process is integrable at time `m + 1` and its integral does not
increase, provided the one-step inequality holds above the level. -/
private lemma integrableOn_and_setIntegral_stoppedFrom_succ_le (ℱ : Filtration ℕ m0)
    {V Y : ℕ → Ω → ℝ} (hY : StronglyAdapted ℱ Y) (s : ℝ) (T m : ℕ)
    (hstep : ∀ n (B : Set Ω), MeasurableSet[ℱ n] B → B ⊆ {ω | s < Y n ω} →
      IntegrableOn (V n) B μ → IntegrableOn (V (n + 1)) B μ ∧
        ∫ ω in B, V (n + 1) ω ∂μ ≤ ∫ ω in B, V n ω ∂μ)
    {C : Set Ω} (hC : MeasurableSet[ℱ (T + m)] C)
    (hint : IntegrableOn (stoppedFrom V Y s T m) C μ) :
    IntegrableOn (stoppedFrom V Y s T (m + 1)) C μ ∧
      ∫ ω in C, stoppedFrom V Y s T (m + 1) ω ∂μ ≤ ∫ ω in C, stoppedFrom V Y s T m ω ∂μ := by
  set A := AboveUpTo Y s T (m + 1)
  have hA : MeasurableSet[ℱ (T + m)] A := measurableSet_aboveUpTo ℱ hY s T m
  have hCA : MeasurableSet[ℱ (T + m)] (C ∩ A) := hC.inter hA
  have hsub : C ∩ A ⊆ {ω | s < Y (T + m) ω} :=
    fun ω hω => aboveUpTo_succ_subset_lt Y s T m hω.2
  have heqA : EqOn (stoppedFrom V Y s T m) (V (T + m)) (C ∩ A) := fun ω hω =>
    stoppedFrom_eq_of_mem V Y s T m ω (aboveUpTo_succ_subset Y s T m hω.2)
  have hintA : IntegrableOn (V (T + m)) (C ∩ A) μ :=
    (hint.mono_set inter_subset_left).congr_fun heqA (ℱ.le _ _ hCA)
  obtain ⟨hint1, hle1⟩ := hstep (T + m) (C ∩ A) hCA hsub hintA
  have heq1 : EqOn (stoppedFrom V Y s T (m + 1)) (V (T + m + 1)) (C ∩ A) := fun ω hω => by
    classical rw [stoppedFrom_succ, ite_eq_left hω.2, add_assoc]
  have heq2 : EqOn (stoppedFrom V Y s T (m + 1)) (stoppedFrom V Y s T m) (C \ A) :=
    fun ω hω => stoppedFrom_succ_eq_of_not_mem V Y s T m ω hω.2
  have hmA : MeasurableSet A := ℱ.le _ _ hA
  have hmC : MeasurableSet C := ℱ.le _ _ hC
  have hint1' : IntegrableOn (stoppedFrom V Y s T (m + 1)) (C ∩ A) μ :=
    hint1.congr_fun heq1.symm (hmC.inter hmA)
  have hint2' : IntegrableOn (stoppedFrom V Y s T (m + 1)) (C \ A) μ :=
    (hint.mono_set sdiff_subset).congr_fun heq2.symm (hmC.diff hmA)
  have hU : IntegrableOn (stoppedFrom V Y s T (m + 1)) C μ := by
    have := hint1'.union hint2'
    rwa [inter_union_sdiff] at this
  refine ⟨hU, ?_⟩
  rw [← integral_inter_add_sdiff hmA hU, ← integral_inter_add_sdiff hmA hint]
  have e1 : ∫ ω in C ∩ A, stoppedFrom V Y s T (m + 1) ω ∂μ = ∫ ω in C ∩ A, V (T + m + 1) ω ∂μ :=
    setIntegral_congr_fun (hmC.inter hmA) heq1
  have e2 : ∫ ω in C ∩ A, stoppedFrom V Y s T m ω ∂μ = ∫ ω in C ∩ A, V (T + m) ω ∂μ :=
    setIntegral_congr_fun (hmC.inter hmA) heqA
  have e3 : ∫ ω in C \ A, stoppedFrom V Y s T (m + 1) ω ∂μ =
      ∫ ω in C \ A, stoppedFrom V Y s T m ω ∂μ :=
    setIntegral_congr_fun (hmC.diff hmA) heq2
  rw [e1, e2, e3]
  linarith

/-- The stopped process stays integrable on a set measurable at the starting time. -/
private lemma integrableOn_stoppedFrom (ℱ : Filtration ℕ m0)
    {V Y : ℕ → Ω → ℝ} (hY : StronglyAdapted ℱ Y) (s : ℝ) (T : ℕ)
    (hstep : ∀ n (B : Set Ω), MeasurableSet[ℱ n] B → B ⊆ {ω | s < Y n ω} →
      IntegrableOn (V n) B μ → IntegrableOn (V (n + 1)) B μ ∧
        ∫ ω in B, V (n + 1) ω ∂μ ≤ ∫ ω in B, V n ω ∂μ)
    {B : Set Ω} (hB : MeasurableSet[ℱ T] B) (hint : IntegrableOn (V T) B μ) :
    ∀ m, IntegrableOn (stoppedFrom V Y s T m) B μ
  | 0 => by rw [stoppedFrom_zero]; exact hint
  | m + 1 => (integrableOn_and_setIntegral_stoppedFrom_succ_le ℱ hY s T m hstep
      (ℱ.mono (by omega) _ hB) (integrableOn_stoppedFrom ℱ hY s T hstep hB hint m)).1

-- The stopped process, restricted to a set measurable at the starting time on which `V T` is
-- integrable, is a supermartingale for the shifted filtration.
lemma supermartingale_indicator_stoppedFrom [IsFiniteMeasure μ] (ℱ : Filtration ℕ m0)
    {V Y : ℕ → Ω → ℝ} (hY : StronglyAdapted ℱ Y) (hV : StronglyAdapted ℱ V) (s : ℝ) (T : ℕ)
    (hstep : ∀ n (B : Set Ω), MeasurableSet[ℱ n] B → B ⊆ {ω | s < Y n ω} →
      IntegrableOn (V n) B μ → IntegrableOn (V (n + 1)) B μ ∧
        ∫ ω in B, V (n + 1) ω ∂μ ≤ ∫ ω in B, V n ω ∂μ)
    {B : Set Ω} (hB : MeasurableSet[ℱ T] B) (hint : IntegrableOn (V T) B μ) :
    Supermartingale (fun m => B.indicator (stoppedFrom V Y s T m)) (shiftFiltration ℱ T) μ := by
  have hBm : MeasurableSet B := ℱ.le _ _ hB
  refine supermartingale_of_setIntegral_succ_le (fun m => ?_) (fun m => ?_) (fun m C hC => ?_)
  · exact (stronglyMeasurable_stoppedFrom ℱ hY hV s T m).indicator (ℱ.mono (by omega) _ hB)
  · exact (integrableOn_stoppedFrom ℱ hY s T hstep hB hint m).integrable_indicator hBm
  · have hC' : MeasurableSet[ℱ (T + m)] C := hC
    have hCB : MeasurableSet[ℱ (T + m)] (C ∩ B) := hC'.inter (ℱ.mono (by omega) _ hB)
    rw [setIntegral_indicator hBm, setIntegral_indicator hBm]
    exact (integrableOn_and_setIntegral_stoppedFrom_succ_le ℱ hY s T m hstep hCB
      ((integrableOn_stoppedFrom ℱ hY s T hstep hB hint m).mono_set inter_subset_right)).2

/-- **Lyapunov criterion for non-divergence.** On a probability space, let `Y` and `V` be adapted
real processes with `V ≥ 0`, and suppose that `V` tends to infinity uniformly as `Y` does: for
every `R` there is `K` with `R ≤ V n ω` whenever `K ≤ Y n ω`. If, above the level `s`, `V` does
not increase in conditional mean over one step (in the integrated form: for every set `B`
measurable at time `n` and contained in `{s < Y n}` on which `V n` is integrable, `V (n + 1)` is
integrable on `B` and `∫_B V (n + 1) ≤ ∫_B V n`), then `Y n → ∞` with probability zero.

The proof stops `V` at the first time after a given time `T` at which `Y ≤ s`, restricts it to
`{V T ≤ R}`, and applies the supermartingale convergence theorem.

Source: derived here, by the argument of [E. Adam, *Criterion for unlimited growth of critical
multidimensional stochastic models* (proof of Theorem 2.1, part i)][adam2016unlimited], with the
process stopped at single steps instead of blocks of steps. -/
theorem measure_tendsto_atTop_eq_zero [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0)
    {Y V : ℕ → Ω → ℝ} {s : ℝ} (hY : StronglyAdapted ℱ Y) (hV : StronglyAdapted ℱ V)
    (hV0 : ∀ n ω, 0 ≤ V n ω) (hVY : ∀ R : ℝ, ∃ K : ℝ, ∀ n ω, K ≤ Y n ω → R ≤ V n ω)
    (hstep : ∀ n (B : Set Ω), MeasurableSet[ℱ n] B → B ⊆ {ω | s < Y n ω} →
      IntegrableOn (V n) B μ → IntegrableOn (V (n + 1)) B μ ∧
        ∫ ω in B, V (n + 1) ω ∂μ ≤ ∫ ω in B, V n ω ∂μ) :
    μ {ω | Tendsto (fun n => Y n ω) atTop atTop} = 0 := by
  have key : ∀ T R : ℕ, ∀ᵐ ω ∂μ, ∃ c,
      Tendsto (fun m => {ω | V T ω ≤ R}.indicator (stoppedFrom V Y s T m) ω) atTop (𝓝 c) := by
    intro T R
    set B : Set Ω := {ω | V T ω ≤ R}
    have hB : MeasurableSet[ℱ T] B := (hV T).measurable measurableSet_Iic
    have hBm : MeasurableSet B := ℱ.le _ _ hB
    have hint : IntegrableOn (V T) B μ := by
      refine Integrable.mono' (integrable_const (R : ℝ)) ((hV T).mono (ℱ.le T)).aestronglyMeasurable
        ((ae_restrict_iff' hBm).2 (Eventually.of_forall fun ω hω => ?_))
      rw [Real.norm_of_nonneg (hV0 T ω)]
      exact hω
    have hS := supermartingale_indicator_stoppedFrom ℱ hY hV s T hstep hB hint
    obtain ⟨_, -, hconv⟩ := hS.exists_ae_tendsto_of_negPart_bdd (C := 0) fun m => by
      refine le_of_eq (integral_eq_zero_of_ae (Eventually.of_forall fun ω => ?_))
      simp only [Pi.zero_apply]
      refine negPart_eq_zero.2 (indicator_nonneg (fun ω _ => ?_) ω)
      induction m with
      | zero => rw [stoppedFrom_zero]; exact hV0 T ω
      | succ m ih =>
        by_cases h : ω ∈ AboveUpTo Y s T (m + 1)
        · rw [stoppedFrom_eq_of_mem V Y s T (m + 1) ω h]; exact hV0 _ ω
        · rw [stoppedFrom_succ_eq_of_not_mem V Y s T m ω h]; exact ih
    filter_upwards [hconv] with ω hω using ⟨_, hω⟩
  have hall : ∀ᵐ ω ∂μ, ∀ T R : ℕ, ∃ c,
      Tendsto (fun m => {ω | V T ω ≤ R}.indicator (stoppedFrom V Y s T m) ω) atTop (𝓝 c) := by
    rw [ae_all_iff]; intro T; rw [ae_all_iff]; exact key T
  refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hall)
  intro hω'
  simp only [mem_ofPred_eq] at hω
  obtain ⟨T, hT⟩ := (tendsto_atTop.1 hω (s + 1)).exists_forall_of_atTop
  obtain ⟨R, hR⟩ := exists_nat_ge (V T ω)
  obtain ⟨c, hc⟩ := hω' T R
  have hmem : ∀ m, ω ∈ AboveUpTo Y s T m := fun m j _ => by
    have := hT (T + j) (by omega); linarith
  have heq : (fun m => {ω | V T ω ≤ R}.indicator (stoppedFrom V Y s T m) ω) =
      fun m => V (T + m) ω := by
    funext m
    rw [indicator_of_mem (show ω ∈ {ω | V T ω ≤ R} from hR), stoppedFrom_eq_of_mem V Y s T m ω
      (hmem m)]
  rw [heq] at hc
  have hinf : Tendsto (fun m => V (T + m) ω) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    obtain ⟨K, hK⟩ := hVY b
    have hY' : Tendsto (fun m => Y (T + m) ω) atTop atTop :=
      hω.comp (tendsto_atTop_atTop_of_monotone (fun a b h => by omega)
        fun b => ⟨b, by omega⟩)
    filter_upwards [tendsto_atTop.1 hY' K] with m hm using hK _ _ hm
  exact not_tendsto_nhds_of_tendsto_atTop hinf c hc

/-- **Escape bound from a bounded Lyapunov function.** On a finite measure space, let `Y` and `Λ`
be adapted real processes with `0 ≤ Λ ≤ C`, and let `λ₀ ≤ Λ n ω` whenever `Y n ω ≤ s`. If, above
the level `s`, `Λ` does not increase in conditional mean over one step (`∫_B Λ (n + 1) ≤ ∫_B Λ n`
for every set `B` measurable at time `n` and contained in `{s < Y n}`), then for every time `T` and
every set `A` measurable at time `T`, `λ₀` times the measure of the part of `A` on which
`Y (T + j) ≤ s` for some `j` is at most `∫_A Λ T`.

Source: derived here. In the proof of [E. Adam, *Criterion for unlimited growth of critical
multidimensional stochastic models* (Theorem 2.1, part ii, Step 2)][adam2016unlimited], an argument
with a bounded supermartingale and (A3) plays this role. -/
theorem measure_inter_exists_le_le [IsFiniteMeasure μ] (ℱ : Filtration ℕ m0)
    {Y Λ : ℕ → Ω → ℝ} {s lam C : ℝ}
    (hY : StronglyAdapted ℱ Y) (hΛ : StronglyAdapted ℱ Λ)
    (hΛ0 : ∀ n ω, 0 ≤ Λ n ω) (hΛC : ∀ n ω, Λ n ω ≤ C)
    (hlow : ∀ n ω, Y n ω ≤ s → lam ≤ Λ n ω)
    (hstep : ∀ n (B : Set Ω), MeasurableSet[ℱ n] B → B ⊆ {ω | s < Y n ω} →
      ∫ ω in B, Λ (n + 1) ω ∂μ ≤ ∫ ω in B, Λ n ω ∂μ)
    (T : ℕ) {A : Set Ω} (hA : MeasurableSet[ℱ T] A) :
    lam * μ.real (A ∩ {ω | ∃ j, Y (T + j) ω ≤ s}) ≤ ∫ ω in A, Λ T ω ∂μ := by
  have hint : ∀ n (B : Set Ω), IntegrableOn (Λ n) B μ := fun n B =>
    (Integrable.mono' (integrable_const C) ((hΛ n).mono (ℱ.le n)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (hΛ0 n ω)]; exact hΛC n ω)).integrableOn
  have hstep' : ∀ n (B : Set Ω), MeasurableSet[ℱ n] B → B ⊆ {ω | s < Y n ω} →
      IntegrableOn (Λ n) B μ → IntegrableOn (Λ (n + 1)) B μ ∧
        ∫ ω in B, Λ (n + 1) ω ∂μ ≤ ∫ ω in B, Λ n ω ∂μ :=
    fun n B hB hsub _ => ⟨hint _ _, hstep n B hB hsub⟩
  have hAm : MeasurableSet A := ℱ.le _ _ hA
  have hU0 : ∀ m ω, 0 ≤ stoppedFrom Λ Y s T m ω := by
    intro m ω
    induction m with
    | zero => rw [stoppedFrom_zero]; exact hΛ0 T ω
    | succ m ih =>
      by_cases h : ω ∈ AboveUpTo Y s T (m + 1)
      · rw [stoppedFrom_eq_of_mem Λ Y s T (m + 1) ω h]; exact hΛ0 _ ω
      · rw [stoppedFrom_succ_eq_of_not_mem Λ Y s T m ω h]; exact ih
  -- the integral of the stopped process over `A` does not increase
  have hdec : ∀ m, ∫ ω in A, stoppedFrom Λ Y s T m ω ∂μ ≤ ∫ ω in A, Λ T ω ∂μ := by
    intro m
    induction m with
    | zero => rw [stoppedFrom_zero]
    | succ m ih =>
      exact ((integrableOn_and_setIntegral_stoppedFrom_succ_le ℱ hY s T m hstep'
        (ℱ.mono (by omega) _ hA)
        (integrableOn_stoppedFrom ℱ hY s T hstep' hA (hint T A) m)).2).trans ih
  -- the events of a return by time `m`
  set E : ℕ → Set Ω := fun m => A ∩ {ω | ∃ j ≤ m, Y (T + j) ω ≤ s}
  have hEm : ∀ m, MeasurableSet (E m) := fun m => by
    refine hAm.inter ?_
    have : {ω | ∃ j ≤ m, Y (T + j) ω ≤ s} = ⋃ j ∈ Finset.range (m + 1), {ω | Y (T + j) ω ≤ s} := by
      ext ω; simp
    rw [this]
    exact Finset.measurableSet_biUnion _ fun j _ =>
      ((hY (T + j)).measurable.mono (ℱ.le _) le_rfl) measurableSet_Iic
  have hE : ∀ m, lam * μ.real (E m) ≤ ∫ ω in A, Λ T ω ∂μ := by
    intro m
    have hUint := integrableOn_stoppedFrom ℱ hY s T hstep' hA (hint T A) m
    calc lam * μ.real (E m) = ∫ ω in E m, lam ∂μ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in E m, stoppedFrom Λ Y s T m ω ∂μ := by
          refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
            (hUint.mono_set inter_subset_left) (hEm m) fun ω hω => ?_
          obtain ⟨j, hj, hYj, heq⟩ := stoppedFrom_eq_of_exists_le Λ Y s T m ω hω.2
          rw [heq]; exact hlow _ ω hYj
      _ ≤ ∫ ω in A, stoppedFrom Λ Y s T m ω ∂μ :=
          setIntegral_mono_set hUint (Eventually.of_forall fun ω => hU0 m ω)
            (Eventually.of_forall inter_subset_left)
      _ ≤ _ := hdec m
  have hmono : Monotone E := fun a b hab ω hω =>
    ⟨hω.1, let ⟨j, hj, h⟩ := hω.2; ⟨j, hj.trans hab, h⟩⟩
  have hU : A ∩ {ω | ∃ j, Y (T + j) ω ≤ s} = ⋃ m, E m := by
    ext ω; simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion, E]
    exact ⟨fun ⟨h1, j, h2⟩ => ⟨j, h1, j, le_rfl, h2⟩, fun ⟨_, h1, j, _, h2⟩ => ⟨h1, j, h2⟩⟩
  have hlim : Tendsto (fun m => μ.real (E m)) atTop (𝓝 (μ.real (⋃ m, E m))) := by
    have := tendsto_measure_iUnion_atTop (μ := μ) hmono
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp this
  rw [hU]
  exact le_of_tendsto' (hlim.const_mul lam) hE

/-- **A process with drift bounded below cannot stay in a strip.** On a finite measure space, let
`Y ≥ 0` be an adapted real process with `Y (n + 1) = Y n + D n + N n`, where `D n ≥ ε > 0`
whenever `a < Y n < b`, the noise `N n` is integrable with `∫_B N n = 0` for every set `B`
measurable at time `n`, and `∫_B (N n)² ≤ K μ(B)` (with `K ≥ 0`) for every such `B` inside the
strip `{a < Y n < b}`. Then for every `T`, the set where `Y (T + j)` lies in the strip for every
`j` has measure zero.

The drift `D n` need not be measurable or integrable. The proof stops `min Y (b + c)` on leaving the
strip, for a large `c`; its mean increases by at least `ε / 2` times the measure of the set still
in the strip, while it stays bounded.

Source: derived here. In the proof of [E. Adam, *Criterion for unlimited growth of critical
multidimensional stochastic models* (Theorem 2.1, part ii, Step 3)][adam2016unlimited], a
martingale argument with Kronecker's lemma plays this role. -/
theorem measure_forall_mem_Ioo_eq_zero [IsFiniteMeasure μ] (ℱ : Filtration ℕ m0)
    {Y D N : ℕ → Ω → ℝ} {a b ε K : ℝ} (hε : 0 < ε) (hK : 0 ≤ K)
    (hY : StronglyAdapted ℱ Y) (hY0 : ∀ n ω, 0 ≤ Y n ω)
    (hdyn : ∀ n ω, Y (n + 1) ω = Y n ω + D n ω + N n ω)
    (hD : ∀ n ω, a < Y n ω → Y n ω < b → ε ≤ D n ω)
    (hN : ∀ n, Integrable (N n) μ)
    (hNmean : ∀ n (B : Set Ω), MeasurableSet[ℱ n] B → ∫ ω in B, N n ω ∂μ = 0)
    (hNvar : ∀ n (B : Set Ω), MeasurableSet[ℱ n] B → B ⊆ {ω | a < Y n ω ∧ Y n ω < b} →
      ∫⁻ ω in B, ENNReal.ofReal (N n ω ^ 2) ∂μ ≤ ENNReal.ofReal (K * μ.real B))
    (T : ℕ) : μ {ω | ∀ j, a < Y (T + j) ω ∧ Y (T + j) ω < b} = 0 := by
  set c : ℝ := |b| + ε + K / (2 * ε) + 1 with hc
  have hcε : K / (2 * ε) ≤ c - ε := by
    have := abs_nonneg b; linarith
  have hcε0 : 0 < c - ε := by
    have := abs_nonneg b; have : 0 ≤ K / (2 * ε) := by positivity
    linarith
  have hbc : 0 ≤ b + c := by
    have := neg_abs_le b; have : 0 ≤ K / (2 * ε) := by positivity
    linarith
  set Y' : ℕ → Ω → ℝ := fun n ω => min (Y n ω - a) (b - Y n ω) with hY'
  set V : ℕ → Ω → ℝ := fun n ω => min (Y n ω) (b + c) with hV
  have hY'a : StronglyAdapted ℱ Y' := fun n =>
    (((hY n).measurable.sub_const a).min ((hY n).measurable.const_sub b)).stronglyMeasurable
  have hVa : StronglyAdapted ℱ V := fun n =>
    ((hY n).measurable.min measurable_const).stronglyMeasurable
  have hstrip : ∀ n ω, 0 < Y' n ω ↔ a < Y n ω ∧ Y n ω < b := fun n ω => by
    simp only [hY', lt_min_iff, sub_pos]
  set U := stoppedFrom V Y' 0 T
  have hU0 : ∀ m ω, 0 ≤ U m ω ∧ U m ω ≤ b + c := by
    intro m ω
    induction m with
    | zero =>
      rw [show U 0 = V T from stoppedFrom_zero V Y' 0 T]
      exact ⟨le_min (hY0 T ω) hbc, min_le_right _ _⟩
    | succ m ih =>
      by_cases h : ω ∈ AboveUpTo Y' 0 T (m + 1)
      · rw [show U (m + 1) ω = V (T + (m + 1)) ω from stoppedFrom_eq_of_mem V Y' 0 T (m + 1) ω h]
        exact ⟨le_min (hY0 _ ω) hbc, min_le_right _ _⟩
      · rw [show U (m + 1) ω = U m ω from stoppedFrom_succ_eq_of_not_mem V Y' 0 T m ω h]
        exact ih
  have hUm : ∀ m, StronglyMeasurable (U m) := fun m =>
    (stronglyMeasurable_stoppedFrom ℱ hY'a hVa 0 T m).mono (ℱ.le _)
  have hUi : ∀ m, Integrable (U m) μ := fun m =>
    Integrable.mono' (integrable_const (b + c)) (hUm m).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (hU0 m ω).1]; exact (hU0 m ω).2)
  -- one step: the mean grows by `ε / 2` times the probability of still being in the strip
  have hgrow : ∀ m, ∫ ω, U m ω ∂μ + ε / 2 * μ.real (AboveUpTo Y' 0 T (m + 1)) ≤
      ∫ ω, U (m + 1) ω ∂μ := by
    intro m
    set A := AboveUpTo Y' 0 T (m + 1)
    have hA : MeasurableSet[ℱ (T + m)] A := measurableSet_aboveUpTo ℱ hY'a 0 T m
    have hAm : MeasurableSet A := ℱ.le _ _ hA
    have hAs : A ⊆ {ω | a < Y (T + m) ω ∧ Y (T + m) ω < b} := fun ω hω =>
      (hstrip _ ω).1 (aboveUpTo_succ_subset_lt Y' 0 T m hω)
    have hNsq : IntegrableOn (fun ω => N (T + m) ω ^ 2) A μ := by
      refine ⟨((hN _).aestronglyMeasurable.pow 2).restrict, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => sq_nonneg _)]
      exact lt_of_le_of_lt (hNvar _ A hA hAs) ENNReal.ofReal_lt_top
    have hNsqle : ∫ ω in A, N (T + m) ω ^ 2 ∂μ ≤ K * μ.real A := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => sq_nonneg _)
        ((hN _).aestronglyMeasurable.pow 2).restrict]
      have hKA : 0 ≤ K * μ.real A := mul_nonneg hK measureReal_nonneg
      calc (∫⁻ ω in A, ENNReal.ofReal (N (T + m) ω ^ 2) ∂μ).toReal
          ≤ (ENNReal.ofReal (K * μ.real A)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top (hNvar _ A hA hAs)
        _ = K * μ.real A := ENNReal.toReal_ofReal hKA
    -- pointwise bound on `A`
    have hpt : ∀ ω ∈ A, ε + N (T + m) ω - N (T + m) ω ^ 2 / (4 * (c - ε)) ≤
        U (m + 1) ω - U m ω := by
      intro ω hω
      have h1 : U (m + 1) ω = min (Y (T + m + 1) ω) (b + c) := by
        rw [show U (m + 1) ω = V (T + (m + 1)) ω from
          stoppedFrom_eq_of_mem V Y' 0 T (m + 1) ω hω]
        rfl
      have h2 : U m ω = Y (T + m) ω := by
        rw [show U m ω = V (T + m) ω from
          stoppedFrom_eq_of_mem V Y' 0 T m ω (aboveUpTo_succ_subset Y' 0 T m hω)]
        have hKe : 0 ≤ K / (2 * ε) := div_nonneg hK (by positivity)
        exact min_eq_left (by linarith [(hAs hω).2, abs_nonneg b, le_abs_self b, hcε0])
      rw [h1, h2, hdyn]
      have hDε := hD _ ω (hAs hω).1 (hAs hω).2
      set x := N (T + m) ω
      set q := c - ε
      have hq : 0 < q := hcε0
      have hsq : ε + x - x ^ 2 / (4 * q) ≤ c := by
        have : 0 ≤ (x - 2 * q) ^ 2 / (4 * q) := by positivity
        have e : (x - 2 * q) ^ 2 / (4 * q) = x ^ 2 / (4 * q) - x + q := by
          field_simp; ring
        linarith
      have hxx : 0 ≤ x ^ 2 / (4 * q) := by positivity
      rcases le_total (Y (T + m) ω + D (T + m) ω + x) (b + c) with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith [(hAs hω).2]
    have i0 : IntegrableOn (fun _ : Ω => ε) A μ := integrableOn_const (measure_ne_top _ _)
    have i1 : IntegrableOn (fun ω => ε + N (T + m) ω) A μ := i0.add (hN _).integrableOn
    have i2 : IntegrableOn (fun ω => N (T + m) ω ^ 2 / (4 * (c - ε))) A μ := hNsq.div_const _
    have hlhs : IntegrableOn
        (fun ω => ε + N (T + m) ω - N (T + m) ω ^ 2 / (4 * (c - ε))) A μ := i1.sub i2
    have iU : Integrable (fun ω => U (m + 1) ω - U m ω) μ := (hUi _).sub (hUi _)
    have hint : ∫ ω in A, (ε + N (T + m) ω - N (T + m) ω ^ 2 / (4 * (c - ε))) ∂μ ≤
        ∫ ω in A, (U (m + 1) ω - U m ω) ∂μ :=
      setIntegral_mono_on hlhs iU.integrableOn hAm hpt
    have hcalc : ε / 2 * μ.real A ≤
        ∫ ω in A, (ε + N (T + m) ω - N (T + m) ω ^ 2 / (4 * (c - ε))) ∂μ := by
      rw [integral_sub i1 i2, integral_add i0 (hN _).integrableOn, setIntegral_const, smul_eq_mul,
        hNmean _ A hA, integral_div]
      have hq : 0 < 4 * (c - ε) := by linarith
      have : (∫ ω in A, N (T + m) ω ^ 2 ∂μ) / (4 * (c - ε)) ≤ ε / 2 * μ.real A := by
        rw [div_le_iff₀ hq]
        have hA0 : 0 ≤ μ.real A := measureReal_nonneg
        have : K ≤ 2 * ε * (c - ε) := by
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).1 hcε; linarith
        nlinarith
      linarith
    -- off `A` the stopped process does not move
    have hoff : ∫ ω in Aᶜ, (U (m + 1) ω - U m ω) ∂μ = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun ω hω => ?_
      rw [show U (m + 1) ω = U m ω from stoppedFrom_succ_eq_of_not_mem V Y' 0 T m ω hω, sub_self]
    have htot : ∫ ω, (U (m + 1) ω - U m ω) ∂μ = ∫ ω in A, (U (m + 1) ω - U m ω) ∂μ := by
      rw [← integral_add_compl hAm iU, hoff, add_zero]
    rw [integral_sub (hUi _) (hUi _)] at htot
    linarith
  -- sum the growth
  have hA_anti : ∀ m L, m ≤ L → AboveUpTo Y' 0 T L ⊆ AboveUpTo Y' 0 T m :=
    fun m L hmL ω hω j hj => hω j (by omega)
  have hsum : ∀ L, ε / 2 * L * μ.real (AboveUpTo Y' 0 T L) ≤ ∫ ω, U L ω ∂μ := by
    intro L
    induction L with
    | zero =>
      simp only [CharP.cast_eq_zero, mul_zero, zero_mul]
      exact integral_nonneg fun ω => (hU0 0 ω).1
    | succ L ih =>
      have h1 := hgrow L
      have h2 : μ.real (AboveUpTo Y' 0 T (L + 1)) ≤ μ.real (AboveUpTo Y' 0 T L) :=
        measureReal_mono (hA_anti L (L + 1) (by omega))
      push_cast
      have h3 : ε / 2 * L * μ.real (AboveUpTo Y' 0 T (L + 1)) ≤
          ε / 2 * L * μ.real (AboveUpTo Y' 0 T L) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
  have hsub : {ω | ∀ j, a < Y (T + j) ω ∧ Y (T + j) ω < b} ⊆ ⋂ L, AboveUpTo Y' 0 T L :=
    fun ω hω => mem_iInter.2 fun L j _ => (hstrip _ ω).2 (hω j)
  refine measure_mono_null hsub ?_
  -- the measure of the intersection is at most `2 (b + c) μ(univ) / (ε L)` for every `L`
  have hbound : ∀ L : ℕ, 0 < L → μ.real (⋂ L, AboveUpTo Y' 0 T L) ≤
      2 * (b + c) * μ.real univ / (ε * L) := by
    intro L hL
    have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
    have hle : μ.real (⋂ L, AboveUpTo Y' 0 T L) ≤ μ.real (AboveUpTo Y' 0 T L) :=
      measureReal_mono (iInter_subset _ L)
    have hUL : ∫ ω, U L ω ∂μ ≤ (b + c) * μ.real univ := by
      calc ∫ ω, U L ω ∂μ ≤ ∫ _, (b + c) ∂μ :=
            integral_mono (hUi L) (integrable_const _) fun ω => (hU0 L ω).2
        _ = (b + c) * μ.real univ := by rw [integral_const, smul_eq_mul, mul_comm]
    rw [le_div_iff₀ (by positivity)]
    have h3 := mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ ε * L)
    have h4 := hsum L
    nlinarith
  have h0 : μ.real (⋂ L, AboveUpTo Y' 0 T L) ≤ 0 := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨L, hL⟩ := exists_nat_gt (2 * (b + c) * μ.real univ / (ε * η))
    have hLpos : 0 < L := by
      have : 0 ≤ 2 * (b + c) * μ.real univ / (ε * η) := by
        have := measureReal_nonneg (μ := μ) (s := univ); positivity
      exact_mod_cast lt_of_le_of_lt this hL
    refine (hbound L hLpos).trans ?_
    rw [zero_add, div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hL
    nlinarith
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (le_antisymm h0 measureReal_nonneg)

end MathlibExt.Probability.LyapunovAboveLevel
