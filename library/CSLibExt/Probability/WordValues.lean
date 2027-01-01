/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.WeightedRuns
public import CSLibExt.Probability.WordCylinders
public import Cslib.Probability.PMF
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.Data.EReal.Operations
public import Mathlib.Probability.ProductMeasure

/-!
# Distribution and expectation of a word value

The value function minimizes over runs for each word separately. A distribution is the
measure of a sublevel event of that function. Expected values retain positive infinity:
the positive and negative parts are integrated separately. For infinite words the integrals
use the completion of the word law, not a claim that projections of Borel sets are Borel.

Source: Michaliszyn and Otop, arXiv:1908.04625v2, §2.1, Remarks 1–2 and Theorem 6.
-/

@[expose] public section

namespace Cslib.Automata.WordProbability

open MeasureTheory
open scoped ENNReal

/-- Extended signed expectation by positive and negative parts: the difference
$\int v^+\,d\mu - \int v^-\,d\mu$ of lower Lebesgue integrals, taken in `EReal`, where
$v^+ = \max(v, 0)$ and $v^- = \max(-v, 0)$ take values in $[0, \infty]$. When both integrals are
infinite this is the junk value $\top - \top = \bot$; as a Lebesgue expectation the difference is
used only when they are not both infinite. -/
noncomputable def signedMean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (v : Ω → EReal) :
    EReal := (∫⁻ w, (v w).toENNReal ∂μ : ℝ≥0∞) -
    ((∫⁻ w, (-(v w)).toENNReal ∂μ : ℝ≥0∞) : EReal)

/-- The extended expectation respects almost-everywhere equality, including at infinite values. -/
theorem signedMean_congr {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {v u : Ω → EReal}
    (h : v =ᵐ[μ] u) : signedMean μ v = signedMean μ u := by
  unfold signedMean
  rw [lintegral_congr_ae (h.mono fun _ e => congrArg EReal.toENNReal e),
    lintegral_congr_ae (h.mono fun _ e => congrArg (fun z : EReal => (-z).toENNReal) e)]

/-- In particular, an almost surely constant finite word value has that same expectation. -/
theorem signedMean_eq_of_ae_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {v : Ω → EReal} {c : ℝ} (h : ∀ᵐ w ∂μ, v w = c) :
    signedMean μ v = c := by
  rw [signedMean_congr (u := fun _ => (c : EReal)) h]
  simp only [signedMean, lintegral_const, measure_univ, mul_one, ← EReal.coe_neg,
    EReal.real_coe_toENNReal, EReal.coe_ennreal_ofReal]
  rcases le_total 0 c with hc | hc
  · simp [max_eq_left hc, max_eq_right (neg_nonpos.mpr hc)]
  · simp [max_eq_right hc, max_eq_left (neg_nonneg.mpr hc)]

theorem signedMean_mono_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {v u : Ω → EReal}
    (h : v ≤ᵐ[μ] u) : signedMean μ v ≤ signedMean μ u := by
  apply EReal.sub_le_sub
  · exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr <|
      lintegral_mono_ae (h.mono fun _ e => EReal.toENNReal_le_toENNReal e)
  · exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr <|
      lintegral_mono_ae (h.mono fun _ e =>
        EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr e))

/-- Cumulative distribution at a finite real threshold, including equality. -/
noncomputable def wordCDF {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (v : Ω → EReal)
    (x : ℝ) : ℝ≥0∞ := μ {w | v w ≤ (x : EReal)}

theorem wordCDF_le_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (v : Ω → EReal) (x : ℝ) : wordCDF μ v x ≤ 1 := prob_le_one

theorem monotone_wordCDF {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (v : Ω → EReal) :
    Monotone (wordCDF μ v) :=
  fun _ _ h => measure_mono fun _ hw => hw.trans (EReal.coe_le_coe_iff.mpr h)

variable {α Q S : Type*} [Fintype α] [Fintype Q] [Fintype S]

/-- Evaluate a nondeterministic finite automaton with rational transition weights under a
finite-state word source. Return the extended expectation and the function taking each real
$x$ to the mass of words of value at most $x$. A stopping source uses sums of accepting paths
(including the empty path of sum zero when accepting); an infinite source uses the limsup of
nonempty prefix averages on all runs. Minimize by infimum on each word first, with value
$+\infty$ for no run of the required kind. Use the discrete law on finite words and the
completed stream law on infinite words, with discrete alphabet and source state spaces.
The discrete finite-word σ-algebra ensures that every sublevel set is measurable, even
though the formula for its mass makes sense without this assumption. Expectation
subtracts the negative-part integral from the positive one, with $+\infty - (+\infty)$ assigned
$-\infty$ by convention. For the computational questions restrict the source to rational rows
and the distribution query to a rational threshold.

Source: The ATLAS roadmap page *Weighted automata evaluated over Markov chains* attributes
these evaluation questions to [J. Michaliszyn and J. Otop, *Non-deterministic weighted
automata evaluated over Markov chains* (JCSS 108, 2020, pp. 118–136)
(not read; unverified)][michaliszynOtop2020markov], with definitions in [the arXiv version
(§2) (not read; unverified)][michaliszynOtop1908v2]. -/
noncomputable def WeightedNFA.markovEvaluation [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace (List α)] [_discrete : MeasurableSingletonClass (List α)]
    (A : WeightedNFA α Q) :
    StoppingSource α S ⊕ MarkovSource α S → EReal × (ℝ → ℝ≥0∞)
  | .inl M => (signedMean M.wordLaw A.sumValue, wordCDF M.wordLaw A.sumValue)
  | .inr M => (signedMean M.wordLaw.completion A.limAvgValue,
      wordCDF M.wordLaw.completion A.limAvgValue)

/-- If almost every word admits a run, the expectation lies between common lower and
upper bounds on enabled weights. Taking their extrema gives the finite case of Remark 1. -/
theorem limAvg_expectation_mem_Icc [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace S] [MeasurableSingletonClass S] (A : WeightedNFA α Q) (M : MarkovSource α S)
    (lo hi : ℚ) (bounds : ∀ s a t (h : t ∈ A.step s a), A.weight s a t h ∈ Set.Icc lo hi)
    (runs : ∀ᵐ w ∂M.wordLaw, Nonempty (A.InfiniteRun w)) :
    signedMean M.wordLaw.completion A.limAvgValue ∈
      Set.Icc ((lo : ℝ) : EReal) ((hi : ℝ) : EReal) := by
  let μ := M.wordLaw.completion
  have : IsProbabilityMeasure μ := ⟨by change M.wordLaw Set.univ = 1; simp⟩
  have hconst (c : ℝ) : signedMean μ (fun _ => (c : EReal)) = c :=
    signedMean_eq_of_ae_const (Filter.Eventually.of_forall fun _ => rfl)
  constructor
  · rw [← hconst lo]
    exact signedMean_mono_ae (Filter.Eventually.of_forall fun w => A.le_limAvgValue lo hi bounds w)
  · rw [← hconst hi]
    exact signedMean_mono_ae (runs.mono fun w ⟨r⟩ => A.limAvgValue_le lo hi bounds w r)

/-- Every finite-word value is measurable for the discrete word σ-algebra. -/
theorem measurable_sumValue [MeasurableSpace (List α)] [MeasurableSingletonClass (List α)]
    (A : WeightedNFA α Q) : Measurable A.sumValue := measurable_of_countable _

/-- Expected length under a terminating source. -/
noncomputable def StoppingSource.expectedLength [MeasurableSpace (List α)]
    (M : StoppingSource α S) : ℝ≥0∞ := ∫⁻ w, (w.length : ℝ≥0∞) ∂M.wordLaw

/-- The uniform one-state source on a nonempty finite alphabet. -/
noncomputable def MarkovSource.uniform (α : Type*) [Fintype α] [Nonempty α] :
    MarkovSource α Unit where
  initial := ()
  row _ := Cslib.Probability.PMF.uniformOfFintype (α × Unit)

/-- Independent uniform letters: a countable product of the same normalized counting law. -/
noncomputable def uniformLetters (α : Type*) [Fintype α] [Nonempty α] [MeasurableSpace α] :
    Measure (ℕ → α) :=
  Measure.infinitePi fun _ => (Cslib.Probability.PMF.uniformOfFintype α).toMeasure

instance (α : Type*) [Fintype α] [Nonempty α] [MeasurableSpace α] :
    IsProbabilityMeasure (uniformLetters α) := by unfold uniformLetters; infer_instance

/-- The one-state uniform Markov source realizes the independent uniform product law. -/
theorem uniform_wordLaw (α : Type*) [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] : (MarkovSource.uniform α).wordLaw = uniformLetters α := by
  classical
  let m := (Cslib.Probability.PMF.uniformOfFintype α).toMeasure
  change _ = Measure.infinitePi (fun _ : ℕ => m)
  apply IsProjectiveLimit.unique _ (Measure.isProjectiveLimit_infinitePi _)
  rw [isProjectiveLimit_nat_iff (isProjectiveMeasureFamily_pi (fun _ : ℕ => m))]
  intro n
  apply Measure.ext_of_singleton
  intro x
  let f (i : Fin (n + 1)) := x ⟨i, Finset.mem_Iic.mpr (Nat.le_of_lt_succ i.isLt)⟩
  have he : (Preorder.frestrictLe (π := fun _ : ℕ => α) n) ⁻¹' {x} =
      wordCylinder (List.ofFn f) := by
    ext w
    simp only [Set.mem_preimage, Set.mem_singleton_iff, wordCylinder, Set.mem_iInter,
      Set.mem_ofPred_eq]
    constructor
    · intro h i
      have hj : i.val ≤ n := by have := i.isLt; simp at this; omega
      simpa only [Preorder.frestrictLe_apply, List.get_ofFn, f, Fin.val_cast] using
        congrFun h ⟨i, Finset.mem_Iic.mpr hj⟩
    · intro h
      funext i
      have hi : i.val < (List.ofFn f).length := by
        simpa only [List.length_ofFn] using Nat.lt_succ_of_le (Finset.mem_Iic.mp i.2)
      simpa only [Preorder.frestrictLe_apply, List.get_ofFn, f, Fin.val_cast] using h ⟨i, hi⟩
  rw [Measure.map_apply (Preorder.measurable_frestrictLe n) (measurableSet_singleton _), he,
    MarkovSource.wordLaw_cylinder, Measure.pi_singleton]
  have mass (w : List α) : (MarkovSource.uniform α).prefixMass w =
      (Fintype.card α : ℝ≥0∞)⁻¹ ^ w.length := by
    change pathMass _ _ w () = _
    induction w with
    | nil => simp [pathMass]
    | cons a w ih =>
      simpa [pathMass, MarkovSource.uniform, pow_succ, mul_comm] using
        congrArg (fun z : ℝ≥0∞ => (Fintype.card α : ℝ≥0∞)⁻¹ * z) ih
  simp [mass, m]

end Cslib.Automata.WordProbability
