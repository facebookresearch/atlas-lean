/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.FosterRecurrence
public import MathlibExt.Probability.MarkovChainPathMeasure
import MathlibExt.Probability.MarkovPropertyChain

/-!
# Repeated visits after an almost-sure return
-/

public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.MarkovChainPath MathlibExt.Probability.MarkovPropertyChain

namespace MarkovChainRecurrence

/-- A time-homogeneous discrete-time Markov chain on a countable state space with the discrete
σ-algebra starts at $i$. If it returns to $i$ at a positive time with probability one, then
with probability one the set of positive times at which it visits $i$ is infinite.

Source: [J. R. Norris, *Markov Chains* (§1.5, definition of recurrence and
Theorem 1.5.3(i))][norris1997markov]. -/
theorem prob_infinite_visits_of_returnPaths_eq_one {S : Type*} [MeasurableSpace S]
    [Countable S] [DiscreteMeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ] (i : S)
    (h : MarkovChainPathMeasure S (Measure.dirac i) κ (returnPaths i) = 1) :
    MarkovChainPathMeasure S (Measure.dirac i) κ
      {ω | Set.Infinite {n : ℕ | 0 < n ∧ ω n = i}} = 1 := by
  have : Nonempty S := ⟨i⟩
  let P := MarkovChainPathMeasure S (Measure.dirac i) κ
  have hret : ∀ᵐ ω ∂P, ω ∈ returnPaths i :=
    (mem_ae_iff_prob_eq_one (measurableSet_returnPaths i)).2 h
  let Y : (ℕ → S) → ℝ := (returnPaths i)ᶜ.indicator 1
  have hY : Measurable Y := measurable_one.indicator (measurableSet_returnPaths i).compl
  have hb : ∃ C : ℝ, ∀ ω, |Y ω| ≤ C := by
    refine ⟨1, fun ω => ?_⟩
    by_cases hω : ω ∈ (returnPaths i)ᶜ <;> simp [Y, hω]
  have hzero : markovExpectation S κ Y i = 0 := by
    unfold markovExpectation Y
    rw [integral_indicator_one (measurableSet_returnPaths i).compl, measureReal_eq_zero_iff]
    exact ae_iff.mp hret
  -- Almost surely, no visit is the last one.
  have hnext : ∀ᵐ ω ∂P, ∀ n : ℕ, ω n = i → shiftPath n ω ∈ returnPaths i := by
    rw [ae_all_iff]
    intro n
    let A := {ω : ℕ → S | ω n = i}
    have hA : MeasurableSet[pathFiltration S n] A := by
      have hm : Measurable[pathFiltration S n] (fun ω : ℕ → S => ω n) := by
        rw [measurable_iff_comap_le]
        exact le_iSup₂ (f := fun j (_ : j ≤ n) =>
          MeasurableSpace.comap (fun ω : ℕ → S => ω j) ‹MeasurableSpace S›) n le_rfl
      exact hm (measurableSet_singleton i)
    have hlast : ∫ ω in A, (Y ∘ shiftPath n) ω ∂P = 0 := by
      refine (markov_setIntegral_shift S (Measure.dirac i) κ Y hY hb n A hA).trans ?_
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro ω (hi : ω n = i)
      rw [hi, hzero]
    apply (ae_restrict_iff' (pathFiltration_le_pi S n A hA)).mp
    rw [ae_iff, ← measureReal_eq_zero_iff]
    refine (integral_indicator_one ((measurable_shiftPath n)
      (measurableSet_returnPaths i).compl)).symm.trans ?_
    simpa only [Y, Function.comp_apply, ← Set.indicator_comp_right] using! hlast
  refine (measure_congr (ae_eq_univ.mpr (ae_iff.mp ?_))).trans (measure_univ (μ := P))
  filter_upwards [hret, hnext] with ω hω hstep
  intro hfin
  obtain ⟨m, hm⟩ := mem_returnPaths.mp hω
  obtain ⟨n, ⟨hn, hi⟩, hmax⟩ := hfin.exists_maximal ⟨m + 1, Nat.succ_pos m, hm⟩
  obtain ⟨k, heq⟩ := mem_returnPaths.mp (hstep n hi)
  have hlt : n < n + (k + 1) := Nat.lt_add_of_pos_right (Nat.succ_pos k)
  exact hlt.not_ge (hmax ⟨hn.trans hlt, heq⟩ hlt.le)

end MarkovChainRecurrence
