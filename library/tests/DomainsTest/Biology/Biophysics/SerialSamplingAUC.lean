/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.SerialSamplingAUC

/-!
# Tests for the serial-sampling estimator of the area to infinity

* The sample estimate is absent exactly where the estimated terminal rate vanishes.
* Where the rate does not vanish, the sample estimate is present.
* The estimated rate is independent of the vector of early sample means.
* The population area is absent exactly when its condition fails.
-/

namespace DomainsTest.Biology.Biophysics.SerialSamplingAUC

open MeasureTheory ProbabilityTheory WantedExt.Biology.Biophysics.SerialSamplingAUC

variable {Ω : Type*} [MeasurableSpace Ω] {J : ℕ} (K : Fin J) (hK : 0 < K.val)
  (hTerminal : K.val + 2 < J) (t : Fin J → ℝ) (hZero : t ⟨0, Nat.zero_lt_of_lt K.isLt⟩ = 0)
  (hTimes : StrictMono t) (n : Fin J → ℕ) (hn : ∀ j, 0 < n j) (P : Measure Ω)
  (X : (j : Fin J) → Fin (n j) → Ω → ℝ) (c : Fin J → ℝ) (hPos : ∀ j i ω, 0 < X j i ω)
  (hVariance : ∀ j i, MemLp (X j i) 2 P)
  (hSameLaw : ∀ j i i', IdentDistrib (X j i) (X j i') P P)
  (hIndependent : iIndepFun (fun p : Sigma (fun j : Fin J => Fin (n j)) => X p.1 p.2) P)

/-- The sample estimate is absent exactly where the estimated terminal rate vanishes. -/
example (ω : Ω) :
    (serialSamplingAUC K hK hTerminal t hZero hTimes n hn P X c hPos hVariance hSameLaw
      hIndependent).1.2.1 ω = none ↔
    (serialSamplingAUC K hK hTerminal t hZero hTimes n hn P X c hPos hVariance hSameLaw
      hIndependent).1.1 ω = 0 := by
  obtain ⟨-, -, hzero, hne, -, -⟩ := (serialSamplingAUC K hK hTerminal t hZero hTimes n hn P X c
    hPos hVariance hSameLaw hIndependent).2
  refine ⟨fun h ↦ ?_, hzero ω⟩
  by_contra hr
  exact Option.some_ne_none _ ((hne ω hr).1.symm.trans h)

/-- Where the estimated rate does not vanish, the sample estimate is present. -/
example (ω : Ω)
    (hω : (serialSamplingAUC K hK hTerminal t hZero hTimes n hn P X c hPos hVariance hSameLaw
      hIndependent).1.1 ω ≠ 0) :
    ((serialSamplingAUC K hK hTerminal t hZero hTimes n hn P X c hPos hVariance hSameLaw
      hIndependent).1.2.1 ω).isSome := by
  obtain ⟨-, -, -, hne, -, -⟩ := (serialSamplingAUC K hK hTerminal t hZero hTimes n hn P X c
    hPos hVariance hSameLaw hIndependent).2
  exact Option.isSome_iff_exists.2 ⟨_, (hne ω hω).1⟩

/-- The estimated rate is independent of the vector of early sample means. -/
example : IndepFun
    (fun ω (j : {j : Fin J // j ≤ K}) ↦ (∑ i, X j.1 i ω) / (n j.1 : ℝ))
    (serialSamplingAUC K hK hTerminal t hZero hTimes n hn P X c hPos hVariance hSameLaw
      hIndependent).1.1 P :=
  (serialSamplingAUC K hK hTerminal t hZero hTimes n hn P X c hPos hVariance hSameLaw
    hIndependent).2.2.1

/-- The population area is absent exactly when its condition fails: some terminal log
measurement is not integrable, or the population terminal rate is not positive. -/
example :
    let terminal := Finset.univ.filter fun j : Fin J => K < j
    let tBar := (∑ j ∈ terminal, t j) / (terminal.card : ℝ)
    let u (j : Fin J) := (t j - tBar) / (∑ l ∈ terminal, (t l - tBar) ^ 2)
    let lambdaPop := -(∑ j ∈ terminal, u j * ∫ ω, (Real.log (X j ⟨0, hn j⟩ ω) + c j) ∂P)
    (serialSamplingAUC K hK hTerminal t hZero hTimes n hn P X c hPos hVariance hSameLaw
      hIndependent).1.2.2 = none ↔
      ¬ ((∀ j ∈ terminal, ∀ i, Integrable (fun ω ↦ Real.log (X j i ω) + c j) P) ∧
        0 < lambdaPop) := by
  intro terminal tBar u lambdaPop
  obtain ⟨-, -, -, -, hpop, hnone⟩ := (serialSamplingAUC K hK hTerminal t hZero hTimes n hn P X c
    hPos hVariance hSameLaw hIndependent).2
  exact ⟨fun h hc ↦ Option.some_ne_none _ ((hpop hc).1.symm.trans h), hnone⟩

end DomainsTest.Biology.Biophysics.SerialSamplingAUC
