/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.CrossingTrajectories

/-!
# Tests for combining pieces of several runs

With two runs and $4$ segments, run $i$ winning the segments $j \equiv i \pmod 2$, the best
combined plan earns $4$, each stored run $2$, the spreads add up to $4$, and the backward-induction
value of the decision process is $-4$. With one run the best combined plan is the stored run, and
with no segment both values are $0$. With fair coins, two runs and two segments, the best combined
plan has mean $3/2$ and the best stored run has mean $11/8$.
-/

@[expose] public section

namespace CSLibExtTest.MachineLearning.CrossingTrajectories

open Finset Cslib.MachineLearning.CrossingTrajectories

/-- Two runs and `4` segments, run `i` winning the segments `j ≡ i mod 2`: the best combined plan
earns `4`, each stored run `2`, the spreads add up to `4`, and the gain `2` equals
`(1 - 1/2) * 4`. -/
example : stitchedValue (cyclicTable 2 2) = 4 ∧ bestRun (cyclicTable 2 2) = 2 ∧
    ∑ j, spread (cyclicTable 2 2) j = 4 := by
  obtain ⟨hB, hL, hgap⟩ := cyclicTable_gain (m := 2) 2
  norm_num at hB hL
  refine ⟨hB, hL, ?_⟩
  rw [hB, hL] at hgap
  linarith

/-- On the same table the backward-induction value of the decision process with the runs as
actions is `-4`. -/
example : (stitchProblem (cyclicTable 2 2)).backwardValue 0 () = -4 := by
  rw [backwardValue_stitchProblem, (cyclicTable_gain (m := 2) 2).1]
  norm_num

/-- With one run the best combined plan is the stored run. -/
example {K : ℕ} (r : Fin 1 → Fin K → ℝ) : stitchedValue r = bestRun r :=
  ((stitchedValue_spec r).2.2.2.1).2 ⟨0, fun j i' => by rw [Subsingleton.elim i' 0]⟩

/-- With no segment both values are `0`. -/
example {m : ℕ} [NeZero m] (r : Fin m → Fin 0 → ℝ) : stitchedValue r = 0 ∧ bestRun r = 0 := by
  have h := (stitchedValue_spec r).2.2.2.2 (Nat.zero_le 1)
  have h0 : stitchedValue r = 0 := by simp [stitchedValue]
  exact ⟨h0, h ▸ h0⟩

/-- With fair coins, two runs and two segments, the best combined plan has mean `3 / 2`. -/
example : coinMean (fun ω : Fin 2 → Fin 2 → Bool => stitchedValue (coinTable ω)) = 3 / 2 := by
  rw [(coinMean_stitchedValue_bestRun (m := 2) (K := 2)).1]
  norm_num

-- The return of a run of coins is the number of segments it wins.
theorem runReturn_coinTable {m K : ℕ} (ω : Fin m → Fin K → Bool) (i : Fin m) :
    runReturn (coinTable ω) i = ((univ.filter fun j => ω i j = true).card : ℝ) := by
  simp [runReturn, coinTable, sum_boole]

-- With two runs the best stored run is the larger of the two returns.
theorem bestRun_two {K : ℕ} (r : Fin 2 → Fin K → ℝ) :
    bestRun r = max (runReturn r 0) (runReturn r 1) := by
  apply le_antisymm
  · exact sup'_le _ _ fun i _ => by fin_cases i <;> simp
  · exact max_le (le_sup' _ (mem_univ 0)) (le_sup' _ (mem_univ 1))

/-- With fair coins, two runs and two segments, the best stored run has mean `11 / 8`. -/
example : coinMean (fun ω : Fin 2 → Fin 2 → Bool => bestRun (coinTable ω)) = 11 / 8 := by
  have hnat : ∑ ω : Fin 2 → Fin 2 → Bool, max (univ.filter fun j => ω 0 j = true).card
      (univ.filter fun j => ω 1 j = true).card = 22 := by decide
  have hpt : ∀ ω : Fin 2 → Fin 2 → Bool, bestRun (coinTable ω) =
      ((max (univ.filter fun j => ω 0 j = true).card
        (univ.filter fun j => ω 1 j = true).card : ℕ) : ℝ) := fun ω => by
    rw [bestRun_two, runReturn_coinTable, runReturn_coinTable, Nat.cast_max]
  simp only [coinMean, hpt]
  rw [← Nat.cast_sum, hnat]
  norm_num

end CSLibExtTest.MachineLearning.CrossingTrajectories
