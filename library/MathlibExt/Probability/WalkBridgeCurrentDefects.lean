/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Stationarity defects and bridge currents

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–36; §4.1.3, edge expansion, pp. 88–89. Vadhan describes
finite walk evolution and edge cuts. The residual certificate here is for a supplied candidate
law, and a stationary law need not balance each edge away from bridges.
-/

@[expose] public section
namespace MathlibExt.Probability.WalkBridgeCurrentDefects
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Net current between two states.** Under a proposed law $m$, subtract the traffic
in the reverse direction from the forward traffic. A row-stochastic table and a probability
law give one-step directed probabilities. Reversibility would set every such current to zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–36; §4.1.3, edge expansion, pp. 88–89. Vadhan describes
probability transport by a walk matrix. Here the two directions are compared under an arbitrary
candidate law. -/
noncomputable def current (P : I → I → ℝ) (m : I → ℝ) (i j : I) := m i*P i j-m j*P j i

/-- **Cut residual controls a distinguished edge current.** For a finite real table
with row sums one, the loss of candidate mass on a cut equals the sum of its outward net
currents. Isolate a specified crossing pair. Its absolute current is bounded by the smaller
of the absolute-residual sums on the two sides, plus the absolute currents on all other
crossing pairs. If the pair is the only possible traffic across that cut, stationarity
forces it to balance exactly, even if edges elsewhere carry a circulation. Nonnegativity
and normalization of the candidate law are needed only for the probability interpretation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–36; §4.1.3, edge expansion, pp. 88–89, for the
random-walk matrix, the one-step update of a distribution and edge cuts. These pages do not state
the cut identity, the residual bound or the bridge consequence, which are derived here. -/
theorem bridge (P : I → I → ℝ) (rows : ∀ i, (∑ j, P i j) = 1) (m : I → ℝ)
    (S : Finset I) (a b : I) (ha : a ∈ S) (hb : b ∉ S) :
    let r := fun j ↦ m j-∑ i,m i*P i j
    let C := S ×ˢ (univ \ S); let J := fun e : I × I ↦ current P m e.1 e.2
    (∑ j ∈ S,r j)=(∑ e ∈ C,J e) ∧
      |J (a,b)| ≤ min (∑ j ∈ S,|r j|) (∑ j ∈ univ \ S,|r j|)+∑ e ∈ C.erase (a,b),|J e| ∧
      ((∀ j,r j=0) → (∀ e ∈ C.erase (a,b),J e=0) → J (a,b)=0) := by
  classical
  intro r C J
  have localR i : r i=∑ j,current P m i j := by
    dsimp [r,current]; rw [sum_sub_distrib,← mul_sum,rows,mul_one]
  have internal (T : Finset I) : (∑ i ∈ T,∑ j ∈ T,current P m i j)=0 := by
    simp only [current,sum_sub_distrib]; rw [sum_comm (f := fun i j ↦ m j*P j i),sub_self]
  have split i : (∑ j,current P m i j)=(∑ j ∈ univ \ S,current P m i j)+∑ j ∈ S,current P m i j :=
    (sum_sdiff (subset_univ S)).symm
  have cut : (∑ i ∈ S,r i)=∑ e ∈ C,J e := by
    simp_rw [localR,split,sum_add_distrib,internal,add_zero]
    exact (sum_product S (univ \ S) J).symm
  have all : (∑ i,r i)=0 := by simp_rw [localR]; exact internal univ
  have sum0 := sum_sdiff (f := r) (subset_univ S); rw [all] at sum0
  have bound : |∑ j ∈ S,r j| ≤ min (∑ j ∈ S,|r j|) (∑ j ∈ univ \ S,|r j|) := by
    refine le_min (abs_sum_le_sum_abs ..) ?_
    have neg : (∑ i ∈ S,r i)= -(∑ i ∈ univ \ S,r i) := by linarith
    rw [neg,abs_neg]; exact abs_sum_le_sum_abs ..
  have e : (a,b) ∈ C := mem_product.mpr ⟨ha,mem_sdiff.mpr ⟨mem_univ _,hb⟩⟩
  have eq := sum_erase_add C J e; rw [← cut] at eq
  have iso : J (a,b)=(∑ i ∈ S,r i)-(∑ t ∈ C.erase (a,b),J t) := by linarith
  refine ⟨cut,?_,?_⟩
  · rw [iso]; exact (abs_sub ..).trans (add_le_add bound (abs_sum_le_sum_abs ..))
  · intro stationary rest; rw [iso,sum_eq_zero rest]; simp [stationary]

end MathlibExt.Probability.WalkBridgeCurrentDefects
