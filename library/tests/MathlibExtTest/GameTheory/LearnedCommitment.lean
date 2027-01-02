/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.LearnedCommitment
public import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic

/-! # Tests for a commitment learned from past moves

The example builds every object of the theorems. The leader has the rows $0$ and $1$ and the
payoffs $A = ((2, 4), (1, 3))$, so that row $0$ is strictly dominant and the only Nash equilibrium
gives it $2$; the follower has the payoffs $B$ equal to the identity matrix. The leader's rows are
the coordinates of an infinite sequence of independent draws with the law $(2/5, 3/5)$, built with
the infinite product measure, and the follower plays column $0$ when the frequency of row $0$ is
at least that of row $1$ and column $1$ otherwise, a best reply to the frequencies. Column $1$ is
the unique best reply to $(2/5, 3/5)$, and the leader's average payoff tends to
$(2/5) \cdot 4 + (3/5) \cdot 3 = 17/5$ almost surely. Every hypothesis is proved. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open MathlibExt.GameTheory.LearnedCommitment

namespace MathlibExtTest.GameTheory.LearnedCommitment

-- The law (2/5, 3/5) on the leader's two rows.
private noncomputable def rowLaw : Measure (Fin 2) :=
  (2 / 5 : ENNReal) • Measure.dirac 0 + (3 / 5 : ENNReal) • Measure.dirac 1

-- The law (2/5, 3/5) is a probability measure.
private instance : IsProbabilityMeasure rowLaw := by
  constructor
  simp only [rowLaw, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [ENNReal.div_add_div_same]
  norm_num
  exact ENNReal.div_self (by norm_num) (by norm_num)

-- The follower's reply: column 0 when row 0 has been seen at least as often as row 1.
private noncomputable def reply (t : ℕ) (ω : ℕ → Fin 2) : Fin 2 :=
  if ((range t).filter fun s => ω s = 1).card ≤ ((range t).filter fun s => ω s = 0).card then 0
  else 1

/-- With the law $(2/5, 3/5)$ on the leader's rows, the payoffs $A = ((2, 4), (1, 3))$ and
$B$ the identity, and the follower replying with column $0$ when row $0$ has been at least as
frequent as row $1$, the leader's average payoff tends to $17/5$ almost surely. -/
example : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => rowLaw),
    Tendsto (fun t : ℕ => (∑ s ∈ range t, ![![(2 : ℝ), 4], ![1, 3]] (ω s) (reply s ω)) / t)
      atTop (𝓝 (17 / 5)) := by
  set μ := Measure.infinitePi fun _ : ℕ => rowLaw
  have hindep : iIndepFun (fun k (ω : ℕ → Fin 2) => ω k) μ :=
    iIndepFun_infinitePi (X := fun _ => id) fun _ => measurable_id
  have hmap : ∀ k, μ.map (fun ω : ℕ → Fin 2 => ω k) = rowLaw :=
    fun k => Measure.infinitePi_map_eval _ k
  have hlaw : ∀ i, μ.real ((fun ω : ℕ → Fin 2 => ω 0) ⁻¹' {i}) = ![2 / 5, 3 / 5] i := by
    intro i
    rw [measureReal_def, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton i),
      hmap 0]
    fin_cases i <;> simp [rowLaw, ENNReal.toReal_div]
  have h := ae_tendsto_average_payoff (μ := μ) (I := fun k ω => ω k) (x := ![2 / 5, 3 / 5])
    (fun k => measurable_pi_apply k) (fun k l hkl => hindep.indepFun hkl)
    (fun k => ⟨(measurable_pi_apply k).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      by rw [hmap k, hmap 0]⟩) hlaw ![![(2 : ℝ), 4], ![1, 3]] (fun i j => if i = j then 1 else 0)
    reply (fun t ht ω j => ?_) (jstar := 1) (fun j hj => ?_)
  · filter_upwards [h] with ω hω
    convert hω using 2
    simp [Fin.sum_univ_two]
    norm_num
  · have htpos : (0 : ℝ) < t := by exact_mod_cast ht
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
    unfold reply
    split_ifs with hle
    · fin_cases j
      · exact le_rfl
      · exact div_le_div_of_nonneg_right (by exact_mod_cast hle) htpos.le
    · fin_cases j
      · exact div_le_div_of_nonneg_right (by exact_mod_cast (not_le.1 hle).le) htpos.le
      · exact le_rfl
  · fin_cases j
    · simp; norm_num
    · exact absurd rfl hj

end MathlibExtTest.GameTheory.LearnedCommitment
