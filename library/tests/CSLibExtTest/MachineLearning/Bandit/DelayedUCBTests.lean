/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.DelayedUCB
public import CSLibExt.MachineLearning.Bandit.MeansDeviation
import Mathlib.Tactic.NormNum

/-!
# Tests for UCB with delayed rewards and for the means of the first rewards of each arm

* Without delay ($D = 0$, $S = N$), the regret bound is
  $\sum_{\Delta_i > 0} (8 \log n / \Delta_i + \Delta_i) + 2K/n^2$.
* One arm with a constant delay $D$: the counts $S(t) = N(t - D)$ of rewards seen satisfy the
  hypotheses, and the theorem applies.
* Two arms with constant rewards $1$ and $0$ on a point mass, $n = 2$, $D = 1$ and no reward seen:
  the arms played are $1$ then $0$, every hypothesis holds, and the regret is $1$.
* One arm with the constant reward $1/2$ on a point mass, and $n = 2$: the event on which the means
  of the first rewards are near the mean exists, and the bound on its complement is $1/4$.
-/

namespace CSLibExtTest.MachineLearning.Bandit.DelayedUCB

open MeasureTheory ProbabilityTheory Finset Cslib.MachineLearning.Bandit

variable {K : ℕ}

/-- Without delay (`D = 0`, every reward of a played arm seen), the regret bound is
`∑_{Δ_i > 0} (8 log n / Δ_i + Δ_i) + 2K / n²`. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [NeZero K]
    {X : Fin K → ℕ → Ω → ℝ} (hXm : ∀ i s, Measurable (X i s))
    (hX01 : ∀ i s ω, X i s ω ∈ Set.Icc (0 : ℝ) 1) (hind : ∀ i, iIndepFun (X i) P)
    {μ : Fin K → ℝ} (hμ : ∀ i s, ∫ ω, X i s ω ∂P = μ i) (n : ℕ) {A : ℕ → Ω → Fin K}
    (hA : ∀ t, Measurable (A t))
    (hplay : ∀ t < n, ∀ ω j,
      (if #{u ∈ range t | A u ω = j} = 0 then 1 else
        (∑ s ∈ range #{u ∈ range t | A u ω = j}, X j s ω) / #{u ∈ range t | A u ω = j} +
          √(2 * Real.log n / #{u ∈ range t | A u ω = j})) ≤
      (if #{u ∈ range t | A u ω = A t ω} = 0 then 1 else
        (∑ s ∈ range #{u ∈ range t | A u ω = A t ω}, X (A t ω) s ω) /
            #{u ∈ range t | A u ω = A t ω} +
          √(2 * Real.log n / #{u ∈ range t | A u ω = A t ω}))) :
    ∫ ω, ∑ t ∈ range n, (univ.sup' univ_nonempty μ - μ (A t ω)) ∂P ≤
      ∑ i with μ i < univ.sup' univ_nonempty μ,
        (8 * Real.log n / (univ.sup' univ_nonempty μ - μ i) +
          (univ.sup' univ_nonempty μ - μ i)) + 2 * K / n ^ 2 := by
  have h := (delayedUCB_regret_le hXm hX01 hind hμ n 0 hA
    (fun i t ω ↦ #{u ∈ range t | A u ω = i}) (fun i t _ ω ↦ ⟨le_rfl, by simp⟩) hplay).2.2
  simpa using h

-- A constant delay `D` leaves at most `D` plays of each arm unknown.
private theorem constDelay (a : ℕ → Fin K) (D : ℕ) (i : Fin K) (t : ℕ) :
    #{u ∈ range (t - D) | a u = i} ≤ #{u ∈ range t | a u = i} ∧
      #{u ∈ range t | a u = i} ≤ #{u ∈ range (t - D) | a u = i} + D := by
  constructor
  · exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_subset_range.2
      (Nat.sub_le t D)))
  · have hsplit : range t = range (t - D) ∪ Ico (t - D) t := by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico, Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _)
        (Nat.sub_le t D)]
    rw [hsplit, Finset.filter_union]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    exact (Finset.card_filter_le _ _).trans (by rw [Nat.card_Ico]; omega)

/-- One arm with a constant delay `D`: with the counts `S(t) = N(t - D)` of rewards seen, the
theorem applies, and its bound on the expected regret is `2 / n²`. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin 1 → ℕ → Ω → ℝ} (hXm : ∀ i s, Measurable (X i s))
    (hX01 : ∀ i s ω, X i s ω ∈ Set.Icc (0 : ℝ) 1) (hind : ∀ i, iIndepFun (X i) P)
    {μ : Fin 1 → ℝ} (hμ : ∀ i s, ∫ ω, X i s ω ∂P = μ i) (n D : ℕ) :
    ∫ ω, ∑ t ∈ range n, (univ.sup' univ_nonempty μ - μ ((fun _ _ ↦ 0 : ℕ → Ω → Fin 1) t ω)) ∂P ≤
      2 / n ^ 2 := by
  have h := (delayedUCB_regret_le hXm hX01 hind hμ n D (A := fun _ _ ↦ 0)
    (fun _ ↦ measurable_const)
    (fun i t ω ↦ #{u ∈ range (t - D) | (fun _ _ ↦ 0 : ℕ → Ω → Fin 1) u ω = i})
    (fun i t _ ω ↦ constDelay (fun _ ↦ 0) D i t)
    (fun t _ ω j ↦ by rw [Subsingleton.elim j 0])).2.2
  have hμs : univ.sup' univ_nonempty μ = μ 0 :=
    le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by rw [Subsingleton.elim i 0])
      (Finset.le_sup' μ (mem_univ 0))
  have hnone : ({i | μ i < μ 0} : Finset (Fin 1)) = ∅ := by
    ext i
    rw [Subsingleton.elim i 0]
    simp
  simpa [hμs, hnone] using h

-- On the point mass of a one-point space, every family of real functions is independent.
private theorem iIndepFun_dirac (f : ℕ → Unit → ℝ) : iIndepFun f (Measure.dirac ()) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  simp only [Measure.dirac_apply]
  by_cases h : ∀ i ∈ S, () ∈ f i ⁻¹' sets i
  · rw [Set.indicator_of_mem (Set.mem_iInter₂.2 h),
      Finset.prod_eq_one fun i hi ↦ Set.indicator_of_mem (h i hi) _]
    rfl
  · push Not at h
    obtain ⟨i, hi, hni⟩ := h
    rw [Set.indicator_of_notMem fun hm ↦ hni (Set.mem_iInter₂.1 hm i hi),
      Finset.prod_eq_zero hi (Set.indicator_of_notMem hni _)]

-- The rewards of the two-arm example: `1` for arm `0` and `0` for arm `1`.
private noncomputable def twoRewards (i : Fin 2) : ℝ := if i = 0 then 1 else 0

-- The arms played in the two-arm example: arm `1` at round `0`, then arm `0`.
private def twoArms (t : ℕ) (_ : Unit) : Fin 2 := if t = 0 then 1 else 0

-- The best mean of the two-arm example is `1`.
private theorem sup_twoRewards : univ.sup' univ_nonempty twoRewards = 1 :=
  le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by unfold twoRewards; split_ifs <;> norm_num)
    ((show (1 : ℝ) = twoRewards 0 by simp [twoRewards]) ▸ Finset.le_sup' _ (mem_univ 0))

/-- **Two arms with constant rewards $1$ and $0$ on a point mass, $n = 2$, $D = 1$ and no reward
seen ($S = 0$): the arms played are $1$ then $0$, every hypothesis of the theorem holds, the regret
is $1$, and it is at most the bound of the theorem.** -/
theorem two_arms :
    ∫ ω, ∑ t ∈ range 2, (univ.sup' univ_nonempty twoRewards - twoRewards (twoArms t ω))
        ∂(Measure.dirac ()) = 1 ∧
      1 ≤ ∑ i with twoRewards i < univ.sup' univ_nonempty twoRewards,
          (8 * Real.log (2 : ℕ) / (univ.sup' univ_nonempty twoRewards - twoRewards i) +
            (univ.sup' univ_nonempty twoRewards - twoRewards i)) +
        ((1 : ℕ) : ℝ) * ∑ i, (univ.sup' univ_nonempty twoRewards - twoRewards i) +
          2 * (2 : ℕ) / ((2 : ℕ) : ℝ) ^ 2 := by
  have hreg : ∫ ω, ∑ t ∈ range 2, (univ.sup' univ_nonempty twoRewards -
      twoRewards (twoArms t ω)) ∂(Measure.dirac ()) = 1 := by
    rw [integral_dirac, sup_twoRewards]
    norm_num [twoArms, twoRewards, sum_range_succ]
  refine ⟨hreg, ?_⟩
  have h := (delayedUCB_regret_le (P := Measure.dirac ()) (K := 2)
    (X := fun i _ _ ↦ twoRewards i) (fun _ _ ↦ measurable_const)
    (fun i _ _ ↦ by unfold twoRewards; split_ifs <;> norm_num)
    (fun i ↦ iIndepFun_dirac _)
    (μ := twoRewards) (fun i s ↦ by simp) 2 1 (A := twoArms) (fun _ ↦ measurable_const)
    (fun _ _ _ ↦ 0)
    (fun i t ht ω ↦ ⟨Nat.zero_le _, (Finset.card_filter_le _ _).trans (by simp; omega)⟩)
    (fun t _ ω j ↦ by simp)).2.2
  rw [← hreg]
  exact h

/-- **One arm with the constant reward $1/2$ on a point mass, and $n = 2$: there is a measurable
event on which the first reward is within $\sqrt{2 \log 2}$ of $1/2$, and its complement has measure
at most $1/4$.** -/
theorem one_arm_half :
    ∃ G : Set Unit, MeasurableSet G ∧
      (∀ ω ∈ G, ∀ (i : Unit) s, 1 ≤ s → s < 2 →
        |(∑ k ∈ range s, (fun (_ : Unit) (_ : ℕ) (_ : Unit) ↦ (1 / 2 : ℝ)) i k ω) / s - 1 / 2| ≤
          √(2 * Real.log (2 : ℕ) / s)) ∧
      (Measure.dirac ()).real Gᶜ ≤ 1 / 4 := by
  obtain ⟨G, hGm, hGnear, hGP⟩ := exists_event_means_near (P := Measure.dirac ())
    (X := fun (_ : Unit) (_ : ℕ) (_ : Unit) ↦ (1 / 2 : ℝ)) (fun _ _ ↦ measurable_const)
    (fun _ _ _ ↦ ⟨by norm_num, by norm_num⟩) (fun _ ↦ iIndepFun_dirac _)
    (μ := fun _ ↦ 1 / 2) (fun _ _ ↦ by simp) 2
  refine ⟨G, hGm, hGnear, hGP.trans (le_of_eq ?_)⟩
  simp only [Fintype.card_unit]
  norm_num

end CSLibExtTest.MachineLearning.Bandit.DelayedUCB
