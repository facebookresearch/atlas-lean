/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.UCB.RegretBound
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Uniform exploration with a fixed recommendation budget

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
DOI 10.1017/9781108571401,
[authors' online edition](https://tor-lattimore.com/downloads/book/book.pdf),
Theorem 33.1 (pp. 403–404), Algorithm 20 (p. 404), and §33.3 (p. 413).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Cslib.MachineLearning.Bandit

variable {k : ℕ}

/-- **Balanced exploration counts.** For a budget $n$ and an arm $i$ numbered from $0$ to $k-1$,
the assigned count is $\lfloor n/k\rfloor+\mathbf{1}\{i<n\bmod k\}$.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
DOI 10.1017/9781108571401,
[authors' online edition](https://tor-lattimore.com/downloads/book/book.pdf),
Algorithm 20 (p. 404)
(cyclic allocation up to a cyclic relabeling of the arms). -/
def uniformPulls (n : ℕ) (i : Fin k) : ℕ := n / k + if i.val < n % k then 1 else 0

private theorem uniformPulls_succ [NeZero k] (n : ℕ) (i : Fin k) :
    uniformPulls (n + 1) i = uniformPulls n i + if n % k = i.val then 1 else 0 := by
  have hk := NeZero.pos k
  have hn := Nat.mod_lt n hk
  have hi := i.isLt
  have hm : (n + 1) % k = (n % k + 1) % k := (Nat.mod_add_mod _ _ _).symm
  by_cases h : n % k + 1 = k
  · have h0 : (n + 1) % k = 0 := by rw [hm, h, Nat.mod_self]
    simp only [uniformPulls, h0, Nat.succ_div_of_mod_eq_zero h0]
    split_ifs <;> omega
  · have h1 : n % k + 1 < k := by omega
    rw [Nat.mod_eq_of_lt h1] at hm
    have hne : (n + 1) % k ≠ 0 := by omega
    simp only [uniformPulls, Nat.succ_div_of_mod_ne_zero hne, hm]
    split_ifs <;> omega

/-- **Counts on a cyclic run.** For $k\ge1$ arms and any reward stacks, consider the history of
the first $n$ rounds of the run playing arm $t\bmod k$ at each zero-based round $t$. Arm $i$ is
played $\lfloor n/k\rfloor$ times, plus once more if $i<n\bmod k$.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
DOI 10.1017/9781108571401,
[authors' online edition](https://tor-lattimore.com/downloads/book/book.pdf),
Algorithm 20 (p. 404). -/
theorem pullCount_uniformRun [NeZero k] (X : ℕ → Fin k → ℝ) (i : Fin k) (n : ℕ) :
    pullCount i (detRun (fun t _ ↦ ⟨t % k, Nat.mod_lt _ (NeZero.pos k)⟩) X n) =
      uniformPulls n i := by
  induction n with
  | zero => simp [detRun, pullCount, uniformPulls]
  | succ n ih =>
    rw [detRun_succ, pullCount_snoc, ih, uniformPulls_succ]
    simp [Fin.ext_iff]

private noncomputable abbrev stackMean (i : Fin k) (n : ℕ) (X : ℕ → Fin k → ℝ) :=
  UCB.empMean (fun m ↦ X m i) n

/-- **Fixed-budget empirical recommendation on reward stacks.** For $k\ge1$ arms and a budget
$n$, the $m$-th zero-based entry on arm $i$ is the reward of its $(m+1)$-st pull. Score each arm
by the mean of its first $\lfloor n/k\rfloor+\mathbf{1}\{i<n\bmod k\}$ entries; an empty mean is
zero. Recommend the least arm of maximum score.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
DOI 10.1017/9781108571401,
[authors' online edition](https://tor-lattimore.com/downloads/book/book.pdf),
Algorithm 20 (p. 404), up to a cyclic
relabeling that starts the allocation at arm zero. The source permits any maximizer. -/
noncomputable def uniformRecommendation [NeZero k] (n : ℕ) (X : ℕ → Fin k → ℝ) : Fin k :=
  ((List.finRange k).argmax fun i ↦ UCB.empMean (fun m ↦ X m i) (uniformPulls n i)).getD 0

private theorem argmax_some [NeZero k] (f : Fin k → ℝ) : ∃ i, (List.finRange k).argmax f = some i :=
  Option.ne_none_iff_exists'.mp fun h ↦ by
    rw [List.argmax_eq_none, List.finRange_eq_nil_iff] at h
    exact NeZero.ne k h

private theorem score_le_recommended [NeZero k] (n : ℕ) (X : ℕ → Fin k → ℝ) (a : Fin k) :
    stackMean a (uniformPulls n a) X ≤
      stackMean (uniformRecommendation n X) (uniformPulls n (uniformRecommendation n X)) X := by
  let f := fun i : Fin k ↦ stackMean i (uniformPulls n i) X
  obtain ⟨i, hi⟩ := argmax_some f
  change f a ≤ f (((List.finRange k).argmax f).getD 0)
  rw [hi, Option.getD_some]
  exact List.le_of_mem_argmax (List.mem_finRange a) hi

private theorem measurable_empirical_argmax [NeZero k] {Ω : Type*} [MeasurableSpace Ω]
    (f : Ω → Fin k → ℝ) (hf : ∀ i, Measurable fun X ↦ f X i) :
    Measurable (fun X ↦ ((List.finRange k).argmax (f X)).getD 0) := by
  refine measurable_to_countable' fun i ↦ ?_
  have eqs : (fun X ↦ ((List.finRange k).argmax (f X)).getD 0) ⁻¹' {i} =
      {X | (∀ a, f X a ≤ f X i) ∧
        ∀ a, f X i ≤ f X a → (List.finRange k).idxOf i ≤ (List.finRange k).idxOf a} := by
    ext X
    obtain ⟨j, hj⟩ := argmax_some (f X)
    change ((List.finRange k).argmax (f X)).getD 0 = i ↔ _
    rw [hj, Option.getD_some]
    constructor
    · rintro rfl
      obtain ⟨-, h, h'⟩ := List.argmax_eq_some_iff.mp hj
      exact ⟨fun a ↦ h a (List.mem_finRange a), fun a ↦ h' a (List.mem_finRange a)⟩
    · rintro ⟨h, h'⟩
      have ht := List.argmax_eq_some_iff.mpr ⟨List.mem_finRange i, fun a _ ↦ h a,
        fun a _ ↦ h' a⟩
      exact Option.some.inj (hj.symm.trans ht)
  rw [eqs]
  refine measurableSet_setOfPred.mpr <| Measurable.and (Measurable.forall fun a ↦ ?_)
    (Measurable.forall fun a ↦ Measurable.imp ?_ measurable_const)
  · exact measurableSet_setOfPred.mp (measurableSet_le (hf a) (hf i))
  · exact measurableSet_setOfPred.mp (measurableSet_le (hf i) (hf a))

private theorem measurable_recommendation [NeZero k] (n : ℕ) :
    Measurable (uniformRecommendation (k := k) n) :=
  measurable_empirical_argmax _ (fun i ↦ UCB.measurable_empMean_entry i (uniformPulls n i))

variable {ν : StochasticBandit k}

private theorem indep_stackMeans {a b : Fin k} (hab : a ≠ b) (s t : ℕ) :
    IndepFun (stackMean a s) (stackMean b t) (UCB.stackLaw ν) := by
  let B (i : Fin k) : Set (ℕ × Fin k) := {p | p.2 = i}
  have hd : Disjoint (B a) (B b) := Set.disjoint_left.mpr fun p ha hb ↦ hab (ha.symm.trans hb)
  have H := (iIndepFun_stack ν).indepFun_set (B a) (B b) hd
    (fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1))
  let readBlock (i : Fin k) (u : ℕ) (v : B i → ℝ) :=
    UCB.empMean (fun m ↦ v ⟨(m, i), rfl⟩) u
  have hm (i : Fin k) (u : ℕ) : Measurable (readBlock i u) :=
    (Finset.measurable_sum _ fun m _ ↦ measurable_pi_apply (⟨(m, i), rfl⟩ : B i)).div_const _
  exact H.comp (hm a s) (hm b t)

private theorem mean_stackMean {c : ℝ≥0}
    (hν : ∀ i, HasSubgaussianMGF (fun r ↦ r - ν.mean i) c (ν.law i))
    (i : Fin k) {s : ℕ} (hs : 0 < s) :
    ∫ X, stackMean i s X ∂UCB.stackLaw ν = ν.mean i := by
  have hi (m : ℕ) : Integrable (fun X : ℕ → Fin k → ℝ ↦ X m i) (UCB.stackLaw ν) := by
    have h := (UCB.hasSubgaussianMGF_entry_sub hν m i).integrable
    have h' : Integrable (fun X : ℕ → Fin k → ℝ ↦ (X m i - ν.mean i) + ν.mean i)
        (UCB.stackLaw ν) := h.add (integrable_const _)
    exact h'.congr (ae_of_all _ fun X ↦ sub_add_cancel _ _)
  have he (m : ℕ) : (∫ X, X m i ∂UCB.stackLaw ν) = ν.mean i := by
    have hm : Measurable fun X : ℕ → Fin k → ℝ ↦ X m i :=
      (measurable_pi_apply i).comp (measurable_pi_apply m)
    have e := integral_map (μ := UCB.stackLaw ν) hm.aemeasurable
      (f := fun r : ℝ ↦ r) measurable_id.aestronglyMeasurable
    rw [map_stack_apply] at e
    exact e.symm
  simp only [stackMean, UCB.empMean, integral_div, integral_finsetSum _ (fun m _ ↦ hi m), he,
    sum_const, card_range, nsmul_eq_mul]
  field_simp

private theorem subGaussian_stackMean {c : ℝ≥0}
    (hν : ∀ i, HasSubgaussianMGF (fun r ↦ r - ν.mean i) c (ν.law i))
    (i : Fin k) {s : ℕ} (hs : 0 < s) :
    HasSubgaussianMGF (fun X ↦ stackMean i s X - ν.mean i) (c / s) (UCB.stackLaw ν) := by
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun (UCB.iIndepFun_entry_sub ν i (ν.mean i))
    (s := range s) (fun m _ ↦ UCB.hasSubgaussianMGF_entry_sub hν m i)
  have h := hsum.const_mul (s : ℝ)⁻¹
  convert h using 1
  · funext X
    simp only [stackMean, UCB.empMean, UCB.sum_range_sub]
    field_simp [hs.ne']
  · apply NNReal.eq
    change (c : ℝ) / s = (s : ℝ)⁻¹ ^ 2 * ((∑ _m ∈ range s, c : ℝ≥0) : ℝ)
    simp only [sum_const, card_range, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]
    field_simp [hs.ne']

private theorem comparison [NeZero k]
    (hν : ∀ i, HasSubgaussianMGF (fun r ↦ r - ν.mean i) 1 (ν.law i))
    {n : ℕ} (hn : k ≤ n) {i : Fin k} (hgap : 0 < ν.maxMean - ν.mean i) :
    (UCB.stackLaw ν).real {X | uniformRecommendation n X = i} ≤
      Real.exp (-((n / k : ℕ) : ℝ) * (ν.maxMean - ν.mean i) ^ 2 / 4) := by
  obtain ⟨a, ha⟩ := ν.exists_mean_eq_maxMean
  have hai : a ≠ i := by rintro rfl; linarith
  let m := n / k
  let N := fun j : Fin k ↦ uniformPulls n j
  have hm : 0 < m := Nat.div_pos hn (NeZero.pos k)
  have hN (j : Fin k) : m ≤ N j := Nat.le_add_right _ _
  have hpos (j : Fin k) : 0 < N j := hm.trans_le (hN j)
  have hmg (j : Fin k) := subGaussian_stackMean hν j (hpos j)
  have he (j : Fin k) := mean_stackMean hν j (hpos j)
  have H := HasSubgaussianMGF.measureReal_le_le_exp (μ := UCB.stackLaw ν)
    (X := stackMean a (N a)) (Y := stackMean i (N i))
    (cX := 1 / (N a : ℝ≥0)) (cY := 1 / (N i : ℝ≥0))
    (by rw [he]; exact hmg a) (by rw [he]; exact hmg i) (indep_stackMeans hai _ _)
    (by rw [he, he, ha]; exact ν.mean_le_maxMean _)
  rw [he, he, ha] at H
  refine (measureReal_mono (s₁ := {X | uniformRecommendation n X = i})
    (s₂ := {X | stackMean a (N a) X ≤ stackMean i (N i) X}) ?_).trans (H.trans ?_)
  · intro X hX
    change uniformRecommendation n X = i at hX
    simpa [hX, N] using score_le_recommended n X a
  · apply Real.exp_le_exp.mpr
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hp (j : Fin k) : (0 : ℝ) < N j := by exact_mod_cast hpos j
    have hrec (j : Fin k) : 1 / (N j : ℝ) ≤ 1 / (m : ℝ) :=
      one_div_le_one_div_of_le hm' (by exact_mod_cast hN j)
    push_cast
    rw [show (ν.mean i - ν.maxMean) ^ 2 = (ν.maxMean - ν.mean i) ^ 2 by ring]
    change -_ / (2 * (1 / (N a : ℝ) + 1 / (N i : ℝ))) ≤ -(m : ℝ) * _ / 4
    have hden : 2 * (1 / (N a : ℝ) + 1 / (N i : ℝ)) ≤ 4 / (m : ℝ) := by
      calc
        _ ≤ 2 * (1 / (m : ℝ) + 1 / (m : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add (hrec a) (hrec i)) zero_le_two
        _ = _ := by ring
    calc
      _ ≤ -((ν.maxMean - ν.mean i) ^ 2) / (4 / (m : ℝ)) := by
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos (by norm_num)
          (add_pos (one_div_pos.mpr (hp a)) (one_div_pos.mpr (hp i)))) hden
      _ = _ := by field_simp [hm'.ne']

/-- **Probability of a suboptimal fixed-budget recommendation.** Suppose each centered arm reward
is $1$-sub-Gaussian and $n\ge k\ge1$. After $n$ cyclic pulls, let $J$ be the least empirical
maximizer, $\mu_i$ the arm means, $\mu_*=\max_i\mu_i$, and $\Delta_i=\mu_*-\mu_i$. Then
$\Pr(\Delta_J>0)\le\sum_{i:\Delta_i>0}\exp(-\lfloor n/k\rfloor\Delta_i^2/4)$.
The probability is under the joint product law of the independent arm stacks, each consisting of
i.i.d. draws from its arm law. Ties between optimal arms are allowed.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
DOI 10.1017/9781108571401,
[authors' online edition](https://tor-lattimore.com/downloads/book/book.pdf),
§33.3 (p. 413), here stated in the
reward-stack model of §4.6 (p. 65) rather than on the history of Algorithm 20 (p. 404). -/
theorem measureReal_uniformRecommendation_suboptimal [NeZero k]
    (hν : ∀ i, HasSubgaussianMGF (fun r ↦ r - ν.mean i) 1 (ν.law i))
    {n : ℕ} (hn : k ≤ n) :
    (UCB.stackLaw ν).real {X | 0 < ν.maxMean - ν.mean (uniformRecommendation n X)} ≤
      ∑ i ∈ univ.filter (fun i ↦ 0 < ν.maxMean - ν.mean i),
        Real.exp (-((n / k : ℕ) : ℝ) * (ν.maxMean - ν.mean i) ^ 2 / 4) := by
  classical
  let S := univ.filter fun i ↦ 0 < ν.maxMean - ν.mean i
  let E := fun i : Fin k ↦ {X | uniformRecommendation n X = i}
  refine (measureReal_mono (s₂ := ⋃ i ∈ S, E i) ?_ (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le S E).trans (sum_le_sum fun i hi ↦ ?_))
  · intro X hX
    exact Set.mem_iUnion₂.mpr ⟨_, mem_filter.mpr ⟨mem_univ _, hX⟩, rfl⟩
  · exact comparison hν hn (mem_filter.mp hi).2

/-- **Simple regret of a fixed-budget uniform experiment.** Suppose centered rewards are
$1$-sub-Gaussian for every arm, and $n\ge k\ge1$. After $n$ cyclic pulls let $J$ denote the least
empirical maximizer and $\Delta_i=\max_j\mu_j-\mu_i$ the gap in arm means. For every $x\ge0$,

$$\mathbb E\Delta_J\le x+\sum_{i:\Delta_i>x}\Delta_i\exp(-\lfloor n/k\rfloor\Delta_i^2/4).$$

The expectation is under the joint product law of the independent arm stacks, each consisting of
i.i.d. draws from its arm law, and includes any partially completed cycle.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
DOI 10.1017/9781108571401,
[authors' online edition](https://tor-lattimore.com/downloads/book/book.pdf),
Theorem 33.1 (pp. 403–404) before
minimization over the cutoff, here stated in the reward-stack model of §4.6 (p. 65). -/
theorem integral_gap_uniformRecommendation_le [NeZero k]
    (hν : ∀ i, HasSubgaussianMGF (fun r ↦ r - ν.mean i) 1 (ν.law i))
    {n : ℕ} (hn : k ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    ∫ X, ν.maxMean - ν.mean (uniformRecommendation n X) ∂UCB.stackLaw ν ≤
      x + ∑ i ∈ univ.filter (fun i ↦ x < ν.maxMean - ν.mean i),
        (ν.maxMean - ν.mean i) *
          Real.exp (-((n / k : ℕ) : ℝ) * (ν.maxMean - ν.mean i) ^ 2 / 4) := by
  classical
  let gap := fun i ↦ ν.maxMean - ν.mean i
  let P := (UCB.stackLaw ν).map (uniformRecommendation n)
  have hJ := measurable_recommendation (k := k) n
  have : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hJ.aemeasurable).2
    inferInstance
  have hP (i : Fin k) : P.real {i} = (UCB.stackLaw ν).real {X | uniformRecommendation n X = i} :=
    congrArg ENNReal.toReal (Measure.map_apply hJ (measurableSet_singleton i))
  have hsum : ∑ i : Fin k, P.real {i} = 1 := by simp
  change (∫ X, gap (uniformRecommendation n X) ∂UCB.stackLaw ν) ≤ _
  rw [← integral_map hJ.aemeasurable (measurable_of_finite gap).aestronglyMeasurable]
  change (∫ i, gap i ∂P) ≤ _
  rw [integral_fintype Integrable.of_finite, sum_filter]
  calc
    _ ≤ ∑ i, (P.real {i} * x + if x < gap i then gap i *
        Real.exp (-((n / k : ℕ) : ℝ) * (gap i) ^ 2 / 4) else 0) := by
      apply sum_le_sum
      intro i _
      change P.real {i} * gap i ≤ _
      by_cases hg : x < gap i
      · rw [ite_eq_left hg]
        have hp := comparison hν hn (hx.trans_lt hg)
        rw [← hP i] at hp
        nlinarith [mul_le_mul_of_nonneg_left hp (hx.trans hg.le),
          mul_nonneg (measureReal_nonneg : 0 ≤ P.real {i}) hx]
      · simp only [ite_eq_right hg, add_zero]
        exact mul_le_mul_of_nonneg_left (le_of_not_gt hg) measureReal_nonneg
    _ = _ := by rw [sum_add_distrib, ← sum_mul, hsum, one_mul]

/-- **Cyclic exploration policy.** For $k\ge1$ arms the action distribution after any history of
$t$ pulls is the point mass at arm $t\bmod k$. Stopping after $n$ pulls gives the exploration
history; the deployment decision is a separate function of that history.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
DOI 10.1017/9781108571401,
[authors' online edition](https://tor-lattimore.com/downloads/book/book.pdf),
Algorithm 20 (p. 404), lines 1–3,
up to a cyclic relabeling of the arms. -/
noncomputable def uniformPolicy [NeZero k] : Policy k where
  kernel t := Kernel.deterministic (fun _ ↦ ⟨t % k, Nat.mod_lt _ (NeZero.pos k)⟩) measurable_const
  isMarkovKernel_kernel _ := inferInstance

/-- **Empirical recommendation from an observed history.** Given a history of $n$ arm–reward
pairs for $k\ge1$ arms, score each arm by its total observed reward divided by its pull count;
an unobserved arm has score zero. Recommend the least-index arm with maximal score.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
DOI 10.1017/9781108571401,
[authors' online edition](https://tor-lattimore.com/downloads/book/book.pdf),
Algorithm 20 (p. 404), line 4.
The source does not prescribe the tie rule. -/
noncomputable def historyRecommendation [NeZero k] (n : ℕ) (h : History k n) : Fin k :=
  ((List.finRange k).argmax fun i ↦ UCB.rewardSum i h / pullCount i h).getD 0

/-- **Measurability of empirical deployment.** With $k\ge1$ arms and a fixed number $n$ of
arm–reward observations, the map choosing the smallest index attaining the largest empirical
mean is measurable for the history's product sigma-algebra and the discrete arm space.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
DOI 10.1017/9781108571401,
[authors' online edition](https://tor-lattimore.com/downloads/book/book.pdf),
Algorithm 20 (p. 404), line 4. The measurable least-index tie rule is a convention here. -/
theorem measurable_historyRecommendation [NeZero k] (n : ℕ) :
    Measurable (historyRecommendation (k := k) n) :=
  measurable_empirical_argmax _ fun i ↦ (UCB.measurable_rewardSum i).div
    ((measurable_of_countable (fun s : ℕ ↦ (s : ℝ))).comp (measurable_pullCount i))

/-- **Agreement of observed and stack recommendations.** For every stack of rewards and any
number $n$ of cyclic pulls on $k\ge1$ arms, the least empirical maximizer read from the actual
arm–reward history equals the recommendation computed from each arm's consumed stack prefix.
This equality is pointwise and does not require a probabilistic assumption on the rewards.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
DOI 10.1017/9781108571401,
[authors' online edition](https://tor-lattimore.com/downloads/book/book.pdf),
Algorithm 20 (p. 404), line 4, and the reward-stack construction in §4.6 (p. 65).
The source does not state this pointwise identity for the chosen tie rule. -/
theorem historyRecommendation_detRun [NeZero k] (n : ℕ) (X : ℕ → Fin k → ℝ) :
    historyRecommendation n (detRun (fun t _ ↦ ⟨t % k, Nat.mod_lt _ (NeZero.pos k)⟩) X n) =
      uniformRecommendation n X := by
  unfold historyRecommendation uniformRecommendation
  simp_rw [UCB.rewardSum_detRun, pullCount_uniformRun, UCB.empMean]

/-- **The cyclic rule for $k \ge 1$ arms.** For $k \ge 1$ arms, the arm chosen after any history
of $t$ rounds is $t \bmod k$; the cyclic exploration policy is the point mass at this arm.

Source: derived here. -/
abbrev cycleAction [NeZero k] (t : ℕ) (_ : History k t) : Fin k :=
  ⟨t % k, Nat.mod_lt _ (NeZero.pos k)⟩

/-- **For a stochastic bandit with $k \ge 1$ arms and every $n$, the law of the first $n$ rounds of
cyclic exploration is the image of the law of the reward stacks under the cyclic run.** For a
stochastic bandit $\nu$ with $k \ge 1$ arms and every $n$, the law of the history of the first $n$
rounds of the cyclic exploration policy is the image of the law of the reward stacks under the run
of the cyclic rule, which plays arm $t \bmod k$ in round $t + 1$ and reads its reward off the next
unused entry of the stack of that arm.

Source: derived here. -/
theorem canonical_uniform_eq_map [NeZero k] (ν : StochasticBandit k) (n : ℕ) :
    canonicalLaw ν uniformPolicy n = (UCB.stackLaw ν).map (fun X ↦ detRun cycleAction X n) := by
  have hm : Measurable (fun X : ℕ → Fin k → ℝ ↦ (X, detRun cycleAction X n)) :=
    measurable_id.prodMk (measurable_detRun (fun _ ↦ measurable_const) _)
  rw [← map_snd_rewardStackLaw, rewardStackLaw_eq_map_detRun ν uniformPolicy (f := cycleAction)
    (fun _ ↦ measurable_const) (fun _ ↦ rfl), Measure.map_map measurable_snd hm]
  rfl

/-- **Wrong deployment after cyclic exploration.** Take a stochastic bandit with $k\ge1$ arms,
whose centered rewards are $1$-sub-Gaussian. For a budget $n\ge k$, pull the arms in cyclic order
for $n$ rounds and use the empirical means in the observed history to recommend the least
empirical maximizer $J$. With $\mu_i$ the arm means and $\Delta_i=\max_j\mu_j-\mu_i$, under the
canonical law of this policy the probability of deploying a strictly suboptimal arm satisfies

$$\Pr(\Delta_J>0)\le\sum_{i:\Delta_i>0}\exp(-\lfloor n/k\rfloor\Delta_i^2/4).$$

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
DOI 10.1017/9781108571401,
[authors' online edition](https://tor-lattimore.com/downloads/book/book.pdf),
§33.3 (p. 413), for the policy of Algorithm 20 (p. 404). -/
theorem measureReal_historyRecommendation_suboptimal_le [NeZero k]
    (hν : ∀ i, HasSubgaussianMGF (fun r ↦ r - ν.mean i) 1 (ν.law i))
    {n : ℕ} (hn : k ≤ n) :
    (canonicalLaw ν uniformPolicy n).real {h | 0 < ν.maxMean - ν.mean (historyRecommendation n h)} ≤
      ∑ i ∈ univ.filter (fun i ↦ 0 < ν.maxMean - ν.mean i),
        Real.exp (-((n / k : ℕ) : ℝ) * (ν.maxMean - ν.mean i) ^ 2 / 4) := by
  have hm := (measurable_of_finite ν.mean).comp (measurable_historyRecommendation (k := k) n)
  have he : MeasurableSet {h : History k n | 0 < ν.maxMean - ν.mean (historyRecommendation n h)} :=
    measurableSet_lt measurable_const (measurable_const.sub hm)
  rw [canonical_uniform_eq_map, map_measureReal_apply
    (measurable_detRun (f := cycleAction) (fun _ ↦ measurable_const) n) he]
  simpa only [Set.preimage_ofPred_eq, cycleAction, historyRecommendation_detRun] using
    measureReal_uniformRecommendation_suboptimal hν hn

/-- **Expected deployment loss after cyclic exploration.** Let the $k\ge1$ arms have means
$\mu_i$ and $1$-sub-Gaussian centered rewards. For $n\ge k$, pull the arms cyclically and let
$J$ be the least maximizer of their empirical means in the resulting history of $n$ observations.
Write $\Delta_i=\max_j\mu_j-\mu_i$. For every cutoff $x\ge0$, expectation under the canonical
history law of the cyclic policy satisfies

$$\mathbb E\Delta_J\le x+\sum_{i:\Delta_i>x}\Delta_i\exp(-\lfloor n/k\rfloor\Delta_i^2/4).$$

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
DOI 10.1017/9781108571401,
[authors' online edition](https://tor-lattimore.com/downloads/book/book.pdf),
Theorem 33.1 (pp. 403–404) for
Algorithm 20 (p. 404), before minimization over the cutoff. -/
theorem integral_gap_historyRecommendation_le [NeZero k]
    (hν : ∀ i, HasSubgaussianMGF (fun r ↦ r - ν.mean i) 1 (ν.law i))
    {n : ℕ} (hn : k ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    ∫ h, ν.maxMean - ν.mean (historyRecommendation n h) ∂canonicalLaw ν uniformPolicy n ≤
      x + ∑ i ∈ univ.filter (fun i ↦ x < ν.maxMean - ν.mean i),
        (ν.maxMean - ν.mean i) *
          Real.exp (-((n / k : ℕ) : ℝ) * (ν.maxMean - ν.mean i) ^ 2 / 4) := by
  have hm := (measurable_of_finite ν.mean).comp (measurable_historyRecommendation (k := k) n)
  rw [integral_canonicalLaw_eq_integral_detRun ν uniformPolicy (f := cycleAction)
    (fun _ ↦ measurable_const) (fun _ ↦ rfl) n (g := fun h ↦ ν.maxMean -
      ν.mean (historyRecommendation n h)) (measurable_const.sub hm)]
  simpa only [cycleAction, historyRecommendation_detRun] using
    integral_gap_uniformRecommendation_le hν hn hx

end Cslib.MachineLearning.Bandit
