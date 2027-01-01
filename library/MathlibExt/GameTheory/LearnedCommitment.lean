/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.StrongLaw
import Mathlib.Tactic

/-!
# A commitment that the follower only learns from past moves

A leader commits to a mixed strategy $x$, but the follower never observes $x$: it sees only the
leader's past moves and best-replies to their frequencies, as in fictitious play. Does the
commitment still pay?

* `ae_eventually_eq_of_unique`: when the moves are independent with law $x$ and $x$ has a unique
  best reply $j^*$, the follower almost surely plays $j^*$ from some round on.
* `ae_tendsto_average_payoff`: under the same hypotheses, the leader's average payoff tends almost
  surely to $\sum_i x_i A(i, j^*)$, the payoff of the commitment against a follower who sees it.

**Reading.** When the moves are pairwise independent and identically distributed with law $x$ and
the follower's best reply to $x$ is unique, a commitment that the follower only learns from past
moves pays the same in the long run as one it observes: by the strong law of large numbers the
frequencies of the moves tend to $x$, and the strict gap of the unique best reply makes every best
reply to the frequencies equal to it from some round on. In the test game, whose only Nash
equilibrium gives the leader $2$, the commitment $(2/5, 3/5)$ gives it $17/5$ in the long run.

Nothing is claimed for commitments with several best replies, among them the tie at which the
optimistic commitment value is attained, for the speed of learning, or for followers who reply to
other statistics of the past.

## References

* D. Fudenberg and D. K. Levine, *Reputation and equilibrium selection in games with a patient
  player*, Econometrica 57 (1989).
* D. Fudenberg and D. K. Levine, *Maintaining a reputation when strategies are imperfectly
  observed*, Review of Economic Studies 59 (1992).
* K. Bagwell, *Commitment and observability in games*, Games and Economic Behavior 8 (1995).
* G. W. Brown, *Iterative solution of games by fictitious play*, in *Activity Analysis of Production
  and Allocation*, Wiley (1951).
-/

@[expose] public section

namespace MathlibExt.GameTheory.LearnedCommitment

open MeasureTheory ProbabilityTheory Filter Topology Finset

variable {Ω M N : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [DecidableEq M] [MeasurableSpace M] [DiscreteMeasurableSpace M]

/-! ### Frequencies -/

-- By the strong law of large numbers, the frequencies of the leader's moves tend to their law;
-- `ae_tendsto_empiricalFreq` of `Domains.Biology.Phylogenetics.GTRInference` is the same statement
-- for patterns of a sequence alignment.
private lemma ae_tendsto_frequency [Countable M] {I : ℕ → Ω → M} {x : M → ℝ}
    (hmeas : ∀ k, Measurable (I k))
    (hindep : Pairwise fun k l => IndepFun (I k) (I l) μ)
    (hident : ∀ k, IdentDistrib (I k) (I 0) μ μ) (hlaw : ∀ i, μ.real (I 0 ⁻¹' {i}) = x i)
    [IsProbabilityMeasure μ] :
    ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun t : ℕ => (((range t).filter fun s => I s ω = i).card : ℝ) / t)
      atTop (𝓝 (x i)) := by
  rw [ae_all_iff]
  intro i
  set φ : M → ℝ := fun m => if m = i then 1 else 0 with hφdef
  have hφ : Measurable φ := Measurable.of_discrete
  set X : ℕ → Ω → ℝ := fun s => φ ∘ I s with hX
  have hX0 : X 0 = (I 0 ⁻¹' {i}).indicator 1 := by
    ext ω
    by_cases h : I 0 ω = i <;> simp [hX, hφdef, h]
  have hset : MeasurableSet (I 0 ⁻¹' {i}) := hmeas 0 (measurableSet_singleton i)
  have hint : Integrable (X 0) μ := by
    rw [hX0]
    exact (integrable_const (1 : ℝ)).indicator hset
  have hlln := strong_law_ae X hint (fun k l hkl => (hindep hkl).comp hφ hφ)
    (fun k => (hident k).comp hφ)
  have hE : μ[X 0] = x i := by
    rw [hX0, integral_indicator_one hset, hlaw]
  rw [hE] at hlln
  filter_upwards [hlln] with ω hω
  refine hω.congr fun t => ?_
  simp only [hX, hφdef, Function.comp_apply, sum_boole, smul_eq_mul]
  rw [div_eq_inv_mul]

/-! ### Documented results -/

/-- **A follower who best-replies to the frequencies of a leader's past moves, drawn independently
from a mixed strategy $x$ that it never sees, almost surely plays the unique best reply to $x$ from
some round on.** A leader with finitely many moves $i$ and a follower with finitely many moves $j$
play repeatedly, with payoffs $A(i, j)$ for the leader and $B(i, j)$ for the follower. The leader
commits to a mixed strategy $x$ that the follower never sees: its moves $I_0, I_1, \dots$ are
measurable, pairwise independent and identically distributed, on a probability space, with
$\mu(I_0 = i) = x_i$ for every $i$. In each round $t \ge 1$ the follower plays a best reply $J_t$ to
the frequencies $f_t(i) = \#\{s < t : I_s = i\} / t$ of the leader's past moves:
$\sum_i f_t(i) B(i, j) \le \sum_i f_t(i) B(i, J_t)$ for every $j$; $J_0$ is arbitrary. Let $j^*$ be
the unique best reply to $x$: $\sum_i x_i B(i, j) < \sum_i x_i B(i, j^*)$ for every $j \ne j^*$.
Then almost surely there is $T$ with $J_t = j^*$ for every $t \ge T$.

Source: derived here, from the strong law of large numbers, for a follower who best-replies to the
frequencies, the learning rule of the fictitious play of G. W. Brown, *Iterative solution of games
by fictitious play*, in *Activity Analysis of Production and Allocation*, Wiley (1951). Related:
short-run players who learn by Bayes' rule from a long-run player's observed play end up
best-replying to its commitment in D. Fudenberg and D. K. Levine, *Reputation and equilibrium
selection in games with a patient player*, Econometrica 57 (1989), and, for a mixed commitment, in
D. Fudenberg and D. K. Levine, *Maintaining a reputation when strategies are imperfectly observed*,
Review of Economic Studies 59 (1992). -/
theorem ae_eventually_eq_of_unique [Fintype M] [Finite N] {I : ℕ → Ω → M} {x : M → ℝ}
    (hmeas : ∀ k, Measurable (I k))
    (hindep : Pairwise fun k l => IndepFun (I k) (I l) μ)
    (hident : ∀ k, IdentDistrib (I k) (I 0) μ μ) (hlaw : ∀ i, μ.real (I 0 ⁻¹' {i}) = x i)
    [IsProbabilityMeasure μ] (B : M → N → ℝ) (J : ℕ → Ω → N)
    (hJ : ∀ t, 1 ≤ t → ∀ ω j,
      ∑ i, (((range t).filter fun s => I s ω = i).card : ℝ) / t * B i j ≤
        ∑ i, (((range t).filter fun s => I s ω = i).card : ℝ) / t * B i (J t ω))
    {jstar : N} (hstar : ∀ j, j ≠ jstar → ∑ i, x i * B i j < ∑ i, x i * B i jstar) :
    ∀ᵐ ω ∂μ, ∃ T, ∀ t, T ≤ t → J t ω = jstar := by
  filter_upwards [ae_tendsto_frequency hmeas hindep hident hlaw] with ω hω
  -- the advantage of `jstar` over every other reply tends to a positive limit
  have hgap : ∀ j, j ≠ jstar → ∀ᶠ t in atTop,
      0 < ∑ i, (((range t).filter fun s => I s ω = i).card : ℝ) / t * (B i jstar - B i j) := by
    intro j hj
    have hlim : Tendsto (fun t : ℕ =>
        ∑ i, (((range t).filter fun s => I s ω = i).card : ℝ) / t * (B i jstar - B i j)) atTop
        (𝓝 (∑ i, x i * (B i jstar - B i j))) :=
      tendsto_finsetSum _ fun i _ => (hω i).mul_const _
    have hpos : 0 < ∑ i, x i * (B i jstar - B i j) := by
      simp only [mul_sub, sum_sub_distrib]
      linarith [hstar j hj]
    exact hlim.eventually (lt_mem_nhds hpos)
  have hall : ∀ᶠ t in atTop, ∀ j, j ≠ jstar →
      0 < ∑ i, (((range t).filter fun s => I s ω = i).card : ℝ) / t * (B i jstar - B i j) := by
    rw [eventually_all]
    intro j
    by_cases hj : j = jstar
    · exact Eventually.of_forall fun _ h => absurd hj h
    · exact (hgap j hj).mono fun _ h _ => h
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hall.and (eventually_ge_atTop 1))
  refine ⟨T, fun t ht => ?_⟩
  by_contra hne
  have h1 := (hT t ht).1 (J t ω) hne
  have h2 := hJ t (hT t ht).2 ω jstar
  simp only [mul_sub, sum_sub_distrib] at h1
  linarith

/-- **A commitment to a mixed strategy $x$ that the follower only learns from the leader's past
moves gives the leader, almost surely, the average payoff $\sum_i x_i A(i, j^*)$ in the long run,
when the follower's best reply $j^*$ to $x$ is unique.** A leader with finitely many moves $i$ and a
follower with finitely many moves $j$ play repeatedly, with payoffs $A(i, j)$ for the leader and
$B(i, j)$ for the follower. The leader commits to a mixed strategy $x$ that the follower never sees:
its moves $I_0, I_1, \dots$ are measurable, pairwise independent and identically distributed, on a
probability space, with $\mu(I_0 = i) = x_i$ for every $i$. In each round $t \ge 1$ the follower
plays a best reply $J_t$ to the frequencies $f_t(i) = \#\{s < t : I_s = i\} / t$ of the leader's
past moves: $\sum_i f_t(i) B(i, j) \le \sum_i f_t(i) B(i, J_t)$ for every $j$; $J_0$ is arbitrary.
Let $j^*$ be the unique best reply to $x$: $\sum_i x_i B(i, j) < \sum_i x_i B(i, j^*)$ for every
$j \ne j^*$. Then almost surely the leader's average payoff $\frac{1}{t} \sum_{s < t} A(I_s, J_s)$
tends to $\sum_i x_i A(i, j^*)$ as $t \to \infty$, the payoff of the commitment to $x$ against a
follower who sees it.

Source: derived here, for a follower who best-replies to the frequencies. Related: a long-run player
gets its commitment payoff when short-run players learn by Bayes' rule from its observed play in D.
Fudenberg and D. K. Levine, *Reputation and equilibrium selection in games with a patient player*,
Econometrica 57 (1989), and, for a mixed commitment, in D. Fudenberg and D. K. Levine, *Maintaining
a reputation when strategies are imperfectly observed*, Review of Economic Studies 59 (1992);
commitment that is not observed is studied in K. Bagwell, *Commitment and observability in games*,
Games and Economic Behavior 8 (1995). -/
theorem ae_tendsto_average_payoff [Fintype M] [Finite N] {I : ℕ → Ω → M} {x : M → ℝ}
    (hmeas : ∀ k, Measurable (I k)) (hindep : Pairwise fun k l => IndepFun (I k) (I l) μ)
    (hident : ∀ k, IdentDistrib (I k) (I 0) μ μ) (hlaw : ∀ i, μ.real (I 0 ⁻¹' {i}) = x i)
    [IsProbabilityMeasure μ] (A B : M → N → ℝ) (J : ℕ → Ω → N)
    (hJ : ∀ t, 1 ≤ t → ∀ ω j,
      ∑ i, (((range t).filter fun s => I s ω = i).card : ℝ) / t * B i j ≤
        ∑ i, (((range t).filter fun s => I s ω = i).card : ℝ) / t * B i (J t ω))
    {jstar : N} (hstar : ∀ j, j ≠ jstar → ∑ i, x i * B i j < ∑ i, x i * B i jstar) :
    ∀ᵐ ω ∂μ, Tendsto (fun t : ℕ => (∑ s ∈ range t, A (I s ω) (J s ω)) / t) atTop
      (𝓝 (∑ i, x i * A i jstar)) := by
  filter_upwards [ae_tendsto_frequency hmeas hindep hident hlaw,
    ae_eventually_eq_of_unique hmeas hindep hident hlaw B J hJ hstar] with ω hω hev
  obtain ⟨T, hT⟩ := hev
  set C := ∑ s ∈ range T, (A (I s ω) (J s ω) - A (I s ω) jstar)
  -- the payoff against `jstar`, grouped by the leader's move
  have hgroup : ∀ t : ℕ, ∑ s ∈ range t, A (I s ω) jstar =
      ∑ i, (((range t).filter fun s => I s ω = i).card : ℝ) * A i jstar := by
    intro t
    rw [← sum_fiberwise (range t) (fun s => I s ω) (fun s => A (I s ω) jstar)]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_congr rfl fun s hs => by rw [(mem_filter.1 hs).2], sum_const, nsmul_eq_mul]
  have heq : ∀ᶠ t in atTop, (∑ s ∈ range t, A (I s ω) (J s ω)) / t =
      ∑ i, (((range t).filter fun s => I s ω = i).card : ℝ) / t * A i jstar + C / t := by
    filter_upwards [eventually_ge_atTop T] with t ht
    have hsplit : ∑ s ∈ range t, (A (I s ω) (J s ω) - A (I s ω) jstar) = C := by
      refine (sum_subset (range_subset_range.2 ht) fun s hs hsT => ?_).symm
      rw [hT s (by simpa using hsT), sub_self]
    rw [sum_sub_distrib, hgroup] at hsplit
    rw [show ∑ s ∈ range t, A (I s ω) (J s ω) =
      ∑ i, (((range t).filter fun s => I s ω = i).card : ℝ) * A i jstar + C by linarith,
      add_div, sum_div]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  refine Tendsto.congr' (EventuallyEq.symm heq) ?_
  have h1 : Tendsto (fun t : ℕ =>
      ∑ i, (((range t).filter fun s => I s ω = i).card : ℝ) / t * A i jstar) atTop
      (𝓝 (∑ i, x i * A i jstar)) :=
    tendsto_finsetSum _ fun i _ => (hω i).mul_const _
  simpa using h1.add (tendsto_const_div_atTop_nhds_zero_nat C)

end MathlibExt.GameTheory.LearnedCommitment

end
