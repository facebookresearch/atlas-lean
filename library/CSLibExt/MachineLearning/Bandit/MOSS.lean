/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.UCB.RegretBound
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import MathlibExt.Probability.Moments.SubGaussianMaximal
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SumIntegralExpDecay
import CSLibExt.MachineLearning.Bandit.GaussianCommitComparison.IndexTails

/-!
# The regret of MOSS

MOSS (J.-Y. Audibert and S. Bubeck, 2009; T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*,
Algorithm 7) is the upper confidence bound policy for a `k`-armed bandit and a known horizon `n`
whose index after `s` plays of an arm is the mean of its rewards plus `√((4 / s) log⁺ (n / (k s)))`,
with `log⁺ y = log (max 1 y)`. On every bandit with `1`-subgaussian rewards its regret over `n`
rounds is at most `39 √(k n) + ∑ i, Δ_i` (`regret_moss_le`), for every `n`: the bound of UCB
tuned for the horizon has an additional factor `√(log n)`.

The proof bounds the probability that the index of an optimal arm falls below its mean by `x` by
`16 k / (n x²)`, with a peeling bound for partial sums of independent sub-Gaussian variables on
dyadic blocks (`measure_exists_sqrt_posLog_add_le_sum`). An arm whose gap exceeds twice this drop
is played at most once plus the number of counts `s` at which its index after `s` plays exceeds
its mean by half its gap; the expected number of such counts is bounded by counting the counts at
which the bonus is large and summing a geometric series.

## Main definitions

* `mossArm n h`: the arm MOSS plays after the history `h`, for the horizon `n`.
* `moss n`: MOSS as a policy of the canonical bandit model.

## References

* [T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press,
  2020][lattimore2020bandit] (read, free online edition: Section 9.1, pp. 123–127, with Algorithm 7,
  Theorems 9.1 and 9.2, Lemma 9.3 and the proof of Theorem 9.1, and Lemma 8.2, p. 118).
* [J.-Y. Audibert and S. Bubeck, *Minimax policies for adversarial and stochastic bandits*,
  Proceedings of the 22nd Annual Conference on Learning Theory (COLT), 2009][audibert2009minimax]
  (read: Section 3, Figure 3 and Theorem 5, p. 3, Theorem 6, p. 4, and Appendix C, pp. 8–10).
-/

@[expose] public section

open Finset Real MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Cslib.MachineLearning.Bandit

variable {k : ℕ}

/-! ### The policy -/

/-- The exploration bonus of MOSS after $s$ plays of an arm, for $k$ arms and the horizon $n$:
$\sqrt{(4/s) \log^+ (n / (k s))}$, where $\log^+ y = \max(0, \log y)$. When $k s = 0$ or $n = 0$ the
bonus is $0$.

Source: Algorithm 7 of [T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University
Press, 2020][lattimore2020bandit] (read, free online edition: Algorithm 7, p. 123), where
$\log^+ y = \log \max(1, y)$, the same for $y \ge 0$; and Figure 3 of [J.-Y. Audibert and S. Bubeck,
*Minimax policies for adversarial and stochastic bandits*, Proceedings of the 22nd Annual Conference
on Learning Theory (COLT), 2009][audibert2009minimax] (read: Figure 3, p. 3), where the bonus is
$\sqrt{\max(\log (n / (K s)), 0) / s}$, for rewards in $[0, 1]$. -/
noncomputable def mossBonus (k n s : ℕ) : ℝ := √(4 / s * posLog (n / (k * s)))

/-- The index of an arm after a history of rounds, for $k$ arms and the horizon $n$: $+\infty$ if
the arm has not been played, and otherwise the mean of its rewards plus
$\sqrt{(4/s) \log^+ (n / (k s))}$, where $s$ is its number of plays and
$\log^+ y = \max(0, \log y)$.

Source: Algorithm 7 of [T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University
Press, 2020][lattimore2020bandit] (read, free online edition: Algorithm 7, p. 123), which plays each
arm once and then maximizes this index; and Figure 3 of [J.-Y. Audibert and S. Bubeck, *Minimax
policies for adversarial and stochastic bandits*, Proceedings of the 22nd Annual Conference on
Learning Theory (COLT), 2009][audibert2009minimax] (read: Figure 3, p. 3), where the index of an arm
not yet played is $+\infty$. -/
noncomputable def mossIndex (n : ℕ) {t : ℕ} (h : History k t) (i : Fin k) : EReal :=
  if pullCount i h = 0 then ⊤
  else ((UCB.rewardSum i h / pullCount i h + mossBonus k n (pullCount i h) : ℝ) : EReal)

/-- The arm MOSS plays after a history of rounds, for $k \ge 1$ arms and the horizon $n$: among the
arms of largest index, where the index of an arm is $+\infty$ if it has not been played and
otherwise the mean of its rewards plus $\sqrt{(4/s) \log^+ (n / (k s))}$ for $s$ plays, the one with
the least label.

Source: Algorithm 7 of [T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University
Press, 2020][lattimore2020bandit] (read, free online edition: Algorithm 7, p. 123) and Figure 3 of
[J.-Y. Audibert and S. Bubeck, *Minimax policies for adversarial and stochastic bandits*,
Proceedings of the 22nd Annual Conference on Learning Theory (COLT), 2009][audibert2009minimax]
(read: Figure 3, p. 3), which play an arm of largest index and do not say how ties are broken; the
least label is the choice made here. -/
noncomputable def mossArm [NeZero k] (n : ℕ) {t : ℕ} (h : History k t) : Fin k :=
  ((List.finRange k).argmax (mossIndex n h)).getD 0

private theorem argmax_mossIndex_eq_some [NeZero k] (n : ℕ) {t : ℕ} (h : History k t) :
    (List.finRange k).argmax (mossIndex n h) = some (mossArm n h) := by
  obtain ⟨m, hm⟩ : ∃ m, (List.finRange k).argmax (mossIndex n h) = some m := by
    refine Option.ne_none_iff_exists'.mp fun h' ↦ ?_
    rw [List.argmax_eq_none, List.finRange_eq_nil_iff] at h'
    exact NeZero.ne k h'
  rw [mossArm, hm, Option.getD_some]

-- The arm chosen by MOSS maximizes the index.
theorem mossIndex_le_mossArm [NeZero k] (n : ℕ) {t : ℕ} (h : History k t) (i : Fin k) :
    mossIndex n h i ≤ mossIndex n h (mossArm n h) :=
  List.le_of_mem_argmax (List.mem_finRange i) (argmax_mossIndex_eq_some n h)

-- The index of an arm is a measurable function of the history.
theorem measurable_mossIndex (n : ℕ) {t : ℕ} (i : Fin k) :
    Measurable fun h : History k t ↦ mossIndex n h i := by
  have hc : Measurable fun h : History k t ↦ (pullCount i h : ℝ) :=
    (measurable_of_countable Nat.cast).comp (measurable_pullCount i)
  have hb : Measurable fun h : History k t ↦ mossBonus k n (pullCount i h) :=
    (measurable_of_countable (mossBonus k n)).comp (measurable_pullCount i)
  refine Measurable.ite ?_ measurable_const
    (measurable_coe_real_ereal.comp (((UCB.measurable_rewardSum i).div hc).add hb))
  exact (measurable_pullCount i) (measurableSet_singleton 0)

-- The arm chosen by MOSS is a measurable function of the history.
theorem measurable_mossArm [NeZero k] (n t : ℕ) :
    Measurable (mossArm n : History k t → Fin k) := by
  refine measurable_to_countable' fun m ↦ ?_
  have hset : (mossArm n : History k t → Fin k) ⁻¹' {m} =
      {h | (∀ a : Fin k, mossIndex n h a ≤ mossIndex n h m) ∧
        ∀ a : Fin k, mossIndex n h m ≤ mossIndex n h a →
          (List.finRange k).idxOf m ≤ (List.finRange k).idxOf a} := by
    ext h
    rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, ← Option.some.injEq,
      ← argmax_mossIndex_eq_some, List.argmax_eq_some_iff]
    simp only [List.mem_finRange, true_and, true_implies]
  rw [hset]
  refine measurableSet_setOfPred.mpr (Measurable.and (Measurable.forall fun a ↦ ?_)
    (Measurable.forall fun a ↦ Measurable.imp ?_ measurable_const))
  · exact measurableSet_setOfPred.mp
      (measurableSet_le (measurable_mossIndex n a) (measurable_mossIndex n m))
  · exact measurableSet_setOfPred.mp
      (measurableSet_le (measurable_mossIndex n m) (measurable_mossIndex n a))

/-- MOSS for $k \ge 1$ arms and the horizon $n$, as a policy: after each history it plays with
probability one the arm of least label among those of largest index, where the index of an arm is
$+\infty$ if it has not been played and otherwise the mean of its rewards plus
$\sqrt{(4/s) \log^+ (n / (k s))}$ for $s$ plays, with $\log^+ y = \max(0, \log y)$.

Source: Algorithm 7 of [T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University
Press, 2020][lattimore2020bandit] (read, free online edition: Algorithm 7, p. 123) and Figure 3 of
[J.-Y. Audibert and S. Bubeck, *Minimax policies for adversarial and stochastic bandits*,
Proceedings of the 22nd Annual Conference on Learning Theory (COLT), 2009][audibert2009minimax]
(read: Figure 3, p. 3); the tie rule is the choice made here. -/
noncomputable def moss [NeZero k] (n : ℕ) : Policy k where
  kernel t := Kernel.deterministic (mossArm n) (measurable_mossArm n t)
  isMarkovKernel_kernel t := Kernel.isMarkovKernel_deterministic (measurable_mossArm n t)

/-! ### The run on reward stacks -/

-- The run of MOSS on the stacks `x`.
private noncomputable def mossRun [NeZero k] (n : ℕ) (x : ℕ → Fin k → ℝ) (t : ℕ) : History k t :=
  detRun (fun _ h ↦ mossArm n h) x t

-- The index of arm `j` after `s` plays on the stacks `x`: the mean of the first `s` entries of its
-- stack plus the bonus.
private noncomputable def stackIndex (k n : ℕ) (x : ℕ → Fin k → ℝ) (j : Fin k) (s : ℕ) : ℝ :=
  UCB.empMean (fun m ↦ x m j) s + mossBonus k n s

private theorem mossIndex_mossRun [NeZero k] (n : ℕ) (x : ℕ → Fin k → ℝ) (t : ℕ) (j : Fin k) :
    mossIndex n (mossRun n x t) j =
      if pullCount j (mossRun n x t) = 0 then ⊤
      else ((stackIndex k n x j (pullCount j (mossRun n x t)) : ℝ) : EReal) := by
  rw [mossIndex, mossRun, UCB.rewardSum_detRun]
  rfl

-- If the index of the arm `a` stays at least `c` for the counts `1, …, n`, then in the first
-- `t ≤ n` rounds, every count `s ≥ 1` at which the arm `i` was played had an index at least `c`.
private theorem le_stackIndex_of_lt_pullCount [NeZero k] (n : ℕ) (x : ℕ → Fin k → ℝ)
    {a i : Fin k} {c : ℝ} (ha : ∀ s ∈ Icc 1 n, c ≤ stackIndex k n x a s) :
    ∀ t ≤ n, ∀ s ∈ Ico 1 (pullCount i (mossRun n x t)), c ≤ stackIndex k n x i s
  | 0, _ => by simp [pullCount]
  | t + 1, ht => by
    have ih := le_stackIndex_of_lt_pullCount n x (i := i) ha t (by omega)
    intro s hs
    have hrun : mossRun n x (t + 1) = Fin.snoc (mossRun n x t) (mossArm n (mossRun n x t),
        x (pullCount (mossArm n (mossRun n x t)) (mossRun n x t))
          (mossArm n (mossRun n x t))) := rfl
    rw [hrun, pullCount_snoc] at hs
    by_cases hA : mossArm n (mossRun n x t) = i
    swap
    · simp only [hA, ↓reduceIte, add_zero] at hs
      exact ih s hs
    simp only [hA, ↓reduceIte, mem_Ico] at hs
    rcases (Nat.lt_succ_iff_lt_or_eq.1 hs.2) with hlt | heq
    · exact ih s (mem_Ico.2 ⟨hs.1, hlt⟩)
    subst heq
    have hidx := mossIndex_le_mossArm n (mossRun n x t) a
    rw [hA, mossIndex_mossRun, mossIndex_mossRun] at hidx
    have hi0 : pullCount i (mossRun n x t) ≠ 0 := by omega
    simp only [hi0, ↓reduceIte] at hidx
    split_ifs at hidx with ha0
    · exact absurd hidx (not_le.2 (EReal.coe_lt_top _))
    · have hsa : pullCount a (mossRun n x t) ∈ Icc 1 n :=
        mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 ha0, (pullCount_le a _).trans (by omega)⟩
      exact (ha _ hsa).trans (EReal.coe_le_coe_iff.1 hidx)

-- Under the same condition, the arm `i` is played at most `1 + #{s ∈ [1, n] : c ≤ index_i(s)}`
-- times in the first `n` rounds.
private theorem pullCount_mossRun_le [NeZero k] (n : ℕ) (x : ℕ → Fin k → ℝ) {a i : Fin k}
    {c : ℝ} (ha : ∀ s ∈ Icc 1 n, c ≤ stackIndex k n x a s) :
    pullCount i (mossRun n x n) ≤ 1 + #{s ∈ Icc 1 n | c ≤ stackIndex k n x i s} := by
  have h := le_stackIndex_of_lt_pullCount n x ha n le_rfl (i := i)
  have hsub : Ico 1 (pullCount i (mossRun n x n)) ⊆ {s ∈ Icc 1 n | c ≤ stackIndex k n x i s} := by
    intro s hs
    have hle := pullCount_le i (mossRun n x n)
    rw [mem_filter, mem_Icc]
    exact ⟨⟨(mem_Ico.1 hs).1, by have := (mem_Ico.1 hs).2; omega⟩, h s hs⟩
  have hc := card_le_card hsub
  rw [Nat.card_Ico] at hc
  omega

/-! ### Peeling -/

-- `exp (-log⁺ z) ≤ 1 / z` for `z > 0`.
private theorem exp_neg_posLog_le {z : ℝ} (hz : 0 < z) : exp (-posLog z) ≤ 1 / z := by
  rw [one_div, ← exp_log (inv_pos.2 hz), log_inv]
  exact exp_le_exp.2 (neg_le_neg (le_max_right _ _))

-- `∑_{j < J} 2^(j+1) exp (-2^j x² / 4) ≤ 16 / x²`: with `y = 2^j x² / 4`, each term is
-- `(8 / x²) y e^(-y) ≤ (16 / x²) (e^(-y/2) - e^(-y))`, and these differences telescope.
private theorem sum_two_pow_mul_exp_le {x : ℝ} (hx : 0 < x) (J : ℕ) :
    ∑ j ∈ range J, (2 : ℝ) ^ (j + 1) * exp (-(2 ^ j * x ^ 2 / 4)) ≤ 16 / x ^ 2 := by
  set f : ℕ → ℝ := fun j ↦ exp (-(2 ^ j * x ^ 2 / 8)) with hf
  have hx2 : 0 < x ^ 2 := by positivity
  have hterm : ∀ j, (2 : ℝ) ^ (j + 1) * exp (-(2 ^ j * x ^ 2 / 4)) ≤
      16 / x ^ 2 * (f j - f (j + 1)) := by
    intro j
    set y : ℝ := 2 ^ j * x ^ 2 / 4 with hy
    have hf1 : f j = exp (-(y / 2)) := by
      simp only [hf, hy]
      ring_nf
    have hf2 : f (j + 1) = exp (-y) := by
      simp only [hf, hy, pow_succ]
      ring_nf
    have h2 : (2 : ℝ) ^ (j + 1) = 8 / x ^ 2 * y := by
      rw [hy, pow_succ]
      field_simp
      ring
    have key : y * exp (-y) ≤ 2 * (exp (-(y / 2)) - exp (-y)) := by
      have h1 := add_one_le_exp (y / 2)
      have e : exp (-(y / 2)) = exp (y / 2) * exp (-y) := by
        rw [← exp_add]
        ring_nf
      rw [e]
      have hpos := exp_pos (-y)
      nlinarith
    rw [hf1, hf2, h2]
    calc 8 / x ^ 2 * y * exp (-y) = 8 / x ^ 2 * (y * exp (-y)) := by ring
      _ ≤ 8 / x ^ 2 * (2 * (exp (-(y / 2)) - exp (-y))) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = 16 / x ^ 2 * (exp (-(y / 2)) - exp (-y)) := by ring
  calc ∑ j ∈ range J, (2 : ℝ) ^ (j + 1) * exp (-(2 ^ j * x ^ 2 / 4))
      ≤ ∑ j ∈ range J, 16 / x ^ 2 * (f j - f (j + 1)) := sum_le_sum fun j _ ↦ hterm j
    _ = 16 / x ^ 2 * (f 0 - f J) := by rw [← mul_sum, sum_range_sub']
    _ ≤ 16 / x ^ 2 := by
        have h0 : f 0 ≤ 1 := by
          rw [hf]
          exact exp_le_one_iff.2 (by simp only [pow_zero, one_mul]; nlinarith)
        have hJ : 0 ≤ f J := (exp_pos _).le
        have : 0 ≤ 16 / x ^ 2 := by positivity
        nlinarith

-- The bound for measurable variables and the sample sizes `s ≤ N`.
private theorem measure_exists_Icc_sqrt_posLog_add_le_sum {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hmeas : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hsub : ∀ i, HasSubgaussianMGF (X i) 1 μ) {δ x : ℝ} (hδ : 0 < δ)
    (hx : 0 < x) (N : ℕ) :
    μ.real {ω | ∃ s ∈ Icc 1 N, √(4 * s * posLog (1 / (s * δ))) + s * x ≤
      ∑ i ∈ range s, X i ω} ≤ 16 * δ / x ^ 2 := by
  set ε : ℕ → ℝ := fun j ↦ √(4 * 2 ^ j * posLog (1 / (2 ^ (j + 1) * δ))) + 2 ^ j * x with hε
  set E : ℕ → Set Ω := fun j ↦ {ω | ∃ s ≤ 2 ^ (j + 1), ε j ≤ ∑ i ∈ range s, X i ω} with hE
  have hεpos : ∀ j, 0 < ε j := fun j ↦
    add_pos_of_nonneg_of_pos (sqrt_nonneg _) (by positivity)
  -- The event lies in the union of the dyadic events.
  have hsubset : {ω | ∃ s ∈ Icc 1 N, √(4 * s * posLog (1 / (s * δ))) + s * x ≤
      ∑ i ∈ range s, X i ω} ⊆ ⋃ j ∈ range (Nat.log 2 N + 1), E j := by
    rintro ω ⟨s, hs, hle⟩
    have hs1 := (mem_Icc.1 hs).1
    have hj1 : 2 ^ Nat.log 2 s ≤ s := Nat.pow_log_le_self 2 (by omega)
    have hj2 : s < 2 ^ (Nat.log 2 s + 1) := Nat.lt_pow_succ_log_self (by norm_num) s
    have hjN : Nat.log 2 s ≤ Nat.log 2 N := Nat.log_mono_right (mem_Icc.1 hs).2
    refine Set.mem_biUnion (x := Nat.log 2 s) (mem_range.2 (by omega)) ⟨s, hj2.le, ?_⟩
    refine le_trans ?_ hle
    have hsR : (2 : ℝ) ^ Nat.log 2 s ≤ s := by exact_mod_cast hj1
    have hsR2 : (s : ℝ) < 2 ^ (Nat.log 2 s + 1) := by exact_mod_cast hj2
    have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
    refine add_le_add (sqrt_le_sqrt (mul_le_mul (by linarith) ?_ posLog_nonneg (by positivity)))
      (mul_le_mul_of_nonneg_right hsR hx.le)
    have hpos : 0 < 1 / (2 ^ (Nat.log 2 s + 1) * δ) := by positivity
    refine posLog_le_posLog (by linarith) ?_
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  -- The bound on each dyadic event.
  have hblock : ∀ j, μ.real (E j) ≤ δ * ((2 : ℝ) ^ (j + 1) * exp (-(2 ^ j * x ^ 2 / 4))) := by
    intro j
    have h := HasSubgaussianMGF.measure_exists_sum_range_ge_le_of_iIndepFun hmeas hind hsub
      (2 ^ (j + 1)) (hεpos j)
    refine h.trans ?_
    set L := posLog (1 / (2 ^ (j + 1) * δ)) with hL
    have hL0 : 0 ≤ L := posLog_nonneg
    have hsq : (√(4 * 2 ^ j * L)) ^ 2 = 4 * 2 ^ j * L := sq_sqrt (by positivity)
    have hε2 : 4 * 2 ^ j * L + (2 ^ j * x) ^ 2 ≤ ε j ^ 2 := by
      simp only [hε]
      nlinarith [sqrt_nonneg (4 * 2 ^ j * L), (by positivity : (0 : ℝ) ≤ 2 ^ j * x)]
    have hden : 2 * ((2 ^ (j + 1) : ℕ) : ℝ) * ((1 : ℝ≥0) : ℝ) = 4 * 2 ^ j := by
      push_cast
      ring
    have hexp : -(ε j) ^ 2 / (2 * ((2 ^ (j + 1) : ℕ) : ℝ) * ((1 : ℝ≥0) : ℝ)) ≤
        -L + -(2 ^ j * x ^ 2 / 4) := by
      rw [hden, div_le_iff₀ (by positivity)]
      nlinarith
    calc exp (-(ε j) ^ 2 / (2 * ((2 ^ (j + 1) : ℕ) : ℝ) * ((1 : ℝ≥0) : ℝ)))
        ≤ exp (-L + -(2 ^ j * x ^ 2 / 4)) := exp_le_exp.2 hexp
      _ = exp (-L) * exp (-(2 ^ j * x ^ 2 / 4)) := exp_add _ _
      _ ≤ (1 / (1 / (2 ^ (j + 1) * δ))) * exp (-(2 ^ j * x ^ 2 / 4)) :=
          mul_le_mul_of_nonneg_right (exp_neg_posLog_le (by positivity)) (exp_pos _).le
      _ = δ * ((2 : ℝ) ^ (j + 1) * exp (-(2 ^ j * x ^ 2 / 4))) := by
          rw [one_div_one_div]
          ring
  calc μ.real {ω | ∃ s ∈ Icc 1 N, √(4 * s * posLog (1 / (s * δ))) + s * x ≤
        ∑ i ∈ range s, X i ω}
      ≤ μ.real (⋃ j ∈ range (Nat.log 2 N + 1), E j) := measureReal_mono hsubset (measure_ne_top _ _)
    _ ≤ ∑ j ∈ range (Nat.log 2 N + 1), μ.real (E j) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ range (Nat.log 2 N + 1),
          δ * ((2 : ℝ) ^ (j + 1) * exp (-(2 ^ j * x ^ 2 / 4))) := sum_le_sum fun j _ ↦ hblock j
    _ ≤ δ * (16 / x ^ 2) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_two_pow_mul_exp_le hx _) hδ.le
    _ = 16 * δ / x ^ 2 := by ring

/-- **The mean of independent sub-Gaussian variables exceeds a confidence radius plus $x$ at some
sample size with probability at most $16 \delta / x^2$.** Let $X_1, X_2, \ldots$ be independent real
random variables on a probability space such that
$\mathbb{E}[e^{\lambda X_i}] \le e^{\lambda^2 / 2}$ for every $i$ and every real $\lambda$. Let
$\delta > 0$ and $x > 0$ be real numbers, and write $\log^+ y = \max(0, \log y)$. Then the
probability that some integer $s \ge 1$ satisfies
$$\sqrt{4 s \log^+ \frac{1}{s \delta}} + s x \le X_1 + \cdots + X_s,$$
that is, $(X_1 + \cdots + X_s) / s \ge \sqrt{(4/s) \log^+ (1 / (s \delta))} + x$, is at most
$16 \delta / x^2$.

Source: Lemma 9.3 of [T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University
Press, 2020][lattimore2020bandit] (read, free online edition: Lemma 9.3 and its proof, pp. 124–125,
and Theorem 9.2, p. 124), by the argument of its proof: a union over the dyadic blocks
$2^j \le s < 2^{j+1}$ and the maximal inequality for partial sums on each block. There the event is
that the mean falls below,
$(X_1 + \cdots + X_s) / s + \sqrt{(4/s) \log^+ (1 / (s \delta))} + x \le 0$ for some $s \ge 1$, the
opposite sign, for $\delta \in (0, 1)$, with the bound $15 \delta / x^2$. Derived here: every
$\delta > 0$, and the bound $16 \delta / x^2$, the sum over the blocks being bounded through
$y e^{-y} \le 2 (e^{-y/2} - e^{-y})$, which telescopes. -/
theorem measure_exists_sqrt_posLog_add_le_sum {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ)
    (hsub : ∀ i, HasSubgaussianMGF (X i) 1 μ) {δ x : ℝ} (hδ : 0 < δ) (hx : 0 < x) :
    μ.real {ω | ∃ s : ℕ, 1 ≤ s ∧ √(4 * s * posLog (1 / (s * δ))) + s * x ≤
      ∑ i ∈ range s, X i ω} ≤ 16 * δ / x ^ 2 := by
  have := hind.isProbabilityMeasure
  -- measurable versions of the variables
  set Y : ℕ → Ω → ℝ := fun i ↦ (hsub i).aemeasurable.mk (X i) with hY
  have hXY : ∀ i, X i =ᵐ[μ] Y i := fun i ↦ (hsub i).aemeasurable.ae_eq_mk
  have hYm : ∀ i, Measurable (Y i) := fun i ↦ (hsub i).aemeasurable.measurable_mk
  -- the events for `s ≤ N` increase to the event for every `s ≥ 1`
  set E : ℕ → Set Ω := fun N ↦ {ω | ∃ s ∈ Icc 1 N, √(4 * s * posLog (1 / (s * δ))) + s * x ≤
    ∑ i ∈ range s, Y i ω} with hE
  have hmono : Monotone E := fun N M hNM ω ⟨s, hs, h⟩ ↦
    ⟨s, mem_Icc.2 ⟨(mem_Icc.1 hs).1, (mem_Icc.1 hs).2.trans hNM⟩, h⟩
  have hbound : ∀ N, μ (E N) ≤ ENNReal.ofReal (16 * δ / x ^ 2) := fun N ↦ by
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (measure_exists_Icc_sqrt_posLog_add_le_sum hYm
      (hind.congr hXY) (fun i ↦ (hsub i).congr (hXY i)) hδ hx N)
  have hU : {ω | ∃ s : ℕ, 1 ≤ s ∧ √(4 * s * posLog (1 / (s * δ))) + s * x ≤
      ∑ i ∈ range s, X i ω} =ᵐ[μ] ⋃ N, E N := by
    filter_upwards [ae_all_iff.2 hXY] with ω hω
    change (∃ s : ℕ, 1 ≤ s ∧ _ ≤ ∑ i ∈ range s, X i ω) ↔
      ω ∈ ⋃ N, {ω | ∃ s ∈ Icc 1 N, _ ≤ ∑ i ∈ range s, Y i ω}
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, hω]
    exact ⟨fun ⟨s, hs, h⟩ ↦ ⟨s, s, mem_Icc.2 ⟨hs, le_rfl⟩, h⟩,
      fun ⟨_, s, hs, h⟩ ↦ ⟨s, (mem_Icc.1 hs).1, h⟩⟩
  rw [measureReal_congr hU, measureReal_def, hmono.measure_iUnion]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (iSup_le hbound)

/-! ### From tail bounds to expectations -/

-- A nonnegative integrable function `f` with `P(f ≥ t) ≤ c / t²` for every `t > 0` has
-- `E f ≤ 2 √c`: by the layer cake formula, `E f ≤ ∫₀^∞ min(1, c / t²) dt = 2 √c`.
private theorem integral_le_two_mul_sqrt {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hint : Integrable f μ) (hnn : ∀ ω, 0 ≤ f ω) {c : ℝ}
    (hc : 0 < c) (htail : ∀ t > 0, μ.real {ω | t ≤ f ω} ≤ c / t ^ 2) :
    ∫ ω, f ω ∂μ ≤ 2 * √c := by
  rw [hint.integral_eq_integral_meas_le (ae_of_all _ hnn)]
  set a := √c with ha
  have ha0 : 0 < a := sqrt_pos.2 hc
  set G : ℝ → ℝ := fun t ↦ μ.real {ω | t ≤ f ω} with hG
  have hGm : Measurable G :=
    (Antitone.measurable fun s t hst ↦ measureReal_mono
      (fun ω (h : t ≤ f ω) ↦ (hst.trans h : s ≤ f ω)) (measure_ne_top _ _))
  have hG0 : ∀ t, 0 ≤ G t := fun t ↦ measureReal_nonneg
  have hG1 : ∀ t, G t ≤ 1 := fun t ↦ measureReal_le_one
  -- the bound `c t^(-2)` on `(a, ∞)`
  have hpow : ∀ t ∈ Set.Ioi a, c / t ^ 2 = c * t ^ (-2 : ℝ) := fun t ht ↦ by
    have ht0 : 0 < t := ha0.trans ht
    rw [rpow_neg ht0.le, rpow_two, div_eq_mul_inv]
  have hintpow : IntegrableOn (fun t : ℝ ↦ c * t ^ (-2 : ℝ)) (Set.Ioi a) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) ha0).const_mul c
  have hint1 : IntegrableOn G (Set.Ioc 0 a) :=
    (integrableOn_const (C := (1 : ℝ)) (by simp)).mono' hGm.aestronglyMeasurable
      (ae_of_all _ fun t ↦ by rw [norm_of_nonneg (hG0 t)]; exact hG1 t)
  have hint2 : IntegrableOn G (Set.Ioi a) :=
    hintpow.mono' hGm.aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_of_nonneg (hG0 t), ← hpow t ht]
      exact htail t (ha0.trans ht))
  rw [← Set.Ioc_union_Ioi_eq_Ioi ha0.le, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi hint1 hint2]
  have h1 : ∫ t in Set.Ioc 0 a, G t ≤ a := by
    calc ∫ t in Set.Ioc 0 a, G t ≤ ∫ _t in Set.Ioc 0 a, (1 : ℝ) :=
          setIntegral_mono_on hint1 (integrableOn_const (by simp)) measurableSet_Ioc
            fun t _ ↦ hG1 t
      _ = a := by simp [ha0.le]
  have h2 : ∫ t in Set.Ioi a, G t ≤ a := by
    calc ∫ t in Set.Ioi a, G t ≤ ∫ t in Set.Ioi a, c * t ^ (-2 : ℝ) :=
          setIntegral_mono_on hint2 hintpow measurableSet_Ioi fun t ht ↦ by
            rw [← hpow t ht]
            exact htail t (ha0.trans ht)
      _ = a := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) ha0]
          have : a ^ ((-2 : ℝ) + 1) = a⁻¹ := by
            rw [show (-2 : ℝ) + 1 = -1 by norm_num, rpow_neg_one]
          rw [this]
          have hca : c = a ^ 2 := (sq_sqrt hc.le).symm
          rw [hca]
          field_simp
          ring
  linarith

/-! ### Elementary bounds -/

-- `s × bonus(s) = √(4 s log⁺ (1 / (s (k / n))))` for `s, k, n ≥ 1`.
private theorem mul_mossBonus {n : ℕ} (hk : 0 < k) (hn : 0 < n) {s : ℕ} (hs : 0 < s) :
    (s : ℝ) * mossBonus k n s = √(4 * s * posLog (1 / (s * ((k : ℝ) / n)))) := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h : (s : ℝ) * mossBonus k n s = √((s : ℝ) ^ 2 * (4 / s * posLog (n / (k * s)))) := by
    rw [sqrt_mul (sq_nonneg _), sqrt_sq hsR.le, mossBonus]
  rw [h, show (1 : ℝ) / (s * (k / n)) = n / (k * s) by field_simp]
  congr 1
  field_simp

-- For `nΔ² ≥ 64 e k`, the bonus after `s ≥ (64 / Δ²) log (nΔ² / (64 k))` plays is at most `Δ / 4`.
private theorem mossBonus_le {n : ℕ} (hk : 0 < k) {Δ : ℝ} (hΔ : 0 < Δ)
    (he : exp 1 ≤ n * Δ ^ 2 / (64 * k)) {s : ℕ}
    (hs : 64 / Δ ^ 2 * log (n * Δ ^ 2 / (64 * k)) ≤ s) : mossBonus k n s ≤ Δ / 4 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  set A : ℝ := n * Δ ^ 2 / (64 * k) with hA
  have hA0 : 0 < A := (exp_pos 1).trans_le he
  have hL : 1 ≤ log A := by
    rw [← log_exp 1]
    exact log_le_log (exp_pos 1) he
  have hcs : log A ≤ Δ ^ 2 / 64 * s := by
    have := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ Δ ^ 2 / 64)
    rwa [← mul_assoc, show Δ ^ 2 / 64 * (64 / Δ ^ 2) = 1 by field_simp, one_mul] at this
  have hsR : (0 : ℝ) < s := by
    have : (0 : ℝ) < Δ ^ 2 / 64 * s := by linarith
    by_contra h
    push Not at h
    have : Δ ^ 2 / 64 * (s : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    linarith
  -- `log⁺ (n / (k s)) ≤ s Δ² / 64`
  have hlog : posLog (n / (k * s)) ≤ Δ ^ 2 / 64 * s := by
    rcases le_or_gt (n / (k * s) : ℝ) 1 with h1 | h1
    · rw [(posLog_eq_zero_iff _).2 (by rw [abs_of_nonneg (by positivity)]; exact h1)]
      positivity
    · rw [posLog_eq_log (by rw [abs_of_nonneg (by positivity)]; exact h1.le)]
      have hn : (n : ℝ) / (k * s) = A / (Δ ^ 2 / 64 * s) := by
        rw [hA]
        field_simp
      rw [hn, log_div hA0.ne' (by positivity)]
      have : 0 ≤ log (Δ ^ 2 / 64 * s) := log_nonneg (by linarith)
      linarith
  rw [mossBonus, sqrt_le_left (by positivity)]
  have h4 : 4 / (s : ℝ) * posLog (n / (k * s)) ≤ 4 / s * (Δ ^ 2 / 64 * s) :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  refine h4.trans (le_of_eq ?_)
  field_simp
  ring

-- `(64 / Δ) log (nΔ² / (64 k)) ≤ (16 / e) √(n / k)`, from `log y ≤ y / e`.
private theorem mul_log_le {n : ℕ} (hk : 0 < k) (hn : 0 < n) {Δ : ℝ} (hΔ : 0 < Δ) :
    64 / Δ * log (n * Δ ^ 2 / (64 * k)) ≤ 16 / exp 1 * (√n / √k) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set y : ℝ := Δ * √n / (8 * √k) with hy
  have hy0 : 0 < y := by positivity
  have hy2 : (n : ℝ) * Δ ^ 2 / (64 * k) = y ^ 2 := by
    rw [hy, div_pow, mul_pow, mul_pow, sq_sqrt hnR.le, sq_sqrt hkR.le]
    ring
  have hlog : log y ≤ y / exp 1 := by
    have h := log_le_sub_one_of_pos (div_pos hy0 (exp_pos 1))
    rw [log_div hy0.ne' (exp_pos 1).ne', log_exp] at h
    linarith
  rw [hy2, log_pow]
  calc 64 / Δ * ((2 : ℕ) * log y) ≤ 64 / Δ * (2 * (y / exp 1)) := by
        push_cast
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 16 / exp 1 * (√n / √k) := by
        rw [hy]
        field_simp
        ring

-- `∑_{s=1}^n exp (-s c) = e^(-c) ∑_{i<n} exp (-c i) ≤ e^(-c) e^c / c = 1 / c` for `c > 0`.
private theorem sum_Icc_exp_le {c : ℝ} (hc : 0 < c) (n : ℕ) :
    ∑ s ∈ Icc 1 n, exp (-(s * c)) ≤ 1 / c := by
  have h := sum_Ico_pow_mul_exp_neg_le (k := 0) (M := n) hc
  simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one] at h
  have hshift : ∀ m : ℕ, ∑ s ∈ Icc 1 m, exp (-((s : ℝ) * c)) =
      exp (-c) * ∑ i ∈ Ico 0 m, exp (-(c * i)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_Icc_succ_top (by omega), ih, sum_Ico_succ_top (Nat.zero_le m), mul_add, ← exp_add]
      push_cast
      ring_nf
  rw [hshift n]
  calc exp (-c) * ∑ i ∈ Ico 0 n, exp (-(c * i)) ≤ exp (-c) * (exp c * 1 / c) :=
        mul_le_mul_of_nonneg_left h (exp_pos _).le
    _ = 1 / c := by
        rw [← mul_div_assoc, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero]
        ring

/-! ### Tail bounds on the stacks -/

section Stacks

variable {ν : StochasticBandit k}

-- The index after `s` plays is a measurable function of the stacks.
private theorem measurable_stackIndex (n : ℕ) (j : Fin k) (s : ℕ) :
    Measurable fun x : ℕ → Fin k → ℝ ↦ stackIndex k n x j s :=
  (UCB.measurable_empMean_entry j s).add_const _

-- The index of an arm falls `t > 0` below its mean at some count `s ∈ [1, n]` with probability at
-- most `16 (k / n) / t²`.
private theorem measureReal_exists_stackIndex_le
    (hν : ∀ i, HasSubgaussianMGF (fun x ↦ x - ν.mean i) 1 (ν.law i)) (hk : 0 < k) {n : ℕ}
    (hn : 0 < n) (a : Fin k) {t : ℝ} (ht : 0 < t) :
    (UCB.stackLaw ν).real {x | ∃ s ∈ Icc 1 n, stackIndex k n x a s ≤ ν.mean a - t} ≤
      16 * ((k : ℝ) / n) / t ^ 2 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (measure_exists_sqrt_posLog_add_le_sum (μ := UCB.stackLaw ν)
      (X := fun m x ↦ ν.mean a - x m a)
      (UCB.iIndepFun_sub_entry ν a (ν.mean a)) (fun m ↦ UCB.hasSubgaussianMGF_sub_entry hν m a)
      (by positivity : (0 : ℝ) < k / n) ht)
  rintro x ⟨s, hs, hle⟩
  have hs1 := (mem_Icc.1 hs).1
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs1
  refine ⟨s, hs1, ?_⟩
  rw [← mul_mossBonus hk hn hs1]
  simp only [stackIndex, UCB.empMean] at hle
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  rw [div_add' _ _ _ hsR.ne', div_le_iff₀ hsR] at hle
  nlinarith

-- For `s ≥ 1` with bonus at most `Δ / 4`, the index of arm `i` after `s` plays reaches
-- `μ_i + Δ / 2` with probability at most `exp (-s Δ² / 32)`.
private theorem measureReal_le_stackIndex_le
    (hν : ∀ i, HasSubgaussianMGF (fun x ↦ x - ν.mean i) 1 (ν.law i)) (n : ℕ) (i : Fin k)
    {Δ : ℝ} (hΔ : 0 < Δ) {s : ℕ} (hs : 1 ≤ s) (hb : mossBonus k n s ≤ Δ / 4) :
    (UCB.stackLaw ν).real {x | ν.mean i + Δ / 2 ≤ stackIndex k n x i s} ≤
      exp (-(s * (Δ ^ 2 / 32))) := by
  refine (measureReal_mono (Set.ofPred_subset_ofPred.2 fun x hx ↦ ?_)
    (measure_ne_top _ _)).trans
    ((GaussianCommitComparison.measureReal_empMean_ge hν i (by positivity : 0 < Δ / 4)
      hs).trans_eq ?_)
  · show ν.mean i + Δ / 4 ≤ UCB.empMean (fun m ↦ x m i) s
    simp only [stackIndex] at hx
    linarith
  · congr 1
    ring

-- For an arm `i` with `n Δ² ≥ 64 e k`, the expected number of counts `s ∈ [1, n]` at which the
-- index of arm `i` reaches `μ_i + Δ / 2` is at most `(64 / Δ²) log (n Δ² / (64 k)) + 32 / Δ²`.
private theorem sum_measureReal_le_stackIndex_le
    (hν : ∀ i, HasSubgaussianMGF (fun x ↦ x - ν.mean i) 1 (ν.law i)) (hk : 0 < k) (n : ℕ)
    (i : Fin k) {Δ : ℝ} (hΔ : 0 < Δ) (he : exp 1 ≤ n * Δ ^ 2 / (64 * k)) :
    ∑ s ∈ Icc 1 n, (UCB.stackLaw ν).real {x | ν.mean i + Δ / 2 ≤ stackIndex k n x i s} ≤
      64 / Δ ^ 2 * log (n * Δ ^ 2 / (64 * k)) + 32 / Δ ^ 2 := by
  set s₀ : ℝ := 64 / Δ ^ 2 * log (n * Δ ^ 2 / (64 * k)) with hs₀
  have hL : 0 ≤ log (n * Δ ^ 2 / (64 * k)) :=
    log_nonneg ((one_le_exp zero_le_one).trans he)
  have hs₀0 : 0 ≤ s₀ := by positivity
  have hterm : ∀ s ∈ Icc 1 n,
      (UCB.stackLaw ν).real {x | ν.mean i + Δ / 2 ≤ stackIndex k n x i s} ≤
        (if ((s : ℕ) : ℝ) < s₀ then 1 else 0) + exp (-(s * (Δ ^ 2 / 32))) := by
    intro s hs
    split_ifs with hlt
    · have := (exp_pos (-(s * (Δ ^ 2 / 32)))).le
      have : (UCB.stackLaw ν).real {x | ν.mean i + Δ / 2 ≤ stackIndex k n x i s} ≤ 1 :=
        measureReal_le_one
      linarith
    · rw [zero_add]
      exact measureReal_le_stackIndex_le hν n i hΔ (mem_Icc.1 hs).1
        (mossBonus_le hk hΔ he (not_lt.1 hlt))
  have hcount : ∑ s ∈ Icc 1 n, (if ((s : ℕ) : ℝ) < s₀ then (1 : ℝ) else 0) ≤ s₀ := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have hsub : {s ∈ Icc 1 n | ((s : ℕ) : ℝ) < s₀} ⊆ Ico 1 ⌈s₀⌉₊ := by
      intro s hs
      rw [mem_filter, mem_Icc] at hs
      exact mem_Ico.2 ⟨hs.1.1, Nat.lt_ceil.2 hs.2⟩
    have h1 := card_le_card hsub
    rw [Nat.card_Ico] at h1
    have h2 : (⌈s₀⌉₊ : ℝ) < s₀ + 1 := Nat.ceil_lt_add_one hs₀0
    rcases Nat.eq_zero_or_pos ⌈s₀⌉₊ with h0 | h0
    · rw [h0] at h1
      have : #{s ∈ Icc 1 n | ((s : ℕ) : ℝ) < s₀} = 0 := by omega
      rw [this, Nat.cast_zero]
      exact hs₀0
    · have h3 : ((#{s ∈ Icc 1 n | ((s : ℕ) : ℝ) < s₀} : ℕ) : ℝ) ≤ ((⌈s₀⌉₊ - 1 : ℕ) : ℝ) := by
        exact_mod_cast h1
      rw [Nat.cast_sub h0, Nat.cast_one] at h3
      linarith
  calc ∑ s ∈ Icc 1 n, (UCB.stackLaw ν).real {x | ν.mean i + Δ / 2 ≤ stackIndex k n x i s}
      ≤ ∑ s ∈ Icc 1 n, ((if ((s : ℕ) : ℝ) < s₀ then 1 else 0) + exp (-(s * (Δ ^ 2 / 32)))) :=
        sum_le_sum hterm
    _ ≤ s₀ + 1 / (Δ ^ 2 / 32) := by
        rw [sum_add_distrib]
        exact add_le_add hcount (sum_Icc_exp_le (by positivity) n)
    _ = s₀ + 32 / Δ ^ 2 := by
        field_simp

end Stacks

/-! ### The regret bound -/

/-- **MOSS has regret at most $39 \sqrt{k n}$ plus the sum of the gaps.** Let $k \ge 1$ and let
$\nu = (P_1, \ldots, P_k)$ be a stochastic bandit with $k$ arms whose rewards are $1$-subgaussian:
for every arm $i$ the mean $\mu_i$ of $P_i$ is finite and
$\int e^{\lambda (y - \mu_i)} \, dP_i(y) \le e^{\lambda^2 / 2}$ for every real $\lambda$. Let
$\mu^* = \max_i \mu_i$ and $\Delta_i = \mu^* - \mu_i$. For an integer $n \ge 0$, MOSS with horizon
$n$ plays in each round an arm whose index is largest, choosing the arm with the least label in case
of ties. The index of an arm that has not been played is $+\infty$; the index of an arm played
$s \ge 1$ times is the mean of its $s$ rewards plus $\sqrt{(4/s) \log^+ (n / (k s))}$, where
$\log^+ y = \max(0, \log y)$. Then the regret of MOSS over $n$ rounds,
$R_n = n \mu^* - \mathbb{E}[Y_1 + \cdots + Y_n]$ with $Y_t$ the reward of round $t$, satisfies
$$R_n \le 39 \sqrt{k n} + \sum_{i=1}^k \Delta_i.$$

Source: Theorem 9.1 of [T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University
Press, 2020][lattimore2020bandit] (read, free online edition: Algorithm 7 and Theorem 9.1, pp.
123–124, and the proof of Theorem 9.1, pp. 125–127), which states this bound, by the argument of its
proof: the expected drop of the index of an optimal arm below its mean, and the plays of each arm
whose gap exceeds twice that drop. That proof bounds the number of plays of such an arm $i$ by the
number $\kappa_i$ of sample sizes $s \le n$ at which its index after $s$ plays is at least
$\mu_i + \Delta_i / 2$; the first play of the arm is not counted there, and the bound used here is
$1 + \kappa_i$. The bound on the expected value of $\kappa_i$ follows the second step of the proof
of Theorem 5 of [J.-Y. Audibert and S. Bubeck, *Minimax policies for adversarial and stochastic
bandits*, Proceedings of the 22nd Annual Conference on Learning Theory (COLT),
2009][audibert2009minimax] (read: Figure 3 and Theorem 5, p. 3, and Appendix C, pp. 8–10), where
MOSS was introduced, there for $K \ge 2$ arms, a horizon $n \ge K$ and rewards in $[0, 1]$, with the
index $\bar X + \sqrt{\max(\log (n / (K s)), 0) / s}$, the bound $49 \sqrt{n K}$, and the first time
at which the index of an arm falls below a threshold in place of the count $\kappa_i$. Both sources
play each arm once and then any arm of largest index. Derived here: the constant
$16 + 14 + 16/e + 16/7 < 39$, for every horizon $n \ge 0$. -/
theorem regret_moss_le [NeZero k] {ν : StochasticBandit k}
    (hν : ∀ i, HasSubgaussianMGF (fun x ↦ x - ν.mean i) 1 (ν.law i)) (n : ℕ) :
    regret ν (moss n) n ≤ 39 * √(k * n) + ∑ i, (ν.maxMean - ν.mean i) := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hP := UCB.hasFiniteMeans_of_hasSubgaussianMGF hν
  set Δ : Fin k → ℝ := fun i ↦ ν.maxMean - ν.mean i with hΔdef
  have hΔ0 : ∀ i, 0 ≤ Δ i := fun i ↦ sub_nonneg.2 (ν.mean_le_maxMean i)
  set S := ∑ i, Δ i with hS
  have hS0 : 0 ≤ S := sum_nonneg fun i _ ↦ hΔ0 i
  rw [regret_eq_sum_sub_mul_integral_pullCount ν _ hP n]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ i, ∫ h, (pullCount i h : ℝ) ∂canonicalLaw ν (moss 0) 0 = 0 := fun i ↦ by
      have : ∀ h : History k 0, (pullCount i h : ℝ) = 0 := fun h ↦ by
        simp [pullCount_le i h |>.antisymm (Nat.zero_le _)]
      simp only [this, integral_zero]
    simp only [h0, mul_zero, sum_const_zero]
    positivity
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  -- The regret as an expectation on the stacks.
  have hsum : ∑ i, (ν.maxMean - ν.mean i) * ∫ h, (pullCount i h : ℝ) ∂canonicalLaw ν (moss n) n =
      ∫ h, ∑ i, Δ i * (pullCount i h : ℝ) ∂canonicalLaw ν (moss n) n := by
    rw [integral_finsetSum _ fun i _ ↦ (integrable_pullCount _ i).const_mul _]
    exact sum_congr rfl fun i _ ↦ (integral_const_mul _ _).symm
  have hgm : Measurable fun h : History k n ↦ ∑ i, Δ i * (pullCount i h : ℝ) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_const.mul
      ((measurable_of_countable Nat.cast).comp (measurable_pullCount i))
  rw [hsum, integral_canonicalLaw_eq_integral_detRun ν (moss n) (fun t ↦ measurable_mossArm n t)
    (fun t ↦ rfl) n hgm]
  change ∫ x, ∑ i, Δ i * (pullCount i (mossRun n x n) : ℝ) ∂UCB.stackLaw ν ≤ _
  -- The quantities.
  obtain ⟨a, ha⟩ := ν.exists_mean_eq_maxMean
  have hne : (Icc 1 n).Nonempty := ⟨1, mem_Icc.2 ⟨le_rfl, hn⟩⟩
  set D : (ℕ → Fin k → ℝ) → ℝ :=
    (Icc 1 n).sup' hne fun s x ↦ ν.maxMean - stackIndex k n x a s with hD
  set D' : (ℕ → Fin k → ℝ) → ℝ := fun x ↦ min (max (D x) 0) S with hD'
  set δ₀ : ℝ := 14 * (√k / √n) with hδ₀
  have hδ₀0 : 0 < δ₀ := by positivity
  set κ : Fin k → (ℕ → Fin k → ℝ) → ℝ := fun i x ↦
    ∑ s ∈ Icc 1 n, ({x | ν.mean i + Δ i / 2 ≤ stackIndex k n x i s}).indicator 1 x with hκ
  set c : Fin k → ℝ := fun i ↦ if δ₀ < Δ i then Δ i else 0 with hc
  have hc0 : ∀ i, 0 ≤ c i := fun i ↦ by simp only [hc]; split_ifs <;> simp [hΔ0 i]
  have hD'0 : ∀ x, 0 ≤ D' x := fun x ↦ le_min (le_max_right _ _) hS0
  have hD'S : ∀ x, D' x ≤ S := fun x ↦ min_le_right _ _
  -- The pathwise bound.
  have hpath : ∀ x, ∑ i, Δ i * (pullCount i (mossRun n x n) : ℝ) ≤
      2 * n * D' x + δ₀ * n + ∑ i, c i * (1 + κ i x) := by
    intro x
    have harm : ∀ i, Δ i * (pullCount i (mossRun n x n) : ℝ) ≤
        (2 * D' x + δ₀) * pullCount i (mossRun n x n) + c i * (1 + κ i x) := by
      intro i
      have hT0 : (0 : ℝ) ≤ pullCount i (mossRun n x n) := Nat.cast_nonneg _
      have hκ0 : 0 ≤ κ i x := sum_nonneg fun s _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
      by_cases h : δ₀ < Δ i ∧ 2 * D' x < Δ i
      · have hΔS : Δ i ≤ S := single_le_sum (fun j _ ↦ hΔ0 j) (mem_univ i)
        have hD'eq : D' x = max (D x) 0 := by
          rcases min_choice (max (D x) 0) S with h1 | h1
          · exact h1
          · exfalso
            have : D' x = S := h1
            linarith [h.2]
        have hDlt : D x < Δ i / 2 := by
          have := le_max_left (D x) 0
          rw [← hD'eq] at this
          linarith [h.2]
        have hcond : ∀ s ∈ Icc 1 n, ν.mean i + Δ i / 2 ≤ stackIndex k n x a s := by
          intro s hs
          have h1 : ν.maxMean - stackIndex k n x a s ≤ D x := by
            rw [hD, Finset.sup'_apply]
            exact Finset.le_sup' (fun s ↦ ν.maxMean - stackIndex k n x a s) hs
          simp only [hΔdef] at hDlt ⊢
          linarith
        have hT := pullCount_mossRun_le n x (i := i) hcond
        have hcard : ((#{s ∈ Icc 1 n | ν.mean i + Δ i / 2 ≤ stackIndex k n x i s} : ℕ) : ℝ) =
            κ i x := by
          rw [natCast_card_filter]
          refine sum_congr rfl fun s _ ↦ ?_
          simp [Set.indicator_apply]
        have hTκ : (pullCount i (mossRun n x n) : ℝ) ≤ 1 + κ i x := by
          rw [← hcard]
          exact_mod_cast hT
        have hci : c i = Δ i := by simp only [hc, h.1, ↓reduceIte]
        rw [hci]
        have : 0 ≤ (2 * D' x + δ₀) * pullCount i (mossRun n x n) :=
          mul_nonneg (by linarith [hD'0 x]) hT0
        nlinarith [hΔ0 i]
      · have hle : Δ i ≤ 2 * D' x + δ₀ := by
          rw [not_and_or] at h
          rcases h with h | h <;> linarith [hD'0 x]
        have : 0 ≤ c i * (1 + κ i x) := mul_nonneg (hc0 i) (by linarith)
        nlinarith
    calc ∑ i, Δ i * (pullCount i (mossRun n x n) : ℝ)
        ≤ ∑ i, ((2 * D' x + δ₀) * pullCount i (mossRun n x n) + c i * (1 + κ i x)) :=
          sum_le_sum fun i _ ↦ harm i
      _ = 2 * n * D' x + δ₀ * n + ∑ i, c i * (1 + κ i x) := by
          rw [sum_add_distrib, ← mul_sum]
          have : ∑ i, (pullCount i (mossRun n x n) : ℝ) = n := by
            rw [← Nat.cast_sum, sum_pullCount]
          rw [this]
          ring
  -- Measurability and integrability.
  have hTm : ∀ i, Measurable fun x : ℕ → Fin k → ℝ ↦ (pullCount i (mossRun n x n) : ℝ) :=
    fun i ↦ (measurable_of_countable Nat.cast).comp ((measurable_pullCount i).comp
      (measurable_detRun (fun t ↦ measurable_mossArm n t) n))
  have hLint : Integrable (fun x ↦ ∑ i, Δ i * (pullCount i (mossRun n x n) : ℝ))
      (UCB.stackLaw ν) :=
    integrable_finsetSum _ fun i _ ↦ ((integrable_const (n : ℝ)).mono'
      (hTm i).aestronglyMeasurable (ae_of_all _ fun x ↦ by
        rw [norm_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast pullCount_le i _)).const_mul _
  have hDm : Measurable D :=
    Finset.measurable_sup' hne fun s _ ↦ measurable_const.sub (measurable_stackIndex n a s)
  have hD'm : Measurable D' := (hDm.max measurable_const).min measurable_const
  have hD'int : Integrable D' (UCB.stackLaw ν) :=
    (integrable_const S).mono' hD'm.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [norm_of_nonneg (hD'0 x)]
      exact hD'S x)
  have hset : ∀ i s, MeasurableSet
      {x : ℕ → Fin k → ℝ | ν.mean i + Δ i / 2 ≤ stackIndex k n x i s} := fun i s ↦
    measurableSet_le measurable_const (measurable_stackIndex n i s)
  have hind : ∀ i s, Integrable (({x : ℕ → Fin k → ℝ | ν.mean i + Δ i / 2 ≤
      stackIndex k n x i s}).indicator (1 : (ℕ → Fin k → ℝ) → ℝ)) (UCB.stackLaw ν) :=
    fun i s ↦ (integrable_const (1 : ℝ)).indicator (hset i s)
  have hκint : ∀ i, Integrable (κ i) (UCB.stackLaw ν) := fun i ↦
    integrable_finsetSum _ fun s _ ↦ hind i s
  have hκE : ∀ i, ∫ x, κ i x ∂UCB.stackLaw ν = ∑ s ∈ Icc 1 n,
      (UCB.stackLaw ν).real {x | ν.mean i + Δ i / 2 ≤ stackIndex k n x i s} := fun i ↦ by
    rw [integral_finsetSum _ fun s _ ↦ hind i s]
    exact sum_congr rfl fun s _ ↦ integral_indicator_one (hset i s)
  -- The integral of the pathwise bound.
  have hR3i : ∀ i, Integrable (fun x ↦ c i * (1 + κ i x)) (UCB.stackLaw ν) := fun i ↦
    ((integrable_const 1).add (hκint i)).const_mul _
  have hR3int : Integrable (fun x ↦ ∑ i, c i * (1 + κ i x)) (UCB.stackLaw ν) :=
    integrable_finsetSum _ fun i _ ↦ hR3i i
  have hR12int : Integrable (fun x ↦ 2 * n * D' x + δ₀ * n) (UCB.stackLaw ν) :=
    (hD'int.const_mul _).add (integrable_const _)
  have hmono := integral_mono hLint (hR12int.add hR3int) hpath
  have hR3 : ∫ x, ∑ i, c i * (1 + κ i x) ∂UCB.stackLaw ν =
      ∑ i, c i * (1 + ∫ x, κ i x ∂UCB.stackLaw ν) := by
    rw [integral_finsetSum _ fun i _ ↦ hR3i i]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, integral_add (integrable_const 1) (hκint i), integral_const,
      probReal_univ, one_smul]
  simp only [Pi.add_apply] at hmono
  rw [integral_add hR12int hR3int, integral_add (hD'int.const_mul _) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul, hR3] at hmono
  -- The bound on the expected drop of the index of the optimal arm.
  have hED : ∫ x, D' x ∂UCB.stackLaw ν ≤ 2 * √(16 * ((k : ℝ) / n)) := by
    refine integral_le_two_mul_sqrt hD'int hD'0 (by positivity) fun t ht ↦ ?_
    refine (measureReal_mono (Set.ofPred_subset_ofPred.2 fun x hx ↦ ?_)
      (measure_ne_top _ _)).trans (measureReal_exists_stackIndex_le hν hk hn a ht)
    have h1 : t ≤ D x := by
      have h2 : t ≤ max (D x) 0 := hx.trans (min_le_left _ _)
      rcases le_max_iff.1 h2 with h | h
      · exact h
      · exact absurd h (not_le.2 ht)
    rw [hD, Finset.sup'_apply, Finset.le_sup'_iff] at h1
    obtain ⟨s, hs, hle⟩ := h1
    refine ⟨s, hs, ?_⟩
    rw [ha]
    linarith
  have hsq : √(16 * ((k : ℝ) / n)) = 4 * (√k / √n) := by
    rw [sqrt_mul (by norm_num), sqrt_div hkR.le, show (16 : ℝ) = 4 ^ 2 by norm_num,
      sqrt_sq (by norm_num)]
  -- The bound for each arm.
  have harm : ∀ i, c i * (1 + ∫ x, κ i x ∂UCB.stackLaw ν) ≤
      Δ i + (16 / exp 1 + 16 / 7) * (√n / √k) := by
    intro i
    have hpos : 0 ≤ (16 / exp 1 + 16 / 7) * (√n / √k) := by positivity
    by_cases h : δ₀ < Δ i
    · have hci : c i = Δ i := by simp only [hc, h, ↓reduceIte]
      have hΔpos : 0 < Δ i := hδ₀0.trans h
      have he : exp 1 ≤ n * Δ i ^ 2 / (64 * k) := by
        have h1 : 196 * ((k : ℝ) / n) < Δ i ^ 2 := by
          have h2 : δ₀ ^ 2 = 196 * ((k : ℝ) / n) := by
            rw [hδ₀, mul_pow, div_pow, sq_sqrt hkR.le, sq_sqrt hnR.le]
            norm_num
          rw [← h2]
          exact pow_lt_pow_left₀ h hδ₀0.le two_ne_zero
        have h1' : 196 * (k : ℝ) < n * Δ i ^ 2 := by
          have := mul_lt_mul_of_pos_right h1 hnR
          rwa [mul_assoc, div_mul_cancel₀ _ hnR.ne', mul_comm (Δ i ^ 2)] at this
        have h3 : (196 : ℝ) / 64 ≤ n * Δ i ^ 2 / (64 * k) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          nlinarith
        have h4 := exp_one_lt_d9
        linarith [show (2.7182818286 : ℝ) ≤ 196 / 64 by norm_num]
      have hE := sum_measureReal_le_stackIndex_le hν hk n i hΔpos he
      rw [← hκE] at hE
      have hlog := mul_log_le hk hn hΔpos (n := n)
      have h32 : 32 / Δ i ≤ 16 / 7 * (√n / √k) := by
        rw [div_le_iff₀ hΔpos]
        have : δ₀ * (16 / 7 * (√n / √k)) = 32 := by
          rw [hδ₀]
          field_simp
          norm_num
        nlinarith [mul_le_mul_of_nonneg_left h.le (by positivity : (0 : ℝ) ≤ 16 / 7 * (√n / √k))]
      rw [hci]
      calc Δ i * (1 + ∫ x, κ i x ∂UCB.stackLaw ν)
          ≤ Δ i * (1 + (64 / Δ i ^ 2 * log (n * Δ i ^ 2 / (64 * k)) + 32 / Δ i ^ 2)) :=
            mul_le_mul_of_nonneg_left (by linarith) hΔpos.le
        _ = Δ i + 64 / Δ i * log (n * Δ i ^ 2 / (64 * k)) + 32 / Δ i := by
            field_simp
            ring
        _ ≤ Δ i + (16 / exp 1 + 16 / 7) * (√n / √k) := by
            nlinarith
    · have hci : c i = 0 := by simp only [hc, h, ↓reduceIte]
      rw [hci, zero_mul]
      linarith [hΔ0 i]
  -- The total.
  have hsumarm : ∑ i, c i * (1 + ∫ x, κ i x ∂UCB.stackLaw ν) ≤
      S + k * ((16 / exp 1 + 16 / 7) * (√n / √k)) := by
    calc ∑ i, c i * (1 + ∫ x, κ i x ∂UCB.stackLaw ν)
        ≤ ∑ i, (Δ i + (16 / exp 1 + 16 / 7) * (√n / √k)) := sum_le_sum fun i _ ↦ harm i
      _ = S + k * ((16 / exp 1 + 16 / 7) * (√n / √k)) := by
          rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have he1 : 16 / exp 1 + 16 / 7 ≤ 9 := by
    have := exp_one_gt_d9
    rw [div_add_div _ _ (exp_pos 1).ne' (by norm_num), div_le_iff₀ (by positivity)]
    nlinarith
  have hkn : √((k : ℝ) * n) = √k * √n := sqrt_mul hkR.le _
  rw [hkn]
  set q := √(n : ℝ) with hqdef
  set r := √(k : ℝ) with hrdef
  have hq : 0 < q := sqrt_pos.2 hnR
  have hr : 0 < r := sqrt_pos.2 hkR
  have hnq : (n : ℝ) = q * q := (mul_self_sqrt hnR.le).symm
  have hkr : (k : ℝ) = r * r := (mul_self_sqrt hkR.le).symm
  have hA : 2 * n * (2 * (4 * (r / q))) = 16 * (r * q) := by
    rw [hnq]
    field_simp
    ring
  have hB : δ₀ * n = 14 * (r * q) := by
    rw [hδ₀, hnq]
    field_simp
  have hC : k * ((16 / exp 1 + 16 / 7) * (q / r)) = (16 / exp 1 + 16 / 7) * (r * q) := by
    rw [hkr]
    field_simp
  have hE2 : 2 * n * ∫ x, D' x ∂UCB.stackLaw ν ≤ 16 * (r * q) := by
    rw [← hA, ← hsq]
    exact mul_le_mul_of_nonneg_left hED (by positivity)
  have hkn0 : 0 ≤ r * q := by positivity
  nlinarith

end Cslib.MachineLearning.Bandit
