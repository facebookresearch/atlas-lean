/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.WaldEquation
public import MathlibExt.Probability.Statistics.SequentialAnalysis
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Independence.InfinitePi

/-!
# Arms that can be played only L times

A coupon, an advertisement or an exam question can be used only a limited number of times. New
ones can always be tried, but nobody knows how good one is before its first use. When should one
go on with the present one, and when try a new one?

**Setting.** Arms $0, 1, 2, \dots$ have real rewards $\mu_0, \mu_1, \dots$, independent with a
common law $\nu$ of finite mean. The first play of an arm shows its reward, every play of it pays
that reward, and an arm can be played at most $L \ge 1$ times. A policy makes $n$ plays; before
each play it sees the arms played and the rewards observed, and it plays an arm already tried with
fewer than $L$ plays or the next arm not yet tried. The rate $\lambda$ is the root of
$E[(\mu_0 - c) + (L - 1)\max(\mu_0 - c, 0)] = 0$.

* `Policy`: a deterministic policy, measurable in what it sees; a choice that is not allowed means
  the next arm not yet tried.
* `tried`, `plays`: the number of arms tried and the number of plays of an arm in a list of arms.
* `nextArm`: the arm played after a history.
* `armAt`: the arm of each play, for given rewards of the arms.
* `totalReward`: the total reward of the first $n$ plays.
* `gain`: $g_c(x) = (x - c) + (L - 1)\max(x - c, 0)$.
* `bestRate`: the supremum of the $c$ with $\int g_c\, d\nu \ge 0$.
* `thresholdPolicy`: play a new arm once and go on with it, up to $L$ plays, exactly when its
  reward is at least a threshold.
* `bestRate_spec`: for a law of finite mean and $L \ge 1$, $\lambda$ is the only root of
  $E\, g_c(\mu_0) = 0$; $E \mu_0 \le \lambda$, $\lambda \le 1$ for rewards at most $1$, $\lambda$
  does not decrease when $L$ grows, and $\lambda = E \mu_0$ for $L = 1$.
* `integral_totalReward_le`: for independent rewards with a common law of finite mean and $L \ge 1$,
  every deterministic policy, measurable in what it sees, earns on average at most $\lambda n$ in
  $n$ plays.
* `le_integral_totalReward_thresholdPolicy`: for independent rewards at most $1$ with a common law
  of finite mean and $L \ge 1$, the threshold policy at $\lambda$ earns on average at least
  $\lambda n - (L - 1)(1 - \lambda)$ in $n$ plays, and at least $\lambda n - (L - 1)$ for
  nonnegative rewards.
* `bestRate_uniform`: for rewards uniform on $[0, 1]$ and $L \ge 1$,
  $\lambda = \sqrt L/(\sqrt L + 1)$.

**Reading.** Keep an arm exactly when its reward is at least the best long-run rate $\lambda$, not
when it is above the mean of a new arm: for rewards at most $1$ and $n \ge 1$, together the two
bounds put the best mean reward per play of a deterministic policy between
$\lambda - (L - 1)(1 - \lambda)/n$ and $\lambda$. The rate $\lambda$ is at least the mean of a new
arm, and strictly above it for $L \ge 2$ unless the rewards are almost surely constant (not
formalized). The more often an arm can be used, the higher the threshold, or at least not lower:
$\lambda$ does not decrease when $L$ grows; for rewards uniform on $[0, 1]$ it is $1/2$ for $L = 1$,
$2/3$ for $L = 4$ and $10/11$ for $L = 100$, so with $100$ plays per arm an arm is kept only when
its reward is at least $10/11$. Repeating an arm worth $\lambda$ has zero excess reward over
$\lambda$; the threshold policy keeps it. Like a forager that leaves a patch when its intake falls
below the best long-run intake, the policy compares the present arm with the best long-run rate. The
bound for every policy is for deterministic policies; a policy that also tosses coins independently
of the rewards satisfies it too, by conditioning on its coins (not formalized). Not claimed: rewards
observed with noise, an unknown law of the rewards, arms that lose value with use, and a cost of
trying a new arm.

## References

* D. Chakrabarti, R. Kumar, F. Radlinski and E. Upfal, *Mortal Multi-Armed Bandits*, Advances in
  Neural Information Processing Systems 21 (2008) (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.Bandit.ArmsWithLimitedPlays

open MeasureTheory ProbabilityTheory Finset

/-- **A policy for arms that can each be played a limited number of times.** Arms $0, 1, 2, \dots$
are tried in this order. After $t$ plays the policy sees, for each earlier play $j < t$, the arm
played and the reward observed, and it names a natural number; this number is played when it is
an arm already tried that has been played fewer than $L$ times, and any other number means the
next arm not yet tried. The choice is a measurable function of what the policy sees.

Source: introduced here. -/
structure Policy where
  /-- The arm chosen after `t` plays, from the arms played and the rewards observed. -/
  choose : (t : ℕ) → (Fin t → ℕ × ℝ) → ℕ
  /-- The choice is a measurable function of the history. -/
  measurable_choose : ∀ t, Measurable (choose t)

/-- **The number of arms tried.** For natural numbers $h_0, \dots, h_{t-1}$, the value is
$\max_{j < t} (h_j + 1)$, and $0$ for $t = 0$. When the $h_j$ are the arms of $t$ plays and arms
are tried in the order $0, 1, 2, \dots$, it is the number of distinct arms played.

Source: introduced here. -/
def tried {t : ℕ} (h : Fin t → ℕ) : ℕ :=
  univ.sup fun j => h j + 1

/-- **The number of plays of an arm.** For natural numbers $h_0, \dots, h_{t-1}$ and a natural
number $a$, the number of $j < t$ with $h_j = a$.

Source: introduced here. -/
def plays {t : ℕ} (h : Fin t → ℕ) (a : ℕ) : ℕ :=
  #{j | h j = a}

/-- **The arm played after a history.** Let $L$ be a natural number, and let a policy name a natural
number after every history of arms played and rewards observed. After $t$ plays with the arms
$h_0, \dots, h_{t-1}$, let $k = \max_{j < t}(h_j + 1)$ ($0$ for $t = 0$) be the number of arms
tried, and let $a$ be the number the policy names. The next arm is $a$ when $a < k$ and $a$ has been
played fewer than $L$ times, and the new arm $k$ otherwise.

Source: introduced here. -/
def nextArm (L : ℕ) (π : Policy) (t : ℕ) (h : Fin t → ℕ × ℝ) : ℕ :=
  if π.choose t h < tried (fun j => (h j).1) ∧ plays (fun j => (h j).1) (π.choose t h) < L then
    π.choose t h
  else tried (fun j => (h j).1)

/-- **The arm of each play.** Let $L$ be a natural number, let a policy name a natural number after
every history of arms played and rewards observed, and let the arms $0, 1, 2, \dots$ have the real
rewards $\mu_0, \mu_1, \dots$. The plays are numbered $0, 1, 2, \dots$. After the plays
$0, \dots, t - 1$, with their arms and their rewards, the arm of play $t$ is the number the policy
names when this is an arm already tried with fewer than $L$ plays, and the next arm not yet tried
otherwise.

Source: introduced here. -/
def armAt (L : ℕ) (π : Policy) (μ : ℕ → ℝ) (t : ℕ) : ℕ :=
  nextArm L π t fun j : Fin t => (armAt L π μ j, μ (armAt L π μ j))
decreasing_by exact j.isLt

/-- **The total reward of the first plays.** Let $L$ be a natural number, let a policy name a
natural number after every history of arms played and rewards observed, let the arms have the real
rewards $\mu_0, \mu_1, \dots$, and let $n$ be a number of plays. The value is
$\sum_{t < n} \mu_{a_t}$, where $a_t$, the arm of play $t$, is the number the policy names after the
plays $0, \dots, t - 1$ when this is an arm already tried with fewer than $L$ plays, and the next
arm not yet tried otherwise.

Source: introduced here. -/
def totalReward (L : ℕ) (π : Policy) (μ : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ t ∈ range n, μ (armAt L π μ t)

/-- **The gain of an arm against a rate.** For a natural number $L$ and real numbers $c$ and $x$,

$$g_c(x) = (x - c) + (L - 1) \max(x - c, 0).$$

For $L \ge 1$ it is the total of $x - c$ over the plays of an arm with reward $x$ that is played
once when $x < c$ and $L$ times when $x \ge c$.

Source: introduced here. -/
def gain (L : ℕ) (c x : ℝ) : ℝ :=
  (x - c) + ((L : ℝ) - 1) * max (x - c) 0

/-- **The best long-run rate.** For a measure $\nu$ on the real numbers and a natural number $L$,
the value is the supremum of the set of real numbers $c$ with $\int g_c(x)\, d\nu(x) \ge 0$, where
$g_c(x) = (x - c) + (L - 1)\max(x - c, 0)$; the supremum of a set that is empty or not bounded
above is taken to be $0$, and so is an integral of a function that is not integrable.

Source: introduced here. -/
noncomputable def bestRate (ν : Measure ℝ) (L : ℕ) : ℝ :=
  sSup {c | 0 ≤ ∫ x, gain L c x ∂ν}

/-- **The threshold policy.** For a real number $c$: the first play takes a new arm; after
$t \ge 1$ plays, play again the arm of the last play when its observed reward is at least $c$, and
take a new arm otherwise. An arm played again is replaced by a new arm once it has been played
$L$ times.

Source: introduced here. -/
noncomputable def thresholdPolicy (c : ℝ) : Policy where
  choose t h := if ht : t = 0 then 0 else
    if c ≤ (h ⟨t - 1, by omega⟩).2 then (h ⟨t - 1, by omega⟩).1 else tried (fun j => (h j).1)
  measurable_choose t := by
    by_cases ht : t = 0
    · subst ht
      exact measurable_const
    · simp only [ht, ↓reduceDIte]
      exact Measurable.ite (measurableSet_le measurable_const
          (measurable_snd.comp (measurable_pi_apply _)))
        (measurable_fst.comp (measurable_pi_apply _))
        ((measurable_of_countable (tried (t := t))).comp
          (Measurable.of_eval fun j => measurable_fst.comp (measurable_pi_apply j)))

-- The gain is continuous in the reward.
private theorem continuous_gain (L : ℕ) (c : ℝ) : Continuous (gain L c) := by
  unfold gain
  fun_prop

-- The gain of an integrable reward is integrable.
private theorem integrable_gain {ν : Measure ℝ} [IsFiniteMeasure ν] (hν : Integrable id ν)
    {L : ℕ} (hL : 1 ≤ L) (c : ℝ) : Integrable (gain L c) ν := by
  refine Integrable.mono' ((hν.norm.add (integrable_const |c|)).const_mul (L : ℝ))
    (continuous_gain L c).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  simp only [Real.norm_eq_abs, id, Pi.add_apply]
  unfold gain
  have h1 : |max (x - c) 0| ≤ |x - c| := by
    rcases le_total (x - c) 0 with h | h
    · rw [max_eq_right h]; simp
    · rw [max_eq_left h]
  have h2 : |x - c| ≤ |x| + |c| := abs_sub _ _
  calc |x - c + ((L : ℝ) - 1) * max (x - c) 0| ≤ |x - c| + ((L : ℝ) - 1) * |max (x - c) 0| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (L : ℝ) - 1 by linarith)]
    _ ≤ |x - c| + ((L : ℝ) - 1) * |x - c| := by
        gcongr
    _ = L * |x - c| := by ring
    _ ≤ L * (|x| + |c|) := by gcongr

-- A larger rate lowers the gain by at least the difference.
private theorem gain_le_of_le {L : ℕ} (hL : 1 ≤ L) {c c' : ℝ} (h : c ≤ c') (x : ℝ) :
    gain L c' x ≤ gain L c x - (c' - c) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL' : (0 : ℝ) ≤ L - 1 := by linarith
  unfold gain
  have : max (x - c') 0 ≤ max (x - c) 0 := max_le_max (by linarith) le_rfl
  nlinarith

-- The gain moves by at most `L` times the change of the rate.
private theorem abs_gain_diff_le {L : ℕ} (hL : 1 ≤ L) (c c' x : ℝ) :
    |gain L c x - gain L c' x| ≤ L * |c - c'| := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  unfold gain
  have hm : |max (x - c) 0 - max (x - c') 0| ≤ |c - c'| := by
    have := abs_max_sub_max_le_abs (x - c) (x - c') 0
    rwa [show x - c - (x - c') = c' - c by ring, abs_sub_comm c' c] at this
  calc |x - c + ((L : ℝ) - 1) * max (x - c) 0 - (x - c' + ((L : ℝ) - 1) * max (x - c') 0)|
      = |(c' - c) + ((L : ℝ) - 1) * (max (x - c) 0 - max (x - c') 0)| := by ring_nf
    _ ≤ |c' - c| + ((L : ℝ) - 1) * |max (x - c) 0 - max (x - c') 0| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (L : ℝ) - 1 by linarith)]
    _ ≤ |c - c'| + ((L : ℝ) - 1) * |c - c'| := by
        rw [abs_sub_comm]
        gcongr
    _ = L * |c - c'| := by ring

-- A larger rate lowers the mean gain by at least the difference.
private theorem integral_gain_le_of_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : Integrable id ν) {L : ℕ} (hL : 1 ≤ L) {c c' : ℝ} (h : c ≤ c') :
    ∫ x, gain L c' x ∂ν ≤ ∫ x, gain L c x ∂ν - (c' - c) := by
  have hint : Integrable (fun x => gain L c x - (c' - c)) ν :=
    (integrable_gain hν hL c).sub (integrable_const _)
  have := integral_mono (integrable_gain hν hL c') hint (fun x => gain_le_of_le hL h x)
  rwa [integral_sub (integrable_gain hν hL c) (integrable_const _), integral_const,
    probReal_univ, one_smul] at this

-- The mean gain at the mean reward is nonnegative.
private theorem integral_gain_mean_nonneg {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : Integrable id ν) {L : ℕ} (hL : 1 ≤ L) : 0 ≤ ∫ x, gain L (∫ y, y ∂ν) x ∂ν := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hν' : Integrable (fun x : ℝ => x) ν := hν
  have hint : Integrable (fun x => x - ∫ y, y ∂ν) ν := hν'.sub (integrable_const _)
  have := integral_mono hint (integrable_gain hν hL (∫ y, y ∂ν)) fun x => by
    simp only [gain]
    nlinarith [le_max_right (x - ∫ y, y ∂ν) 0]
  rw [integral_sub hν' (integrable_const _), integral_const, probReal_univ, one_smul,
    sub_self] at this
  exact this

-- The rate equation has exactly one root, below which the mean gain is nonnegative.
private theorem bestRate_char {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : Integrable id ν)
    {L : ℕ} (hL : 1 ≤ L) :
    (∀ c, 0 ≤ ∫ x, gain L c x ∂ν ↔ c ≤ bestRate ν L) ∧ ∫ x, gain L (bestRate ν L) x ∂ν = 0 := by
  set F := fun c => ∫ x, gain L c x ∂ν with hF
  have hanti : ∀ c c', c ≤ c' → F c' ≤ F c - (c' - c) := fun c c' h =>
    integral_gain_le_of_le hν hL h
  have hcont : Continuous F := by
    refine (LipschitzWith.of_dist_le_mul (K := (L : NNReal)) fun c c' => ?_).continuous
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_natCast, ← integral_sub (integrable_gain hν hL c)
      (integrable_gain hν hL c')]
    calc |∫ x, (gain L c x - gain L c' x) ∂ν| ≤ ∫ x, |gain L c x - gain L c' x| ∂ν :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _, (L : ℝ) * |c - c'| ∂ν := integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun _ => abs_nonneg _) (integrable_const _)
          (Filter.Eventually.of_forall fun x => abs_gain_diff_le hL c c' x)
      _ = L * |c - c'| := by simp
  set m := ∫ x, x ∂ν
  have hm : 0 ≤ F m := integral_gain_mean_nonneg hν hL
  have hb : F (m + F m) ≤ 0 := by
    have := hanti m (m + F m) (by linarith)
    linarith
  obtain ⟨r, hr, hFr⟩ : ∃ r ∈ Set.Icc m (m + F m), F r = 0 := by
    have := intermediate_value_Icc' (show m ≤ m + F m by linarith) hcont.continuousOn
    exact this ⟨hb, hm⟩
  have hset : {c | 0 ≤ F c} = Set.Iic r := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_Iic]
    constructor
    · intro hc
      by_contra hlt
      push Not at hlt
      have := hanti r c hlt.le
      linarith
    · intro hc
      have := hanti c r hc
      linarith
  have hbr : bestRate ν L = r := by
    change sSup {c | 0 ≤ F c} = r
    rw [hset, csSup_Iic]
  refine ⟨fun c => ?_, ?_⟩
  · rw [hbr]
    exact Set.ext_iff.1 hset c
  · rw [hbr]
    exact hFr

/-- **For a law of finite mean and $L \ge 1$, the equation
$E[(X - c) + (L - 1)\max(X - c, 0)] = 0$ has exactly one root $\lambda$; it satisfies
$E X \le \lambda$, $\lambda \le 1$ when $X \le 1$ almost surely, $\lambda$ does not decrease when
$L$ grows, and $\lambda = E X$ for $L = 1$.** Let $\nu$ be a probability measure on the real
numbers with $\int |x|\, d\nu(x) < \infty$, let $X$ have the law $\nu$, let $L \ge 1$ be an
integer, let $g^L_c(x) = (x - c) + (L - 1)\max(x - c, 0)$, and let $\lambda_L$ be the supremum
of the real numbers $c$ with $E\, g^L_c(X) \ge 0$. Then

1. $E\, g^L_{\lambda_L}(X) = 0$;
2. for every real number $c$, $E\, g^L_c(X) = 0$ exactly when $c = \lambda_L$;
3. $E X \le \lambda_L$;
4. if $X \le 1$ almost surely, then $\lambda_L \le 1$;
5. $\lambda_L \le \lambda_{L'}$ for every integer $L' \ge L$;
6. $\lambda_1 = E X$.

Source: derived here. -/
theorem bestRate_spec (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : Integrable id ν) {L : ℕ}
    (hL : 1 ≤ L) :
    ∫ x, gain L (bestRate ν L) x ∂ν = 0 ∧
    (∀ c, ∫ x, gain L c x ∂ν = 0 ↔ c = bestRate ν L) ∧
    ∫ x, x ∂ν ≤ bestRate ν L ∧
    ((∀ᵐ x ∂ν, x ≤ 1) → bestRate ν L ≤ 1) ∧
    (∀ L', L ≤ L' → bestRate ν L ≤ bestRate ν L') ∧
    bestRate ν 1 = ∫ x, x ∂ν := by
  obtain ⟨hchar, hroot⟩ := bestRate_char hν hL
  set b := bestRate ν L
  have hiff : ∀ c, ∫ x, gain L c x ∂ν = 0 ↔ c = b := by
    intro c
    constructor
    · intro hc
      have hcb : c ≤ b := (hchar c).1 hc.ge
      by_contra hne
      have hlt : c < b := lt_of_le_of_ne hcb hne
      have := integral_gain_le_of_le hν hL hlt.le
      rw [hc, hroot] at this
      linarith
    · rintro rfl
      exact hroot
  have hmean : ∀ c, ∫ x, gain 1 c x ∂ν = ∫ x, x ∂ν - c := by
    intro c
    have hν' : Integrable (fun x : ℝ => x) ν := hν
    simp only [gain, Nat.cast_one, sub_self, zero_mul, add_zero]
    rw [integral_sub hν' (integrable_const c)]
    simp
  refine ⟨hroot, hiff, ?_, fun h1 => ?_, fun L' hLL' => ?_, ?_⟩
  · exact (hchar _).1 (integral_gain_mean_nonneg hν hL)
  · by_contra hgt
    push Not at hgt
    have hν' : Integrable (fun x : ℝ => x) ν := hν
    have h1' : ∫ x, gain L 1 x ∂ν = ∫ x, x ∂ν - 1 := by
      rw [show ∫ x, gain L 1 x ∂ν = ∫ x, (x - 1) ∂ν from integral_congr_ae (by
        filter_upwards [h1] with x hx
        simp [gain, max_eq_right (by linarith : x - 1 ≤ 0)])]
      rw [integral_sub hν' (integrable_const (1 : ℝ))]
      simp
    have hm1 : ∫ x, x ∂ν ≤ 1 := by
      have := integral_mono_ae hν' (integrable_const (1 : ℝ)) h1
      simpa using this
    have := integral_gain_le_of_le hν hL hgt.le
    rw [hroot, h1'] at this
    linarith
  · obtain ⟨hchar', -⟩ := bestRate_char hν (hL.trans hLL')
    refine (hchar' b).1 ?_
    rw [← hroot]
    refine integral_mono (integrable_gain hν hL b) (integrable_gain hν (hL.trans hLL') b)
      fun x => ?_
    have : ((L : ℝ) - 1) ≤ (L' : ℝ) - 1 := by
      have : (L : ℝ) ≤ L' := by exact_mod_cast hLL'
      linarith
    simp only [gain]
    nlinarith [le_max_right (x - b) 0]
  · obtain ⟨-, hroot1⟩ := bestRate_char hν le_rfl
    rw [hmean] at hroot1
    linarith

/-! ### The run of a policy -/

-- The number of arms tried in the first `t` plays.
private def triedAt (L : ℕ) (π : Policy) (μ : ℕ → ℝ) (t : ℕ) : ℕ :=
  (range t).sup fun j => armAt L π μ j + 1

-- The number of plays of the arm `a` among the first `t` plays.
private def playsAt (L : ℕ) (π : Policy) (μ : ℕ → ℝ) (t a : ℕ) : ℕ :=
  #{j ∈ range t | armAt L π μ j = a}

-- The number of arms tried, read off a prefix.
private theorem tried_prefix (f : ℕ → ℕ) (t : ℕ) :
    tried (fun j : Fin t => f j) = (range t).sup fun j => f j + 1 :=
  le_antisymm (Finset.sup_le fun j _ => Finset.le_sup (f := fun j => f j + 1) (mem_range.2 j.2))
    (Finset.sup_le fun j hj => Finset.le_sup (f := fun j : Fin t => f j + 1)
      (mem_univ ⟨j, mem_range.1 hj⟩))

-- The number of plays of an arm, read off a prefix.
private theorem plays_prefix (f : ℕ → ℕ) (t a : ℕ) :
    plays (fun j : Fin t => f j) a = #{j ∈ range t | f j = a} := by
  rw [plays, card_filter, card_filter]
  exact Fin.sum_univ_eq_sum_range (fun j => if f j = a then 1 else 0) t

-- The arm of play `t`: an arm tried before with fewer than `L` plays, or the next new arm.
private theorem armAt_cases (L : ℕ) (π : Policy) (μ : ℕ → ℝ) (t : ℕ) :
    (armAt L π μ t < triedAt L π μ t ∧ playsAt L π μ t (armAt L π μ t) < L) ∨
      armAt L π μ t = triedAt L π μ t := by
  have h := armAt.eq_1 L π μ t
  have h1 : tried (fun j : Fin t => armAt L π μ j) = triedAt L π μ t :=
    tried_prefix (fun j => armAt L π μ j) t
  have h2 := plays_prefix (fun j => armAt L π μ j) t
  rw [nextArm] at h
  simp only at h
  rw [h1, h2] at h
  split_ifs at h with hc
  · left
    rw [h]
    exact hc
  · right
    exact h

-- The number of arms tried grows by one exactly at a new arm.
private theorem triedAt_succ (L : ℕ) (π : Policy) (μ : ℕ → ℝ) (t : ℕ) :
    triedAt L π μ (t + 1) = max (triedAt L π μ t) (armAt L π μ t + 1) := by
  rw [triedAt, triedAt, range_add_one, sup_insert, max_comm]

-- The plays of an arm grow by one exactly when it is played.
private theorem playsAt_succ (L : ℕ) (π : Policy) (μ : ℕ → ℝ) (t a : ℕ) :
    playsAt L π μ (t + 1) a = playsAt L π μ t a + if armAt L π μ t = a then 1 else 0 := by
  rw [playsAt, playsAt, range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · rfl

-- The invariants of a run: few arms tried, at most `L` plays per arm, and exactly the arms tried
-- have been played.
private theorem run_invariant (L : ℕ) (hL : 1 ≤ L) (π : Policy) (μ : ℕ → ℝ) (t : ℕ) :
    triedAt L π μ t ≤ t ∧ (∀ a, playsAt L π μ t a ≤ L) ∧
      ∀ a, (0 < playsAt L π μ t a ↔ a < triedAt L π μ t) := by
  induction t with
  | zero => simp [triedAt, playsAt]
  | succ t ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [triedAt_succ]
    rcases armAt_cases L π μ t with ⟨ha, hp⟩ | ha
    · rw [max_eq_left (by omega)]
      refine ⟨by omega, fun a => ?_, fun a => ?_⟩
      · rw [playsAt_succ]
        split_ifs with h
        · subst h; omega
        · simpa using h2 a
      · rw [playsAt_succ, ← h3 a]
        split_ifs with h
        · subst h
          have := (h3 _).2 ha
          omega
        · simp
    · rw [max_eq_right (by omega)]
      have h0 : playsAt L π μ t (triedAt L π μ t) = 0 := by
        by_contra hne
        have := (h3 _).1 (Nat.pos_of_ne_zero hne)
        omega
      refine ⟨by omega, fun a => ?_, fun a => ?_⟩
      · rw [playsAt_succ]
        split_ifs with h
        · rw [← h, ha, h0]; omega
        · simpa using h2 a
      · rw [playsAt_succ, ha]
        split_ifs with h
        · subst h
          rw [h0]
          omega
        · rw [add_zero, h3 a]
          omega

-- Every arm of the first `n` plays is below `n`.
private theorem armAt_lt (L : ℕ) (hL : 1 ≤ L) (π : Policy) (μ : ℕ → ℝ) {t n : ℕ}
    (ht : t < n) : armAt L π μ t < n := by
  have := (run_invariant L hL π μ t).1
  rcases armAt_cases L π μ t with ⟨ha, -⟩ | ha <;> omega

-- The number of arms tried is at most the number of plays.
private theorem triedAt_le (L : ℕ) (hL : 1 ≤ L) (π : Policy) (μ : ℕ → ℝ) (n : ℕ) :
    triedAt L π μ n ≤ n :=
  (run_invariant L hL π μ n).1

-- The total reward groups by arm.
private theorem totalReward_eq_sum (L : ℕ) (hL : 1 ≤ L) (π : Policy) (μ : ℕ → ℝ) (n : ℕ) :
    totalReward L π μ n = ∑ a ∈ range n, μ a * playsAt L π μ n a := by
  rw [totalReward, ← sum_fiberwise_of_maps_to (g := armAt L π μ) (t := range n)
    fun t ht => mem_range.2 (armAt_lt L hL π μ (mem_range.1 ht))]
  refine sum_congr rfl fun a _ => ?_
  rw [playsAt, sum_congr rfl fun t ht => by rw [(mem_filter.1 ht).2], sum_const, nsmul_eq_mul,
    mul_comm]

-- The plays of the arms add up to the number of plays.
private theorem sum_playsAt (L : ℕ) (hL : 1 ≤ L) (π : Policy) (μ : ℕ → ℝ) (n : ℕ) :
    ∑ a ∈ range n, (playsAt L π μ n a : ℝ) = n := by
  have := card_eq_sum_card_fiberwise (f := armAt L π μ) (s := range n) (t := range n)
    fun t ht => mem_range.2 (armAt_lt L hL π μ (mem_range.1 ht))
  rw [card_range] at this
  exact_mod_cast this.symm

-- A run gains at most the gains of the arms tried, compared with `c` per play.
private theorem totalReward_le_sum_gain (L : ℕ) (hL : 1 ≤ L) (π : Policy) (μ : ℕ → ℝ) (n : ℕ)
    (c : ℝ) : totalReward L π μ n ≤
      c * n + ∑ a ∈ range (triedAt L π μ n), gain L c (μ a) := by
  obtain ⟨-, h2, h3⟩ := run_invariant L hL π μ n
  have hk := triedAt_le L hL π μ n
  have hsplit : ∑ a ∈ range (triedAt L π μ n), gain L c (μ a) =
      ∑ a ∈ range n, if a < triedAt L π μ n then gain L c (μ a) else 0 := by
    rw [sum_ite, sum_const_zero, add_zero]
    congr 1
    ext a
    simp only [mem_range, mem_filter]
    omega
  rw [hsplit, totalReward_eq_sum L hL, ← sum_playsAt L hL π μ n, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hpL : (playsAt L π μ n a : ℝ) ≤ L := by exact_mod_cast h2 a
  split_ifs with ha
  · have hp1 : (1 : ℝ) ≤ playsAt L π μ n a := by exact_mod_cast (h3 a).2 ha
    simp only [gain]
    rcases le_total c (μ a) with h | h
    · rw [max_eq_left (by linarith)]
      nlinarith
    · rw [max_eq_right (by linarith)]
      nlinarith
  · have : playsAt L π μ n a = 0 := by
      by_contra hne
      exact ha ((h3 a).1 (Nat.pos_of_ne_zero hne))
    rw [this]
    simp

-- Two reward sequences that agree below `k` give the same run as long as fewer than `k + 1` arms
-- are tried.
private theorem armAt_congr (L : ℕ) (π : Policy) {μ μ' : ℕ → ℝ} {k : ℕ}
    (h : ∀ j < k, μ j = μ' j) :
    ∀ t, triedAt L π μ t ≤ k → ∀ j < t, armAt L π μ j = armAt L π μ' j := by
  intro t
  induction t with
  | zero => intro _ j hj; omega
  | succ t ih =>
    intro ht j hj
    have ht' : triedAt L π μ t ≤ k := by
      rw [triedAt_succ] at ht
      omega
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact ih ht' j hj
    · rw [armAt.eq_1 L π μ j, armAt.eq_1 L π μ' j]
      congr 1
      funext i
      have hi : armAt L π μ i = armAt L π μ' i := ih ht' i i.2
      have hlt : armAt L π μ i < k := by
        have : armAt L π μ i + 1 ≤ triedAt L π μ j :=
          Finset.le_sup (f := fun i => armAt L π μ i + 1) (mem_range.2 i.2)
        omega
      rw [← hi, h _ hlt]

-- The number of arms tried, once at most `k`, is the same for sequences agreeing below `k`.
private theorem triedAt_congr (L : ℕ) (π : Policy) {μ μ' : ℕ → ℝ} {k : ℕ}
    (h : ∀ j < k, μ j = μ' j) {n : ℕ} (hn : triedAt L π μ n ≤ k) :
    triedAt L π μ' n = triedAt L π μ n := by
  unfold triedAt
  exact Finset.sup_congr rfl fun j hj => by rw [armAt_congr L π h n hn j (mem_range.1 hj)]

-- The run is measurable in the rewards.
private theorem measurable_armAt (L : ℕ) (π : Policy) (t : ℕ) :
    Measurable fun μ : ℕ → ℝ => armAt L π μ t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    have hhist : Measurable fun μ : ℕ → ℝ =>
        fun j : Fin t => (armAt L π μ j, μ (armAt L π μ j)) := by
      refine Measurable.of_eval fun j => (ih j j.2).prodMk ?_
      have hev : Measurable fun p : (ℕ → ℝ) × ℕ => p.1 p.2 :=
        measurable_from_prod_countable_left fun a => measurable_pi_apply a
      exact hev.comp (measurable_id.prodMk (ih j j.2))
    have hnext : Measurable (nextArm L π t) := by
      have hG : Measurable fun p : ℕ × (Fin t → ℕ) =>
          if p.1 < tried p.2 ∧ plays p.2 p.1 < L then p.1 else tried p.2 :=
        measurable_of_countable _
      exact hG.comp ((π.measurable_choose t).prodMk
        (Measurable.of_eval fun j => measurable_fst.comp (measurable_pi_apply j)))
    have : (fun μ : ℕ → ℝ => armAt L π μ t) =
        fun μ => nextArm L π t fun j : Fin t => (armAt L π μ j, μ (armAt L π μ j)) := by
      funext μ
      exact armAt.eq_1 L π μ t
    rw [this]
    exact hnext.comp hhist

-- The number of arms tried is measurable in the rewards.
private theorem measurable_triedAt (L : ℕ) (π : Policy) (n : ℕ) :
    Measurable fun μ : ℕ → ℝ => triedAt L π μ n := by
  have : (fun μ : ℕ → ℝ => triedAt L π μ n) =
      fun μ => tried fun j : Fin n => armAt L π μ j := by
    funext μ
    exact (tried_prefix (fun j => armAt L π μ j) n).symm
  rw [this]
  exact (measurable_of_countable (tried (t := n))).comp
    (Measurable.of_eval fun j => measurable_armAt L π j)

-- The reward of a play is measurable in the rewards.
private theorem measurable_reward_armAt (L : ℕ) (π : Policy) (t : ℕ) :
    Measurable fun μ : ℕ → ℝ => μ (armAt L π μ t) := by
  have hev : Measurable fun p : (ℕ → ℝ) × ℕ => p.1 p.2 :=
    measurable_from_prod_countable_left fun a => measurable_pi_apply a
  exact hev.comp (measurable_id.prodMk (measurable_armAt L π t))

-- The number of arms tried is a stopping time of the observations.
private theorem isStoppingTime_triedAt (L : ℕ) (π : Policy) (n : ℕ) :
    IsStoppingTime (observationFiltration ℝ) fun μ => (triedAt L π μ n : WithTop ℕ) := by
  intro k
  have hset : {μ : ℕ → ℝ | (triedAt L π μ n : WithTop ℕ) ≤ k} =
      (fun μ : ℕ → ℝ => fun j => if j < k then μ j else 0) ⁻¹'
        ((fun μ : ℕ → ℝ => triedAt L π μ n) ⁻¹' Set.Iic k) := by
    ext μ
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic, Nat.cast_le]
    have hagree : ∀ j < k, μ j = (fun j => if j < k then μ j else 0) j := fun j hj => by
      simp [hj]
    have hagree' : ∀ j < k, (fun j => if j < k then μ j else 0) j = μ j := fun j hj => by
      simp [hj]
    constructor
    · intro h
      rw [triedAt_congr L π hagree h]
      exact h
    · intro h
      rw [triedAt_congr L π hagree' h]
      exact h
  change MeasurableSet[(observationFiltration ℝ) k]
    {μ : ℕ → ℝ | (triedAt L π μ n : WithTop ℕ) ≤ k}
  rw [hset]
  -- the cut sequence is a measurable function of the first `k` coordinates
  have hext : Measurable fun x : (range k) → ℝ =>
      fun j : ℕ => if h : j < k then x ⟨j, mem_range.2 h⟩ else 0 := by
    refine Measurable.of_eval fun j => ?_
    by_cases hj : j < k
    · simp only [hj, ↓reduceDIte]
      exact measurable_pi_apply _
    · simp only [hj, ↓reduceDIte]
      exact measurable_const
  have hcomp : (fun μ : ℕ → ℝ => fun j => if j < k then μ j else 0) =
      (fun x : (range k) → ℝ => fun j : ℕ => if h : j < k then x ⟨j, mem_range.2 h⟩ else 0) ∘
        (range k).restrict := by
    funext μ j
    by_cases hj : j < k <;> simp [hj]
  rw [hcomp]
  exact (hext.comp (comap_measurable _)) ((measurable_triedAt L π n) measurableSet_Iic)

-- Each reward is independent of the observations of the earlier arms.
private theorem indep_gain_observation (ν : Measure ℝ) [IsProbabilityMeasure ν] (L : ℕ)
    (c : ℝ) (k : ℕ) :
    Indep (MeasurableSpace.comap (fun μ : ℕ → ℝ => gain L c (μ k)) inferInstance)
      ((observationFiltration ℝ) k) (Measure.infinitePi fun _ => ν) := by
  have hiInd := iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ => id)
    (fun _ => measurable_id)
  have h := hiInd.indepFun_finset {k} (range k) (by simp) (fun i => measurable_pi_apply i)
  rw [IndepFun_iff_Indep] at h
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left h ?_) le_rfl
  have hX : (fun μ : ℕ → ℝ => gain L c (μ k)) =
      (fun x : ({k} : Finset ℕ) → ℝ => gain L c (x ⟨k, mem_singleton_self k⟩)) ∘
        fun μ (i : ({k} : Finset ℕ)) => id (μ i) := rfl
  rw [hX]
  exact (((continuous_gain L c).measurable.comp (measurable_pi_apply _)).comp
    (comap_measurable _)).comap_le

-- Wald's equation for the gains of the arms tried.
private theorem integral_sum_gain (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : Integrable id ν)
    {L : ℕ} (hL : 1 ≤ L) (π : Policy) (n : ℕ) (c : ℝ) :
    Integrable (fun μ : ℕ → ℝ => ∑ a ∈ range (triedAt L π μ n), gain L c (μ a))
      (Measure.infinitePi fun _ => ν) ∧
    ∫ μ, ∑ a ∈ range (triedAt L π μ n), gain L c (μ a) ∂(Measure.infinitePi fun _ => ν) =
      (∫ x, gain L c x ∂ν) * ∫ μ, (triedAt L π μ n : ℝ) ∂(Measure.infinitePi fun _ => ν) := by
  set P := Measure.infinitePi fun _ : ℕ => ν
  have hiid : ∀ i j, IdentDistrib (fun μ : ℕ → ℝ => gain L c (μ i))
      (fun μ : ℕ → ℝ => gain L c (μ j)) P P := fun i j =>
    (show IdentDistrib (fun μ : ℕ → ℝ => μ i) (fun μ : ℕ → ℝ => μ j) P P from
      ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply j).aemeasurable, by
        rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]⟩).comp
      (continuous_gain L c).measurable
  have hint0 : Integrable (fun μ : ℕ → ℝ => gain L c (μ 0)) P :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) 0).integrable_comp_of_integrable
      (g := gain L c) (integrable_gain hν hL c)
  have hT : Integrable (fun μ : ℕ → ℝ => (triedAt L π μ n : ℝ)) P :=
    Integrable.of_bound ((measurable_from_nat.comp (measurable_triedAt L π n)).aestronglyMeasurable)
      n (Filter.Eventually.of_forall fun μ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast triedAt_le L hL π μ n)
  have hstop := isStoppingTime_triedAt L π n
  have hind := indep_gain_observation ν L c
  refine ⟨wald_integrable_stopped_sum hiid hint0 hstop hind hT, ?_⟩
  rw [wald_equation hiid hint0 hstop hind hT]
  congr 1
  rw [← integral_map (measurable_pi_apply 0).aemeasurable
    (continuous_gain L c).aestronglyMeasurable, Measure.infinitePi_map_eval]

-- The total reward is integrable.
private theorem integrable_totalReward (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : Integrable id ν) {L : ℕ} (hL : 1 ≤ L) (π : Policy) (n : ℕ) :
    Integrable (fun μ => totalReward L π μ n) (Measure.infinitePi fun _ => ν) := by
  have hcoord : ∀ a, Integrable (fun μ : ℕ → ℝ => μ a) (Measure.infinitePi fun _ => ν) :=
    fun a => (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) a).integrable_comp_of_integrable
      (g := id) hν
  refine integrable_finsetSum _ fun t ht => ?_
  refine Integrable.mono' (integrable_finsetSum (range n) fun a _ => (hcoord a).abs)
    (measurable_reward_armAt L π t).aestronglyMeasurable (Filter.Eventually.of_forall fun μ => ?_)
  rw [Real.norm_eq_abs]
  exact single_le_sum (f := fun a => |μ a|) (fun a _ => abs_nonneg _)
    (mem_range.2 (armAt_lt L hL π μ (mem_range.1 ht)))

/-- **For independent rewards with a common law of finite mean and $L \ge 1$, every deterministic
policy, measurable in what it sees, that plays each arm at most $L$ times earns on average at most
$\lambda n$ in $n$ plays, where $\lambda$ is the only root of
$E[(X - c) + (L - 1)\max(X - c, 0)] = 0$.** Let $\nu$ be a probability measure on the real numbers
with $\int |x|\, d\nu(x) < \infty$, let the rewards $\mu_0, \mu_1, \dots$ of the arms
$0, 1, 2, \dots$ be independent with the law $\nu$, and let $L \ge 1$ be an integer. Consider a
deterministic policy that, before each play, sees the arms played and the rewards observed so far,
and plays either an arm already tried that has been played fewer than $L$ times or the next arm not
yet tried, the arms being tried in the order $0, 1, 2, \dots$; its choice is a measurable function
of what it sees. Let $\lambda$ be the only real number $c$ with
$E[(\mu_0 - c) + (L - 1)\max(\mu_0 - c, 0)] = 0$. Then for every number $n$ of plays, the expected
total reward of the first $n$ plays is at most $\lambda n$.

Source: derived here. Background: D. Chakrabarti, R. Kumar, F. Radlinski and E. Upfal, *Mortal
Multi-Armed Bandits*, Advances in Neural Information Processing Systems 21 (2008) (not read;
unverified). -/
theorem integral_totalReward_le (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : Integrable id ν)
    {L : ℕ} (hL : 1 ≤ L) (π : Policy) (n : ℕ) :
    ∫ μ, totalReward L π μ n ∂(Measure.infinitePi fun _ => ν) ≤ bestRate ν L * n := by
  obtain ⟨hint, hwald⟩ := integral_sum_gain ν hν hL π n (bestRate ν L)
  have hroot := (bestRate_spec ν hν hL).1
  calc ∫ μ, totalReward L π μ n ∂(Measure.infinitePi fun _ => ν)
      ≤ ∫ μ, (bestRate ν L * n + ∑ a ∈ range (triedAt L π μ n), gain L (bestRate ν L) (μ a))
          ∂(Measure.infinitePi fun _ => ν) :=
        integral_mono (integrable_totalReward ν hν hL π n) ((integrable_const _).add hint)
          fun μ => totalReward_le_sum_gain L hL π μ n _
    _ = bestRate ν L * n := by
        rw [integral_add (integrable_const _) hint, hwald, hroot]
        simp

-- The first play is the first arm.
private theorem armAt_zero (L : ℕ) (π : Policy) (μ : ℕ → ℝ) : armAt L π μ 0 = 0 := by
  rcases armAt_cases L π μ 0 with ⟨h, -⟩ | h
  · simp [triedAt] at h
  · simpa [triedAt] using h

-- One step of the threshold policy: replay the last arm when its reward is at least `c` and it
-- may still be played, otherwise take a new arm.
private theorem armAt_thresholdPolicy_succ (L : ℕ) (c : ℝ) (μ : ℕ → ℝ) (t : ℕ) :
    armAt L (thresholdPolicy c) μ (t + 1) =
      if c ≤ μ (armAt L (thresholdPolicy c) μ t) ∧
          armAt L (thresholdPolicy c) μ t < triedAt L (thresholdPolicy c) μ (t + 1) ∧
          playsAt L (thresholdPolicy c) μ (t + 1) (armAt L (thresholdPolicy c) μ t) < L
        then armAt L (thresholdPolicy c) μ t else triedAt L (thresholdPolicy c) μ (t + 1) := by
  set π := thresholdPolicy c
  have hch : ∀ h : Fin (t + 1) → ℕ × ℝ, π.choose (t + 1) h =
      if c ≤ (h ⟨t, by omega⟩).2 then (h ⟨t, by omega⟩).1 else tried (fun j => (h j).1) :=
    fun h => rfl
  have h1 : tried (fun j : Fin (t + 1) => armAt L π μ j) = triedAt L π μ (t + 1) :=
    tried_prefix (fun j => armAt L π μ j) (t + 1)
  have h2 := plays_prefix (fun j => armAt L π μ j) (t + 1)
  rw [armAt.eq_1, nextArm, hch]
  simp only
  rw [h1, h2]
  by_cases hc : c ≤ μ (armAt L π μ t)
  · simp only [hc, ↓reduceIte, true_and]
    rfl
  · simp only [hc, ↓reduceIte, false_and, lt_irrefl]

-- The run of the threshold policy after `t + 1` plays: the last arm played is the last arm
-- tried, every earlier arm was played `L` times if its reward is at least `c` and once otherwise,
-- and the last arm was played once if its reward is below `c`.
private theorem threshold_invariant (L : ℕ) (hL : 1 ≤ L) (c : ℝ) (μ : ℕ → ℝ) (t : ℕ) :
    armAt L (thresholdPolicy c) μ t + 1 = triedAt L (thresholdPolicy c) μ (t + 1) ∧
      (∀ a, a + 1 < triedAt L (thresholdPolicy c) μ (t + 1) →
        playsAt L (thresholdPolicy c) μ (t + 1) a = if c ≤ μ a then L else 1) ∧
      (μ (armAt L (thresholdPolicy c) μ t) < c →
        playsAt L (thresholdPolicy c) μ (t + 1) (armAt L (thresholdPolicy c) μ t) = 1) := by
  set π := thresholdPolicy c
  induction t with
  | zero =>
    have h0 : armAt L π μ 0 = 0 := armAt_zero L π μ
    have ht : triedAt L π μ (0 + 1) = 1 := by
      rw [triedAt_succ, h0]
      simp [triedAt]
    refine ⟨by rw [h0, ht], fun a ha => by rw [ht] at ha; omega, fun _ => ?_⟩
    rw [playsAt_succ, h0]
    simp [playsAt]
  | succ t ih =>
    obtain ⟨hlast, hold, hone⟩ := ih
    obtain ⟨-, hle, hiff⟩ := run_invariant L hL π μ (t + 1)
    set m := armAt L π μ t
    have hstep : armAt L π μ (t + 1) =
        if c ≤ μ m ∧ m < triedAt L π μ (t + 1) ∧ playsAt L π μ (t + 1) m < L then m
        else triedAt L π μ (t + 1) :=
      armAt_thresholdPolicy_succ L c μ t
    by_cases hA : c ≤ μ m ∧ playsAt L π μ (t + 1) m < L
    · have hnext : armAt L π μ (t + 1) = m := by
        rw [hstep]
        split_ifs with h
        · rfl
        · exact absurd ⟨hA.1, by omega, hA.2⟩ h
      have htried : triedAt L π μ (t + 2) = m + 1 := by
        rw [triedAt_succ, hnext]
        omega
      rw [hnext, htried]
      refine ⟨rfl, fun a ha => ?_, fun h => absurd hA.1 (not_le.2 h)⟩
      have ham : armAt L π μ (t + 1) ≠ a := by omega
      rw [playsAt_succ]
      simp only [ham, ↓reduceIte, add_zero]
      exact hold a (by omega)
    · have hnext : armAt L π μ (t + 1) = m + 1 := by
        rw [hstep]
        split_ifs with h
        · exact absurd ⟨h.1, h.2.2⟩ hA
        · omega
      have htried : triedAt L π μ (t + 2) = m + 2 := by
        rw [triedAt_succ, hnext]
        omega
      have hk0 : playsAt L π μ (t + 1) (m + 1) = 0 := by
        by_contra hne
        have := (hiff _).1 (Nat.pos_of_ne_zero hne)
        omega
      rw [hnext, htried]
      refine ⟨rfl, fun a ha => ?_, fun _ => ?_⟩
      · have ham : armAt L π μ (t + 1) ≠ a := by omega
        rw [playsAt_succ]
        simp only [ham, ↓reduceIte, add_zero]
        rcases Nat.lt_or_ge (a + 1) (m + 1) with h | h
        · exact hold a (by omega)
        · have ham' : a = m := by omega
          rw [ham']
          by_cases hc : c ≤ μ m
          · simp only [hc, ↓reduceIte]
            have := hle m
            have : ¬ playsAt L π μ (t + 1) m < L := fun h => hA ⟨hc, h⟩
            omega
          · simp only [hc, ↓reduceIte]
            exact hone (not_le.1 hc)
      · rw [playsAt_succ, hnext, hk0]
        simp

-- The threshold policy loses, against the gains of the arms tried, at most what the last arm
-- loses by being cut off.
private theorem threshold_bound (L : ℕ) (hL : 1 ≤ L) {c : ℝ} (hc : c ≤ 1) (μ : ℕ → ℝ)
    (hμ : ∀ i, μ i ≤ 1) (n : ℕ) :
    c * n + ∑ a ∈ range (triedAt L (thresholdPolicy c) μ n), gain L c (μ a) -
      ((L : ℝ) - 1) * (1 - c) ≤ totalReward L (thresholdPolicy c) μ n := by
  set π := thresholdPolicy c with hπ
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  obtain ⟨-, h2, h3⟩ := run_invariant L hL π μ n
  have hk := triedAt_le L hL π μ n
  -- the total reward minus `c n` is the sum over the arms tried
  have htot : totalReward L π μ n = c * n +
      ∑ a ∈ range (triedAt L π μ n), (μ a - c) * playsAt L π μ n a := by
    rw [sum_subset (f := fun a => (μ a - c) * (playsAt L π μ n a : ℝ)) (range_mono hk)
      fun a _ ha => by
      have : playsAt L π μ n a = 0 := by
        by_contra hne
        exact ha (mem_range.2 ((h3 a).1 (Nat.pos_of_ne_zero hne)))
      simp [this]]
    rw [totalReward_eq_sum L hL, ← sum_playsAt L hL π μ n, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    ring
  rw [htot]
  have hL0 : 0 ≤ ((L : ℝ) - 1) * (1 - c) := mul_nonneg (by linarith) (by linarith)
  rcases n with _ | t
  · simp [triedAt] at hk ⊢
    linarith
  obtain ⟨hlast, hold, hone⟩ := threshold_invariant L hL c μ t
  rw [← hπ] at hlast hold hone
  set m := armAt L π μ t
  rw [← hlast, sum_range_succ, sum_range_succ]
  have hterms : ∑ a ∈ range m, gain L c (μ a) =
      ∑ a ∈ range m, (μ a - c) * (playsAt L π μ (t + 1) a : ℝ) := by
    refine sum_congr rfl fun a ha => ?_
    rw [hold a (by rw [← hlast]; simpa using ha)]
    simp only [gain]
    split_ifs with h
    · rw [max_eq_left (by linarith)]
      ring
    · rw [max_eq_right (by linarith)]
      push_cast
      ring
  rw [hterms]
  have hpm : 1 ≤ playsAt L π μ (t + 1) m := (h3 m).2 (by omega)
  have hpL : (playsAt L π μ (t + 1) m : ℝ) ≤ L := by exact_mod_cast h2 m
  have hp1 : (1 : ℝ) ≤ playsAt L π μ (t + 1) m := by exact_mod_cast hpm
  have hlastterm : gain L c (μ m) - ((L : ℝ) - 1) * (1 - c) ≤
      (μ m - c) * (playsAt L π μ (t + 1) m : ℝ) := by
    simp only [gain]
    by_cases hcm : c ≤ μ m
    · rw [max_eq_left (by linarith)]
      have := hμ m
      nlinarith
    · rw [max_eq_right (by linarith), hone (not_le.1 hcm)]
      push_cast
      linarith
  linarith

/-- **For independent rewards at most $1$ with a common law of finite mean and $L \ge 1$, the
policy that keeps an arm exactly when its reward is at least $\lambda$ earns on average at least
$\lambda n - (L - 1)(1 - \lambda)$ in $n$ plays, and at least $\lambda n - (L - 1)$ when the
rewards are also nonnegative, where $\lambda$ is the only root of
$E[(X - c) + (L - 1)\max(X - c, 0)] = 0$.** Let $\nu$ be a probability measure on the real numbers
with $\int |x|\, d\nu(x) < \infty$ and $\nu$-almost every $x \le 1$, let the rewards
$\mu_0, \mu_1, \dots$ of the arms $0, 1, 2, \dots$ be independent with the law $\nu$, let $L \ge 1$
be an integer, and let $\lambda$ be the only real number $c$ with
$E[(\mu_0 - c) + (L - 1)\max(\mu_0 - c, 0)] = 0$. Consider the policy that tries the arms in the
order $0, 1, 2, \dots$, plays each new arm once, and goes on with it until its $L$-th play when its
reward is at least $\lambda$, and takes the next arm otherwise. Then for every number $n$ of plays

1. its expected total reward in the first $n$ plays is at least $\lambda n - (L - 1)(1 - \lambda)$;
2. if moreover $\nu$-almost every $x \ge 0$, this expected total is at least $\lambda n - (L - 1)$.

Source: derived here. Background: D. Chakrabarti, R. Kumar, F. Radlinski and E. Upfal, *Mortal
Multi-Armed Bandits*, Advances in Neural Information Processing Systems 21 (2008) (not read;
unverified). -/
theorem le_integral_totalReward_thresholdPolicy (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : Integrable id ν) (hν1 : ∀ᵐ x ∂ν, x ≤ 1) {L : ℕ} (hL : 1 ≤ L) (n : ℕ) :
    bestRate ν L * n - ((L : ℝ) - 1) * (1 - bestRate ν L) ≤
      ∫ μ, totalReward L (thresholdPolicy (bestRate ν L)) μ n ∂(Measure.infinitePi fun _ => ν) ∧
    ((∀ᵐ x ∂ν, 0 ≤ x) → bestRate ν L * n - ((L : ℝ) - 1) ≤
      ∫ μ, totalReward L (thresholdPolicy (bestRate ν L)) μ n
        ∂(Measure.infinitePi fun _ => ν)) := by
  obtain ⟨hroot, -, hmean, hle1, -, -⟩ := bestRate_spec ν hν hL
  set b := bestRate ν L
  have hb1 := hle1 hν1
  obtain ⟨hint, hwald⟩ := integral_sum_gain ν hν hL (thresholdPolicy b) n b
  have hae : ∀ᵐ μ ∂(Measure.infinitePi fun _ : ℕ => ν), ∀ i, μ i ≤ 1 := by
    refine ae_all_iff.2 fun i => ?_
    have h := (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) i).quasiMeasurePreserving.ae
      hν1
    exact h
  set P := Measure.infinitePi fun _ : ℕ => ν
  have hint2 : Integrable (fun μ : ℕ → ℝ => b * n +
      ∑ a ∈ range (triedAt L (thresholdPolicy b) μ n), gain L b (μ a) -
        ((L : ℝ) - 1) * (1 - b)) P :=
    ((integrable_const _).add hint).sub (integrable_const _)
  have hval : ∫ μ, (b * n + ∑ a ∈ range (triedAt L (thresholdPolicy b) μ n), gain L b (μ a) -
      ((L : ℝ) - 1) * (1 - b)) ∂P = b * n - ((L : ℝ) - 1) * (1 - b) := by
    have h1 : Integrable (fun μ : ℕ → ℝ => b * n +
        ∑ a ∈ range (triedAt L (thresholdPolicy b) μ n), gain L b (μ a)) P :=
      (integrable_const _).add hint
    rw [integral_sub h1 (integrable_const _), integral_add (integrable_const _) hint, hwald,
      hroot]
    simp
  have hmain : b * n - ((L : ℝ) - 1) * (1 - b) ≤
      ∫ μ, totalReward L (thresholdPolicy b) μ n ∂P := by
    rw [← hval]
    exact integral_mono_ae hint2 (integrable_totalReward ν hν hL _ n) (by
      filter_upwards [hae] with μ hμ
      exact threshold_bound L hL hb1 μ hμ n)
  refine ⟨hmain, fun h0 => le_trans ?_ hmain⟩
  have hm0 : 0 ≤ ∫ x, x ∂ν := integral_nonneg_of_ae h0
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  nlinarith

/-- **For rewards uniform on $[0, 1]$ and $L \ge 1$, the only root $\lambda$ of
$E[(X - c) + (L - 1)\max(X - c, 0)] = 0$ is $\sqrt L/(\sqrt L + 1)$.** Let $X$ be uniform on the
interval $[0, 1]$ and let $L \ge 1$ be an integer. The only real number $c$ with
$E[(X - c) + (L - 1)\max(X - c, 0)] = 0$, which is also the supremum of the $c$ with a
nonnegative left-hand side, is $\lambda = \sqrt L/(\sqrt L + 1)$; for instance $\lambda = 1/2$ for
$L = 1$, $\lambda = 2/3$ for $L = 4$ and $\lambda = 10/11$ for $L = 100$.

Source: derived here. -/
theorem bestRate_uniform {L : ℕ} (hL : 1 ≤ L) :
    bestRate (volume.restrict (Set.Icc (0 : ℝ) 1)) L = √L / (√L + 1) := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Icc]⟩
  have hint : Integrable id (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    continuous_id.integrableOn_Icc
  set s := √(L : ℝ) with hs
  have hs1 : 1 ≤ s := by
    rw [hs, Real.one_le_sqrt]
    exact_mod_cast hL
  have hss : s ^ 2 = L := Real.sq_sqrt (Nat.cast_nonneg L)
  set c := s / (s + 1) with hc
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := by rw [hc, div_le_one (by linarith)]; linarith
  refine ((bestRate_spec _ hint hL).2.1 c).1 ?_ |>.symm
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hcont : Continuous fun x : ℝ => max (x - c) 0 := by fun_prop
  have hlin : ∀ a b : ℝ, ∫ x in a..b, (x - c) = (b ^ 2 - a ^ 2) / 2 - c * (b - a) := by
    intro a b
    rw [intervalIntegral.integral_sub (f := fun x : ℝ => x)
      (continuous_id.intervalIntegrable a b) intervalIntegrable_const]
    simp only [integral_id, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hsplit : ∫ x in (0 : ℝ)..1, max (x - c) 0 = (1 - c) ^ 2 / 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := c)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
    have h1 : ∫ x in (0 : ℝ)..c, max (x - c) 0 = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun x hx => by
        rw [Set.uIcc_of_le hc0] at hx
        exact max_eq_right (by linarith [hx.2])]
      simp
    have h2 : ∫ x in c..1, max (x - c) 0 = ∫ x in c..1, (x - c) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hc1] at hx
      exact max_eq_left (by linarith [hx.1])
    rw [h1, h2, hlin]
    ring
  simp only [gain]
  rw [intervalIntegral.integral_add ((continuous_sub_right c).intervalIntegrable _ _)
    ((hcont.intervalIntegrable _ _).const_mul _), intervalIntegral.integral_const_mul, hsplit,
    hlin, ← hss, hc]
  field_simp
  ring

end Cslib.MachineLearning.Bandit.ArmsWithLimitedPlays
