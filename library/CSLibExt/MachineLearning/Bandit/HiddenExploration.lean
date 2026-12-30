/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import MathlibExt.Analysis.SpecialFunctions.Integrals.AffineReciprocal
import Mathlib.Tactic

/-!
# For 0 < μ ≤ 1/2, obeyed recommendations make the second agent explore with probability up to 2μ

Two arms have rewards drawn once and then fixed: $R_1$ uniform on $[0, 1]$ and, independently,
$R_2 \in \{0, 1\}$ with $P(R_2 = 1) = \mu$, $0 < \mu \le 1/2$. Agents arrive one by one, one per
step, and each pulls one arm. The first agent pulls arm 1, whose prior mean $1/2$ is at least $\mu$.
A planner observes only the rewards of arms already pulled and recommends an arm to each later
agent. Each later agent knows the prior, the planner's policy and their place in the line, sees only
their own recommendation, and follows it when it is at least as good for them in expectation. Under
full disclosure, where the first agent pulls arm 1 and each later agent sees the rewards pulled so
far, arm 2 is never tried with probability $1 - \mu$. For every $\mu \in (0, 1/2]$, no obeyed
recommendation makes the second agent try arm 2 with probability more than $2\mu$, and the threshold
rule attains $2\mu$. At $\mu = 1/3$, a policy obeyed by every agent receiving a recommendation sends
one of the agents 2, 3 and 4 to arm 2 for every $R_1 \in [0, 1]$ and every $R_2$.

* `Rule`, `IsPolicy`, `prob`, `exploreProb`, `gainArm2`, `gainArm1`, `IsObeyed`: recommendation
  rules; policies, measurable and blind to $R_2$ until arm 2 has been recommended; the weight of an
  event of $(R_1, R_2)$, a probability for $0 \le \mu \le 1$ and events measurable in $R_1$; the
  weight of the recommendations of arm 2 to an agent; the unconditional gains of following each
  recommendation; and obedience, both gains being nonnegative.
* `informedChoice`, `disclosed`, `disclosure_never_tried`: for $0 \le \mu \le 1$, under full
  disclosure with arm 1 pulled first, a later agent tries arm 2 only when $R_1 < \mu$, so arm 2 is
  never tried exactly when $R_1 \ge \mu$, with probability $1 - \mu$.
* `integral_le_two_mul`, `exploreProb_le_two_mul`: for $\mu \ge 0$, if the unconditional gain of
  following a recommendation of arm 2 to the second agent, randomized or not, is nonnegative, then
  the weight of that recommendation is at most $2\mu$; for $\mu \le 1$ and measurable
  recommendations this weight is the probability of the recommendation.
* `exploitAfter`, `exploitAfter_obeyed`: for $0 \le \mu \le 1/2$, recommending arm 2 to the second
  agent exactly when $R_1 \le 2\mu$, and to every later agent exactly when arm 2 has been tried and
  gave $1$, arm 1 otherwise, is a policy obeyed by every agent receiving a recommendation, which
  sends the second agent to arm 2 with probability $2\mu$.
* `twoThresholds`, `twoThresholds_obeyed`, `twoThresholds_margins`: at $\mu = 1/3$, the policy with
  thresholds $2/3$ and $9/10$ for the second and third agents, which sends agent 4 to arm 2 when arm
  2 has given $1$ or has not been tried, is obeyed by every agent receiving a recommendation, and
  one of the agents 2, 3 and 4 is sent to arm 2 for every $R_1 \in [0, 1]$ and every $R_2$; the
  unconditional gains of following a recommendation of arm 2 are $0$, $233/5400$ and $31/300$ for
  agents 2, 3 and 4.

**Reading.** At $\mu = 1/3$, full disclosure leaves arm 2 untried forever with probability $2/3$, so
it tries arm 2 with probability $1/3$. A planner who observes only the rewards of arms already
pulled, whose recommendations are obeyed and who only says which arm to pull, sends the second agent
to arm 2 with probability at most $2/3$, twice as often, and the threshold policy attains it; with
the policy with thresholds $2/3$ and $9/10$, one of the agents 2, 3 and 4 is sent to arm 2 for every
$R_1 \in [0, 1]$ and every $R_2$. Planners who observe rewards of arms not yet pulled are outside
the statements.

## References

* I. Kremer, Y. Mansour and M. Perry, *Implementing the "wisdom of the crowd"*, Journal of Political
  Economy 122(5) (2014), 988–1012.
* Y.-K. Che and J. Hörner, *Recommender systems as mechanisms for social learning*, Quarterly
  Journal of Economics 133(2) (2018), 871–925.
* Y. Mansour, A. Slivkins and V. Syrgkanis, *Bayesian incentive-compatible bandit exploration*,
  Operations Research 68(4) (2020), 1132–1161.
-/

@[expose] public section

namespace Cslib.MachineLearning.Bandit.HiddenExploration

open MeasureTheory Set

/-- **A recommendation rule.** A rule $r$ says, for each $k \in \mathbb N$, each value $x$ of $R_1$
and each value $b$ of $R_2$, whether agent $k + 2$ is recommended arm 2; the first agent plays arm 1
and is not recommended.

Source: in substance I. Kremer, Y. Mansour and M. Perry, *Implementing the "wisdom of the crowd"*,
Journal of Political Economy 122(5) (2014), 988–1012. -/
abbrev Rule := ℕ → ℝ → Bool → Prop

/-- **A policy.** A rule whose recommendation sets are measurable in $R_1$ and which cannot use
$R_2$ before arm 2 has been recommended: if no earlier agent was recommended arm 2, for either value
of $R_2$, then the recommendation to agent $k + 2$ is the same for both values of $R_2$. This is how
the rules encode a planner who observes only the rewards of arms already pulled.

Source: in substance I. Kremer, Y. Mansour and M. Perry, *Implementing the "wisdom of the crowd"*,
Journal of Political Economy 122(5) (2014), 988–1012. -/
structure IsPolicy (r : Rule) : Prop where
  /-- For every agent and every value of $R_2$, the values of $R_1$ at which arm 2 is recommended
  form a measurable set. -/
  measurable : ∀ k b, MeasurableSet {x | r k x b}
  /-- If no earlier agent was recommended arm 2, for either value of $R_2$, then the
  recommendation to agent $k + 2$ is the same for both values of $R_2$. -/
  feasible : ∀ k x, (∀ j < k, ¬ r j x true ∧ ¬ r j x false) → (r k x true ↔ r k x false)

/-- **The weight of an event of $(R_1, R_2)$, its probability for $0 \le \mu \le 1$.** For a real
$\mu$, the event $E$ has the weight
$\mu \cdot |\{x \in [0,1] : E(x, 1)\}| + (1 - \mu) \cdot |\{x \in [0,1] : E(x, 0)\}|$, where $|S|$
is the length of $S$. For $0 \le \mu \le 1$ and an event measurable in $R_1$, it is the probability
of $E$ when $R_1$ is uniform on $[0, 1]$ and $R_2 \in \{0, 1\}$ is independent with
$P(R_2 = 1) = \mu$.

Source: in substance I. Kremer, Y. Mansour and M. Perry, *Implementing the "wisdom of the crowd"*,
Journal of Political Economy 122(5) (2014), 988–1012. -/
noncomputable def prob (μ : ℝ) (E : ℝ → Bool → Prop) : ℝ :=
  μ * volume.real {x | x ∈ Icc (0 : ℝ) 1 ∧ E x true} +
    (1 - μ) * volume.real {x | x ∈ Icc (0 : ℝ) 1 ∧ E x false}

/-- **The weight of the recommendations of arm 2 to agent $k + 2$.** Under the rule $r$ and for a
real $\mu$, the weight of the event that agent $k + 2$ is recommended arm 2; for $0 \le \mu \le 1$
and measurable recommendation sets, it is the probability that agent $k + 2$ is sent to arm 2.

Source: in substance I. Kremer, Y. Mansour and M. Perry, *Implementing the "wisdom of the crowd"*,
Journal of Political Economy 122(5) (2014), 988–1012. -/
noncomputable def exploreProb (μ : ℝ) (r : Rule) (k : ℕ) : ℝ := prob μ (r k)

/-- **The unconditional gain of following a recommendation of arm 2.** For agent $k + 2$ and a real
$\mu$, the weighted integral of $R_2 - R_1$ over the recommendations of arm 2; for $0 \le \mu \le 1$
and measurable recommendation sets, it is the expectation of
$(R_2 - R_1) \cdot 1\{\text{arm 2 recommended}\}$, not conditioned on the recommendation.

Source: in substance I. Kremer, Y. Mansour and M. Perry, *Implementing the "wisdom of the crowd"*,
Journal of Political Economy 122(5) (2014), 988–1012. -/
noncomputable def gainArm2 (μ : ℝ) (r : Rule) (k : ℕ) : ℝ :=
  μ * (∫ x in {x | x ∈ Icc (0 : ℝ) 1 ∧ r k x true}, (1 - x)) +
    (1 - μ) * ∫ x in {x | x ∈ Icc (0 : ℝ) 1 ∧ r k x false}, -x

/-- **The unconditional gain of following a recommendation of arm 1.** For agent $k + 2$ and a real
$\mu$, the weighted integral of $R_1 - R_2$ over the recommendations of arm 1; for $0 \le \mu \le 1$
and measurable recommendation sets, it is the expectation of
$(R_1 - R_2) \cdot 1\{\text{arm 1 recommended}\}$, not conditioned on the recommendation.

Source: in substance I. Kremer, Y. Mansour and M. Perry, *Implementing the "wisdom of the crowd"*,
Journal of Political Economy 122(5) (2014), 988–1012. -/
noncomputable def gainArm1 (μ : ℝ) (r : Rule) (k : ℕ) : ℝ :=
  μ * (∫ x in {x | x ∈ Icc (0 : ℝ) 1 ∧ ¬ r k x true}, (x - 1)) +
    (1 - μ) * ∫ x in {x | x ∈ Icc (0 : ℝ) 1 ∧ ¬ r k x false}, x

/-- **Obedience.** For a real $\mu$, agent $k + 2$ obeys both recommendations when the unconditional
gains of following each are nonnegative. For $0 \le \mu \le 1$ and measurable recommendation sets,
each recommendation received with positive probability is then at least as good for the agent in
expectation as the other arm, given that it was received.

Source: in substance I. Kremer, Y. Mansour and M. Perry, *Implementing the "wisdom of the crowd"*,
Journal of Political Economy 122(5) (2014), 988–1012. -/
def IsObeyed (μ : ℝ) (r : Rule) (k : ℕ) : Prop := 0 ≤ gainArm2 μ r k ∧ 0 ≤ gainArm1 μ r k

/-- **The choice of an agent who sees every reward pulled so far.** An agent who knows $R_1 = x$ and
has not observed $R_2$ pulls arm 2 when $x < \mu$; an agent who also knows $R_2 = b$ pulls arm 2
when $x$ is below the value of $b$.

Source: in substance I. Kremer, Y. Mansour and M. Perry, *Implementing the "wisdom of the crowd"*,
Journal of Political Economy 122(5) (2014), 988–1012, for the herding of full disclosure. -/
def informedChoice (μ x : ℝ) : Option Bool → Prop
  | none => x < μ
  | some b => x < if b then 1 else 0

/-- **What agent $k + 2$ knows of $R_2$ under full disclosure.** The first agent pulls arm 1, so the
second agent has not observed $R_2$; after an agent who has not observed $R_2$ pulls arm 2, which
happens when $R_1 < \mu$, every later agent knows $R_2$.

Source: in substance I. Kremer, Y. Mansour and M. Perry, *Implementing the "wisdom of the crowd"*,
Journal of Political Economy 122(5) (2014), 988–1012. -/
noncomputable def disclosed (μ x : ℝ) (b : Bool) : ℕ → Option Bool
  | 0 => none
  | k + 1 =>
    match disclosed μ x b k with
    | none => if x < μ then some b else none
    | some c => some c

/-- **The threshold policy.** For a real $\mu$, the second agent is recommended arm 2 exactly when
$R_1 \le 2\mu$; every later agent is recommended arm 2 exactly when arm 2 has been tried and gave
$1$, and arm 1 otherwise.

Source: in substance I. Kremer, Y. Mansour and M. Perry, *Implementing the "wisdom of the crowd"*,
Journal of Political Economy 122(5) (2014), 988–1012, for the threshold of the second agent. -/
def exploitAfter (μ : ℝ) : Rule := fun k x b => x ≤ 2 * μ ∧ (k = 0 ∨ b = true)

/-- **A policy for $\mu = 1/3$ with two thresholds.** The second agent is recommended arm 2 when
$R_1 \le 2/3$; the third when $R_1 \le 2/3$ and $R_2 = 1$, or $2/3 < R_1 \le 9/10$; agent 4 when
$R_1 \le 9/10$ and $R_2 = 1$, or $R_1 > 9/10$ (arm 2 not yet tried); every later agent when
$R_2 = 1$.

Source: derived here, for the policies of I. Kremer, Y. Mansour and M. Perry, *Implementing the
"wisdom of the crowd"*, Journal of Political Economy 122(5) (2014), 988–1012. -/
def twoThresholds : Rule := fun k x b =>
  match k with
  | 0 => x ≤ 2 / 3
  | 1 => (x ≤ 2 / 3 ∧ b = true) ∨ (2 / 3 < x ∧ x ≤ 9 / 10)
  | 2 => (x ≤ 9 / 10 ∧ b = true) ∨ 9 / 10 < x
  | _ => b = true

/-! ### Integrals over intervals -/

-- The integral of an affine function over the interval `(a, c]`.
private theorem integral_Ioc_affine {a c : ℝ} (hac : a ≤ c) (p q : ℝ) :
    ∫ x in Ioc a c, (p + q * x) = p * (c - a) + q * (c ^ 2 - a ^ 2) / 2 := by
  have h := integral_quadratic p q 0 a c
  simp only [zero_mul, add_zero, zero_div] at h
  rw [← intervalIntegral.integral_of_le hac, h]
  ring

-- The integral of an affine function over the interval `[a, c]`.
private theorem integral_Icc_affine {a c : ℝ} (hac : a ≤ c) (p q : ℝ) :
    ∫ x in Icc a c, (p + q * x) = p * (c - a) + q * (c ^ 2 - a ^ 2) / 2 := by
  rw [integral_Icc_eq_integral_Ioc, integral_Ioc_affine hac]

-- `1 - x` as an affine function under the integral.
private theorem one_sub_eq (S : Set ℝ) : ∫ x in S, (1 - x) = ∫ x in S, (1 + (-1) * x) := by
  congr 1; funext x; ring

-- `-x` as an affine function under the integral.
private theorem neg_eq (S : Set ℝ) : ∫ x in S, -x = ∫ x in S, (0 + (-1) * x) := by
  congr 1; funext x; ring

-- `x - 1` as an affine function under the integral.
private theorem sub_one_eq (S : Set ℝ) : ∫ x in S, (x - 1) = ∫ x in S, (-1 + 1 * x) := by
  congr 1; funext x; ring

-- `x` as an affine function under the integral.
private theorem id_eq' (S : Set ℝ) : ∫ x in S, x = ∫ x in S, (0 + 1 * x) := by
  congr 1; funext x; ring

-- Over the arms not recommended, an integral is the integral over `[0, 1]` minus the one over the
-- recommended set.
private theorem integral_keep {P : ℝ → Prop} (hP : MeasurableSet {x | P x}) {f : ℝ → ℝ}
    (hf : Continuous f) :
    ∫ x in {x | x ∈ Icc (0 : ℝ) 1 ∧ ¬ P x}, f x =
      (∫ x in Icc (0 : ℝ) 1, f x) - ∫ x in {x | x ∈ Icc (0 : ℝ) 1 ∧ P x}, f x := by
  rw [eq_sub_iff_add_eq, add_comm]
  exact integral_inter_add_sdiff hP hf.integrableOn_Icc

-- The recommendation of arm 1 is worth `1/2 - μ` more than that of arm 2.
private theorem gainArm1_eq {μ : ℝ} {r : Rule} {k : ℕ} (h1 : MeasurableSet {x | r k x true})
    (h2 : MeasurableSet {x | r k x false}) :
    gainArm1 μ r k = 1 / 2 - μ + gainArm2 μ r k := by
  have e1 := integral_keep (P := fun x => r k x true) (f := fun x => x - 1) h1 (by fun_prop)
  have e2 := integral_keep (P := fun x => r k x false) (f := fun x => x) h2 (by fun_prop)
  have n1 : ∫ x in {x | x ∈ Icc (0 : ℝ) 1 ∧ r k x true}, (x - 1) =
      -∫ x in {x | x ∈ Icc (0 : ℝ) 1 ∧ r k x true}, (1 - x) := by
    rw [← integral_neg]; congr 1; funext x; ring
  have n2 : ∫ x in {x | x ∈ Icc (0 : ℝ) 1 ∧ r k x false}, x =
      -∫ x in {x | x ∈ Icc (0 : ℝ) 1 ∧ r k x false}, -x := by
    rw [integral_neg, neg_neg]
  rw [gainArm1, gainArm2, e1, e2, n1, n2, sub_one_eq, id_eq', integral_Icc_affine zero_le_one,
    integral_Icc_affine zero_le_one]
  ring

-- For `μ ≤ 1/2`, obedience to the recommendation of arm 2 implies obedience to the other one.
private theorem isObeyed_of_gainArm2 {μ : ℝ} (hμ : μ ≤ 1 / 2) {r : Rule} (hr : IsPolicy r)
    {k : ℕ} (h : 0 ≤ gainArm2 μ r k) : IsObeyed μ r k :=
  ⟨h, by rw [gainArm1_eq (hr.measurable k true) (hr.measurable k false)]; linarith⟩

/-! ### Full disclosure -/

-- Under full disclosure nothing is learned about arm 2 when its prior mean is at most `R₁`.
private theorem disclosed_eq_none {μ x : ℝ} (h : μ ≤ x) (b : Bool) :
    ∀ k, disclosed μ x b k = none
  | 0 => rfl
  | k + 1 => by
    rw [disclosed, disclosed_eq_none h b k]
    simp [not_lt.2 h]

/-- **For $0 \le \mu \le 1$, full disclosure never tries arm 2 with probability $1 - \mu$.** For
$0 \le \mu \le 1$, when the first agent pulls arm 1 and every later agent sees all rewards pulled so
far and pulls arm 2 exactly when its expected reward is larger, arm 2 is never pulled exactly when
$R_1 \ge \mu$, and this happens with probability $1 - \mu$.

Source: in substance I. Kremer, Y. Mansour and M. Perry, *Implementing the "wisdom of the crowd"*,
Journal of Political Economy 122(5) (2014), 988–1012. -/
theorem disclosure_never_tried {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    (∀ x b, (∀ k, ¬ informedChoice μ x (disclosed μ x b k)) ↔ μ ≤ x) ∧
      prob μ (fun x b => ∀ k, ¬ informedChoice μ x (disclosed μ x b k)) = 1 - μ := by
  have key : ∀ x b, (∀ k, ¬ informedChoice μ x (disclosed μ x b k)) ↔ μ ≤ x := by
    intro x b
    constructor
    · intro h
      have := h 0
      simp only [disclosed, informedChoice, not_lt] at this
      exact this
    · intro h k
      rw [disclosed_eq_none h b k]
      simp [informedChoice, not_lt.2 h]
  refine ⟨key, ?_⟩
  have hset : ∀ b, {x | x ∈ Icc (0 : ℝ) 1 ∧ ∀ k, ¬ informedChoice μ x (disclosed μ x b k)} =
      Icc μ 1 := by
    intro b
    ext x
    simp only [mem_ofPred_eq, key x b, mem_Icc]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨hμ0.trans h1, h2⟩, h1⟩
  rw [prob, hset, hset, Real.volume_real_Icc_of_le hμ1]
  ring

/-! ### The bound for the second agent -/

/-- **For $\mu \ge 0$, a weight $s$ with values in $[0, 1]$ whose obedience integral
$\int_0^1 s(x)(\mu - x)\,dx$ is nonnegative has $\int_0^1 s \le 2\mu$.** Let $\mu \ge 0$ and let $s$
be measurable with values in $[0, 1]$ on $[0, 1]$. If $\int_0^1 s(x)(\mu - x)\,dx \ge 0$, then
$\int_0^1 s \le 2\mu$. For $\mu \le 1$, when the second agent is recommended arm 2 with probability
$s(x)$ at $R_1 = x$, the first integral is the unconditional gain of following that recommendation
and $\int_0^1 s$ is its probability.

Source: for recommendations that are not randomized, in substance the partition argument of I.
Kremer, Y. Mansour and M. Perry, *Implementing the "wisdom of the crowd"*, Journal of Political
Economy 122(5) (2014), 988–1012. Derived here: the bound for measurable weights $s$. -/
theorem integral_le_two_mul {μ : ℝ} (hμ : 0 ≤ μ) {s : ℝ → ℝ} (hs : Measurable s)
    (hs01 : ∀ x ∈ Icc (0 : ℝ) 1, s x ∈ Icc (0 : ℝ) 1)
    (hobey : 0 ≤ ∫ x in Icc (0 : ℝ) 1, s x * (μ - x)) :
    ∫ x in Icc (0 : ℝ) 1, s x ≤ 2 * μ := by
  have hb : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), x ∈ Icc (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Icc
  have hsi : Integrable s (volume.restrict (Icc (0 : ℝ) 1)) := by
    refine Integrable.of_bound hs.aestronglyMeasurable 1 ?_
    filter_upwards [hb] with x hx
    have := hs01 x hx
    rw [Real.norm_eq_abs, abs_of_nonneg this.1]
    exact this.2
  have hsx : Integrable (fun x => s x * x) (volume.restrict (Icc (0 : ℝ) 1)) := by
    refine Integrable.of_bound (hs.mul measurable_id).aestronglyMeasurable 1 ?_
    filter_upwards [hb] with x hx
    have := hs01 x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg this.1 hx.1)]
    nlinarith [hx.1, hx.2, this.2]
  set m := ∫ x in Icc (0 : ℝ) 1, s x with hm
  have hm0 : 0 ≤ m := setIntegral_nonneg measurableSet_Icc fun x hx => (hs01 x hx).1
  have hm1 : m ≤ 1 := by
    have : m ≤ ∫ x in Icc (0 : ℝ) 1, (1 : ℝ) :=
      setIntegral_mono_on hsi (integrableOn_const (by simp)) measurableSet_Icc
        fun x hx => (hs01 x hx).2
    rw [setIntegral_const, Real.volume_real_Icc_of_le zero_le_one, smul_eq_mul, mul_one,
      sub_zero] at this
    exact this
  -- the recommended set of mass `m` with the least mean of `R₁` is `[0, m]`
  have hlow : -(m ^ 2 / 2) ≤ ∫ x in Icc (0 : ℝ) 1, s x * (x - m) := by
    have hind : ∫ x in Icc (0 : ℝ) 1, (Iic m).indicator (fun x => x - m) x = -(m ^ 2 / 2) := by
      have hset : Icc (0 : ℝ) 1 ∩ Iic m = Icc 0 m := by
        ext x; simp only [mem_inter_iff, mem_Icc, mem_Iic]
        constructor
        · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3.trans hm1⟩, h3⟩
      rw [setIntegral_indicator measurableSet_Iic, hset]
      have e : ∫ x in Icc 0 m, (x - m) = ∫ x in Icc 0 m, (-m + 1 * x) := by
        congr 1; funext x; ring
      rw [e, integral_Icc_affine hm0]
      ring
    rw [← hind]
    refine setIntegral_mono_on ?_ ?_ measurableSet_Icc fun x hx => ?_
    · exact ((continuous_id.sub continuous_const).integrableOn_Icc (a := 0) (b := 1)).indicator
        measurableSet_Iic
    · exact (hsx.sub (hsi.mul_const m)).congr
        (Filter.Eventually.of_forall fun x => by simp only [Pi.sub_apply]; ring)
    · have h01 := hs01 x hx
      by_cases hxm : x ≤ m
      · rw [indicator_of_mem (show x ∈ Iic m from hxm)]
        nlinarith [mul_nonneg (sub_nonneg.2 h01.2) (sub_nonneg.2 hxm)]
      · rw [indicator_of_notMem (show x ∉ Iic m from hxm)]
        exact mul_nonneg h01.1 (by linarith [not_le.1 hxm])
  have e1 : ∫ x in Icc (0 : ℝ) 1, s x * (x - m) = (∫ x in Icc (0 : ℝ) 1, s x * x) - m * m := by
    rw [show (fun x => s x * (x - m)) = fun x => s x * x - m * s x by funext x; ring,
      integral_sub hsx (hsi.const_mul m), integral_const_mul]
  have e2 : ∫ x in Icc (0 : ℝ) 1, s x * (μ - x) = μ * m - ∫ x in Icc (0 : ℝ) 1, s x * x := by
    rw [show (fun x => s x * (μ - x)) = fun x => μ * s x - s x * x by funext x; ring,
      integral_sub (hsi.const_mul μ) hsx, integral_const_mul]
  rw [e1] at hlow
  rw [e2] at hobey
  nlinarith

/-- **For $\mu \ge 0$, a policy whose unconditional gain of following a recommendation of arm 2 to
the second agent is nonnegative gives that recommendation a weight at most $2\mu$.** For $\mu \ge 0$
and every policy whose unconditional gain of following a recommendation of arm 2 to the second agent
is nonnegative, the weight of the recommendations of arm 2 to that agent is at most $2\mu$; for
$\mu \le 1$ it is the probability that the second agent is sent to arm 2.

Source: in substance the binding threshold of the second agent of I. Kremer, Y. Mansour and M.
Perry, *Implementing the "wisdom of the crowd"*, Journal of Political Economy 122(5) (2014),
988–1012. -/
theorem exploreProb_le_two_mul {μ : ℝ} (hμ : 0 ≤ μ) {r : Rule} (hr : IsPolicy r)
    (hobey : 0 ≤ gainArm2 μ r 0) : exploreProb μ r 0 ≤ 2 * μ := by
  have hTF : {x | x ∈ Icc (0 : ℝ) 1 ∧ r 0 x false} = {x | x ∈ Icc (0 : ℝ) 1 ∧ r 0 x true} := by
    ext x
    simp only [mem_ofPred_eq, hr.feasible 0 x (fun j hj => absurd hj (Nat.not_lt_zero j))]
  set T := {x | x ∈ Icc (0 : ℝ) 1 ∧ r 0 x true} with hT
  have hmT := hr.measurable 0 true
  set s : ℝ → ℝ := {x | r 0 x true}.indicator fun _ => 1 with hs
  have hsm : Measurable s := measurable_const.indicator hmT
  have hs01 : ∀ x ∈ Icc (0 : ℝ) 1, s x ∈ Icc (0 : ℝ) 1 := by
    intro x _
    by_cases h : x ∈ {x | r 0 x true}
    · rw [hs, indicator_of_mem h]; exact ⟨zero_le_one, le_rfl⟩
    · rw [hs, indicator_of_notMem h]; exact ⟨le_rfl, zero_le_one⟩
  have hint : IntegrableOn (fun x : ℝ => μ - x) T :=
    (continuous_const.sub continuous_id).integrableOn_Icc.mono_set fun x h => h.1
  have hgain : gainArm2 μ r 0 = ∫ x in Icc (0 : ℝ) 1, s x * (μ - x) := by
    have h1 : ∫ x in Icc (0 : ℝ) 1, s x * (μ - x) = ∫ x in T, (μ - x) := by
      rw [show (fun x => s x * (μ - x)) = {x | r 0 x true}.indicator (fun x => μ - x) by
        funext x; by_cases h : x ∈ {x | r 0 x true}
        · rw [hs, indicator_of_mem h, indicator_of_mem h, one_mul]
        · rw [hs, indicator_of_notMem h, indicator_of_notMem h, zero_mul],
        setIntegral_indicator hmT]
      rfl
    rw [h1, gainArm2, hTF, ← hT, ← integral_const_mul, ← integral_const_mul,
      ← integral_add]
    · congr 1; funext x; ring
    · exact ((continuous_const.sub continuous_id).integrableOn_Icc (a := 0) (b := 1)).mono_set
        (fun x (h : x ∈ T) => h.1) |>.const_mul μ
    · exact ((continuous_neg).integrableOn_Icc (a := 0) (b := 1)).mono_set
        (fun x (h : x ∈ T) => h.1) |>.const_mul (1 - μ)
  have hprob : exploreProb μ r 0 = ∫ x in Icc (0 : ℝ) 1, s x := by
    rw [exploreProb, prob, hTF, hs, setIntegral_indicator hmT, setIntegral_const, smul_eq_mul,
      mul_one]
    change μ * volume.real T + (1 - μ) * volume.real T = volume.real T
    ring
  rw [hprob]
  exact integral_le_two_mul hμ hsm hs01 (hgain ▸ hobey)

/-! ### A policy that attains the bound -/

/-- **For $0 \le \mu \le 1/2$, the threshold policy is obeyed by every agent receiving a
recommendation and attains $2\mu$.** For $0 \le \mu \le 1/2$, the policy that recommends arm 2 to
the second agent exactly when $R_1 \le 2\mu$, and to every later agent exactly when arm 2 has been
tried and gave $1$, arm 1 otherwise, is a policy that every agent receiving a recommendation obeys,
and it sends the second agent to arm 2 with probability $2\mu$.

Source: the threshold $2\mu$ of the second agent is, in substance, that of I. Kremer, Y. Mansour and
M. Perry, *Implementing the "wisdom of the crowd"*, Journal of Political Economy 122(5) (2014),
988–1012. Derived here: the obedience of the later agents to this continuation. -/
theorem exploitAfter_obeyed {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ ≤ 1 / 2) :
    IsPolicy (exploitAfter μ) ∧ (∀ k, IsObeyed μ (exploitAfter μ) k) ∧
      exploreProb μ (exploitAfter μ) 0 = 2 * μ := by
  have h2 : 2 * μ ≤ 1 := by linarith
  have h20 : 0 ≤ 2 * μ := by linarith
  have hmeas : ∀ k b, MeasurableSet {x | exploitAfter μ k x b} := fun k b =>
    (measurableSet_le measurable_id measurable_const).inter (MeasurableSet.const _)
  have hpol : IsPolicy (exploitAfter μ) := by
    refine ⟨hmeas, fun k x hk => ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [exploitAfter]
    · have := (hk 0 hk0).1
      simp only [exploitAfter, true_or, and_true, not_le] at this
      simp [exploitAfter, not_le.2 this]
  have hT0 : ∀ b, {x | x ∈ Icc (0 : ℝ) 1 ∧ exploitAfter μ 0 x b} = Icc 0 (2 * μ) := by
    intro b; ext x
    simp only [exploitAfter, mem_ofPred_eq, mem_Icc, true_or, and_true]
    constructor
    · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3.trans h2⟩, h3⟩
  have hT : ∀ k, 0 < k → {x | x ∈ Icc (0 : ℝ) 1 ∧ exploitAfter μ k x true} = Icc 0 (2 * μ) := by
    intro k hk; ext x
    simp only [exploitAfter, mem_ofPred_eq, mem_Icc, or_true, and_true]
    constructor
    · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3.trans h2⟩, h3⟩
  have hF : ∀ k, 0 < k → {x | x ∈ Icc (0 : ℝ) 1 ∧ exploitAfter μ k x false} = ∅ := by
    intro k hk; ext x
    simp [exploitAfter, hk.ne']
  refine ⟨hpol, fun k => isObeyed_of_gainArm2 hμ hpol ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [gainArm2, hT0, hT0, one_sub_eq, neg_eq, integral_Icc_affine h20,
        integral_Icc_affine h20]
      nlinarith
    · rw [gainArm2, hT k hk0, hF k hk0, setIntegral_empty, one_sub_eq,
        integral_Icc_affine h20]
      nlinarith
  · rw [exploreProb, prob, hT0, hT0, Real.volume_real_Icc_of_le h20]
    ring

/-! ### Two thresholds at $\mu = 1/3$ -/

-- The recommendation sets of the policy with two thresholds are measurable.
private theorem twoThresholds_measurable (k : ℕ) (b : Bool) :
    MeasurableSet {x | twoThresholds k x b} := by
  have hle : ∀ c : ℝ, MeasurableSet {x : ℝ | x ≤ c} := fun c => measurableSet_Iic
  have hlt : ∀ c : ℝ, MeasurableSet {x : ℝ | c < x} := fun c => measurableSet_Ioi
  rcases k with _ | _ | _ | k
  · exact hle _
  · exact ((hle _).inter (MeasurableSet.const _)).union ((hlt _).inter (hle _))
  · exact ((hle _).inter (MeasurableSet.const _)).union (hlt _)
  · exact MeasurableSet.const _

-- The second agent is sent to arm 2 exactly for `R₁` in `[0, 2/3]`.
private theorem rec0 (b : Bool) :
    {x | x ∈ Icc (0 : ℝ) 1 ∧ twoThresholds 0 x b} = Icc 0 (2 / 3) := by
  ext x; simp only [twoThresholds, mem_ofPred_eq, mem_Icc]
  constructor
  · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by linarith⟩, h3⟩

-- When `R₂ = 1`, the third agent is sent to arm 2 exactly for `R₁` in `[0, 9/10]`.
private theorem rec1t : {x | x ∈ Icc (0 : ℝ) 1 ∧ twoThresholds 1 x true} = Icc 0 (9 / 10) := by
  ext x; simp only [twoThresholds, mem_ofPred_eq, mem_Icc, and_true]
  constructor
  · rintro ⟨⟨h1, -⟩, h3 | h3⟩
    · exact ⟨h1, by linarith⟩
    · exact ⟨h1, h3.2⟩
  · rintro ⟨h1, h3⟩
    refine ⟨⟨h1, by linarith⟩, ?_⟩
    by_cases h : x ≤ 2 / 3
    · exact Or.inl h
    · exact Or.inr ⟨not_le.1 h, h3⟩

-- When `R₂ = 0`, the third agent is sent to arm 2 exactly for `R₁` in `(2/3, 9/10]`.
private theorem rec1f :
    {x | x ∈ Icc (0 : ℝ) 1 ∧ twoThresholds 1 x false} = Ioc (2 / 3) (9 / 10) := by
  ext x; simp only [twoThresholds, mem_ofPred_eq, mem_Icc, mem_Ioc, Bool.false_eq_true, and_false,
    false_or]
  constructor
  · rintro ⟨-, h⟩; exact h
  · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, by linarith⟩, h1, h2⟩

-- When `R₂ = 1`, agent 4 is sent to arm 2 for every `R₁` in `[0, 1]`.
private theorem rec2t : {x | x ∈ Icc (0 : ℝ) 1 ∧ twoThresholds 2 x true} = Icc 0 1 := by
  ext x; simp only [twoThresholds, mem_ofPred_eq, and_true, and_iff_left_iff_imp]
  intro _
  by_cases h : x ≤ 9 / 10
  · exact Or.inl h
  · exact Or.inr (not_le.1 h)

-- When `R₂ = 0`, agent 4 is sent to arm 2 exactly for `R₁` in `(9/10, 1]`.
private theorem rec2f : {x | x ∈ Icc (0 : ℝ) 1 ∧ twoThresholds 2 x false} = Ioc (9 / 10) 1 := by
  ext x; simp only [twoThresholds, mem_ofPred_eq, mem_Icc, mem_Ioc, Bool.false_eq_true, and_false,
    false_or]
  constructor
  · rintro ⟨⟨-, h2⟩, h⟩; exact ⟨h, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, h2⟩, h1⟩

-- When `R₂ = 1`, every later agent is sent to arm 2 for every `R₁` in `[0, 1]`.
private theorem rec3t (k : ℕ) : {x | x ∈ Icc (0 : ℝ) 1 ∧ twoThresholds (k + 3) x true} = Icc 0 1 :=
by ext x; simp [twoThresholds]

-- When `R₂ = 0`, no later agent is sent to arm 2.
private theorem rec3f (k : ℕ) : {x | x ∈ Icc (0 : ℝ) 1 ∧ twoThresholds (k + 3) x false} = ∅ := by
  ext x; simp [twoThresholds]

/-- **At $\mu = 1/3$, the policy with thresholds $2/3$ and $9/10$ is obeyed by every agent receiving
a recommendation and sends one of the agents 2, 3 and 4 to arm 2 for every $R_1 \in [0, 1]$ and
every $R_2$.** For $\mu = 1/3$, the policy with thresholds $2/3$ and $9/10$ for the second and third
agents, which sends agent 4 to arm 2 when $R_1 \le 9/10$ and $R_2 = 1$ or when $R_1 > 9/10$, is a
policy that every agent receiving a recommendation obeys, and for every $R_1 \in [0, 1]$ and every
$R_2$ one of the agents 2, 3 and 4 is sent to arm 2.

Source: derived here, for the policies of I. Kremer, Y. Mansour and M. Perry, *Implementing the
"wisdom of the crowd"*, Journal of Political Economy 122(5) (2014), 988–1012. -/
theorem twoThresholds_obeyed :
    IsPolicy twoThresholds ∧ (∀ k, IsObeyed (1 / 3) twoThresholds k) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ b, ∃ k ≤ 2, twoThresholds k x b := by
  have hpol : IsPolicy twoThresholds := by
    refine ⟨twoThresholds_measurable, fun k x hk => ?_⟩
    rcases k with _ | _ | _ | k
    · simp [twoThresholds]
    · have h0 := (hk 0 (by norm_num)).1
      simp only [twoThresholds, not_le] at h0
      simp [twoThresholds, not_le.2 h0]
    · have h0 := (hk 0 (by norm_num)).1
      have h1 := (hk 1 (by norm_num)).2
      simp only [twoThresholds, not_le] at h0
      simp only [twoThresholds, Bool.false_eq_true, and_false, false_or, not_and, not_le] at h1
      have h9 := h1 h0
      simp [twoThresholds, h9]
    · have h2 := (hk 2 (by omega)).1
      simp only [twoThresholds, and_true, not_or, not_le, not_lt] at h2
      exact absurd h2.2 (not_le.2 h2.1)
  refine ⟨hpol, fun k => isObeyed_of_gainArm2 (by norm_num) hpol ?_, fun x hx b => ?_⟩
  · rcases k with _ | _ | _ | k
    · rw [gainArm2, rec0, rec0, one_sub_eq, neg_eq, integral_Icc_affine (by norm_num),
        integral_Icc_affine (by norm_num)]
      norm_num
    · rw [gainArm2, rec1t, rec1f, one_sub_eq, neg_eq, integral_Icc_affine (by norm_num),
        integral_Ioc_affine (by norm_num)]
      norm_num
    · rw [gainArm2, rec2t, rec2f, one_sub_eq, neg_eq, integral_Icc_affine (by norm_num),
        integral_Ioc_affine (by norm_num)]
      norm_num
    · rw [gainArm2, rec3t, rec3f, setIntegral_empty, one_sub_eq,
        integral_Icc_affine zero_le_one]
      norm_num
  · by_cases h1 : x ≤ 2 / 3
    · exact ⟨0, by norm_num, h1⟩
    · by_cases h2 : x ≤ 9 / 10
      · exact ⟨1, by norm_num, Or.inr ⟨not_le.1 h1, h2⟩⟩
      · exact ⟨2, le_rfl, Or.inr (not_le.1 h2)⟩

/-- **At $\mu = 1/3$, the policy with thresholds $2/3$ and $9/10$ has unconditional gains $0$,
$233/5400$ and $31/300$ of following a recommendation of arm 2 for agents 2, 3 and 4, and sends the
second agent to arm 2 with probability $2/3$.** For $\mu = 1/3$ and the policy with thresholds $2/3$
and $9/10$, the unconditional gains of following a recommendation of arm 2 are $0$, $233/5400$ and
$31/300$ for agents 2, 3 and 4, and the second agent is sent to arm 2 with probability $2/3$.

Source: derived here. -/
theorem twoThresholds_margins :
    gainArm2 (1 / 3) twoThresholds 0 = 0 ∧ gainArm2 (1 / 3) twoThresholds 1 = 233 / 5400 ∧
      gainArm2 (1 / 3) twoThresholds 2 = 31 / 300 ∧
        exploreProb (1 / 3) twoThresholds 0 = 2 / 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [gainArm2, rec0, rec0, one_sub_eq, neg_eq, integral_Icc_affine (by norm_num),
      integral_Icc_affine (by norm_num)]
    norm_num
  · rw [gainArm2, rec1t, rec1f, one_sub_eq, neg_eq, integral_Icc_affine (by norm_num),
      integral_Ioc_affine (by norm_num)]
    norm_num
  · rw [gainArm2, rec2t, rec2f, one_sub_eq, neg_eq, integral_Icc_affine (by norm_num),
      integral_Ioc_affine (by norm_num)]
    norm_num
  · rw [exploreProb, prob, rec0, rec0, Real.volume_real_Icc_of_le (by norm_num)]
    norm_num

end Cslib.MachineLearning.Bandit.HiddenExploration
