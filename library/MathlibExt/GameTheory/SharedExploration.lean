/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Complexity.LagStreakFirstReversal
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

/-!
# Two-period exploration with shared results: free riding in the symmetric equilibrium

Each of $n$ learners, for example several language-model agents trying a new tool, chooses in each
of two periods, without discounting, between a safe arm paying $s \in (0, 1)$ and a risky arm that
is good with probability $\mu$ and then pays $1$ per period, and otherwise pays $0$. The risky arm
has one common hidden state. The first choices are simultaneous; in a symmetric profile each learner
explores with probability $q$, independently of the others and of the state. The results of the
first period are public, and one pull of the risky arm reveals its state. In the second period each
learner takes the arm of larger expected payoff given what it has seen, the safe arm on a tie. For
$s/(2 - s) < \mu < s$, does sharing results lead to more exploration?

* `payoff`, `expectedPayoff`, `IsSymmetricEquilibrium`, `kappa`: the two-period game, a
  learner's weighted payoff, its expected payoff when $\mu, q \in [0, 1]$ and the others each
  explore with probability $q$, the symmetric equilibria, and
  $\kappa = (\mu (2 - s) - s) / (\mu (1 - s))$.
* `expectedPayoff_eq`: for $s \in [0, 1]$ and real $\mu \le s$ and $q$, the weighted payoffs of
  exploring and of waiting against $m$ others are $2\mu + (1 - \mu)s$ and
  $2s + (1 - (1 - q)^m)\mu(1 - s)$; they are expected payoffs when $\mu, q \in [0, 1]$.
* `lone_explores_iff`: for $s \in [0, 1]$ and $\mu \le s$, exploring alone is at least as good as
  waiting exactly when $\mu (2 - s) \ge s$.
* `isSymmetricEquilibrium_iff`, `existsUnique_isSymmetricEquilibrium`: for $n \ge 2$ learners,
  $0 < s < 1$ and $s/(2 - s) < \mu < s$, the unique symmetric equilibrium has
  $(1 - q)^{n - 1} = 1 - \kappa$, with $\kappa \in (0, 1)$.
* `noneProb_eq`: for $n \ge 2$ learners, $0 < s < 1$ and $s/(2 - s) < \mu < s$, in the symmetric
  equilibrium each learner gets the value $2\mu + (1 - \mu)s$ of exploring alone, and nobody
  explores with probability $(1 - \kappa)^{n/(n - 1)}$.
* `noneProb_lt_and_tendsto`: for $0 < s < 1$ and $s/(2 - s) < \mu < s$, this probability
  $(1 - \kappa)^{n/(n - 1)}$ rises strictly from $n$ to $n + 1$ for every $n \ge 2$ and tends to
  $1 - \kappa$.

**Reading.** For learners with public results, a safe arm paying $s \in (0, 1)$ and a risky arm good
with probability $\mu$, $s/(2 - s) < \mu < s$, exploring alone pays more than waiting, but in the
symmetric equilibrium of $n \ge 2$ learners each one explores with a probability $q$ such that
$(1 - q)^{n - 1} = 1 - \kappa \in (0, 1)$, and gets exactly what it would get alone. With $s = 1/2$
and $\mu = 2/5$, where $\kappa = 1/2$, a lone learner explores and gets $11/10$; two learners each
explore with probability $1/2$, nobody explores with probability $1/4$, and each still gets $11/10$;
for three learners $(1 - q)^2 = 1/2$, and the probability that nobody explores rises with the number
of learners towards $1/2$.

## References

* A. Diekmann, *Volunteer's dilemma*, Journal of Conflict Resolution 29 (1985).
* P. Bolton and C. Harris, *Strategic experimentation*, Econometrica 67 (1999).
* G. Keller, S. Rady and M. Cripps, *Strategic experimentation with exponential bandits*,
  Econometrica 73 (2005).
-/

@[expose] public section

namespace MathlibExt.GameTheory.SharedExploration

open Finset Filter Topology MathlibExt.Probability

/-- **A learner's payoff over two periods.** For a risky arm of prior mean $\mu$ (its probability of
being good when $\mu \in [0, 1]$), paying $1$ per period if good and $0$ otherwise, and a safe arm
paying $s$, the value at the learner's choice $a$ (true for the risky arm in the first period), the
state (true when the risky arm is good) and the indicator that some other learner explored is the
sum of the first-period payoff and of the second-period payoff: once the risky arm has been tried by
someone the learner receives the larger of the revealed payoff and $s$; otherwise it takes the safe
arm if $\mu \le s$ and the risky arm if $\mu > s$.

Source: introduced here as notation. Related: P. Bolton and C. Harris, *Strategic experimentation*,
Econometrica 67 (1999), on experimentation with shared results. -/
noncomputable def payoff (μ s : ℝ) (a good other : Bool) : ℝ :=
  (if a then (if good then 1 else 0) else s) +
    (if a || other then max (if good then 1 else 0) s
      else if μ ≤ s then s else (if good then 1 else 0))

/-- **The payoff of a learner against $m$ others, weighted over the state and over their choices; an
expected payoff when $\mu, q \in [0, 1]$ and the choices are independent.** For the choice $a$ of
the learner, it is the sum, over the state and over the choices of the $m$ others, of the weight
$\mu$ or $1 - \mu$ of the state times the product of the weights $q$ or $1 - q$ of the choices,
times the payoff of the learner, which depends on the others only through whether one of them
explored. For $\mu, q \in [0, 1]$ this is the expected payoff when the common state is good with
probability $\mu$ and each of the others explores with probability $q$, independently of one another
and of the state. For other real values it is this weighted sum.

Source: introduced here as notation. -/
noncomputable def expectedPayoff (μ s q : ℝ) (m : ℕ) (a : Bool) : ℝ :=
  ∑ good : Bool, ∑ x : Fin m → Bool,
    bitWeight μ good * (∏ j, bitWeight q (x j)) * payoff μ s a good (decide (∃ j, x j = true))

/-- **A symmetric equilibrium of two-period shared exploration.** The condition asks $q \in [0, 1]$,
with $q = 1$ if exploring has a strictly larger weighted payoff than waiting against the $n - 1$
others, and $q = 0$ if it has a strictly smaller one. For $n \ge 1$ and $\mu \in [0, 1]$ this is the
best-reply condition of the profile in which each of $n$ learners explores with probability $q$,
independently. For $n = 0$ the number $n - 1$ of others is read as $0$.

Source: introduced here as notation. -/
def IsSymmetricEquilibrium (μ s q : ℝ) (n : ℕ) : Prop :=
  q ∈ Set.Icc (0 : ℝ) 1 ∧
    (expectedPayoff μ s q (n - 1) false < expectedPayoff μ s q (n - 1) true → q = 1) ∧
    (expectedPayoff μ s q (n - 1) true < expectedPayoff μ s q (n - 1) false → q = 0)

/-- **The constant $\kappa = (\mu (2 - s) - s) / (\mu (1 - s))$** of shared exploration, for a risky
arm of prior mean $\mu$ and a safe arm paying $s$. When $\mu (1 - s) = 0$ its value is $0$, by the
convention $x / 0 = 0$.

Source: introduced here, as notation. -/
noncomputable def kappa (μ s : ℝ) : ℝ :=
  (μ * (2 - s) - s) / (μ * (1 - s))

/-! ### Helper lemmas -/

-- The product weights of the other learners' choices sum to one.
private lemma sum_prod_bitWeight (q : ℝ) (m : ℕ) :
    ∑ x : Fin m → Bool, ∏ j, bitWeight q (x j) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => bitWeight q b)]
  simp [bitWeight]

-- The total weight of choices in which some other learner explores.
private lemma sum_prod_bitWeight_exists (q : ℝ) (m : ℕ) :
    ∑ x : Fin m → Bool, (∏ j, bitWeight q (x j)) * (if ∃ j, x j = true then 1 else 0) =
      1 - (1 - q) ^ m := by
  have hnone : ∑ x : Fin m → Bool, (∏ j, bitWeight q (x j)) *
      (if ∀ j, x j = false then 1 else 0) = (1 - q) ^ m := by
    have h : ∀ x : Fin m → Bool, (∏ j, bitWeight q (x j)) *
        (if ∀ j, x j = false then 1 else 0) =
        ∏ j, (bitWeight q (x j) * if x j = false then 1 else 0) := by
      intro x
      rw [prod_mul_distrib, prod_boole]
      simp
    simp_rw [h]
    rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) =>
      bitWeight q b * if b = false then 1 else 0)]
    simp [bitWeight]
  have hsplit : ∀ x : Fin m → Bool, (∏ j, bitWeight q (x j)) *
      (if ∃ j, x j = true then 1 else 0) = ∏ j, bitWeight q (x j) -
        (∏ j, bitWeight q (x j)) * (if ∀ j, x j = false then 1 else 0) := by
    intro x
    by_cases h : ∃ j, x j = true
    · have h' : ¬ ∀ j, x j = false := fun h' => by
        obtain ⟨j, hj⟩ := h
        simp [h' j] at hj
      simp [h']
    · have h' : ∀ j, x j = false := fun j => by
        by_contra hj
        exact h ⟨j, by simpa using hj⟩
      simp [h']
  simp_rw [hsplit]
  rw [sum_sub_distrib, sum_prod_bitWeight, hnone]

-- Factor the state weight out of the sum over the other learners.
private lemma expectedPayoff_eq_sum (μ s q : ℝ) (m : ℕ) (a : Bool) :
    expectedPayoff μ s q m a = ∑ good : Bool, bitWeight μ good *
      ∑ x : Fin m → Bool, (∏ j, bitWeight q (x j)) *
        payoff μ s a good (decide (∃ j, x j = true)) := by
  unfold expectedPayoff
  refine sum_congr rfl fun good _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun x _ => by ring

-- A payoff affine in the event that some other learner explores, averaged over the others.
private lemma sum_affine (q : ℝ) (m : ℕ) (c d : ℝ) :
    ∑ x : Fin m → Bool, (∏ j, bitWeight q (x j)) *
      (c + d * (if ∃ j, x j = true then 1 else 0)) = c + d * (1 - (1 - q) ^ m) := by
  have h : ∀ x : Fin m → Bool, (∏ j, bitWeight q (x j)) *
      (c + d * (if ∃ j, x j = true then 1 else 0)) = c * ∏ j, bitWeight q (x j) +
        d * ((∏ j, bitWeight q (x j)) * (if ∃ j, x j = true then 1 else 0)) := fun x => by ring
  simp_rw [h]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_prod_bitWeight, sum_prod_bitWeight_exists,
    mul_one]

-- The payoff of exploring.
private lemma payoff_true {μ s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (good other : Bool) :
    payoff μ s true good other = if good then 2 else s := by
  cases good <;> simp [payoff, max_eq_left hs1, max_eq_right hs]
  norm_num

-- The payoff of waiting.
private lemma payoff_false {μ s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hμs : μ ≤ s)
    (good other : Bool) :
    payoff μ s false good other =
      2 * s + (if good then 1 - s else 0) * (if other then 1 else 0) := by
  cases good <;> cases other <;> simp [payoff, max_eq_left hs1, max_eq_right hs, hμs] <;> ring

/-! ### Documented results -/

/-- **For a safe arm paying $s \in [0, 1]$ and real $\mu \le s$ and $q$, the weighted payoffs of
exploring and of waiting against $m$ others in two periods without discounting are
$2\mu + (1 - \mu)s$ and $2s + (1 - (1 - q)^m)\mu(1 - s)$.** For $\mu, q \in [0, 1]$ they are
expected payoffs: the risky arm has a common hidden state, pays $1$ per period if good, with
probability $\mu$, and $0$ otherwise; the others explore independently of one another and of the
state, each with probability $q$; one pull of the risky arm reveals the state publicly; in the
second period each learner takes the arm of larger expected payoff given what it has seen, the safe
arm on a tie.

Source: derived here. -/
theorem expectedPayoff_eq {μ s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hμs : μ ≤ s) (q : ℝ) (m : ℕ) :
    expectedPayoff μ s q m true = 2 * μ + (1 - μ) * s ∧
      expectedPayoff μ s q m false = 2 * s + (1 - (1 - q) ^ m) * (μ * (1 - s)) := by
  constructor
  · rw [expectedPayoff_eq_sum]
    have h : ∀ good : Bool, ∑ x : Fin m → Bool, (∏ j, bitWeight q (x j)) *
        payoff μ s true good (decide (∃ j, x j = true)) = if good then 2 else s := by
      intro good
      simp only [payoff_true hs hs1]
      rw [← sum_mul, sum_prod_bitWeight, one_mul]
    rw [Fintype.sum_bool, h true, h false]
    simp only [bitWeight, ite_true, Bool.false_eq_true, ite_false]
    ring
  · rw [expectedPayoff_eq_sum]
    have h : ∀ good : Bool, ∑ x : Fin m → Bool, (∏ j, bitWeight q (x j)) *
        payoff μ s false good (decide (∃ j, x j = true)) =
          2 * s + (if good then 1 - s else 0) * (1 - (1 - q) ^ m) := by
      intro good
      simp only [payoff_false hs hs1 hμs, decide_eq_true_eq]
      exact sum_affine q m _ _
    rw [Fintype.sum_bool, h true, h false]
    simp only [bitWeight, ite_true, Bool.false_eq_true, ite_false]
    ring

/-- **For $s \in [0, 1]$ and real $\mu \le s$, the weighted payoff of exploring alone is at least
that of waiting exactly when $\mu (2 - s) \ge s$.** For $0 \le \mu \le s$ this compares the two
first choices of a lone learner who chooses twice, without discounting, between a safe arm paying
$s$ and a risky arm good with probability $\mu$, which pays $1$ per period if good and $0$
otherwise. Trying it in the first period reveals its state; in the second period the learner takes
the arm of larger expected payoff given what it has seen, the safe arm on a tie. The equivalence of
weighted payoffs holds for every real $\mu \le s$.

Source: derived here. -/
theorem lone_explores_iff {μ s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hμs : μ ≤ s) (q : ℝ) :
    expectedPayoff μ s q 0 false ≤ expectedPayoff μ s q 0 true ↔ s ≤ μ * (2 - s) := by
  obtain ⟨h1, h2⟩ := expectedPayoff_eq hs hs1 hμs q 0
  rw [h1, h2]
  constructor <;> intro h <;> nlinarith

-- The difference of the weighted payoffs against m others.
private lemma gain_eq {μ s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hμs : μ ≤ s) (q : ℝ) (m : ℕ) :
    expectedPayoff μ s q m true - expectedPayoff μ s q m false =
      μ * (2 - s) - s - (1 - (1 - q) ^ m) * (μ * (1 - s)) := by
  obtain ⟨h1, h2⟩ := expectedPayoff_eq hs hs1 hμs q m
  rw [h1, h2]
  ring

-- The bounds on κ.
private lemma kappa_facts {μ s : ℝ} (hs : 0 < s) (hs1 : s < 1) (hlow : s / (2 - s) < μ)
    (hμs : μ < s) :
    0 < μ * (1 - s) ∧ 0 < kappa μ s ∧ kappa μ s < 1 ∧
      kappa μ s * (μ * (1 - s)) = μ * (2 - s) - s := by
  have h2s : 0 < 2 - s := by linarith
  have hμ : s < μ * (2 - s) := by rwa [div_lt_iff₀ h2s] at hlow
  have hμ0 : 0 < μ := by nlinarith
  have hD : 0 < μ * (1 - s) := mul_pos hμ0 (by linarith)
  refine ⟨hD, div_pos (by linarith) hD, ?_, div_mul_cancel₀ _ hD.ne'⟩
  rw [kappa, div_lt_one hD]
  nlinarith

/-- **For $n \ge 2$ learners with public results, a safe arm paying $s \in (0, 1)$ and a risky arm
good with probability $\mu$, $s/(2 - s) < \mu < s$, the symmetric equilibria are exactly the
profiles in which nobody else explores with probability $1 - \kappa$.** Each of $n$ learners chooses
in each of two periods, without discounting, between a safe arm paying $s$ and a risky arm with one
common hidden state, which pays $1$ per period if good, with probability $\mu$, and $0$ otherwise.
In a symmetric profile each learner takes the risky arm in the first period with probability $q$,
independently of the others and of the state. The results of the first period are public, and one
pull of the risky arm reveals its state; in the second period each learner takes the arm of larger
expected payoff given what it has seen, the safe arm on a tie. Let $0 < s < 1$,
$s/(2 - s) < \mu < s$, $n \ge 2$ and $\kappa = (\mu(2 - s) - s)/(\mu(1 - s))$. Then $q$ is a
symmetric equilibrium if and only if $q \in [0, 1]$ and $(1 - q)^{n - 1} = 1 - \kappa$.

Source: in substance, the indifference condition of the volunteer's dilemma in A. Diekmann,
*Volunteer's dilemma*, Journal of Conflict Resolution 29 (1985), with benefit $\mu(1 - s)$ and cost
$s - \mu$. The statement is written here for the two-period game, and its proof is derived here. -/
theorem isSymmetricEquilibrium_iff {μ s : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hlow : s / (2 - s) < μ) (hμs : μ < s) {n : ℕ} (hn : 2 ≤ n) (q : ℝ) :
    IsSymmetricEquilibrium μ s q n ↔ q ∈ Set.Icc (0 : ℝ) 1 ∧ (1 - q) ^ (n - 1) = 1 - kappa μ s := by
  obtain ⟨hD, -, -, hk⟩ := kappa_facts hs hs1 hlow hμs
  have hg := gain_eq hs.le hs1.le hμs.le q (n - 1)
  have hm : n - 1 ≠ 0 := by omega
  have h2s : 0 < 2 - s := by linarith
  have hμ : s < μ * (2 - s) := by rwa [div_lt_iff₀ h2s] at hlow
  -- the gain vanishes exactly at the indifference condition
  have hzero : expectedPayoff μ s q (n - 1) true - expectedPayoff μ s q (n - 1) false = 0 ↔
      (1 - q) ^ (n - 1) = 1 - kappa μ s := by
    rw [hg]
    constructor
    · intro h
      have : (1 - (1 - q) ^ (n - 1)) * (μ * (1 - s)) = kappa μ s * (μ * (1 - s)) := by
        rw [hk]
        linarith
      have := mul_right_cancel₀ hD.ne' this
      linarith
    · intro h
      rw [h, ← hk]
      ring
  constructor
  · rintro ⟨hq, hup, hdown⟩
    refine ⟨hq, hzero.1 ?_⟩
    rcases lt_trichotomy (expectedPayoff μ s q (n - 1) true - expectedPayoff μ s q (n - 1) false) 0
      with hlt | heq | hgt
    · exfalso
      have h0 := hdown (by linarith)
      rw [hg, h0] at hlt
      simp at hlt
      linarith
    · exact heq
    · exfalso
      have h1 := hup (by linarith)
      rw [hg, h1] at hgt
      simp [zero_pow hm] at hgt
      nlinarith
  · rintro ⟨hq, hr⟩
    have h0 := hzero.2 hr
    exact ⟨hq, fun h => by linarith, fun h => by linarith⟩

/-- **For $n \ge 2$ learners who choose twice, without discounting, between a safe arm paying
$s \in (0, 1)$ and a risky arm with a common hidden state, good with probability $\mu$,
$s/(2 - s) < \mu < s$, with public results, there is exactly one symmetric equilibrium in
independent first choices, and $0 < \kappa < 1$ for $\kappa = (\mu(2 - s) - s)/(\mu(1 - s))$.** Each
of $n$ learners chooses in each of two periods, without discounting, between a safe arm paying $s$
and a risky arm with one common hidden state, which pays $1$ per period if good, with probability
$\mu$, and $0$ otherwise. In a symmetric profile each learner takes the risky arm in the first
period with probability $q$, independently of the others and of the state. The results of the first
period are public, and one pull of the risky arm reveals its state; in the second period each
learner takes the arm of larger expected payoff given what it has seen, the safe arm on a tie.

Source: in substance, the symmetric equilibrium of the volunteer's dilemma in A. Diekmann,
*Volunteer's dilemma*, Journal of Conflict Resolution 29 (1985). The statement is written here for
the two-period game, and its proof is derived here. -/
theorem existsUnique_isSymmetricEquilibrium {μ s : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hlow : s / (2 - s) < μ) (hμs : μ < s) {n : ℕ} (hn : 2 ≤ n) :
    0 < kappa μ s ∧ kappa μ s < 1 ∧ (∃! q, IsSymmetricEquilibrium μ s q n) := by
  obtain ⟨-, hk0, hk1, -⟩ := kappa_facts hs hs1 hlow hμs
  have hm : n - 1 ≠ 0 := by omega
  have hb0 : 0 ≤ 1 - kappa μ s := by linarith
  set r := (1 - kappa μ s) ^ (((n - 1 : ℕ) : ℝ)⁻¹) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg hb0 _
  have hr1 : r ≤ 1 := Real.rpow_le_one hb0 (by linarith) (inv_nonneg.2 (Nat.cast_nonneg _))
  refine ⟨hk0, hk1, ⟨1 - r, ?_, fun q hq => ?_⟩⟩
  · change IsSymmetricEquilibrium μ s (1 - r) n
    rw [isSymmetricEquilibrium_iff hs hs1 hlow hμs hn]
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [sub_sub_cancel, hr, Real.rpow_inv_natCast_pow hb0 hm]
  · obtain ⟨⟨hq0, hq1⟩, hqr⟩ := (isSymmetricEquilibrium_iff hs hs1 hlow hμs hn q).1 hq
    have h : (1 - q) ^ (n - 1) = r ^ (n - 1) := by
      rw [hqr, hr, Real.rpow_inv_natCast_pow hb0 hm]
    have := (pow_left_inj₀ (by linarith) hr0 hm).1 h
    linarith

/-- **For $n \ge 2$ learners who choose twice, without discounting, between a safe arm paying
$s \in (0, 1)$ and a risky arm with a common hidden state, good with probability $\mu$,
$s/(2 - s) < \mu < s$, with public results, the symmetric equilibrium in independent first choices
gives each learner the expected value of exploring alone, and nobody explores with probability
$(1 - \kappa)^{n/(n - 1)}$, $\kappa = (\mu(2 - s) - s)/(\mu(1 - s))$.** Each of $n$ learners chooses
in each of two periods, without discounting, between a safe arm paying $s$ and a risky arm with one
common hidden state, which pays $1$ per period if good, with probability $\mu$, and $0$ otherwise.
In a symmetric profile each learner takes the risky arm in the first period with probability $q$,
independently of the others and of the state. The results of the first period are public, and one
pull of the risky arm reveals its state; in the second period each learner takes the arm of larger
expected payoff given what it has seen, the safe arm on a tie. In the symmetric equilibrium both
choices are worth $2\mu + (1 - \mu)s$, and the probability $(1 - q)^n$ that no learner explores is
$(1 - \kappa)^{n/(n - 1)}$.

Source: in substance, the probability that nobody volunteers in the volunteer's dilemma is in A.
Diekmann, *Volunteer's dilemma*, Journal of Conflict Resolution 29 (1985). The statement is written
here for the two-period game; its proof and the value of each learner are derived here. -/
theorem noneProb_eq {μ s : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hlow : s / (2 - s) < μ) (hμs : μ < s) {n : ℕ} (hn : 2 ≤ n) {q : ℝ}
    (hq : IsSymmetricEquilibrium μ s q n) :
    expectedPayoff μ s q (n - 1) true = 2 * μ + (1 - μ) * s ∧
      expectedPayoff μ s q (n - 1) false = 2 * μ + (1 - μ) * s ∧
      (1 - q) ^ n = (1 - kappa μ s) ^ ((n : ℝ) / (n - 1)) := by
  obtain ⟨⟨hq0, hq1⟩, hqr⟩ := (isSymmetricEquilibrium_iff hs hs1 hlow hμs hn q).1 hq
  obtain ⟨-, -, -, hk⟩ := kappa_facts hs hs1 hlow hμs
  obtain ⟨h1, h2⟩ := expectedPayoff_eq hs.le hs1.le hμs.le q (n - 1)
  refine ⟨h1, ?_, ?_⟩
  · rw [h2, hqr]
    have : (1 - (1 - kappa μ s)) * (μ * (1 - s)) = μ * (2 - s) - s := by rw [← hk]; ring
    rw [this]
    ring
  · have hc : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]
      simp
    have hpos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [← hqr, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith), hc,
      mul_div_cancel₀ _ hpos.ne']

/-- **For $0 < s < 1$, $s/(2 - s) < \mu < s$ and $\kappa = (\mu(2 - s) - s)/(\mu(1 - s))$, the
probability $(1 - \kappa)^{n/(n - 1)}$ that nobody explores in the symmetric equilibrium of $n$
learners rises strictly with $n \ge 2$ and tends to $1 - \kappa$.** Each of $n$ learners chooses in
each of two periods, without discounting, between a safe arm paying $s$ and a risky arm with one
common hidden state, which pays $1$ per period if good, with probability $\mu$, and $0$ otherwise.
In a symmetric profile each learner takes the risky arm in the first period with probability $q$,
independently of the others and of the state. The results of the first period are public, and one
pull of the risky arm reveals its state; in the second period each learner takes the arm of larger
expected payoff given what it has seen, the safe arm on a tie.

Source: in substance, the probability that nobody volunteers in the volunteer's dilemma is in A.
Diekmann, *Volunteer's dilemma*, Journal of Conflict Resolution 29 (1985). Derived here: the strict
rise and the limit. -/
theorem noneProb_lt_and_tendsto {μ s : ℝ} (hs : 0 < s) (hs1 : s < 1) (hlow : s / (2 - s) < μ)
    (hμs : μ < s) :
    (∀ n : ℕ, 2 ≤ n →
      (1 - kappa μ s) ^ ((n : ℝ) / (n - 1)) < (1 - kappa μ s) ^ (((n + 1 : ℕ) : ℝ) / n)) ∧
      Tendsto (fun n : ℕ => (1 - kappa μ s) ^ ((n : ℝ) / (n - 1))) atTop (𝓝 (1 - kappa μ s)) := by
  obtain ⟨-, hk0, hk1, -⟩ := kappa_facts hs hs1 hlow hμs
  have hb0 : 0 < 1 - kappa μ s := by linarith
  have hb1 : 1 - kappa μ s < 1 := by linarith
  constructor
  · intro n hn
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    apply Real.rpow_lt_rpow_of_exponent_gt hb0 hb1
    push_cast
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · have he : Tendsto (fun n : ℕ => (n : ℝ) / (n - 1)) atTop (𝓝 1) := by
      have := tendsto_natCast_div_add_atTop (𝕜 := ℝ) (-1)
      simpa [sub_eq_add_neg] using this
    have hc : Tendsto (fun n : ℕ => (1 - kappa μ s) ^ ((n : ℝ) / (n - 1))) atTop
        (𝓝 ((1 - kappa μ s) ^ (1 : ℝ))) :=
      (Real.continuousAt_const_rpow hb0.ne').tendsto.comp he
    rwa [Real.rpow_one] at hc

end MathlibExt.GameTheory.SharedExploration

end
