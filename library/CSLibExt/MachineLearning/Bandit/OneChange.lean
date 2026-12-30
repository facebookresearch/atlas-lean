/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteProbability
import MathlibExt.Data.Finset.PeriodicCount

/-!
# An arm that is rarely tried can improve unseen

A good bandit policy rarely tries a bad arm: on a problem that does not change, it plays this arm
only a few times. If the arm becomes the best one at some unknown step, how long does the policy
take to notice? Two arms are played for $n$ steps. The mean reward of the second arm is below that
of the first one by $D$ before the change, and above it by $G$ after it. The rewards are given by
an outcome $\omega$, with no assumption on their joint law, and the policy chooses each arm from
$\omega$ and the rewards it has seen, without knowing the step of the change. The regret of a run
counts $D$ for each play of the second arm before the change and $G$ for each play of the first arm
after it: the gaps between the mean reward of the best arm of the step and that of the arm played.
Let $R(c)$ be the mean regret with the change at the step $c$, and $R_{\mathrm{none}}$ the mean
regret without change.

* Few trials, late discovery: for $D > 0$, $G \ge 0$ and $m \ge 1$ blocks of $L$ steps with
  $mL \le n$, the average of $R(jL)$ over $j < m$ is at least $GL(1 - R_{\mathrm{none}}/(Dm))$. A
  policy that does not play the second arm in a block does not see before the end of this block
  that the arm has changed at its start.
* Consequences for $D > 0$: over $n = mL$ steps, if $G \ge 0$, $R_{\mathrm{none}} > 0$ and $m$ is
  between $2R_{\mathrm{none}}/D$ and $4R_{\mathrm{none}}/D$, some change costs at least
  $GDn/(8R_{\mathrm{none}})$; over $n = L^2$ steps, if $G = D$ and $L \ge 1$, one of $L + 1$
  problems costs at least $D\sqrt{n}/2$.
* For one family of sure rewards the order $\sqrt{n}$ is reached. The first arm pays $1/2$, the
  second arm $0$ before the change and $1$ after it. The policy that tries the second arm every
  $L \ge 1$ steps and keeps it once it pays $1$ loses $m/2$ over $mL$ steps without change, and at
  most $m/2 + (L - 1)/2$ with a change at any step; for $m = L$ this is at most $L = \sqrt{n}$.

**Reading.** A policy with a very small regret on a problem that does not change is slow to see a
change; to be safe it must keep trying the bad arm. Nothing is claimed on several changes, on upper
bounds for random rewards, or on policies that know the step of the change.

## Results

* `one_change_lower_bound`: the lower bound, for every outcome and in the mean.
* `one_change_consequences`: the bounds of order $n/R_{\mathrm{none}}$ and $\sqrt{n}$.
* `try_every_regret`: for a family of sure rewards, a policy whose regret is at most $\sqrt{n}$.

## Implementation notes

Outcomes form a type `Ω`; the rewards are functions `x y z : Ω → ℕ → ℝ` of the outcome and the step,
and a policy is a function `Ω → List ℝ → Bool` of the outcome and the rewards seen, the value `true`
standing for the second arm. The run with the change at the step `c` is given by `seen`, the rewards
seen, and `arm`, the arms played; the run without change is the run with the change at the step `n`,
just after the last one. Means over finitely many outcomes with weights are
`MathlibExt.Probability.FiniteProbability.expectation`. The first item of the lower bound holds for
every outcome, before any mean is taken, so no measurability and no independence are needed.

## References

* A. Garivier and E. Moulines, *On Upper-Confidence Bound Policies for Switching Bandit Problems*,
  ALT 2011 (not read; unverified)
-/

@[expose] public section

namespace Cslib.MachineLearning.Bandit.OneChange

open Finset MathlibExt.Probability.FiniteProbability

variable {Ω : Type*}

/-- **Rewards seen in a run with one change.** Two arms are played; an outcome $\omega$ fixes the
reward $x_t(\omega)$ of the first arm at the step $t$ and the rewards $y_t(\omega)$ and
$z_t(\omega)$ of the second arm before and after the change, which is at the step $c$: the second
arm pays $y_t(\omega)$ at the steps $t < c$ and $z_t(\omega)$ at the steps $t \ge c$. A policy $\pi$
chooses the second arm at the outcome $\omega$ after the list $\ell$ of the rewards it has seen when
$\pi(\omega, \ell)$ is true, and the first arm otherwise. The list of the rewards seen in the first
$t$ steps is empty for $t = 0$, and for $t + 1$ it is the list of the first $t$ steps followed by
the reward of the arm that the policy chooses after it.

Source: introduced here. -/
def seen (π : Ω → List ℝ → Bool) (x y z : Ω → ℕ → ℝ) (c : ℕ) (ω : Ω) : ℕ → List ℝ
  | 0 => []
  | t + 1 => seen π x y z c ω t ++
      [if π ω (seen π x y z c ω t) then (if t < c then y ω t else z ω t) else x ω t]

/-- **Arm played at a step of a run with one change.** Two arms are played; an outcome $\omega$
fixes the reward $x_t(\omega)$ of the first arm at the step $t$ and the rewards $y_t(\omega)$ and
$z_t(\omega)$ of the second arm before and after the change, which is at the step $c$: the second
arm pays $y_t(\omega)$ at the steps $t < c$ and $z_t(\omega)$ at the steps $t \ge c$. A policy $\pi$
chooses the second arm at the outcome $\omega$ after the list $\ell$ of the rewards it has seen when
$\pi(\omega, \ell)$ is true, and the first arm otherwise. The arm played at the step $t$ is the
choice of $\pi$ at $\omega$ after the rewards seen in the first $t$ steps: true for the second arm,
false for the first.

Source: introduced here as notation. -/
def arm (π : Ω → List ℝ → Bool) (x y z : Ω → ℕ → ℝ) (c : ℕ) (ω : Ω) (t : ℕ) : Bool :=
  π ω (seen π x y z c ω t)

/-- **Number of plays of the second arm in a run with one change.** Two arms are played; an outcome
$\omega$ fixes the reward $x_t(\omega)$ of the first arm at the step $t$ and the rewards
$y_t(\omega)$ and $z_t(\omega)$ of the second arm before and after the change, which is at the step
$c$: the second arm pays $y_t(\omega)$ at the steps $t < c$ and $z_t(\omega)$ at the steps $t \ge
c$. A policy $\pi$ chooses the second arm at the outcome $\omega$ after the list $\ell$ of the
rewards it has seen when $\pi(\omega, \ell)$ is true, and the first arm otherwise. The number is
that of the steps $t < n$ at which the policy plays the second arm.

Source: introduced here as notation. -/
def plays (π : Ω → List ℝ → Bool) (x y z : Ω → ℕ → ℝ) (c n : ℕ) (ω : Ω) : ℕ :=
  #{t ∈ range n | arm π x y z c ω t = true}

/-- **Regret of a run with one change.** Two arms are played for $n$ steps, numbered from $0$. An
outcome $\omega$ fixes the reward $x_t(\omega)$ that the first arm would pay at the step $t$, the
rewards $y_t(\omega)$ and $z_t(\omega)$ that the second arm would pay at the step $t$ before and
after the change, and the randomness of the policy. When the change is at the step $c$, the second
arm pays $y_t(\omega)$ at the steps $t < c$ and $z_t(\omega)$ at the steps $t \ge c$. At each step
a policy chooses an arm from the outcome $\omega$ and the list of the rewards it has seen at the
earlier steps; it does not know the step of the change. The regret of a run with the change at the
step $c$ counts $D$ for each play of the second arm at a step $t < c$ and $G$ for each play of the
first arm at a step $t \ge c$, among the first $n$ steps. When the mean reward of the second arm is
that of the first arm minus $D \ge 0$ before the change and plus $G \ge 0$ after it, this is the
sum over the steps of the difference between the larger mean reward of the step and the mean reward
of the arm played, often called the pseudo-regret. Its expectation is the expected loss of reward
against the arm of larger mean at each step, if the rewards of each step are independent of the
choice at this step.

Source: introduced here. -/
def regret (π : Ω → List ℝ → Bool) (x y z : Ω → ℕ → ℝ) (D G : ℝ) (n c : ℕ) (ω : Ω) : ℝ :=
  D * #{t ∈ range n | t < c ∧ arm π x y z c ω t = true} +
    G * #{t ∈ range n | c ≤ t ∧ arm π x y z c ω t = false}

/-- **A policy that keeps trying the second arm.** For a natural number $L$, the policy plays the
second arm at the steps that are multiples of $L$ (only the step $0$ when $L = 0$) and at every
step after it has seen a reward equal to $1$, and the first arm at the other steps. The step is the
number of rewards it has seen.

Source: introduced here. -/
noncomputable def tryEvery (L : ℕ) (_ : Unit) (h : List ℝ) : Bool :=
  by classical exact decide (L ∣ h.length ∨ (1 : ℝ) ∈ h)

/-! ### Two runs that see the same rewards -/

-- The run with the change at `c` sees the same rewards as the run with the change at `c' ≥ c` as
-- long as the latter does not play the second arm from the step `c` on.
private theorem seen_eq {π : Ω → List ℝ → Bool} {x y z : Ω → ℕ → ℝ} {c c' : ℕ} (hc : c ≤ c')
    {ω : Ω} {t : ℕ} (h : ∀ s, c ≤ s → s < t → arm π x y z c' ω s = false) :
    seen π x y z c ω t = seen π x y z c' ω t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ih' := ih fun s hs hst => h s hs (Nat.lt_succ_of_lt hst)
    simp only [seen, ih']
    by_cases ha : π ω (seen π x y z c' ω t) = true
    · have htc : t < c := by
        by_contra hct
        have := h t (not_lt.1 hct) (Nat.lt_succ_self t)
        simp [arm, ha] at this
      simp [ha, htc, lt_of_lt_of_le htc hc]
    · simp [ha]

-- The two runs play the same arms as long as the run with the later change does not play the
-- second arm from the earlier change on.
private theorem arm_eq {π : Ω → List ℝ → Bool} {x y z : Ω → ℕ → ℝ} {c c' : ℕ} (hc : c ≤ c')
    {ω : Ω} {t : ℕ} (h : ∀ s, c ≤ s → s < t → arm π x y z c' ω s = false) :
    arm π x y z c ω t = arm π x y z c' ω t := by
  rw [arm, arm, seen_eq hc h]

/-! ### The lower bound -/

-- The regret is not negative.
private theorem regret_nonneg (π : Ω → List ℝ → Bool) (x y z : Ω → ℕ → ℝ) {D G : ℝ} (hD : 0 ≤ D)
    (hG : 0 ≤ G) (n c : ℕ) (ω : Ω) : 0 ≤ regret π x y z D G n c ω :=
  add_nonneg (mul_nonneg hD (Nat.cast_nonneg _)) (mul_nonneg hG (Nat.cast_nonneg _))

-- Without change the regret counts the plays of the second arm.
private theorem regret_self (π : Ω → List ℝ → Bool) (x y z : Ω → ℕ → ℝ) (D G : ℝ) (n : ℕ)
    (ω : Ω) : regret π x y z D G n n ω = D * plays π x y z n n ω := by
  have h1 : (range n).filter (fun t => t < n ∧ arm π x y z n ω t = true) =
      (range n).filter (fun t => arm π x y z n ω t = true) := by
    ext t
    simp only [mem_filter, mem_range]
    constructor
    · exact fun h => ⟨h.1, h.2.2⟩
    · exact fun h => ⟨h.1, h.1, h.2⟩
  have h2 : (range n).filter (fun t => n ≤ t ∧ arm π x y z n ω t = false) = ∅ := by
    ext t
    simp only [mem_filter, mem_range, notMem_empty, iff_false, not_and]
    intro ht hnt
    omega
  rw [regret, plays, h1, h2, card_empty, Nat.cast_zero, mul_zero, add_zero]

-- In the run with the change at the start of a block, the block costs `G` at each of its `L`
-- steps unless the run without change plays the second arm in it.
private theorem block_le_regret (π : Ω → List ℝ → Bool) (x y z : Ω → ℕ → ℝ) {D G : ℝ}
    (hD : 0 ≤ D) (hG : 0 ≤ G) {L n j : ℕ} (hj : j * L + L ≤ n) (ω : Ω) :
    G * L * (1 - #{t ∈ Ico (j * L) (j * L + L) | arm π x y z n ω t = true}) ≤
      regret π x y z D G n (j * L) ω := by
  rcases Nat.eq_zero_or_pos #{t ∈ Ico (j * L) (j * L + L) | arm π x y z n ω t = true}
    with h0 | hpos
  · rw [h0, Nat.cast_zero, sub_zero, mul_one]
    have hfalse : ∀ t ∈ Ico (j * L) (j * L + L), arm π x y z n ω t = false := by
      intro t ht
      by_contra hne
      have : t ∈ (Ico (j * L) (j * L + L)).filter (fun t => arm π x y z n ω t = true) := by
        simpa [mem_filter, ht] using hne
      rw [card_eq_zero] at h0
      simp [h0] at this
    have hsub : Ico (j * L) (j * L + L) ⊆
        (range n).filter (fun t => j * L ≤ t ∧ arm π x y z (j * L) ω t = false) := by
      intro t ht
      have ht' := mem_Ico.1 ht
      rw [mem_filter, mem_range]
      refine ⟨by omega, ht'.1, ?_⟩
      rw [arm_eq (le_trans (Nat.le_add_right _ _) hj) fun s hs hst =>
        hfalse s (mem_Ico.2 ⟨hs, by omega⟩)]
      exact hfalse t ht
    have hcard := card_le_card hsub
    rw [Nat.card_Ico, Nat.add_sub_cancel_left] at hcard
    have hcard' : (L : ℝ) ≤ #{t ∈ range n | j * L ≤ t ∧ arm π x y z (j * L) ω t = false} := by
      exact_mod_cast hcard
    have hDterm : 0 ≤ D * #{t ∈ range n | t < j * L ∧ arm π x y z (j * L) ω t = true} :=
      mul_nonneg hD (Nat.cast_nonneg _)
    rw [regret]
    nlinarith
  · have h1 : (1 : ℝ) ≤ #{t ∈ Ico (j * L) (j * L + L) | arm π x y z n ω t = true} := by
      exact_mod_cast hpos
    have hGL : 0 ≤ G * L := mul_nonneg hG (Nat.cast_nonneg _)
    have := regret_nonneg π x y z hD hG n (j * L) ω
    nlinarith

-- The plays in the blocks add up to the plays in the first `m L` steps.
private theorem sum_blocks (P : ℕ → Prop) [DecidablePred P] (m L : ℕ) :
    ∑ j ∈ range m, #{t ∈ Ico (j * L) (j * L + L) | P t} = #{t ∈ range (m * L) | P t} := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.succ_mul, card_filter, card_filter, card_filter,
      ← sum_range_add_sum_Ico _ (Nat.le_add_right (m * L) L)]

/-- **If $D > 0$, $G \ge 0$, $m \ge 1$, $mL \le n$ and the outcomes are finitely many with
nonnegative weights of sum $1$, then for every policy the average over $j < m$ of the mean regrets
with the change at the step $jL$ is at least $GL(1 - R_{\mathrm{none}}/(Dm))$, with
$R_{\mathrm{none}}$ the mean regret without change, and the mean regret for some of these changes is
at least this average.** Two arms are played for $n$ steps, numbered from $0$. An outcome $\omega$
fixes the reward $x_t(\omega)$ that the first arm would pay at the step $t$, the rewards
$y_t(\omega)$ and $z_t(\omega)$ that the second arm would pay at the step $t$ before and after the
change, and the randomness of the policy. When the change is at the step $c$, the second arm pays
$y_t(\omega)$ at the steps $t < c$ and $z_t(\omega)$ at the steps $t \ge c$. At each step a policy
chooses an arm from the outcome $\omega$ and the list of the rewards it has seen at the earlier
steps; it does not know the step of the change. The regret of a run with the change at the step $c$
counts $D$ for each play of the second arm at a step $t < c$ and $G$ for each play of the first arm
at a step $t \ge c$, among the first $n$ steps. No law of the rewards is assumed: the run with the
change at the step $c$ and the run without change are the same until the second arm is played at a
step from $c$ on. The run without change is the run with the change at the step $n$, just after the
last one, and $N(\omega)$ is its number of plays of the second arm. Let $m$, $L$ and $n$ be natural
numbers with $mL \le n$. Then:

1. if $D \ge 0$ and $G \ge 0$, for every outcome $\omega$, the sum over $j < m$ of the regrets of
   the runs with the change at the step $jL$ is at least $GL(m - N(\omega))$;
2. if $D > 0$, $G \ge 0$, $m \ge 1$ and the outcomes are finitely many with weights
   $w(\omega) \ge 0$ of sum $1$, let $R(c)$ be the mean regret of the run with the change at the
   step $c$ and $R_{\mathrm{none}} = R(n)$ the mean regret without change; then
   $GL(1 - R_{\mathrm{none}}/(Dm)) \le (1/m) \sum_{j<m} R(jL)$, and this average is at most $R(jL)$
   for some $j < m$.

Source: derived here. -/
theorem one_change_lower_bound (π : Ω → List ℝ → Bool) (x y z : Ω → ℕ → ℝ) {D G : ℝ}
    {m L n : ℕ} (hn : m * L ≤ n) :
    (0 ≤ D → 0 ≤ G → ∀ ω, G * L * (m - plays π x y z n n ω) ≤
      ∑ j ∈ range m, regret π x y z D G n (j * L) ω) ∧
    (∀ [Fintype Ω], 0 < D → 0 ≤ G → 1 ≤ m → ∀ w : Ω → ℝ, (∀ ω, 0 ≤ w ω) → ∑ ω, w ω = 1 →
      G * L * (1 - expectation w (regret π x y z D G n n) / (D * m)) ≤
        (∑ j ∈ range m, expectation w (regret π x y z D G n (j * L))) / m ∧
      ∃ j < m, (∑ j ∈ range m, expectation w (regret π x y z D G n (j * L))) / m ≤
        expectation w (regret π x y z D G n (j * L))) := by
  -- the bound for every outcome
  have h1 : 0 ≤ D → 0 ≤ G → ∀ ω, G * L * (m - plays π x y z n n ω) ≤
      ∑ j ∈ range m, regret π x y z D G n (j * L) ω := fun hD hG ω => by
    have hblock : ∀ j ∈ range m, G * L * (1 - #{t ∈ Ico (j * L) (j * L + L) |
        arm π x y z n ω t = true}) ≤ regret π x y z D G n (j * L) ω := fun j hj =>
      block_le_regret π x y z hD hG (by
        have := mem_range.1 hj
        nlinarith) ω
    have hsum := sum_le_sum hblock
    have hcount : (∑ j ∈ range m, (#{t ∈ Ico (j * L) (j * L + L) | arm π x y z n ω t = true} :
        ℝ)) ≤ plays π x y z n n ω := by
      rw [← Nat.cast_sum, sum_blocks]
      exact_mod_cast card_le_card (filter_subset_filter _ (range_subset_range.2 hn))
    have hGL : 0 ≤ G * L := mul_nonneg hG (Nat.cast_nonneg _)
    rw [← mul_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one] at hsum
    nlinarith
  refine ⟨h1, ?_⟩
  intro _ hD hG hm w hw0 hw1
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  -- the mean of the bound
  have hmean : G * L * (m - expectation w fun ω => (plays π x y z n n ω : ℝ)) ≤
      ∑ j ∈ range m, expectation w (regret π x y z D G n (j * L)) := by
    rw [← expectation_sum]
    have h := sum_le_sum fun ω (_ : ω ∈ univ) =>
      mul_le_mul_of_nonneg_left (h1 hD.le hG ω) (hw0 ω)
    simp only [expectation]
    have hlhs' : ∑ ω, w ω * (G * L * (m - plays π x y z n n ω)) =
        G * L * (m - ∑ ω, w ω * plays π x y z n n ω) := by
      have : ∑ ω, w ω * (G * L * (m - plays π x y z n n ω)) =
          G * L * m * ∑ ω, w ω - G * L * ∑ ω, w ω * plays π x y z n n ω := by
        rw [mul_sum, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun ω _ => by ring
      rw [this, hw1]
      ring
    rw [← hlhs']
    exact h
  have hR0 : expectation w (regret π x y z D G n n) =
      D * expectation w fun ω => (plays π x y z n n ω : ℝ) := by
    simp only [expectation, regret_self, mul_sum]
    exact sum_congr rfl fun ω _ => by ring
  have havg : G * L * (1 - expectation w (regret π x y z D G n n) / (D * m)) ≤
      (∑ j ∈ range m, expectation w (regret π x y z D G n (j * L))) / m := by
    rw [hR0, le_div_iff₀ hm']
    have : G * L * (1 - D * (expectation w fun ω => (plays π x y z n n ω : ℝ)) / (D * m)) * m =
        G * L * (m - expectation w fun ω => (plays π x y z n n ω : ℝ)) := by
      field_simp
    rw [this]
    exact hmean
  refine ⟨havg, ?_⟩
  obtain ⟨j, hj, hle⟩ := exists_le_of_sum_le (s := range m) (nonempty_range_iff.2 (by omega))
    (f := fun _ => (∑ j ∈ range m, expectation w (regret π x y z D G n (j * L))) / m)
    (g := fun j => expectation w (regret π x y z D G n (j * L))) (by
      rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ hm'.ne'])
  exact ⟨j, mem_range.1 hj, hle⟩

/-! ### Consequences -/

/-- **If $D > 0$ and the outcomes are finitely many with nonnegative weights of sum $1$, then for
every policy, with $R_{\mathrm{none}}$ its mean regret without change: over $n = mL$ steps, if $G
\ge 0$, $R_{\mathrm{none}} > 0$ and $2R_{\mathrm{none}}/D \le m \le 4R_{\mathrm{none}}/D$, some
change has a mean regret of at least $GDn/(8R_{\mathrm{none}})$; over $n = L^2$ steps, if $G = D$
and $L \ge 1$, one of $L + 1$ problems has a mean regret of at least $D\sqrt{n}/2$.** Two arms are
played for $n$ steps, numbered from $0$. An outcome $\omega$ fixes the reward $x_t(\omega)$ that the
first arm would pay at the step $t$, the rewards $y_t(\omega)$ and $z_t(\omega)$ that the second arm
would pay at the step $t$ before and after the change, and the randomness of the policy. When the
change is at the step $c$, the second arm pays $y_t(\omega)$ at the steps $t < c$ and $z_t(\omega)$
at the steps $t \ge c$. At each step a policy chooses an arm from the outcome $\omega$ and the list
of the rewards it has seen at the earlier steps; it does not know the step of the change. The regret
of a run with the change at the step $c$ counts $D$ for each play of the second arm at a step $t <
c$ and $G$ for each play of the first arm at a step $t \ge c$, among the first $n$ steps. The
outcomes are finitely many, with weights $w(\omega) \ge 0$ of sum $1$; $R(c)$ is the mean regret of
the run with the change at the step $c$, and $R_{\mathrm{none}} = R(n)$ the mean regret without
change, the change at the step $n$, just after the last one. Then:

1. for $G \ge 0$ and natural numbers $m$, $L$, with $n = mL$: if $R_{\mathrm{none}} > 0$ and
   $2R_{\mathrm{none}}/D \le m \le 4R_{\mathrm{none}}/D$, then
   $GDmL/(8R_{\mathrm{none}}) \le R(jL)$ for some $j < m$;
2. for $G = D$ and a natural number $L \ge 1$, with $n = L^2$: $DL \le R_{\mathrm{none}} + R(jL)$
   for some $j < L$;
3. for $G = D$ and a natural number $L \ge 1$, with $n = L^2$: $DL/2 \le R(jL)$ for some $j \le L$,
   the case $j = L$ being the problem without change.

Source: a lower bound of the order of $\sqrt{n}$ on the regret of every policy for problems with one
change is shown by A. Garivier and E. Moulines, *On Upper-Confidence Bound Policies for Switching
Bandit Problems*, ALT 2011 (not read; unverified). Derived here: these bounds with their constants,
with their proofs. -/
theorem one_change_consequences [Fintype Ω] (π : Ω → List ℝ → Bool) (x y z : Ω → ℕ → ℝ)
    {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) {D : ℝ} (hD : 0 < D) :
    (∀ {G : ℝ} {m L : ℕ}, 0 ≤ G → 0 < expectation w (regret π x y z D G (m * L) (m * L)) →
      2 * expectation w (regret π x y z D G (m * L) (m * L)) / D ≤ m →
      m ≤ 4 * expectation w (regret π x y z D G (m * L) (m * L)) / D →
      ∃ j < m, G * D * (m * L) / (8 * expectation w (regret π x y z D G (m * L) (m * L))) ≤
        expectation w (regret π x y z D G (m * L) (j * L))) ∧
    (∀ {L : ℕ}, 1 ≤ L → ∃ j < L, D * L ≤ expectation w (regret π x y z D D (L * L) (L * L)) +
        expectation w (regret π x y z D D (L * L) (j * L))) ∧
    (∀ {L : ℕ}, 1 ≤ L → ∃ j ≤ L,
      D * L / 2 ≤ expectation w (regret π x y z D D (L * L) (j * L))) := by
  have hb := fun (G : ℝ) (m L : ℕ) => one_change_lower_bound (n := m * L) π x y z (D := D)
    (G := G) (m := m) (L := L) le_rfl
  -- with `m` blocks, the half of `L` and the bound `n / R` for the mean regret `R` without change
  have ha : ∀ {G : ℝ} {m L : ℕ}, 0 ≤ G →
      0 < expectation w (regret π x y z D G (m * L) (m * L)) →
      2 * expectation w (regret π x y z D G (m * L) (m * L)) / D ≤ m →
      m ≤ 4 * expectation w (regret π x y z D G (m * L) (m * L)) / D →
      ∃ j < m, G * D * (m * L) / (8 * expectation w (regret π x y z D G (m * L) (m * L))) ≤
        expectation w (regret π x y z D G (m * L) (j * L)) := by
    intro G m L hG hR h2 h4
    set R := expectation w (regret π x y z D G (m * L) (m * L)) with hRdef
    have hmpos : (0 : ℝ) < m := lt_of_lt_of_le (div_pos (by linarith) hD) h2
    have hm : 1 ≤ m := by exact_mod_cast hmpos
    obtain ⟨havg, j, hj, hle⟩ := (hb G m L).2 hD hG hm w hw0 hw1
    refine ⟨j, hj, le_trans ?_ (havg.trans hle)⟩
    have h2' : 2 * R ≤ D * m := by
      rw [div_le_iff₀ hD] at h2
      linarith
    have h4' : D * m ≤ 4 * R := by
      rw [le_div_iff₀ hD] at h4
      linarith
    have hhalf : 1 / 2 ≤ 1 - R / (D * m) := by
      have : R / (D * m) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < D * m)]
        linarith
      linarith
    have hGL : 0 ≤ G * L := mul_nonneg hG (Nat.cast_nonneg _)
    have hq : D * m / (8 * R) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8 * R)]
      linarith
    calc G * D * (m * L) / (8 * R) = G * L * (D * m / (8 * R)) := by ring
      _ ≤ G * L * (1 / 2) := mul_le_mul_of_nonneg_left hq hGL
      _ ≤ G * L * (1 - R / (D * m)) := mul_le_mul_of_nonneg_left hhalf hGL
  -- with `L` blocks of `L` steps and `G = D`
  have hsq : ∀ {L : ℕ}, 1 ≤ L → ∃ j < L, D * L ≤
      expectation w (regret π x y z D D (L * L) (L * L)) +
        expectation w (regret π x y z D D (L * L) (j * L)) := by
    intro L hL
    obtain ⟨havg, j, hj, hle⟩ := (hb D L L).2 hD hD.le hL w hw0 hw1
    refine ⟨j, hj, ?_⟩
    have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
    have : D * L * (1 - expectation w (regret π x y z D D (L * L) (L * L)) / (D * L)) =
        D * L - expectation w (regret π x y z D D (L * L) (L * L)) := by
      field_simp
    linarith
  refine ⟨ha, hsq, fun {L} hL => ?_⟩
  obtain ⟨j, hj, hle⟩ := hsq hL
  by_cases h0 : D * L / 2 ≤ expectation w (regret π x y z D D (L * L) (L * L))
  · exact ⟨L, le_rfl, h0⟩
  · exact ⟨j, hj.le, by linarith⟩

/-! ### A policy that keeps trying -/

-- The policy has seen one reward at each earlier step.
private theorem length_seen (π : Ω → List ℝ → Bool) (x y z : Ω → ℕ → ℝ) (c : ℕ) (ω : Ω)
    (t : ℕ) : (seen π x y z c ω t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [seen, ih]

-- When the policy plays the second arm.
private theorem tryEvery_eq_true (L : ℕ) (h : List ℝ) :
    tryEvery L () h = true ↔ L ∣ h.length ∨ (1 : ℝ) ∈ h := by
  unfold tryEvery
  exact decide_eq_true_iff

-- With sure rewards, the policy has seen the reward `1` exactly after the first multiple `k` of
-- `L` from the change on.
private theorem one_mem_seen {L c k : ℕ} (hkc : c ≤ k) (hkL : L ∣ k)
    (hmin : ∀ k', c ≤ k' → L ∣ k' → k ≤ k') (t : ℕ) :
    (1 : ℝ) ∈ seen (tryEvery L) (fun _ _ => 1 / 2) (fun _ _ => 0) (fun _ _ => 1) c () t ↔
      k < t := by
  induction t with
  | zero => simp [seen]
  | succ t ih =>
    have harm : tryEvery L ()
        (seen (tryEvery L) (fun _ _ => 1 / 2) (fun _ _ => 0) (fun _ _ => 1) c () t) = true ↔
        L ∣ t ∨ k < t := by
      rw [tryEvery_eq_true, length_seen, ih]
    simp only [seen, List.mem_append, List.mem_singleton, ih]
    rcases lt_trichotomy k t with hkt | hkt | hkt
    · simp only [hkt, true_or, true_iff]
      omega
    · subst hkt
      have ha : tryEvery L ()
          (seen (tryEvery L) (fun _ _ => 1 / 2) (fun _ _ => 0) (fun _ _ => 1) c () k) = true :=
        harm.2 (Or.inl hkL)
      simp only [ha, ↓reduceIte, not_lt.2 hkc]
      exact iff_of_true (Or.inr trivial) (Nat.lt_succ_self k)
    · have hfalse : ¬ k < t + 1 := by omega
      simp only [hfalse, iff_false, not_or, not_lt.2 hkt.le, not_false_eq_true, true_and]
      by_cases ha : tryEvery L ()
          (seen (tryEvery L) (fun _ _ => 1 / 2) (fun _ _ => 0) (fun _ _ => 1) c () t) = true
      · have hLt : L ∣ t := by
          rcases harm.1 ha with h | h
          · exact h
          · omega
        by_cases htc : t < c
        · simp only [ha, htc, ↓reduceIte]
          norm_num
        · exact absurd (hmin t (not_lt.1 htc) hLt) (not_le.2 hkt)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte]
        norm_num

-- The multiples of `L` below `m L` are `m`.
private theorem card_dvd {L : ℕ} (hL : 1 ≤ L) (m : ℕ) : #{t ∈ range (m * L) | L ∣ t} = m := by
  rw [mul_comm, card_filter_multiples L m hL _ fun _ h => h]
  simp

/-- **When the first arm always pays $1/2$, the second arm $0$ before the change and $1$ after it,
and $D = G = 1/2$, the policy that tries the second arm at the steps $0, L, 2L, \dots$ with
$L \ge 1$ and keeps it once it pays $1$ loses exactly $m/2$ over $mL$ steps without change, and at
most $m/2 + (L - 1)/2$ for a change at any step; for $m = L$ both are at most $L = \sqrt{n}$.** Let
$L \ge 1$ and $m$ be natural numbers. The first arm pays $1/2$ at every step; the second arm pays
$0$ before the change and $1$ from the change on; the policy plays the second arm at the steps that
are multiples of $L$ and at every step after it has seen a reward $1$. The regret counts $1/2$ for
each play of the second arm before the change and $1/2$ for each play of the first arm from the
change on. Then:

1. over $n = mL$ steps without change, the change at the step $n$, the regret is $m/2$;
2. over $n = mL$ steps with the change at any step $c$, the regret is at most $m/2 + (L - 1)/2$;
3. over $n = L^2$ steps with the change at any step $c$, the regret is at most $L$.

Source: derived here. -/
theorem try_every_regret {m L : ℕ} (hL : 1 ≤ L) :
    regret (tryEvery L) (fun _ _ => 1 / 2) (fun _ _ => 0) (fun _ _ => 1) (1 / 2) (1 / 2)
      (m * L) (m * L) () = m / 2 ∧
    (∀ c, regret (tryEvery L) (fun _ _ => 1 / 2) (fun _ _ => 0) (fun _ _ => 1) (1 / 2) (1 / 2)
      (m * L) c () ≤ m / 2 + ((L : ℝ) - 1) / 2) ∧
    ∀ c, regret (tryEvery L) (fun _ _ => 1 / 2) (fun _ _ => 0) (fun _ _ => 1) (1 / 2) (1 / 2)
      (L * L) c () ≤ L := by
  -- the first multiple of `L` from the change on
  have hex : ∀ c : ℕ, ∃ k, c ≤ k ∧ L ∣ k := fun c => ⟨L * c, Nat.le_mul_of_pos_left c hL,
    dvd_mul_right L c⟩
  have hk : ∀ c, c ≤ Nat.find (hex c) ∧ L ∣ Nat.find (hex c) := fun c => Nat.find_spec (hex c)
  have hmin : ∀ c k', c ≤ k' → L ∣ k' → Nat.find (hex c) ≤ k' := fun c k' h1 h2 =>
    Nat.find_min' (hex c) ⟨h1, h2⟩
  have hlt : ∀ c, Nat.find (hex c) < c + L := fun c => by
    by_contra hge
    push Not at hge
    have h1 : c ≤ Nat.find (hex c) - L := by omega
    have h2 : L ∣ Nat.find (hex c) - L := Nat.dvd_sub (hk c).2 dvd_rfl
    have := hmin c _ h1 h2
    omega
  -- the arms of the run with the change at `c`
  have harm : ∀ c t, arm (tryEvery L) (fun _ _ => 1 / 2) (fun _ _ => 0) (fun _ _ => 1) c () t =
      true ↔ L ∣ t ∨ Nat.find (hex c) < t := fun c t => by
    rw [arm, tryEvery_eq_true, length_seen,
      one_mem_seen (hk c).1 (hk c).2 (hmin c) t]
  -- the general bound
  have hbound : ∀ m c, regret (tryEvery L) (fun _ _ => 1 / 2) (fun _ _ => 0) (fun _ _ => 1)
      (1 / 2) (1 / 2) (m * L) c () ≤ m / 2 + ((L : ℝ) - 1) / 2 := fun m c => by
    have h1 : #{t ∈ range (m * L) | t < c ∧
        arm (tryEvery L) (fun _ _ => 1 / 2) (fun _ _ => 0) (fun _ _ => 1) c () t = true} ≤ m := by
      refine le_trans (card_le_card fun t ht => ?_) (card_dvd hL m).le
      rw [mem_filter] at ht ⊢
      refine ⟨ht.1, ?_⟩
      rcases (harm c t).1 ht.2.2 with h | h
      · exact h
      · have := (hk c).1
        omega
    have h2 : #{t ∈ range (m * L) | c ≤ t ∧
        arm (tryEvery L) (fun _ _ => 1 / 2) (fun _ _ => 0) (fun _ _ => 1) c () t = false} ≤
        L - 1 := by
      refine (card_le_card (t := Ico c (Nat.find (hex c))) fun t ht => ?_).trans ?_
      · rw [mem_filter] at ht
        rw [mem_Ico]
        have hnot := ht.2.2
        have hn : ¬ (L ∣ t ∨ Nat.find (hex c) < t) := fun h => by
          rw [← harm c t] at h
          rw [h] at hnot
          exact absurd hnot (by decide)
        push Not at hn
        refine ⟨ht.2.1, lt_of_le_of_ne hn.2 fun h => hn.1 (h ▸ (hk c).2)⟩
      · rw [Nat.card_Ico]
        have := hlt c
        omega
    have h1' : (#{t ∈ range (m * L) | t < c ∧
        arm (tryEvery L) (fun _ _ => 1 / 2) (fun _ _ => 0) (fun _ _ => 1) c () t = true} : ℝ) ≤
        m := by exact_mod_cast h1
    have h2' : (#{t ∈ range (m * L) | c ≤ t ∧
        arm (tryEvery L) (fun _ _ => 1 / 2) (fun _ _ => 0) (fun _ _ => 1) c () t = false} : ℝ) ≤
        (L : ℝ) - 1 := by
      have : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
        rw [Nat.cast_sub hL, Nat.cast_one]
      rw [← this]
      exact_mod_cast h2
    rw [regret]
    linarith
  refine ⟨?_, hbound m, fun c => (hbound L c).trans (by linarith)⟩
  -- without change the second arm is played at the multiples of `L` only
  have hfilter : (range (m * L)).filter (fun t => t < m * L ∧
      arm (tryEvery L) (fun _ _ => 1 / 2) (fun _ _ => 0) (fun _ _ => 1) (m * L) () t = true) =
      (range (m * L)).filter (fun t => L ∣ t) := by
    ext t
    simp only [mem_filter, mem_range, harm]
    have := (hk (m * L)).1
    constructor
    · rintro ⟨h1, -, h | h⟩
      · exact ⟨h1, h⟩
      · omega
    · rintro ⟨h1, h⟩
      exact ⟨h1, h1, Or.inl h⟩
  have hempty : (range (m * L)).filter (fun t => m * L ≤ t ∧
      arm (tryEvery L) (fun _ _ => 1 / 2) (fun _ _ => 0) (fun _ _ => 1) (m * L) () t =
        false) = ∅ := by
    ext t
    simp only [mem_filter, mem_range, notMem_empty, iff_false, not_and]
    intro h1 h2
    omega
  rw [regret, hfilter, hempty, card_dvd hL, card_empty, Nat.cast_zero, mul_zero, add_zero]
  ring

end Cslib.MachineLearning.Bandit.OneChange
