/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.BradleyTerryPlackettLuce
public import MathlibExt.GameTheory.SocialChoice.MaximalLotteries
public import Mathlib.Order.SaddlePoint
public import Mathlib.Probability.ProbabilityMassFunction.Monad
import MathlibExt.GameTheory.SymmetricZeroSumGame

/-!
# The unregularized preference game

Let $Y$ be a finite nonempty set of responses and $P : Y \times Y \to \mathbb{R}$ a preference
with $P(y, y') + P(y', y) = 1$, read as the probability that $y$ is preferred to $y'$. For
policies $\pi, \pi'$ (probability mass functions on $Y$), the preference of $\pi$ over $\pi'$ is
$\mathcal{P}(\pi \succ \pi') = \sum_{y, y'} \pi(y)\, \pi'(y')\, P(y, y')$. In the game where one
player chooses $\pi$ to maximize $\mathcal{P}(\pi \succ \pi')$ and the other chooses $\pi'$ to
minimize it, a von Neumann winner is a policy $\pi$ with $\mathcal{P}(\pi \succ \pi') \ge 1/2$ for
every $\pi'$. This file proves:

* a policy is a von Neumann winner exactly when it is a symmetric equilibrium of the game;
* a von Neumann winner exists, since the matrix $P^{\mathsf T} - 1/2$ is skew-symmetric, and the
  value of the game is $1/2$;
* the point mass at a response is a von Neumann winner exactly when the response is preferred to
  every other with probability at least $1/2$, and it is the only one when these preferences are
  strict;
* for Bradley–Terry preferences, the von Neumann winners are the policies that charge only
  responses of maximal reward;
* for majority preferences of voters with strict rankings, the von Neumann winners are the maximal
  lotteries.

## Implementation notes

The preference between policies is defined here, in its own namespace, with the same formula as
the regularized preference game uses; it is not documented, so that it gets no page of its own.
Existence comes from the solution of the symmetric zero-sum game with the skew-symmetric matrix
$P^{\mathsf T} - 1/2$ on the standard simplex, turned into a probability mass function. For
majority preferences, $P(a, b) - 1/2 = M_{ab} / (2N)$ for all candidates $a, b$, where $M$ is the
majority margin and $N$ the number of voters, so the two conditions differ by a positive factor.

## References

* R. Munos et al., *Nash Learning from Human Feedback*, ICML 2024 (not read; unverified), for the
  preference game.
-/

@[expose] public section

namespace Cslib.MachineLearning.PreferenceGame.Unregularized

open Matrix Convexity

variable {Y : Type*} [Fintype Y]

/-! ### Preferences between policies -/

-- The preference of the policy `π` over the policy `π'`:
-- `𝒫(π ≻ π') = ∑ y, π(y) ∑ y', π'(y') P(y, y')`, the formula of the regularized preference game.
@[nolint docBlame]
noncomputable def preference (P : Y → Y → ℝ) (π π' : PMF Y) : ℝ :=
  ∑ y, (π y).toReal * ∑ y', (π' y').toReal * P y y'

private theorem sum_toReal_eq_one (p : PMF Y) : ∑ y, (p y).toReal = 1 := by
  have h := p.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum fun y _ => p.apply_ne_top y, h, ENNReal.toReal_one]

private theorem preference_eq_sum (P : Y → Y → ℝ) (π π' : PMF Y) :
    preference P π π' = ∑ y, ∑ y', (π y).toReal * (π' y').toReal * P y y' := by
  unfold preference
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y' _ => by ring

-- `𝒫(π ≻ π') + 𝒫(π' ≻ π) = 1`.
theorem preference_add_preference_swap {P : Y → Y → ℝ} (hP : ∀ y y', P y y' + P y' y = 1)
    (π π' : PMF Y) : preference P π π' + preference P π' π = 1 := by
  have h2 : preference P π' π = ∑ y, ∑ y', (π y).toReal * (π' y').toReal * P y' y := by
    rw [preference_eq_sum, Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => by ring
  rw [preference_eq_sum, h2, ← Finset.sum_add_distrib]
  calc ∑ y, (∑ y', (π y).toReal * (π' y').toReal * P y y' +
        ∑ y', (π y).toReal * (π' y').toReal * P y' y)
      = ∑ y, ∑ y', (π y).toReal * (π' y').toReal := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y' _ => by rw [← mul_add, hP, mul_one]
    _ = 1 := by rw [← Finset.sum_mul_sum, sum_toReal_eq_one, sum_toReal_eq_one, one_mul]

-- `𝒫(π ≻ π) = 1/2`.
theorem preference_self {P : Y → Y → ℝ} (hP : ∀ y y', P y y' + P y' y = 1) (π : PMF Y) :
    preference P π π = 1 / 2 := by
  linarith [preference_add_preference_swap hP π π]

-- The preference of `π` over the point mass at `y` is `∑ y', π(y') P(y', y)`.
theorem preference_pure_right (P : Y → Y → ℝ) (π : PMF Y) (y : Y) :
    preference P π (PMF.pure y) = ∑ y', (π y').toReal * P y' y := by
  classical
  unfold preference
  refine Finset.sum_congr rfl fun y' _ => ?_
  congr 1
  rw [Finset.sum_eq_single y (fun b _ hb => by simp [PMF.pure_apply, hb]) (by simp)]
  simp [PMF.pure_apply]

-- The preference of the point mass at `y` over `π'` is `∑ y', π'(y') P(y, y')`.
theorem preference_pure_left (P : Y → Y → ℝ) (y : Y) (π' : PMF Y) :
    preference P (PMF.pure y) π' = ∑ y', (π' y').toReal * P y y' := by
  classical
  unfold preference
  rw [Finset.sum_eq_single y (fun b _ hb => by simp [PMF.pure_apply, hb]) (by simp)]
  simp [PMF.pure_apply]

-- The preference of `π` over `π'` is the `π'`-average of the preferences of `π` over point masses.
private theorem preference_eq_sum_pure (P : Y → Y → ℝ) (π π' : PMF Y) :
    preference P π π' = ∑ y', (π' y').toReal * preference P π (PMF.pure y') := by
  simp_rw [preference_pure_right, preference_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => by ring

-- A bound on the preference between any two policies, used for suprema and infima.
private theorem abs_preference_le (P : Y → Y → ℝ) (π π' : PMF Y) :
    |preference P π π'| ≤ ∑ y, ∑ y', |P y y'| := by
  rw [preference_eq_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y' _ => ?_)
  have ha : (π y).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using π.coe_le_one y)
  have hb : (π' y').toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using π'.coe_le_one y')
  rw [abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg]
  calc (π y).toReal * (π' y').toReal * |P y y'| ≤ 1 * 1 * |P y y'| := by
        gcongr
    _ = |P y y'| := by ring

/-! ### Von Neumann winners -/

/-- **Von Neumann winner of a preference game.** Let $Y$ be a finite set of responses and $P : Y
\times Y \to \mathbb{R}$ a preference, $P(y, y')$ being read as the probability that $y$ is
preferred to $y'$. For probability mass functions $\pi$ and $\pi'$ on $Y$ (policies), let

$$\mathcal{P}(\pi \succ \pi') = \sum_{y \in Y} \sum_{y' \in Y} \pi(y)\, \pi'(y')\, P(y, y').$$

A policy $\pi$ is a von Neumann winner if $\mathcal{P}(\pi \succ \pi') \ge 1/2$ for every policy
$\pi'$.

Source: R. Munos et al., *Nash Learning from Human Feedback*, ICML 2024 (not read; unverified),
for the preference game. -/
def IsVonNeumannWinner (P : Y → Y → ℝ) (π : PMF Y) : Prop :=
  ∀ π' : PMF Y, 1 / 2 ≤ preference P π π'

-- It suffices to test the point masses.
theorem isVonNeumannWinner_iff_forall_pure {P : Y → Y → ℝ} {π : PMF Y} :
    IsVonNeumannWinner P π ↔ ∀ y, 1 / 2 ≤ ∑ y', (π y').toReal * P y' y := by
  refine ⟨fun h y => preference_pure_right P π y ▸ h (PMF.pure y), fun h π' => ?_⟩
  rw [preference_eq_sum_pure]
  calc (1 / 2 : ℝ) = ∑ y', (π' y').toReal * (1 / 2) := by
        rw [← Finset.sum_mul, sum_toReal_eq_one, one_mul]
    _ ≤ ∑ y', (π' y').toReal * preference P π (PMF.pure y') :=
        Finset.sum_le_sum fun y' _ => mul_le_mul_of_nonneg_left
          (preference_pure_right P π y' ▸ h y') ENNReal.toReal_nonneg

/-- **Von Neumann winners are the symmetric equilibria of the preference game.** Let $Y$ be a finite
set of responses and $P : Y \times Y \to \mathbb{R}$ a preference with $P(y, y') + P(y', y) = 1$ for
all $y, y'$. For probability mass functions $\pi$ and $\pi'$ on $Y$ (policies), let $\mathcal{P}(\pi
\succ \pi') = \sum_{y, y' \in Y} \pi(y)\, \pi'(y')\, P(y, y')$. Then a policy $\pi$ is a von Neumann
winner, that is, $\mathcal{P}(\pi \succ \pi') \ge 1/2$ for every policy $\pi'$, if and only if the
pair $(\pi, \pi)$ is an equilibrium of the zero-sum game in which one player chooses $\pi_1$ to
maximize $\mathcal{P}(\pi_1 \succ \pi_2)$ and the other chooses $\pi_2$ to minimize it:

$$\mathcal{P}(\pi_1 \succ \pi) \le \mathcal{P}(\pi \succ \pi_2)
  \quad \text{for all policies } \pi_1, \pi_2.$$

Source: R. Munos et al., *Nash Learning from Human Feedback*, ICML 2024 (not read; unverified),
for the preference game; the equivalence is derived here. -/
theorem isVonNeumannWinner_iff_isSaddlePointOn {P : Y → Y → ℝ}
    (hP : ∀ y y', P y y' + P y' y = 1) {π : PMF Y} :
    IsVonNeumannWinner P π ↔
      IsSaddlePointOn Set.univ Set.univ (fun π₂ π₁ : PMF Y => preference P π₁ π₂) π π := by
  refine ⟨fun h π₂ _ π₁ _ => ?_, fun h π₂ => ?_⟩
  · have h1 := preference_add_preference_swap hP π π₁
    have h2 := h π₁
    have h3 := h π₂
    simp only
    linarith
  · have := h π₂ (Set.mem_univ _) π (Set.mem_univ _)
    simp only at this
    rwa [preference_self hP] at this

/-- **A von Neumann winner exists.** Let $Y$ be a finite nonempty set of responses and $P : Y \times
Y \to \mathbb{R}$ a preference with $P(y, y') + P(y', y) = 1$ for all $y, y'$. For probability mass
functions $\pi$ and $\pi'$ on $Y$ (policies), let $\mathcal{P}(\pi \succ \pi') = \sum_{y, y' \in Y}
\pi(y)\, \pi'(y')\, P(y, y')$. Then some policy $\pi^*$ is a von Neumann winner: $\mathcal{P}(\pi^*
\succ \pi) \ge 1/2$ for every policy $\pi$. No bound on the values of $P$ is needed.

Source: R. Munos et al., *Nash Learning from Human Feedback*, ICML 2024 (not read; unverified),
for the preference game; the existence is derived here. -/
theorem exists_isVonNeumannWinner [Nonempty Y] {P : Y → Y → ℝ}
    (hP : ∀ y y', P y y' + P y' y = 1) : ∃ π : PMF Y, IsVonNeumannWinner P π := by
  classical
  let A : Matrix Y Y ℝ := fun i j => P j i - 1 / 2
  have hA : Aᵀ = -A := by
    ext i j
    change P i j - 1 / 2 = -(P j i - 1 / 2)
    linarith [hP i j]
  obtain ⟨z, -, hz⟩ := MathlibExt.GameTheory.exists_isSymmetricZeroSumSolution hA
  have hw : ∑ y, z.weights y = 1 := by
    have := z.total
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
  let π : PMF Y := PMF.ofFintype (fun y => ENNReal.ofReal (z.weights y)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => z.weights_nonneg y, hw, ENNReal.ofReal_one])
  have hπ : ∀ y, (π y).toReal = z.weights y := fun y => by
    simp only [π, PMF.ofFintype_apply, ENNReal.toReal_ofReal (z.weights_nonneg y)]
  refine ⟨π, isVonNeumannWinner_iff_forall_pure.2 fun y => ?_⟩
  have hy : 0 ≤ ∑ j, (P j y - 1 / 2) * z.weights j := hz y
  simp_rw [hπ]
  calc (1 / 2 : ℝ) = ∑ j, z.weights j * (1 / 2) := by rw [← Finset.sum_mul, hw, one_mul]
    _ ≤ ∑ j, z.weights j * P j y := by
        rw [← sub_nonneg, ← Finset.sum_sub_distrib]
        convert hy using 2 with j
        ring

/-- **The value of the preference game is one half.** Let $Y$ be a finite nonempty set of responses
and $P : Y \times Y \to \mathbb{R}$ a preference with $P(y, y') + P(y', y) = 1$ for all $y, y'$. For
probability mass functions $\pi$ and $\pi'$ on $Y$ (policies), let $\mathcal{P}(\pi \succ \pi') =
\sum_{y, y' \in Y} \pi(y)\, \pi'(y')\, P(y, y')$. Then

$$\sup_{\pi} \inf_{\pi'} \mathcal{P}(\pi \succ \pi') = \inf_{\pi'} \sup_{\pi}
  \mathcal{P}(\pi \succ \pi') = \frac12,$$

the suprema and infima ranging over all policies.

Source: R. Munos et al., *Nash Learning from Human Feedback*, ICML 2024 (not read; unverified),
for the preference game; the value is derived here. -/
theorem iSup_iInf_preference_eq_and_iInf_iSup_preference_eq [Nonempty Y] {P : Y → Y → ℝ}
    (hP : ∀ y y', P y y' + P y' y = 1) :
    (⨆ π : PMF Y, ⨅ π' : PMF Y, preference P π π') = 1 / 2 ∧
      (⨅ π' : PMF Y, ⨆ π : PMF Y, preference P π π') = 1 / 2 := by
  have : Nonempty (PMF Y) := ⟨PMF.pure (Classical.arbitrary Y)⟩
  obtain ⟨πs, hπs⟩ := exists_isVonNeumannWinner hP
  set B := ∑ y, ∑ y', |P y y'|
  have hbdd_below (π : PMF Y) : BddBelow (Set.range fun π' => preference P π π') :=
    ⟨-B, by
      rintro _ ⟨π', rfl⟩
      exact neg_le_of_abs_le (abs_preference_le P π π')⟩
  have hbdd_above (π' : PMF Y) : BddAbove (Set.range fun π => preference P π π') :=
    ⟨B, by
      rintro _ ⟨π, rfl⟩
      exact le_of_abs_le (abs_preference_le P π π')⟩
  have hinf_le (π : PMF Y) : (⨅ π', preference P π π') ≤ 1 / 2 :=
    (ciInf_le (hbdd_below π) π).trans_eq (preference_self hP π)
  have hsup_ge (π' : PMF Y) : 1 / 2 ≤ ⨆ π, preference P π π' :=
    (preference_self hP π').symm.le.trans (le_ciSup (hbdd_above π') π')
  refine ⟨le_antisymm (ciSup_le hinf_le) ?_, le_antisymm ?_ (le_ciInf hsup_ge)⟩
  · exact le_ciSup_of_le ⟨1 / 2, by rintro _ ⟨π, rfl⟩; exact hinf_le π⟩ πs (le_ciInf hπs)
  · refine ciInf_le_of_le ⟨1 / 2, by rintro _ ⟨π', rfl⟩; exact hsup_ge π'⟩ πs (ciSup_le ?_)
    intro π
    linarith [preference_add_preference_swap hP π πs, hπs π]

/-! ### Condorcet winners -/

/-- **Point masses that are von Neumann winners are the weak Condorcet winners.** Let $Y$ be a
finite set of responses and $P : Y \times Y \to \mathbb{R}$ a preference with $P(y, y') + P(y', y) =
1$ for all $y, y'$. For probability mass functions $\pi$ and $\pi'$ on $Y$ (policies), let
$\mathcal{P}(\pi \succ \pi') = \sum_{y, y' \in Y} \pi(y)\, \pi'(y')\, P(y, y')$, and call $\pi$ a
von Neumann winner if $\mathcal{P}(\pi \succ \pi') \ge 1/2$ for every policy $\pi'$. Then for a
response $y$, the point mass $\delta_y$ at $y$ is a von Neumann winner if and only if $y$ is a weak
Condorcet winner: $P(y, y') \ge 1/2$ for every response $y' \ne y$.

Source: R. Munos et al., *Nash Learning from Human Feedback*, ICML 2024 (not read; unverified),
for the preference game; the equivalence is derived here. -/
theorem isVonNeumannWinner_pure_iff {P : Y → Y → ℝ} (hP : ∀ y y', P y y' + P y' y = 1) (y : Y) :
    IsVonNeumannWinner P (PMF.pure y) ↔ ∀ y', y' ≠ y → 1 / 2 ≤ P y y' := by
  have hyy : P y y = 1 / 2 := by linarith [hP y y]
  constructor
  · intro h y' _
    have := h (PMF.pure y')
    rwa [preference_pure_left, Finset.sum_eq_single y' (fun b _ hb => by
      simp [PMF.pure_apply, hb]) (by simp), PMF.pure_apply_self, ENNReal.toReal_one,
      one_mul] at this
  · intro h π'
    rw [preference_pure_left]
    calc (1 / 2 : ℝ) = ∑ y', (π' y').toReal * (1 / 2) := by
          rw [← Finset.sum_mul, sum_toReal_eq_one, one_mul]
      _ ≤ ∑ y', (π' y').toReal * P y y' := Finset.sum_le_sum fun y' _ => by
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          by_cases hy' : y' = y
          · rw [hy', hyy]
          · exact h y' hy'

omit [Fintype Y] in
-- A probability mass function that vanishes off `y` is the point mass at `y`.
private theorem eq_pure_of_forall_ne {π : PMF Y} {y : Y} (h : ∀ y', y' ≠ y → π y' = 0) :
    π = PMF.pure y := by
  have hsupp : π.support = {y} := by
    refine Set.Subset.antisymm (fun y' hy' => ?_) ?_
    · by_contra hne
      exact (PMF.mem_support_iff π y').1 hy' (h y' hne)
    · obtain ⟨y', hy'⟩ := π.support_nonempty
      have : y' = y := by
        by_contra hne
        exact (PMF.mem_support_iff π y').1 hy' (h y' hne)
      rintro _ rfl
      rwa [← this]
  rw [← PMF.support_pure y] at hsupp
  ext y'
  by_cases hy' : y' = y
  · subst hy'
    rw [(PMF.apply_eq_one_iff π y').2 (hsupp.trans (PMF.support_pure y')), PMF.pure_apply_self]
  · simp [h y' hy', PMF.pure_apply, hy']

/-- **A strict Condorcet winner is the only von Neumann winner.** Let $Y$ be a finite set of
responses and $P : Y \times Y \to \mathbb{R}$ a preference with $P(y, y') + P(y', y) = 1$ for all
$y, y'$. For probability mass functions $\pi$ and $\pi'$ on $Y$ (policies), let $\mathcal{P}(\pi
\succ \pi') = \sum_{y, y' \in Y} \pi(y)\, \pi'(y')\, P(y, y')$, and call $\pi$ a von Neumann winner
if $\mathcal{P}(\pi \succ \pi') \ge 1/2$ for every policy $\pi'$. Let $y$ be a Condorcet winner:
$P(y, y') > 1/2$ for every response $y' \ne y$. Then a policy is a von Neumann winner if and only if
it is the point mass $\delta_y$ at $y$.

Source: R. Munos et al., *Nash Learning from Human Feedback*, ICML 2024 (not read; unverified),
for the preference game; the uniqueness is derived here. -/
theorem isVonNeumannWinner_iff_eq_pure {P : Y → Y → ℝ} (hP : ∀ y y', P y y' + P y' y = 1)
    {y : Y} (hy : ∀ y', y' ≠ y → 1 / 2 < P y y') {π : PMF Y} :
    IsVonNeumannWinner P π ↔ π = PMF.pure y := by
  refine ⟨fun h => eq_pure_of_forall_ne fun y₀ hy₀ => ?_, fun h => h ▸
    (isVonNeumannWinner_pure_iff hP y).2 fun y' hy' => (hy y' hy').le⟩
  by_contra hne
  have hyy : P y y = 1 / 2 := by linarith [hP y y]
  have hle : ∀ y' ∈ Finset.univ, (π y').toReal * P y' y ≤ (π y').toReal * (1 / 2) :=
    fun y' _ => by
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      by_cases hy' : y' = y
      · rw [hy', hyy]
      · linarith [hP y y', hy y' hy']
  have hlt : (π y₀).toReal * P y₀ y < (π y₀).toReal * (1 / 2) :=
    mul_lt_mul_of_pos_left (by linarith [hP y y₀, hy y₀ hy₀])
      (ENNReal.toReal_pos hne (π.apply_ne_top y₀))
  have hsum := Finset.sum_lt_sum hle ⟨y₀, Finset.mem_univ _, hlt⟩
  rw [← Finset.sum_mul, sum_toReal_eq_one, one_mul] at hsum
  have := isVonNeumannWinner_iff_forall_pure.1 h y
  linarith

/-! ### Bradley–Terry preferences -/

/-- **Von Neumann winners under Bradley–Terry preferences.** Let $X$ be a set of prompts, $Y$ a
finite set of responses, $r : X \times Y \to \mathbb{R}$ a reward, and $x$ a prompt. Take the
Bradley–Terry preference $P(y, y') = e^{r(x,y)} / (e^{r(x,y)} + e^{r(x,y')})$. For probability mass
functions $\pi$ and $\pi'$ on $Y$ (policies), let $\mathcal{P}(\pi \succ \pi') = \sum_{y, y' \in Y}
\pi(y)\, \pi'(y')\, P(y, y')$, and call $\pi$ a von Neumann winner if $\mathcal{P}(\pi \succ \pi')
\ge 1/2$ for every policy $\pi'$. Then a policy $\pi$ is a von Neumann winner if and only if it
charges only responses of maximal reward: for every $y$ with $\pi(y) > 0$, $r(x, y) \ge r(x, y')$
for every response $y'$.

Source: R. Munos et al., *Nash Learning from Human Feedback*, ICML 2024 (not read; unverified),
for the preference game; the characterization is derived here. -/
theorem isVonNeumannWinner_bradleyTerry_iff {X : Type*} (r : X × Y → ℝ) (x : X) (π : PMF Y) :
    IsVonNeumannWinner (bradleyTerry r x) π ↔ ∀ y, π y ≠ 0 → ∀ y', r (x, y') ≤ r (x, y) := by
  have hhalf : ∀ y y', 1 / 2 ≤ bradleyTerry r x y y' ↔ r (x, y') ≤ r (x, y) := fun y y' => by
    rw [bradleyTerry_eq_sigmoid, one_div, ← Real.sigmoid_zero, Real.sigmoid_le_iff, sub_nonneg]
  have hlt : ∀ y y', bradleyTerry r x y y' < 1 / 2 ↔ r (x, y) < r (x, y') := fun y y' => by
    rw [bradleyTerry_eq_sigmoid, one_div, ← Real.sigmoid_zero, Real.sigmoid_lt_iff, sub_neg]
  rw [isVonNeumannWinner_iff_forall_pure]
  constructor
  · intro h y hy y'
    by_contra hcon'
    have hcon := not_le.1 hcon'
    have : Nonempty Y := ⟨y⟩
    obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun y => r (x, y))
      Finset.univ_nonempty
    have hle : ∀ y'' ∈ Finset.univ, (π y'').toReal * bradleyTerry r x y'' m ≤
        (π y'').toReal * (1 / 2) := fun y'' _ => by
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      rcases (hm y'' (Finset.mem_univ _)).lt_or_eq with h' | h'
      · exact ((hlt y'' m).2 h').le
      · rw [bradleyTerry_eq_sigmoid, h', sub_self, Real.sigmoid_zero, one_div]
    have hstrict : (π y).toReal * bradleyTerry r x y m < (π y).toReal * (1 / 2) :=
      mul_lt_mul_of_pos_left ((hlt y m).2 (hcon.trans_le (hm y' (Finset.mem_univ _))))
        (ENNReal.toReal_pos hy (π.apply_ne_top y))
    have hsum := Finset.sum_lt_sum hle ⟨y, Finset.mem_univ _, hstrict⟩
    rw [← Finset.sum_mul, sum_toReal_eq_one, one_mul] at hsum
    linarith [h m]
  · intro h y
    calc (1 / 2 : ℝ) = ∑ y', (π y').toReal * (1 / 2) := by
          rw [← Finset.sum_mul, sum_toReal_eq_one, one_mul]
      _ ≤ ∑ y', (π y').toReal * bradleyTerry r x y' y := Finset.sum_le_sum fun y' _ => by
          by_cases hy' : π y' = 0
          · simp [hy']
          · exact mul_le_mul_of_nonneg_left ((hhalf y' y).2 (h y' hy' y)) ENNReal.toReal_nonneg

/-! ### Majority preferences and maximal lotteries -/

open Classical in
-- The number of voters with a property, as a filter of all voters.
private theorem natCard_eq_card_filter {V : Type*} [Fintype V] (q : V → Prop) :
    Nat.card {v // q v} = (Finset.univ.filter q).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

open MathlibExt.GameTheory.SocialChoice in
-- Under strict rankings, the voters ranking `a` above `b` and those ranking `b` above `a`
-- together make up all voters.
private theorem natCard_lt_add_natCard_lt {C V : Type*} [Fintype V]
    (prof : ArrowWanted.Profile C V) {a b : C} (hab : a ≠ b) :
    Nat.card {v // (prof v).lt a b} + Nat.card {v // (prof v).lt b a} = Fintype.card V := by
  classical
  rw [natCard_eq_card_filter, natCard_eq_card_filter]
  have h : (Finset.univ.filter fun v => (prof v).lt b a) =
      Finset.univ.filter fun v => ¬ (prof v).lt a b :=
    Finset.filter_congr fun v _ => ⟨fun hba hab' => (prof v).irrefl a
      ((prof v).trans hab' hba), fun hn => ((prof v).total hab).resolve_left hn⟩
  rw [h, Finset.card_filter_add_card_filter_not, Finset.card_univ]

open MathlibExt.GameTheory.SocialChoice in
/-- **Von Neumann winners of majority preferences are the maximal lotteries.** Let $C$ be a finite
set of candidates and $V$ a finite nonempty set of $N$ voters, each ranking the candidates by a
strict total order $\succ_v$. Let $P$ be the majority preference: $P(a, a) = 1/2$, and for $a \ne
b$, $P(a, b)$ is the fraction of voters who rank $a$ above $b$. For probability mass functions $\pi$
and $\pi'$ on $C$, let $\mathcal{P}(\pi \succ \pi') = \sum_{a, b \in C} \pi(a)\, \pi'(b)\, P(a, b)$.
Let $p$ be the point of the standard simplex with the same probabilities as $\pi$. Then
$\mathcal{P}(\pi \succ \pi') \ge 1/2$ for every $\pi'$ if and only if $p$ is a maximal lottery:
$\sum_a p_a M_{ab} \ge 0$ for every candidate $b$, where $M_{ab} = |\{v : a \succ_v b\}| - |\{v : b
\succ_v a\}|$ is the majority margin.

Source: R. Munos et al., *Nash Learning from Human Feedback*, ICML 2024 (not read; unverified),
for the preference game; the equivalence is derived here. -/
theorem isVonNeumannWinner_iff_isMaximalLottery {C V : Type*} [Fintype C] [DecidableEq C]
    [Fintype V] [Nonempty V] (prof : ArrowWanted.Profile C V) {P : C → C → ℝ}
    (hself : ∀ a, P a a = 1 / 2)
    (hmaj : ∀ a b, a ≠ b → P a b = Nat.card {v // (prof v).lt a b} / Fintype.card V)
    {π : PMF C} {p : StdSimplex ℝ C} (hp : ∀ c, p.weights c = (π c).toReal) :
    IsVonNeumannWinner P π ↔ IsMaximalLottery prof p := by
  have hN : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have hM : ∀ a b, P a b - 1 / 2 = (netPreference prof a b : ℝ) / (2 * Fintype.card V) := by
    intro a b
    by_cases hab : a = b
    · subst hab
      rw [hself, netPreference_self]
      simp
    · have hc := natCard_lt_add_natCard_lt prof hab
      rw [hmaj a b hab, netPreference, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
        ← natCard_eq_card_filter, ← natCard_eq_card_filter]
      have hc' : (Nat.card {v // (prof v).lt b a} : ℝ) =
          Fintype.card V - Nat.card {v // (prof v).lt a b} := by
        rw [← hc, Nat.cast_add]
        ring
      rw [hc']
      field_simp
      ring
  rw [isVonNeumannWinner_iff_forall_pure, IsMaximalLottery]
  refine forall_congr' fun b => ?_
  have key : ∑ a, (π a).toReal * P a b - 1 / 2 =
      (∑ a, p.weights a * (netPreference prof a b : ℝ)) / (2 * Fintype.card V) := by
    calc ∑ a, (π a).toReal * P a b - 1 / 2
        = ∑ a, (π a).toReal * (P a b - 1 / 2) := by
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_toReal_eq_one,
            one_mul]
      _ = _ := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hM, hp]
          ring
  constructor
  · intro h
    have : 0 ≤ (∑ a, p.weights a * (netPreference prof a b : ℝ)) / (2 * Fintype.card V) := by
      rw [← key]
      linarith
    exact (div_nonneg_iff.1 this).elim (fun h => h.1) fun h => absurd h.2 (by linarith)
  · intro h
    have : 0 ≤ ∑ a, (π a).toReal * P a b - 1 / 2 := key ▸ div_nonneg h (by positivity)
    linarith

end Cslib.MachineLearning.PreferenceGame.Unregularized
