/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PreferenceGames.RegularizedNash
public import CSLibExt.MachineLearning.PreferenceGames.UnregularizedGame
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Sequences
import MathlibExt.InformationTheory.FiniteEntropy
import MathlibExt.Probability.FiniteProbability

/-!
# The path of regularized Nash equilibria

Let $Y$ be a finite nonempty set of responses, $P$ a preference with $P(y, y') + P(y', y) = 1$ and
$\mu$ a reference policy charging every response. For $\tau > 0$ the regularized preference game has
a unique Nash equilibrium $(\pi_\tau, \pi_\tau)$ (`exists_nashEquilibrium`). This file follows
$\pi_\tau$ as $\tau$ varies: its relative entropy to $\mu$ is at most that of every von Neumann
winner and does not increase with $\tau$, the masses of $\pi_\tau$ tend to those of $\mu$ as $\tau
\to \infty$, and they tend to those of the von Neumann winner closest to $\mu$ in relative entropy,
which exists and is unique, as $\tau \to 0^+$.

## Statements

* `regularized_nash_path`: the four properties of the path $\tau \mapsto \pi_\tau$.

## Implementation notes

Write $a(\pi, \pi') = \mathcal{P}(\pi \succ \pi') - 1/2$, which is antisymmetric. Since $\pi_\tau$
maximizes the regularized preference against itself and the game has value $1/2$,
$$a(\pi, \pi_\tau) \le \tau\, \mathrm{KL}(\pi \,\|\, \mu)
  {} - \tau\, \mathrm{KL}(\pi_\tau \,\|\, \mu)$$
for every policy $\pi$; this is item 2, and the other items follow from it.

* Item 1 takes $\pi$ a von Neumann winner, for which $a(\pi, \pi_\tau) \ge 0$.
* Item 3: adding the inequalities for $(\tau, \pi_{\tau'})$ and $(\tau', \pi_\tau)$, the terms $a$
  cancel and
  $(\tau' - \tau)(\mathrm{KL}(\pi_{\tau'} \,\|\, \mu) - \mathrm{KL}(\pi_\tau \,\|\, \mu)) \le 0$;
  taking $\pi = \mu$ gives $\tau\, \mathrm{KL}(\pi_\tau \,\|\, \mu) \le -a(\mu, \pi_\tau)$, at most
  $1/2$ when $P \ge 0$ and bounded in general.
* Item 4: on the masses,
  $\mathrm{KL}(\pi \,\|\, \mu) = \sum_y (\pi(y) \log \pi(y) - \pi(y) \log \mu(y))$ is continuous and
  strictly convex. The von Neumann winners form a nonempty compact convex set of probability
  vectors, so the least divergence is attained, and at one winner only, since the midpoint of two
  would do better. A limit of $\pi_{\tau_n}$ with $\tau_n \to 0^+$ is a von Neumann winner by item 2
  applied to the point masses, and its divergence is at most the least one by item 1, so it is
  $\hat\pi$. Every sequence of probability vectors has a convergent subsequence, which gives the
  convergence; the limit at infinity is obtained in the same way, from
  $\mathrm{KL}(\pi_\tau \,\|\, \mu) \to 0$.

The divergences are Mathlib's `klDiv` of the laws, taken as real numbers, as in the regularized
preference game.

## References

* [R. Munos et al., *Nash Learning from Human Feedback*][munos2024nash]: the preference game and von
  Neumann winners, Section 3 (not read; unverified); the regularized preference game and the
  existence and uniqueness of its Nash equilibrium, arXiv:2312.00886v4, Section 4, Proposition 1
  (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.PreferenceGame

open MeasureTheory InformationTheory Filter Topology Set
open scoped ENNReal

variable {Y : Type*}

/-! ### Masses as vectors -/

section Vectors

-- The masses of a law, as a vector.
private noncomputable def vec (π : PMF Y) : Y → ℝ := fun y => (π y).toReal

private theorem vec_injective : Function.Injective (vec (Y := Y)) := fun π π' h =>
  PMF.ext fun y => (ENNReal.toReal_eq_toReal_iff' (π.apply_ne_top y) (π'.apply_ne_top y)).mp
    (congrFun h y)

private theorem toReal_le_one (q : PMF Y) (y : Y) : (q y).toReal ≤ 1 := by
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (q.coe_le_one y)

variable [Fintype Y]

-- The probability vectors. Mathlib's set `stdSimplex` and its lemmas are deprecated, replaced by
-- the type `StdSimplex`, so the set and its two properties are kept here.
private def simplex (Y : Type*) [Fintype Y] : Set (Y → ℝ) := {v | (∀ y, 0 ≤ v y) ∧ ∑ y, v y = 1}

private theorem isClosed_simplex : IsClosed (simplex Y) := by
  have : simplex Y = (⋂ y, {v : Y → ℝ | 0 ≤ v y}) ∩ {v | ∑ y, v y = 1} := by
    ext v
    simp [simplex]
  rw [this]
  exact (isClosed_iInter fun y => isClosed_le continuous_const (continuous_apply y)).inter
    (isClosed_eq (continuous_finsetSum _ fun y _ => continuous_apply y) continuous_const)

private theorem isCompact_simplex : IsCompact (simplex Y) := by
  refine (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    isClosed_simplex fun v hv y _ => ⟨hv.1 y, ?_⟩
  rw [← hv.2]
  exact Finset.single_le_sum (fun i _ => hv.1 i) (Finset.mem_univ y)

private theorem vec_mem (π : PMF Y) : vec π ∈ simplex Y :=
  ⟨fun _ => ENNReal.toReal_nonneg, MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one π⟩

-- The law with the masses of a probability vector.
private noncomputable def ofVec (a : Y → ℝ) (ha : a ∈ simplex Y) : PMF Y :=
  PMF.ofFintype (fun y => ENNReal.ofReal (a y)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => ha.1 y, ha.2, ENNReal.ofReal_one])

private theorem vec_ofVec {a : Y → ℝ} (ha : a ∈ simplex Y) : vec (ofVec a ha) = a :=
  funext fun y => by simp [vec, ofVec, ENNReal.toReal_ofReal (ha.1 y)]

-- The relative entropy to `μ` as a function of the masses.
private noncomputable def kfun (μ : PMF Y) (v : Y → ℝ) : ℝ :=
  ∑ y, (v y * Real.log (v y) - v y * Real.log (μ y).toReal)

private theorem continuous_kfun (μ : PMF Y) : Continuous (kfun μ) :=
  continuous_finsetSum _ fun y _ =>
    (Real.continuous_mul_log.comp (continuous_apply y)).sub
      ((continuous_apply y).mul continuous_const)

-- `kfun μ` is strictly convex on the probability vectors, at the midpoint.
private theorem kfun_mid_lt (μ : PMF Y) {u v : Y → ℝ} (hu : u ∈ simplex Y)
    (hv : v ∈ simplex Y) (huv : u ≠ v) :
    kfun μ ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) < 1 / 2 * kfun μ u + 1 / 2 * kfun μ v := by
  obtain ⟨y0, hy0⟩ : ∃ y, u y ≠ v y := Function.ne_iff.mp huv
  unfold kfun
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hlin : ∀ y, ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) y * Real.log (μ y).toReal =
      1 / 2 * (u y * Real.log (μ y).toReal) + 1 / 2 * (v y * Real.log (μ y).toReal) := fun y => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hval : ∀ y, ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) y = (1 / 2 : ℝ) • u y + (1 / 2 : ℝ) • v y :=
    fun y => rfl
  apply Finset.sum_lt_sum
  · intro y _
    have h := Real.strictConvexOn_mul_log.convexOn.2 (hu.1 y) (hv.1 y)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [hlin, hval]
    simp only [smul_eq_mul] at h ⊢
    linarith
  · refine ⟨y0, Finset.mem_univ _, ?_⟩
    have h := Real.strictConvexOn_mul_log.2 (hu.1 y0) (hv.1 y0) hy0
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    rw [hlin, hval]
    simp only [smul_eq_mul] at h ⊢
    linarith

-- In the compact set of probability vectors, a family whose limits along subsequences are all
-- `w` tends to `w`.
omit [Fintype Y] in
private theorem tendsto_vec_of_limits [Finite Y] {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] (π : ι → PMF Y) {w : Y → ℝ}
    (h : ∀ ns : ℕ → ι, Tendsto ns atTop l → ∀ a,
      Tendsto (fun n => vec (π (ns n))) atTop (𝓝 a) → a = w) :
    Tendsto (fun i => vec (π i)) l (𝓝 w) := by
  have := Fintype.ofFinite Y
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨a, -, φ, hφ, ha⟩ := isCompact_simplex.tendsto_subseq
    (x := fun n => vec (π (ns n))) fun n => vec_mem (π (ns n))
  refine ⟨φ, ?_⟩
  have := h (ns ∘ φ) (hns.comp hφ.tendsto_atTop) a ha
  rw [← this]
  exact ha

end Vectors

/-! ### The relative entropy and the preference -/

section Preference

variable [Fintype Y]

-- The preference of the unregularized game has the same formula.
private theorem unregularized_preference (P : Y → Y → ℝ) (π π' : PMF Y) :
    Unregularized.preference P π π' = preference P π π' := rfl

private theorem neg_le_preference (P : Y → Y → ℝ) (π π' : PMF Y) :
    -∑ y, ∑ y', |P y y'| ≤ preference P π π' := by
  unfold preference preferenceAgainst
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  set X := ∑ y', (π' y').toReal * P y y'
  have h1 : |X| ≤ ∑ y', |P y y'| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y' _ => by
      rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_of_le_one_left (abs_nonneg _) (toReal_le_one π' y'))
  have h2 := toReal_le_one π y
  have h0 : 0 ≤ (π y).toReal := ENNReal.toReal_nonneg
  have h3 : 0 ≤ (π y).toReal * (X + |X|) := mul_nonneg h0 (by linarith [neg_abs_le X])
  have h4 : 0 ≤ (1 - (π y).toReal) * |X| := mul_nonneg (by linarith) (abs_nonneg _)
  nlinarith

private theorem preference_nonneg {P : Y → Y → ℝ} (hP0 : ∀ y y', 0 ≤ P y y') (π π' : PMF Y) :
    0 ≤ preference P π π' := by
  unfold preference preferenceAgainst
  exact Finset.sum_nonneg fun y _ => mul_nonneg ENNReal.toReal_nonneg
    (Finset.sum_nonneg fun y' _ => mul_nonneg ENNReal.toReal_nonneg (hP0 y y'))

-- `∑ y', p(y') P(y', y) = 1 - 𝒫(y ≻ p)`.
private theorem sum_mul_swap {P : Y → Y → ℝ} (hP : ∀ y y', P y y' + P y' y = 1) (p : PMF Y)
    (y : Y) : ∑ y', (p y').toReal * P y' y = 1 - preference P (PMF.pure y) p := by
  rw [← unregularized_preference, Unregularized.preference_pure_left,
    ← MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one p, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y' _ => ?_
  have := hP y y'
  rw [show P y' y = 1 - P y y' by linarith]
  ring

variable [MeasurableSpace Y] [MeasurableSingletonClass Y] {μ : PMF Y}

private theorem kl_eq (hμ : ∀ y, μ y ≠ 0) (π : PMF Y) :
    (klDiv π.toMeasure μ.toMeasure).toReal = kfun μ (vec π) := by
  rw [toReal_klDiv_toMeasure (fun y h => absurd h (hμ y))]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h0 : (π y).toReal = 0
  · simp [vec, h0]
  · have hμ0 : (μ y).toReal ≠ 0 := (ENNReal.toReal_pos (hμ y) (μ.apply_ne_top y)).ne'
    rw [Real.log_div h0 hμ0]
    simp only [vec]
    ring

omit [Fintype Y] [MeasurableSingletonClass Y] in
private theorem kl_nonneg (π : PMF Y) : 0 ≤ (klDiv π.toMeasure μ.toMeasure).toReal :=
  ENNReal.toReal_nonneg

omit [Fintype Y] in
private theorem kl_pure [Finite Y] (hμ : ∀ y, μ y ≠ 0) (y : Y) :
    (klDiv (PMF.pure y).toMeasure μ.toMeasure).toReal = Real.log ((μ y).toReal)⁻¹ := by
  classical
  have := Fintype.ofFinite Y
  rw [toReal_klDiv_toMeasure (fun y' h => absurd h (hμ y')),
    Finset.sum_eq_single y (fun b _ hb => by simp [PMF.pure_apply, hb]) (by simp)]
  simp [PMF.pure_apply]

omit [MeasurableSingletonClass Y] in
-- The equilibrium condition: no policy `σ` beats the equilibrium `p` by more than
-- `1 / 2 + τ (KL(σ ‖ μ) - KL(p ‖ μ))`.
private theorem preference_le_of_isMaxOn {P : Y → Y → ℝ} (hP : ∀ y y', P y y' + P y' y = 1)
    {τ : ℝ} {p : PMF Y} (hmax : IsMaxOn (fun σ => regularizedPreference P μ τ σ p) univ p)
    (σ : PMF Y) :
    preference P σ p ≤ 1 / 2 + τ * ((klDiv σ.toMeasure μ.toMeasure).toReal -
      (klDiv p.toMeasure μ.toMeasure).toReal) := by
  have h := isMaxOn_iff.mp hmax σ (mem_univ σ)
  simp only [regularizedPreference_self hP] at h
  unfold regularizedPreference at h
  linarith

end Preference

/-! ### The von Neumann winner closest to the reference -/

section Closest

variable [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] {P : Y → Y → ℝ}
  {μ : PMF Y}

-- The masses of the von Neumann winners.
private def winnerSet (P : Y → Y → ℝ) : Set (Y → ℝ) :=
  {v | v ∈ simplex Y ∧ ∀ y, 1 / 2 ≤ ∑ y', v y' * P y' y}

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
private theorem isCompact_winnerSet (P : Y → Y → ℝ) : IsCompact (winnerSet P) := by
  refine isCompact_simplex.of_isClosed_subset ?_ fun v hv => hv.1
  have : winnerSet P = simplex Y ∩ ⋂ y, {v : Y → ℝ | 1 / 2 ≤ ∑ y', v y' * P y' y} := by
    ext v
    simp [winnerSet]
  rw [this]
  exact isClosed_simplex.inter (isClosed_iInter fun y => isClosed_le continuous_const
    (continuous_finsetSum _ fun y' _ => (continuous_apply y').mul continuous_const))

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
private theorem vec_mem_winnerSet_iff {π : PMF Y} :
    vec π ∈ winnerSet P ↔ Unregularized.IsVonNeumannWinner P π := by
  rw [Unregularized.isVonNeumannWinner_iff_forall_pure]
  exact ⟨fun h => h.2, fun h => ⟨vec_mem π, h⟩⟩

private theorem exists_closest [Nonempty Y] (hP : ∀ y y', P y y' + P y' y = 1)
    (hμ : ∀ y, μ y ≠ 0) :
    ∃ πh : PMF Y, Unregularized.IsVonNeumannWinner P πh ∧
      ∀ πs, Unregularized.IsVonNeumannWinner P πs →
        (klDiv πh.toMeasure μ.toMeasure).toReal ≤ (klDiv πs.toMeasure μ.toMeasure).toReal := by
  obtain ⟨π0, h0⟩ := Unregularized.exists_isVonNeumannWinner hP
  obtain ⟨a, ha, hmin⟩ := (isCompact_winnerSet P).exists_isMinOn
    ⟨vec π0, vec_mem_winnerSet_iff.mpr h0⟩ (continuous_kfun μ).continuousOn
  refine ⟨ofVec a ha.1, vec_mem_winnerSet_iff.mp (by rw [vec_ofVec]; exact ha), fun πs hs => ?_⟩
  rw [kl_eq hμ, kl_eq hμ, vec_ofVec]
  exact isMinOn_iff.mp hmin _ (vec_mem_winnerSet_iff.mpr hs)

private theorem closest_unique (hμ : ∀ y, μ y ≠ 0) {π₁ π₂ : PMF Y}
    (h₁ : Unregularized.IsVonNeumannWinner P π₁ ∧ ∀ πs, Unregularized.IsVonNeumannWinner P πs →
      (klDiv π₁.toMeasure μ.toMeasure).toReal ≤ (klDiv πs.toMeasure μ.toMeasure).toReal)
    (h₂ : Unregularized.IsVonNeumannWinner P π₂ ∧ ∀ πs, Unregularized.IsVonNeumannWinner P πs →
      (klDiv π₂.toMeasure μ.toMeasure).toReal ≤ (klDiv πs.toMeasure μ.toMeasure).toReal) :
    π₁ = π₂ := by
  by_contra hne
  have hv : vec π₁ ≠ vec π₂ := fun h => hne (vec_injective h)
  set w := (1 / 2 : ℝ) • vec π₁ + (1 / 2 : ℝ) • vec π₂ with hw_def
  have hw : w ∈ simplex Y := by
    refine ⟨fun y => ?_, ?_⟩
    · simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have := (vec_mem π₁).1 y
      have := (vec_mem π₂).1 y
      positivity
    · simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, (vec_mem π₁).2, (vec_mem π₂).2]
      norm_num
  have hwin : Unregularized.IsVonNeumannWinner P (ofVec w hw) := by
    rw [← vec_mem_winnerSet_iff, vec_ofVec]
    refine ⟨hw, fun y => ?_⟩
    have a1 := (vec_mem_winnerSet_iff.mpr h₁.1).2 y
    have a2 := (vec_mem_winnerSet_iff.mpr h₂.1).2 y
    simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum]
    linarith
  have hlt := kfun_mid_lt μ (vec_mem π₁) (vec_mem π₂) hv
  have m1 := h₁.2 _ hwin
  have m2 := h₂.2 _ h₁.1
  have m3 := h₁.2 _ h₂.1
  rw [kl_eq hμ, kl_eq hμ, vec_ofVec] at m1
  rw [kl_eq hμ, kl_eq hμ] at m2 m3
  linarith

end Closest

/-! ### The path -/

section Path

variable [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- **For a finite nonempty set of responses, a preference with $P(y, y') + P(y', y) = 1$ and a
reference policy of full support, the regularized Nash equilibria tend to the reference policy as
$\tau \to \infty$ and to the von Neumann winner closest to it in relative entropy as $\tau \to
0^+$.** Let $Y$ be a finite nonempty set of responses and $P : Y \times Y \to \mathbb{R}$ a
preference with $P(y, y') + P(y', y) = 1$ for all $y, y'$. For probability mass functions $\pi$ and
$\pi'$ on $Y$ (policies), let $\mathcal{P}(\pi \succ \pi') = \sum_{y, y'} \pi(y)\, \pi'(y')\, P(y,
y')$, and let $\mu$ be a reference policy with $\mu(y) > 0$ for every $y$. For $\tau > 0$, the
regularized preference game, in which the first player chooses $\pi$ to maximize $$\mathcal{P}(\pi
\succ \pi') - \tau\, \mathrm{KL}(\pi \,\|\, \mu) + \tau\, \mathrm{KL}(\pi' \,\|\, \mu)$$ and the
second chooses $\pi'$ to minimize it, has exactly one Nash equilibrium, and it is symmetric:
$(\pi_\tau, \pi_\tau)$. Here $\mathrm{KL}$ is the Kullback–Leibler divergence. A von Neumann winner
is a policy $\pi^\ast$ with $\mathcal{P}(\pi^\ast \succ \pi) \ge 1/2$ for every policy $\pi$. Then:

1. $\mathrm{KL}(\pi_\tau \,\|\, \mu) \le \mathrm{KL}(\pi^\ast \,\|\, \mu)$ for every $\tau > 0$ and
   every von Neumann winner $\pi^\ast$;
2. for every $\tau > 0$ and every policy $\pi$, $\mathcal{P}(\pi \succ \pi_\tau)$ is at most
   $\frac12 + \tau\, \mathrm{KL}(\pi \,\|\, \mu) - \tau\, \mathrm{KL}(\pi_\tau \,\|\, \mu)$; in
   particular, for every response $y$, $\sum_{y'} \pi_\tau(y') P(y, y') \le \frac12 + \tau \log (1 /
   \mu(y))$;
3. $\tau \mapsto \mathrm{KL}(\pi_\tau \,\|\, \mu)$ is nonincreasing on $(0, \infty)$; if $P$ takes
   values in $[0, 1]$, then $\mathrm{KL}(\pi_\tau \,\|\, \mu) \le 1 / (2 \tau)$; and the masses
   $\pi_\tau(y)$ tend to $\mu(y)$ as $\tau \to \infty$;
4. exactly one von Neumann winner $\hat\pi$ has the least divergence
   $\mathrm{KL}(\hat\pi \,\|\, \mu)$ among the von Neumann winners, and the masses $\pi_\tau(y)$
   tend to $\hat\pi(y)$ as $\tau \to 0^+$.

So the regularized equilibria tend to the reference policy under strong regularization and to a von
Neumann winner under weak regularization; in the limit of weak regularization they do not pick an
arbitrary von Neumann winner, but the one closest to the reference policy in relative entropy.

Source: for $0 \le P \le 1$, the preference game and its von Neumann winners are those of [R. Munos
et al., *Nash Learning from Human Feedback*, Section 3][munos2024nash] (not read; unverified); the
regularized preference game and the existence and uniqueness of its Nash equilibrium for $0 \le P
\le 1$ are in the same work, arXiv:2312.00886v4, Section 4, Proposition 1 (not read; unverified).
Derived here: items 1 to 4 and the proofs. -/
theorem regularized_nash_path [Nonempty Y] {P : Y → Y → ℝ} (hP : ∀ y y', P y y' + P y' y = 1)
    {μ : PMF Y} (hμ : ∀ y, μ y ≠ 0) {π : ℝ → PMF Y}
    (hπ : ∀ τ, 0 < τ →
      IsMaxOn (fun σ => regularizedPreference P μ τ σ (π τ)) univ (π τ) ∧
        IsMinOn (fun σ => regularizedPreference P μ τ (π τ) σ) univ (π τ)) :
    (∀ τ, 0 < τ → ∀ πs, Unregularized.IsVonNeumannWinner P πs →
      (klDiv (π τ).toMeasure μ.toMeasure).toReal ≤ (klDiv πs.toMeasure μ.toMeasure).toReal) ∧
    (∀ τ, 0 < τ →
      (∀ σ, preference P σ (π τ) ≤ 1 / 2 + τ * ((klDiv σ.toMeasure μ.toMeasure).toReal -
        (klDiv (π τ).toMeasure μ.toMeasure).toReal)) ∧
      ∀ y, preference P (PMF.pure y) (π τ) ≤ 1 / 2 + τ * Real.log ((μ y).toReal)⁻¹) ∧
    (∀ τ τ', 0 < τ → τ ≤ τ' →
      (klDiv (π τ').toMeasure μ.toMeasure).toReal ≤ (klDiv (π τ).toMeasure μ.toMeasure).toReal) ∧
    ((∀ y y', 0 ≤ P y y') → ∀ τ, 0 < τ →
      (klDiv (π τ).toMeasure μ.toMeasure).toReal ≤ 1 / (2 * τ)) ∧
    (∀ y, Tendsto (fun τ => (π τ y).toReal) atTop (𝓝 (μ y).toReal)) ∧
    (∃! πh : PMF Y, Unregularized.IsVonNeumannWinner P πh ∧
      ∀ πs, Unregularized.IsVonNeumannWinner P πs →
        (klDiv πh.toMeasure μ.toMeasure).toReal ≤ (klDiv πs.toMeasure μ.toMeasure).toReal) ∧
    ∀ πh : PMF Y, (Unregularized.IsVonNeumannWinner P πh ∧
      ∀ πs, Unregularized.IsVonNeumannWinner P πs →
        (klDiv πh.toMeasure μ.toMeasure).toReal ≤ (klDiv πs.toMeasure μ.toMeasure).toReal) →
      ∀ y, Tendsto (fun τ => (π τ y).toReal) (𝓝[>] 0) (𝓝 (πh y).toReal) := by
  -- Item 2.
  have h2 : ∀ τ, 0 < τ → ∀ σ, preference P σ (π τ) ≤ 1 / 2 +
      τ * ((klDiv σ.toMeasure μ.toMeasure).toReal - (klDiv (π τ).toMeasure μ.toMeasure).toReal) :=
    fun τ hτ σ => preference_le_of_isMaxOn hP (hπ τ hτ).1 σ
  have h2p : ∀ τ, 0 < τ → ∀ y,
      preference P (PMF.pure y) (π τ) ≤ 1 / 2 + τ * Real.log ((μ y).toReal)⁻¹ := by
    intro τ hτ y
    have h := h2 τ hτ (PMF.pure y)
    rw [kl_pure hμ] at h
    have := mul_nonneg hτ.le (kl_nonneg (μ := μ) (π τ))
    nlinarith
  -- Item 1.
  have h1 : ∀ τ, 0 < τ → ∀ πs, Unregularized.IsVonNeumannWinner P πs →
      (klDiv (π τ).toMeasure μ.toMeasure).toReal ≤ (klDiv πs.toMeasure μ.toMeasure).toReal := by
    intro τ hτ πs hs
    have h := h2 τ hτ πs
    have hw : 1 / 2 ≤ preference P πs (π τ) := hs (π τ)
    by_contra hlt
    have hlt := not_le.mp hlt
    nlinarith
  -- Item 3.
  have h3a : ∀ τ τ', 0 < τ → τ ≤ τ' →
      (klDiv (π τ').toMeasure μ.toMeasure).toReal ≤ (klDiv (π τ).toMeasure μ.toMeasure).toReal := by
    intro τ τ' hτ hle
    rcases hle.lt_or_eq with hlt | rfl
    · have e1 := h2 τ hτ (π τ')
      have e2 := h2 τ' (hτ.trans hlt) (π τ)
      have hsw := preference_add_preference_swap hP (π τ') (π τ)
      by_contra hgt
      have hgt := not_le.mp hgt
      nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 hgt)]
    · exact le_rfl
  have h3b : (∀ y y', 0 ≤ P y y') → ∀ τ, 0 < τ →
      (klDiv (π τ).toMeasure μ.toMeasure).toReal ≤ 1 / (2 * τ) := by
    intro hP0 τ hτ
    have h := h2 τ hτ μ
    rw [klDiv_self, ENNReal.toReal_zero] at h
    have := preference_nonneg hP0 μ (π τ)
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hbound : ∀ τ, 0 < τ → (klDiv (π τ).toMeasure μ.toMeasure).toReal ≤
      (1 / 2 + ∑ y, ∑ y', |P y y'|) / τ := by
    intro τ hτ
    have h := h2 τ hτ μ
    rw [klDiv_self, ENNReal.toReal_zero] at h
    have := neg_le_preference P μ (π τ)
    rw [le_div_iff₀ hτ]
    nlinarith
  have h3c : ∀ y, Tendsto (fun τ => (π τ y).toReal) atTop (𝓝 (μ y).toReal) := by
    refine tendsto_pi_nhds.1 (tendsto_vec_of_limits π fun ns hns a ha => ?_)
    have hamem : a ∈ simplex Y :=
      isClosed_simplex.mem_of_tendsto ha (Eventually.of_forall fun n => vec_mem _)
    have hk : Tendsto (fun n => kfun μ (vec (π (ns n)))) atTop (𝓝 (kfun μ a)) :=
      ((continuous_kfun μ).tendsto a).comp ha
    have hk0 : Tendsto (fun n => kfun μ (vec (π (ns n)))) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ)))
        ((tendsto_const_nhds (x := (1 / 2 + ∑ y, ∑ y', |P y y'| : ℝ))).div_atTop hns)
        (Eventually.of_forall fun n => ?_) ?_
      · rw [← kl_eq hμ]
        exact kl_nonneg _
      · filter_upwards [hns.eventually_gt_atTop 0] with n hn
        rw [← kl_eq hμ]
        exact hbound _ hn
    have h0 : kfun μ a = 0 := tendsto_nhds_unique hk hk0
    have hμa : ofVec a hamem = μ := by
      refine (toReal_klDiv_eq_zero_iff hμ).1 ?_
      rw [kl_eq hμ, vec_ofVec, h0]
    rw [← vec_ofVec hamem, hμa]
    rfl
  -- Item 4.
  have h4a : ∃! πh : PMF Y, Unregularized.IsVonNeumannWinner P πh ∧
      ∀ πs, Unregularized.IsVonNeumannWinner P πs →
        (klDiv πh.toMeasure μ.toMeasure).toReal ≤ (klDiv πs.toMeasure μ.toMeasure).toReal := by
    obtain ⟨πh, hh⟩ := exists_closest hP hμ
    exact ⟨πh, hh, fun π' h' => closest_unique hμ h' hh⟩
  refine ⟨h1, fun τ hτ => ⟨h2 τ hτ, h2p τ hτ⟩, h3a, h3b, h3c, h4a, fun πh hh => ?_⟩
  refine tendsto_pi_nhds.1 (tendsto_vec_of_limits π fun ns hns a ha => ?_)
  have hns0 : Tendsto ns atTop (𝓝 0) := hns.mono_right nhdsWithin_le_nhds
  have hpos : ∀ᶠ n in atTop, 0 < ns n := hns.eventually self_mem_nhdsWithin
  have hamem : a ∈ simplex Y :=
    isClosed_simplex.mem_of_tendsto ha (Eventually.of_forall fun n => vec_mem _)
  have hwin : Unregularized.IsVonNeumannWinner P (ofVec a hamem) := by
    rw [← vec_mem_winnerSet_iff, vec_ofVec]
    refine ⟨hamem, fun y => ?_⟩
    have hg : Tendsto (fun n => ∑ y', vec (π (ns n)) y' * P y' y) atTop
        (𝓝 (∑ y', a y' * P y' y)) :=
      ((continuous_finsetSum _ fun y' _ => (continuous_apply y').mul continuous_const).tendsto
        a).comp ha
    have hlow : Tendsto (fun n => 1 / 2 - ns n * Real.log ((μ y).toReal)⁻¹) atTop
        (𝓝 (1 / 2)) := by
      have := (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub
        (hns0.mul_const (Real.log ((μ y).toReal)⁻¹))
      simpa using this
    refine le_of_tendsto_of_tendsto hlow hg ?_
    filter_upwards [hpos] with n hn
    have h := h2p (ns n) hn y
    have hs := sum_mul_swap hP (π (ns n)) y
    simp only [vec]
    linarith
  have hkl : kfun μ a ≤ (klDiv πh.toMeasure μ.toMeasure).toReal := by
    refine le_of_tendsto (((continuous_kfun μ).tendsto a).comp ha) ?_
    filter_upwards [hpos] with n hn
    simp only [Function.comp_apply]
    rw [← kl_eq hμ]
    exact h1 _ hn πh hh.1
  have hclosest : Unregularized.IsVonNeumannWinner P (ofVec a hamem) ∧
      ∀ πs, Unregularized.IsVonNeumannWinner P πs →
        (klDiv (ofVec a hamem).toMeasure μ.toMeasure).toReal ≤
          (klDiv πs.toMeasure μ.toMeasure).toReal :=
    ⟨hwin, fun πs hs => by
      rw [kl_eq hμ, vec_ofVec]
      exact hkl.trans (hh.2 πs hs)⟩
  rw [← vec_ofVec hamem, closest_unique hμ hclosest hh]
  rfl

end Path

end Cslib.MachineLearning.PreferenceGame
