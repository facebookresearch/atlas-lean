/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.LinearBellmanClosure
public import CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import MathlibExt.InformationTheory.FiniteEntropy
import MathlibExt.InformationTheory.ProductKLPinsker
import MathlibExt.Probability.LearningTheory.LeCamKL
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-! # Linear realizability and feature coverage do not suffice for offline evaluation

Wang, Foster and Kakade's lower bound for offline policy evaluation with linear function
approximation: even when the action values of every policy are linear in known `d`-dimensional
features and every data distribution has the best possible feature covariance, estimating the
value of a policy from offline data takes a number of samples exponential in the horizon.

## Main definitions

* `LayeredMDP X A U H`: an episodic Markov decision process with horizon `H`, whose states of
  level `h` are the pairs `(h, x)`, `x : X`, with an initial state of level `0`, next-state laws
  `P_h(· | x, a)` and reward laws `R_h(x, a)` on a finite set `U` of reals.
* `LayeredMDP.actionValue M π h x a`, `LayeredMDP.policyValue M π`: the action values `Q^π_h` and
  the value `V^π` of a stochastic policy `π`, by the backward recursion.
* `LayeredMDP.IsLinearlyRealizable M φ`: Assumption 1, the action values of every stochastic
  policy are linear in the features `φ`.
* `HasFeatureCoverage φ μ`: Assumption 2, the features have norm at most `1` and the feature
  covariance of every data distribution `μ_h` has smallest eigenvalue `1 / d`, in the form of the
  minimum of its quadratic form over unit vectors.
* `LayeredMDP.dataLaw M μ n`: the law of the offline datasets, `n h` independent samples
  `(x, a, r, x')` at each level `h`, with `(x, a) ∼ μ_h`, `r ∼ R_h(x, a)` and
  `x' ∼ P_h(· | x, a)`.

## Main statement

* `exists_offlineEvaluation_lower_bound`: for `d = 2 d̂` and every horizon `H ≥ 1`, two layered
  MDPs with deterministic transitions, linearly realizable for every policy in the same features,
  with the same data distributions satisfying feature coverage, such that every policy has value
  `0` in the first and `1` in the second, and an estimator that is at distance less than `1 / 2`
  from the value of a policy with probability at least `9 / 10` in both needs at least
  `(32 / 25) d̂ ^ H` samples at the last level.

## Implementation notes

The states of level `h` are the pairs `(h, x)`, so the levels are disjoint, and policies are main's
stochastic policies on these pairs. The episodic MDPs of main (`CountableEpisodicMDP`) have
deterministic rewards in `[0, 1]`, while the construction needs random rewards `±1`, hence the new
structure. The action values are defined by their backward recursion, through main's undiscounted
`qValue` of the Markov decision process `MDP.ofPMF` of each level. Rewards take values in a finite
set `U` of reals, so that the datasets, whose rewards lie in `U`, form a finite type; an estimator
is any real function of the datasets.

The smallest eigenvalue of the symmetric matrix `E_{μ_h}[φ φᵀ]` is the minimum of
`v ↦ E_{μ_h}[⟨v, φ⟩²]` over unit vectors `v`, so `HasFeatureCoverage` is Assumption 2.

The construction is the source's, with levels numbered from `0`. With `t = √d̂`, each level has the
states `0, …, d̂ - 1` and an extra state `d̂`, and two actions: `true` moves to the extra state of
the next level and `false` keeps the index. The features are `e_c` and `e_{d̂+c}` for the two
actions at the state `c < d̂`, and `t⁻¹ ∑_{c < d̂} e_c` at the extra state; the data distributions
are uniform on the `2 d̂` pairs of the states `c < d̂`, whose feature covariance is `I / d`. For a
parameter `r₀`, the rewards at the last level are `±1` with mean `r₀` at the states `c < d̂` and
`r₀ t` at the extra state, and at the other levels `0` at the states `c < d̂` and
`r₀ (t - 1) t^{H-h-1}` at the extra state. The action values at the extra state are then
`r₀ t^{H-h}`, linear in the features for every policy, and the value of every policy, from the
extra state of level `0`, is `r₀ t^H`. The instances `r₀ = 0` and `r₀ = t^{-H}` have values `0` and
`1`, and their datasets differ only in the rewards at the last level, whose laws have divergence at
most `t^{-2H} = d̂^{-H}`. By the tensorization of the divergence over the independent samples and
Le Cam's bound in KL form, a test between the two instances that errs with probability at most
`1 / 10` in each needs `n_{H-1} d̂^{-H} ≥ 32 / 25`.

## References

* R. Wang, D. P. Foster and S. M. Kakade, *What are the statistical limits of offline RL with
  linear function approximation?*, International Conference on Learning Representations
  (ICLR 2021): Section 3 (the setting and Assumption 1), Section 4 (Assumption 2, Theorem 4.1,
  the construction and the proof), Lemma 4.2 and Appendix A.
-/

namespace Cslib.Algorithms.Lean.MarkovDecision

open MeasureTheory Finset
open scoped InnerProductSpace ENNReal

/-- **Layered episodic Markov decision process.** Let `X` be a type, `A` a type of actions, `U` a
finite set of real numbers and `H ∈ ℕ`. A layered episodic Markov decision process with horizon
`H` has, at each level `h = 0, …, H - 1`, the states `(h, x)` for `x ∈ X`. It consists of an
initial state `x₀`, of level `0`, and, for each level `h`, each `x ∈ X` and each action `a`, of the
law `P_h(· | x, a)` on `X` of the next state, of level `h + 1`, after action `a` in the state
`(h, x)`, and of the law `R_h(x, a)` on `U` of the reward of action `a` in that state.

Source: introduced here, for the episodic Markov decision processes of R. Wang, D. P. Foster and
S. M. Kakade, *What are the statistical limits of offline RL with linear function approximation?*,
ICLR 2021, Section 3, which are stated there with a general state space of pairwise disjoint levels
`S_1, …, S_H`, reward laws on the real numbers and rewards in `[-1, 1]` almost surely. -/
structure LayeredMDP (X A : Type*) (U : Finset ℝ) (H : ℕ) where
  /-- The initial state, of level `0`. -/
  init : X
  /-- The law `next h x a` of the next state after action `a` in the state `x` of level `h`. -/
  next : Fin H → X → A → PMF X
  /-- The law `reward h x a` on `U` of the reward of action `a` in the state `x` of level `h`. -/
  reward : Fin H → X → A → PMF U

namespace LayeredMDP

variable {X A : Type*} {U : Finset ℝ} {H : ℕ}

/-- **Mean reward.** For a layered episodic Markov decision process with reward laws `R_h(x, a)` on
a finite set `U` of reals, the mean reward of action `a` in the state `(h, x)` is
`r̄_h(x, a) = ∑_{u ∈ U} R_h(x, a)(u) u`.

Source: introduced here, for the mean of the reward law `R(s, a)` of Wang, Foster and Kakade,
*What are the statistical limits of offline RL with linear function approximation?*, ICLR 2021,
Section 3. -/
noncomputable def meanReward (M : LayeredMDP X A U H) (h : Fin H) (x : X) (a : A) : ℝ :=
  ∑ u : U, (M.reward h x a u).toReal * (u : ℝ)

/-- **Deterministic transitions.** A layered episodic Markov decision process has deterministic
transitions when each of its next-state laws `P_h(· | x, a)` is a point mass.

Source: introduced here, for the deterministic Markov decision processes of Wang, Foster and Kakade,
*What are the statistical limits of offline RL with linear function approximation?*, ICLR 2021,
Theorem 4.1. -/
def HasDeterministicTransitions (M : LayeredMDP X A U H) : Prop :=
  ∀ h x a, ∃ x', M.next h x a = PMF.pure x'

variable [Fintype X] [Fintype A]

/-- **Action values of a stochastic policy.** Let `M` be a layered episodic Markov decision process
with horizon `H`, finitely many states per level and finitely many actions, and let `π` be a
stochastic policy, a law `π(· | (h, x))` on the actions for each state `(h, x)`. The action values
`Q^π_h(x, a)` are defined by the backward recursion
`Q^π_h(x, a) = r̄_h(x, a) + ∑_{x'} P_h(x' | x, a) V^π_{h+1}(x')`, where `r̄_h` is the mean reward,
`V^π_{h+1}(x') = ∑_{a'} π(a' | (h + 1, x')) Q^π_{h+1}(x', a')` when `h + 1 < H`, and
`V^π_H = 0`.

Source's version: Wang, Foster and Kakade define `Q^π_h(s, a)` as the expectation of the sum of
the rewards of the levels `h` to `H` given `s_h = s`, `a_h = a` and `π`; here the action values are
defined by their backward recursion.

Source: R. Wang, D. P. Foster and S. M. Kakade, *What are the statistical limits of offline RL with
linear function approximation?*, ICLR 2021, Section 3 (value functions). -/
noncomputable def actionValue (M : LayeredMDP X A U H)
    (π : Simplex.StochasticPolicy (Fin H × X) A) (h : Fin H) (x : X) (a : A) : ℝ :=
  qValue (MDP.ofPMF (M.meanReward h) (M.next h)) 1
    (fun x' => if hh : h.val + 1 < H then
      ∑ a', π.prob (⟨h.val + 1, hh⟩, x') a' * M.actionValue π ⟨h.val + 1, hh⟩ x' a'
    else 0) x a
termination_by H - h.val

/-- **Value of a stochastic policy.** For a layered episodic Markov decision process with horizon
`H ≥ 1`, finitely many states per level and finitely many actions, the value of a stochastic policy
`π` is `V^π = ∑_a π(a | (0, x₀)) Q^π_0(x₀, a)`, the mean of the action values at the initial state
`x₀` under `π`.

Source: R. Wang, D. P. Foster and S. M. Kakade, *What are the statistical limits of offline RL with
linear function approximation?*, ICLR 2021, Section 3 (value functions, `V^π = V^π_1(s_1)`). -/
noncomputable def policyValue [NeZero H] (M : LayeredMDP X A U H)
    (π : Simplex.StochasticPolicy (Fin H × X) A) : ℝ :=
  ∑ a, π.prob (0, M.init) a * M.actionValue π 0 M.init a

/-- **Linear realizability for every policy.** A layered episodic Markov decision process `M`, with
finitely many states per level and finitely many actions, is linearly realizable in a feature map
`φ`, which gives a vector `φ((h, x), a) ∈ ℝ^d` for each state `(h, x)` and action `a`, when for
every stochastic policy `π` there are `θ_0, …, θ_{H-1} ∈ ℝ^d` with
`Q^π_h(x, a) = ⟨θ_h, φ((h, x), a)⟩` for every level `h`, every `x` and every action `a`.

Source: R. Wang, D. P. Foster and S. M. Kakade, *What are the statistical limits of offline RL with
linear function approximation?*, ICLR 2021, Assumption 1. -/
def IsLinearlyRealizable {d : ℕ} (M : LayeredMDP X A U H)
    (φ : Fin H × X → A → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ π : Simplex.StochasticPolicy (Fin H × X) A, ∃ θ : Fin H → EuclideanSpace ℝ (Fin d),
    ∀ h x a, M.actionValue π h x a = ⟪θ h, φ (h, x) a⟫_ℝ

/-- **Law of an offline sample.** Let `M` be a layered episodic Markov decision process with
finitely many states per level and finitely many actions, and let `μ_h` be a law on the pairs
`(x, a)` of a state `x` and an action `a`, for each level `h`. The law of a sample of level `h` is
the law on the tuples `(x, a, r, x')` that gives `(x, a, r, x')` the probability
`μ_h(x, a) R_h(x, a)(r) P_h(x' | x, a)`.

Source: R. Wang, D. P. Foster and S. M. Kakade, *What are the statistical limits of offline RL with
linear function approximation?*, ICLR 2021, Section 3 (offline reinforcement learning:
`(s, a) ∼ μ_h`, `r ∼ r(s, a)`, `s' ∼ P(s, a)`). -/
noncomputable def sampleLaw (M : LayeredMDP X A U H) (μ : Fin H → PMF (X × A)) (h : Fin H) :
    PMF (X × A × U × X) :=
  PMF.ofFintype
    (fun t => μ h (t.1, t.2.1) * M.reward h t.1 t.2.1 t.2.2.1 * M.next h t.1 t.2.1 t.2.2.2) (by
      have hP : ∀ x a, ∑ x', M.next h x a x' = 1 := fun x a => by
        have h1 := (M.next h x a).tsum_coe
        rwa [tsum_fintype] at h1
      have hR : ∀ x a, ∑ r, M.reward h x a r = 1 := fun x a => by
        have h1 := (M.reward h x a).tsum_coe
        rwa [tsum_fintype] at h1
      have hμ : ∑ p, μ h p = 1 := by
        have h1 := (μ h).tsum_coe
        rwa [tsum_fintype] at h1
      calc ∑ t : X × A × U × X,
            μ h (t.1, t.2.1) * M.reward h t.1 t.2.1 t.2.2.1 * M.next h t.1 t.2.1 t.2.2.2
          = ∑ x : X, ∑ a : A, ∑ r : U, ∑ x' : X,
              μ h (x, a) * M.reward h x a r * M.next h x a x' := by
            simp only [Fintype.sum_prod_type]
        _ = ∑ x : X, ∑ a : A, μ h (x, a) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_
            simp only [← Finset.mul_sum, hP, hR, mul_one]
        _ = 1 := by
            rw [← Fintype.sum_prod_type' (fun x a => μ h (x, a))]
            exact hμ)

/-- **Index of the offline samples.** For sample counts `n_h`, the type of the indices `(h, i)` of
the samples: the `i`-th sample of level `h`, for `i < n_h`.

Source: introduced here, for the datasets `D_1, …, D_H` of Wang, Foster and Kakade, *What are the
statistical limits of offline RL with linear function approximation?*, ICLR 2021, Section 3. -/
abbrev SampleIndex (n : Fin H → ℕ) : Type := Σ h : Fin H, Fin (n h)

/-- **Law of the offline datasets.** Let `M` be a layered episodic Markov decision process with
finitely many states per level and finitely many actions, let `μ_h` be a law on the state-action
pairs for each level `h`, and let `n_h ∈ ℕ` for each level `h`. The law of the datasets, the
families of `n_h` samples `(x, a, r, x')` of each level `h`, is the law under which all samples are
independent and each sample of level `h` has the law `μ_h(x, a) R_h(x, a)(r) P_h(x' | x, a)` of
the samples of that level.

Source: R. Wang, D. P. Foster and S. M. Kakade, *What are the statistical limits of offline RL with
linear function approximation?*, ICLR 2021, Section 3 (offline reinforcement learning: the datasets
`D_h` of independent samples). -/
noncomputable def dataLaw [MeasurableSpace X] [MeasurableSpace A] (M : LayeredMDP X A U H)
    (μ : Fin H → PMF (X × A)) (n : Fin H → ℕ) : Measure (SampleIndex n → X × A × U × X) :=
  Measure.pi fun j => (M.sampleLaw μ j.1).toMeasure

end LayeredMDP

/-- **Feature covariance form.** For finitely many states per level and finitely many actions, a
feature map `φ` into `ℝ^d` and a law `μ_h` on the state-action pairs of each level `h`, the
quadratic form of the feature covariance at level `h` sends `v ∈ ℝ^d` to
`E_{(x, a) ∼ μ_h}[⟨v, φ((h, x), a)⟩²]`.

Source: introduced here, for the quadratic form of the feature covariance matrix
`E_{(s, a) ∼ μ_h}[φ(s, a) φ(s, a)ᵀ]` of Wang, Foster and Kakade, *What are the statistical limits
of offline RL with linear function approximation?*, ICLR 2021, Assumption 2. -/
noncomputable def featureCovarianceForm {X A : Type*} [Fintype X] [Fintype A] {H d : ℕ}
    (φ : Fin H × X → A → EuclideanSpace ℝ (Fin d)) (μ : Fin H → PMF (X × A)) (h : Fin H)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ p : X × A, (μ h p).toReal * ⟪v, φ (h, p.1) p.2⟫_ℝ ^ 2

/-- **Feature coverage.** For finitely many states per level and finitely many actions, a feature
map `φ` into `ℝ^d` and laws `μ_h` on the state-action pairs of the levels `h` have feature coverage
when `‖φ((h, x), a)‖ ≤ 1` for every state `(h, x)` and action `a`, and for every level `h` the
minimum of `E_{(x, a) ∼ μ_h}[⟨v, φ((h, x), a)⟩²]` over the unit vectors `v ∈ ℝ^d` is `1 / d`.

Source's version: Wang, Foster and Kakade ask that the smallest eigenvalue of the feature
covariance matrix `E_{(s, a) ∼ μ_h}[φ(s, a) φ(s, a)ᵀ]` be `1 / d`.

Source: R. Wang, D. P. Foster and S. M. Kakade, *What are the statistical limits of offline RL with
linear function approximation?*, ICLR 2021, Assumption 2. -/
def HasFeatureCoverage {X A : Type*} [Fintype X] [Fintype A] {H d : ℕ}
    (φ : Fin H × X → A → EuclideanSpace ℝ (Fin d)) (μ : Fin H → PMF (X × A)) : Prop :=
  (∀ s a, ‖φ s a‖ ≤ 1) ∧
    ∀ h, IsLeast {q | ∃ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 ∧
      featureCovarianceForm φ μ h v = q} (1 / (d : ℝ))

namespace LayeredMDP

variable {X A : Type*} {U : Finset ℝ} {H : ℕ} [Fintype X] [Fintype A]

instance [MeasurableSpace X] [MeasurableSpace A] (M : LayeredMDP X A U H)
    (μ : Fin H → PMF (X × A)) (n : Fin H → ℕ) : IsProbabilityMeasure (M.dataLaw μ n) := by
  unfold dataLaw
  infer_instance

-- The backward recursion of the action values.
theorem actionValue_eq (M : LayeredMDP X A U H) (π : Simplex.StochasticPolicy (Fin H × X) A)
    (h : Fin H) (x : X) (a : A) :
    M.actionValue π h x a = M.meanReward h x a +
      ∑ x', (M.next h x a x').toReal * (if hh : h.val + 1 < H then
        ∑ a', π.prob (⟨h.val + 1, hh⟩, x') a' * M.actionValue π ⟨h.val + 1, hh⟩ x' a'
      else 0) := by
  rw [actionValue]
  simp [qValue, MDP.ofPMF]

end LayeredMDP

/-! ### The construction -/

namespace OfflineLinearLowerBound

open LayeredMDP

-- Downward induction on the levels.
private theorem fin_down_induction {H : ℕ} {P : Fin H → Prop}
    (hlast : ∀ h : Fin H, ¬ h.val + 1 < H → P h)
    (hstep : ∀ (h : Fin H) (hh : h.val + 1 < H), P ⟨h.val + 1, hh⟩ → P h) (h : Fin H) : P h := by
  obtain ⟨k, hk⟩ : ∃ k, H - 1 - h.val = k := ⟨_, rfl⟩
  induction k generalizing h with
  | zero => exact hlast h (by omega)
  | succ k ih => exact hstep h (by omega) (ih _ (by simp only; omega))

-- A sum against a point mass.
private theorem sum_pure_toReal_mul {α : Type*} [Fintype α] (y : α) (F : α → ℝ) :
    ∑ x, ((PMF.pure y) x).toReal * F x = F y := by
  classical
  simp only [PMF.pure_apply]
  rw [Finset.sum_eq_single y (fun x _ hx => by simp [hx]) (fun h => absurd (Finset.mem_univ y) h)]
  simp

-- The masses of a law on a finite type, as reals, sum to `1`.
private theorem pmf_toReal_sum {α : Type*} [Fintype α] (p : PMF α) : ∑ a, (p a).toReal = 1 := by
  have h1 := p.tsum_coe
  rw [tsum_fintype] at h1
  rw [← ENNReal.toReal_sum (fun a _ => p.apply_ne_top a), h1, ENNReal.toReal_one]

variable (dh H : ℕ)

-- `t = √d̂`.
private noncomputable def rt : ℝ := Real.sqrt dh

-- The parameter `r₀` of the instance: `0` for `false`, `t^{-H}` for `true`.
private noncomputable def r0 (b : Bool) : ℝ := if b then (rt dh ^ H)⁻¹ else 0

-- The reward of the extra state at level `h`.
private noncomputable def extraReward (b : Bool) (h : Fin H) : ℝ :=
  if h.val + 1 < H then r0 dh H b * (rt dh - 1) * rt dh ^ (H - h.val - 1) else r0 dh H b * rt dh

-- The reward values.
private noncomputable def hardU : Finset ℝ :=
  insert (-1) (insert 0 (insert 1 (univ.image fun p : Bool × Fin H => extraReward dh H p.1 p.2)))

private theorem neg_one_mem : (-1 : ℝ) ∈ hardU dh H := by simp [hardU]

private theorem zero_mem : (0 : ℝ) ∈ hardU dh H := by simp [hardU]

private theorem one_mem : (1 : ℝ) ∈ hardU dh H := by simp [hardU]

private theorem extra_mem (b : Bool) (h : Fin H) : extraReward dh H b h ∈ hardU dh H := by
  simp only [hardU, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inr (Or.inr (Or.inr ⟨(b, h), rfl⟩))

variable [NeZero dh]

private theorem rt_pos : 0 < rt dh :=
  Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos dh))

private theorem one_le_rt : 1 ≤ rt dh :=
  Real.one_le_sqrt.mpr (by exact_mod_cast NeZero.one_le)

omit [NeZero dh] in
private theorem rt_sq : rt dh ^ 2 = dh := Real.sq_sqrt (Nat.cast_nonneg _)

private theorem r0_nonneg (b : Bool) : 0 ≤ r0 dh H b := by
  unfold r0
  split_ifs
  · exact inv_nonneg.mpr (pow_nonneg (rt_pos dh).le _)
  · exact le_rfl

private theorem r0_le_one (b : Bool) : r0 dh H b ≤ 1 := by
  unfold r0
  split_ifs
  · exact inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_rt dh))
  · exact zero_le_one

-- The law on `U` of the rewards `±1` with mean `r₀`.
private noncomputable def pmLaw (b : Bool) : PMF (hardU dh H) :=
  PMF.ofFintype (fun u => if (u : ℝ) = 1 then ENNReal.ofReal ((1 + r0 dh H b) / 2)
    else if (u : ℝ) = -1 then ENNReal.ofReal ((1 - r0 dh H b) / 2) else 0) (by
      rw [Finset.sum_coe_sort (hardU dh H)
        (fun u => if u = 1 then ENNReal.ofReal ((1 + r0 dh H b) / 2)
          else if u = -1 then ENNReal.ofReal ((1 - r0 dh H b) / 2) else 0)]
      rw [Finset.sum_eq_add 1 (-1) (by norm_num) (fun c _ hc => by simp [hc.1, hc.2])
        (fun h => absurd (one_mem dh H) h) (fun h => absurd (neg_one_mem dh H) h)]
      have h1 := r0_nonneg dh H b
      have h2 := r0_le_one dh H b
      simp only [ite_true, show (-1 : ℝ) ≠ 1 by norm_num, ite_false]
      rw [← ENNReal.ofReal_add (by linarith) (by linarith),
        show (1 + r0 dh H b) / 2 + (1 - r0 dh H b) / 2 = 1 by ring, ENNReal.ofReal_one])

-- The reward laws of the instance `b`.
private noncomputable def hardReward (b : Bool) (h : Fin H) (x : Fin (dh + 1)) (_a : Bool) :
    PMF (hardU dh H) :=
  if x = Fin.last dh then PMF.pure ⟨extraReward dh H b h, extra_mem dh H b h⟩
  else if h.val + 1 < H then PMF.pure ⟨0, zero_mem dh H⟩ else pmLaw dh H b

-- The transitions: `true` moves to the extra state, `false` keeps the index.
private noncomputable def hardNext (_h : Fin H) (x : Fin (dh + 1)) (a : Bool) :
    PMF (Fin (dh + 1)) :=
  PMF.pure (if a then Fin.last dh else x)

-- The instance `b`.
private noncomputable def hardMDP (b : Bool) : LayeredMDP (Fin (dh + 1)) Bool (hardU dh H) H where
  init := Fin.last dh
  next := hardNext dh H
  reward := hardReward dh H b

-- The features.
private noncomputable def hardFeature (s : Fin H × Fin (dh + 1)) (a : Bool) :
    EuclideanSpace ℝ (Fin (dh + dh)) :=
  if hx : s.2 = Fin.last dh then
    WithLp.toLp 2 (Fin.addCases (motive := fun _ => ℝ) (fun _ => (rt dh)⁻¹) (fun _ => 0))
  else if a then EuclideanSpace.single (Fin.castAdd dh (s.2.castPred hx)) 1
  else EuclideanSpace.single (Fin.natAdd dh (s.2.castPred hx)) 1

-- The data distributions: uniform on the pairs of the states `c < d̂`.
private noncomputable def hardData (_h : Fin H) : PMF (Fin (dh + 1) × Bool) :=
  PMF.ofFintype (fun p => if p.1 = Fin.last dh then 0 else (2 * (dh : ℝ≥0∞))⁻¹) (by
    rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc]
    simp only [Fin.castSucc_ne_last, ite_false, ite_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, mul_zero, add_zero, Nat.cast_ofNat]
    have h2 : (2 * (dh : ℝ≥0∞)) ≠ 0 := by
      have := NeZero.ne dh
      simp [this]
    have h3 : (2 * (dh : ℝ≥0∞)) ≠ ⊤ := by simp [ENNReal.mul_eq_top]
    calc (dh : ℝ≥0∞) * (2 * (2 * (dh : ℝ≥0∞))⁻¹)
        = (2 * (dh : ℝ≥0∞)) * (2 * (dh : ℝ≥0∞))⁻¹ := by ring
      _ = 1 := ENNReal.mul_inv_cancel h2 h3)

/-! ### Mean rewards and action values -/

private theorem hardMDP_next (b : Bool) (h : Fin H) (x : Fin (dh + 1)) (a : Bool) :
    (hardMDP dh H b).next h x a = PMF.pure (if a then Fin.last dh else x) := rfl

private theorem meanReward_pure (v : hardU dh H) (b : Bool) (h : Fin H) (x : Fin (dh + 1))
    (a : Bool) (hR : hardReward dh H b h x a = PMF.pure v) :
    (hardMDP dh H b).meanReward h x a = v := by
  simp only [meanReward, hardMDP, hR]
  exact sum_pure_toReal_mul v (fun u : hardU dh H => (u : ℝ))

private theorem pmLaw_mean (b : Bool) :
    ∑ u : hardU dh H, (pmLaw dh H b u).toReal * (u : ℝ) = r0 dh H b := by
  have h1 := r0_nonneg dh H b
  have h2 := r0_le_one dh H b
  simp only [pmLaw, PMF.ofFintype_apply]
  rw [Finset.sum_coe_sort (hardU dh H) (fun u => (if u = 1 then ENNReal.ofReal ((1 + r0 dh H b) / 2)
    else if u = -1 then ENNReal.ofReal ((1 - r0 dh H b) / 2) else 0).toReal * u)]
  rw [Finset.sum_eq_add 1 (-1) (by norm_num) (fun c _ hc => by simp [hc.1, hc.2])
    (fun h => absurd (one_mem dh H) h) (fun h => absurd (neg_one_mem dh H) h)]
  simp only [ite_true, show (-1 : ℝ) ≠ 1 by norm_num, ite_false]
  rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
  ring

private theorem meanReward_extra (b : Bool) (h : Fin H) (a : Bool) :
    (hardMDP dh H b).meanReward h (Fin.last dh) a = extraReward dh H b h :=
  meanReward_pure dh H ⟨extraReward dh H b h, extra_mem dh H b h⟩ b h (Fin.last dh) a
    (by simp [hardReward])

private theorem meanReward_data (b : Bool) (h : Fin H) (c : Fin dh) (a : Bool) :
    (hardMDP dh H b).meanReward h c.castSucc a = if h.val + 1 < H then 0 else r0 dh H b := by
  split_ifs with hh
  · exact meanReward_pure dh H ⟨0, zero_mem dh H⟩ b h c.castSucc a
      (by simp [hardReward, hh, Fin.castSucc_ne_last])
  · simp only [meanReward, hardMDP, hardReward, Fin.castSucc_ne_last, ite_false, hh]
    exact pmLaw_mean dh H b

-- The action values at the extra state.
private theorem actionValue_extra (b : Bool)
    (π : Simplex.StochasticPolicy (Fin H × Fin (dh + 1)) Bool) (h : Fin H) (a : Bool) :
    (hardMDP dh H b).actionValue π h (Fin.last dh) a = r0 dh H b * rt dh ^ (H - h.val) := by
  revert a
  refine fin_down_induction (P := fun h => ∀ a, (hardMDP dh H b).actionValue π h (Fin.last dh) a =
    r0 dh H b * rt dh ^ (H - h.val)) (fun h hh a => ?_) (fun h hh ih a => ?_) h
  · rw [actionValue_eq, meanReward_extra]
    simp only [hh, dite_false, mul_zero, Finset.sum_const_zero, add_zero]
    simp only [extraReward, hh, ite_false]
    have : H - h.val = 1 := by omega
    rw [this, pow_one]
  · rw [actionValue_eq, meanReward_extra]
    simp only [hardMDP_next, ite_self]
    rw [sum_pure_toReal_mul]
    simp only [hh, dite_true]
    simp only [ih, ← Finset.sum_mul, Simplex.StochasticPolicy.sum_prob, one_mul]
    simp only [extraReward, hh, ite_true]
    have he : H - h.val = (H - (h.val + 1)) + 1 := by omega
    have he' : H - h.val - 1 = H - (h.val + 1) := by omega
    rw [he', he, pow_succ]
    ring

-- The action values of the action `true` at the states `c < d̂`.
private theorem actionValue_data_true (b : Bool)
    (π : Simplex.StochasticPolicy (Fin H × Fin (dh + 1)) Bool) (h : Fin H) (c : Fin dh) :
    (hardMDP dh H b).actionValue π h c.castSucc true = r0 dh H b * rt dh ^ (H - h.val - 1) := by
  rw [actionValue_eq, meanReward_data]
  simp only [hardMDP_next, ite_true]
  rw [sum_pure_toReal_mul]
  by_cases hh : h.val + 1 < H
  · simp only [hh, ite_true, dite_true, zero_add]
    simp only [actionValue_extra, ← Finset.sum_mul, Simplex.StochasticPolicy.sum_prob, one_mul]
    congr 2
  · simp only [hh, ite_false, dite_false, add_zero]
    have : H - h.val - 1 = 0 := by omega
    rw [this, pow_zero, mul_one]

/-! ### Realizability, coverage, values and rewards -/

-- The parameter vectors of the action values of `π`.
private noncomputable def hardTheta (b : Bool)
    (π : Simplex.StochasticPolicy (Fin H × Fin (dh + 1)) Bool) (h : Fin H) :
    EuclideanSpace ℝ (Fin (dh + dh)) :=
  WithLp.toLp 2 (Fin.addCases (motive := fun _ => ℝ) (fun _ => r0 dh H b * rt dh ^ (H - h.val - 1))
    (fun c => (hardMDP dh H b).actionValue π h c.castSucc false))

private theorem isLinearlyRealizable (b : Bool) :
    (hardMDP dh H b).IsLinearlyRealizable (hardFeature dh H) := by
  intro π
  refine ⟨hardTheta dh H b π, fun h x a => ?_⟩
  by_cases hx : x = Fin.last dh
  · subst hx
    rw [actionValue_extra]
    simp only [hardFeature, dite_true]
    rw [PiLp.inner_apply, Fin.sum_univ_add]
    simp only [hardTheta, WithLp.ofLp_toLp, Fin.addCases_left, Fin.addCases_right,
      RCLike.inner_apply, conj_trivial, zero_mul, Finset.sum_const_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hd : (dh : ℝ) = rt dh ^ 2 := (rt_sq dh).symm
    have hexp : rt dh ^ (H - h.val) = rt dh ^ (H - h.val - 1) * rt dh := by
      rw [← pow_succ]
      congr 1
      omega
    have hrt := (rt_pos dh).ne'
    rw [hexp, hd]
    field_simp
  · obtain ⟨c, rfl⟩ := Fin.exists_castSucc_eq.mpr hx
    cases a
    · simp only [hardFeature, Fin.castSucc_ne_last, dite_false, Fin.castPred_castSucc,
        Bool.false_eq_true, ite_false]
      rw [EuclideanSpace.inner_single_right]
      simp only [hardTheta, WithLp.ofLp_toLp, Fin.addCases_right, one_mul, conj_trivial]
    · rw [actionValue_data_true]
      simp only [hardFeature, Fin.castSucc_ne_last, dite_false, Fin.castPred_castSucc, ite_true]
      rw [EuclideanSpace.inner_single_right]
      simp only [hardTheta, WithLp.ofLp_toLp, Fin.addCases_left, one_mul, conj_trivial]

private theorem norm_extraFeature :
    ‖(WithLp.toLp 2 (Fin.addCases (motive := fun _ => ℝ) (fun _ => (rt dh)⁻¹) (fun _ => 0)) :
      EuclideanSpace ℝ (Fin (dh + dh)))‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, norm_inv,
    Real.norm_eq_abs, abs_of_pos (rt_pos dh)]
  have hrt := (rt_pos dh).ne'
  rw [show (dh : ℝ) * ((rt dh)⁻¹) ^ 2 = 1 by rw [← rt_sq dh]; field_simp, Real.sqrt_one]

private theorem hardFeature_norm_le (s : Fin H × Fin (dh + 1)) (a : Bool) :
    ‖hardFeature dh H s a‖ ≤ 1 := by
  unfold hardFeature
  split_ifs
  · exact (norm_extraFeature dh).le
  · rw [PiLp.norm_single]
    simp
  · rw [PiLp.norm_single]
    simp

omit [NeZero dh] in
private theorem norm_sq_eq_sum (v : EuclideanSpace ℝ (Fin (dh + dh))) :
    ‖v‖ ^ 2 = ∑ c : Fin dh, (v (Fin.castAdd dh c) ^ 2 + v (Fin.natAdd dh c) ^ 2) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Fin.sum_univ_add, ← Finset.sum_add_distrib]
  simp only [Real.norm_eq_abs, sq_abs]

private theorem covarianceForm_eq (h : Fin H) (v : EuclideanSpace ℝ (Fin (dh + dh))) :
    featureCovarianceForm (hardFeature dh H) (hardData dh H) h v =
      ‖v‖ ^ 2 / ((dh + dh : ℕ) : ℝ) := by
  unfold featureCovarianceForm
  rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc]
  simp only [hardData, PMF.ofFintype_apply, Fin.castSucc_ne_last, ite_false, ite_true,
    ENNReal.toReal_zero, zero_mul, Finset.sum_const_zero, add_zero, Fintype.sum_bool]
  simp only [hardFeature, Fin.castSucc_ne_last, dite_false, Fin.castPred_castSucc, ite_true,
    Bool.false_eq_true, ite_false, EuclideanSpace.inner_single_right, one_mul, conj_trivial]
  rw [norm_sq_eq_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hdh : (0 : ℝ) < dh := Nat.cast_pos.mpr (NeZero.pos dh)
  rw [ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_natCast]
  push_cast
  field_simp
  ring

private theorem hasFeatureCoverage : HasFeatureCoverage (hardFeature dh H) (hardData dh H) := by
  refine ⟨hardFeature_norm_le dh H, fun h => ⟨?_, ?_⟩⟩
  · refine ⟨EuclideanSpace.single ⟨0, by have := NeZero.pos dh; omega⟩ 1, ?_, ?_⟩
    · rw [PiLp.norm_single]
      simp
    · rw [covarianceForm_eq, PiLp.norm_single]
      simp
  · rintro q ⟨v, hv, rfl⟩
    rw [covarianceForm_eq, hv]
    simp

private theorem policyValue_hard [NeZero H] (b : Bool)
    (π : Simplex.StochasticPolicy (Fin H × Fin (dh + 1)) Bool) :
    (hardMDP dh H b).policyValue π = r0 dh H b * rt dh ^ H := by
  simp only [LayeredMDP.policyValue, show (hardMDP dh H b).init = Fin.last dh from rfl,
    actionValue_extra,
    Fin.val_zero, Nat.sub_zero, ← Finset.sum_mul, Simplex.StochasticPolicy.sum_prob, one_mul]

private theorem policyValue_false [NeZero H]
    (π : Simplex.StochasticPolicy (Fin H × Fin (dh + 1)) Bool) :
    (hardMDP dh H false).policyValue π = 0 := by
  rw [policyValue_hard]
  simp [r0]

private theorem policyValue_true [NeZero H]
    (π : Simplex.StochasticPolicy (Fin H × Fin (dh + 1)) Bool) :
    (hardMDP dh H true).policyValue π = 1 := by
  rw [policyValue_hard]
  simp only [r0, ite_true]
  exact inv_mul_cancel₀ (pow_ne_zero _ (rt_pos dh).ne')

private theorem abs_le_one_of_mem [NeZero H] (u : ℝ) (hu : u ∈ hardU dh H) : |u| ≤ 1 := by
  simp only [hardU, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hu
  rcases hu with rfl | rfl | rfl | ⟨⟨b, h⟩, rfl⟩
  · simp
  · simp
  · simp
  · have hrt := rt_pos dh
    have h1 := one_le_rt dh
    unfold extraReward r0
    cases b
    · simp
    · simp only [ite_true]
      split_ifs with hh
      · have hsplit : rt dh ^ H = rt dh ^ (H - h.val - 1) * rt dh ^ (h.val + 1) := by
          rw [← pow_add]
          congr 1
          omega
        have hpos : 0 < rt dh ^ (h.val + 1) := pow_pos hrt _
        have hle : rt dh - 1 ≤ rt dh ^ (h.val + 1) :=
          (sub_le_self _ zero_le_one).trans (le_self_pow₀ h1 (by omega))
        have heq : (rt dh ^ H)⁻¹ * (rt dh - 1) * rt dh ^ (H - h.val - 1) =
            (rt dh - 1) / rt dh ^ (h.val + 1) := by
          rw [hsplit]
          field_simp
        rw [heq, abs_le]
        constructor
        · have : 0 ≤ (rt dh - 1) / rt dh ^ (h.val + 1) := div_nonneg (by linarith) hpos.le
          linarith
        · exact (div_le_one hpos).mpr hle
      · have hle : rt dh ≤ rt dh ^ H := le_self_pow₀ h1 (NeZero.ne H)
        have hpos : 0 < rt dh ^ H := pow_pos hrt _
        rw [abs_le]
        constructor
        · have : 0 ≤ (rt dh ^ H)⁻¹ * rt dh := mul_nonneg (inv_nonneg.mpr hpos.le) hrt.le
          linarith
        · rw [inv_mul_le_iff₀ hpos, mul_one]
          exact hle

/-! ### The datasets -/

private theorem sampleLaw_apply (b : Bool) (h : Fin H) (x : Fin (dh + 1)) (a : Bool)
    (r : hardU dh H) (x' : Fin (dh + 1)) :
    (hardMDP dh H b).sampleLaw (hardData dh H) h (x, a, r, x') =
      hardData dh H h (x, a) * hardReward dh H b h x a r * hardNext dh H h x a x' := rfl

-- Before the last level, the two instances have the same law of samples.
private theorem sampleLaw_eq (h : Fin H) (hh : h.val + 1 < H) :
    (hardMDP dh H true).sampleLaw (hardData dh H) h =
      (hardMDP dh H false).sampleLaw (hardData dh H) h := by
  ext ⟨x, a, r, x'⟩
  rw [sampleLaw_apply, sampleLaw_apply]
  by_cases hx : x = Fin.last dh
  · simp [hardData, hx]
  · simp [hardReward, hx, hh]

-- The masses of the reward laws `±1`, as reals.
private noncomputable def pmVal (b : Bool) (u : ℝ) : ℝ :=
  if u = 1 then (1 + r0 dh H b) / 2 else if u = -1 then (1 - r0 dh H b) / 2 else 0

private theorem pmLaw_toReal (b : Bool) (r : hardU dh H) :
    (pmLaw dh H b r).toReal = pmVal dh H b r := by
  have h1 := r0_nonneg dh H b
  have h2 := r0_le_one dh H b
  simp only [pmLaw, PMF.ofFintype_apply, pmVal]
  split_ifs
  · exact ENNReal.toReal_ofReal (by linarith)
  · exact ENNReal.toReal_ofReal (by linarith)
  · rfl

private theorem pmLaw_false_ne_zero (r : hardU dh H) (hr : pmLaw dh H true r ≠ 0) :
    pmLaw dh H false r ≠ 0 := by
  simp only [pmLaw, PMF.ofFintype_apply] at hr ⊢
  split_ifs at hr ⊢
  · simp [r0]
  · simp [r0]
  · exact absurd rfl hr

private theorem sampleLaw_support (h : Fin H) :
    ((hardMDP dh H true).sampleLaw (hardData dh H) h).support ⊆
      ((hardMDP dh H false).sampleLaw (hardData dh H) h).support := by
  by_cases hh : h.val + 1 < H
  · rw [sampleLaw_eq dh H h hh]
  · rintro ⟨x, a, r, x'⟩ ht
    rw [PMF.mem_support_iff, sampleLaw_apply] at ht ⊢
    have hμ : hardData dh H h (x, a) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul ht)
    have hR : hardReward dh H true h x a r ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul ht)
    have hP : hardNext dh H h x a x' ≠ 0 := right_ne_zero_of_mul ht
    have hx : x ≠ Fin.last dh := fun hx => hμ (by simp [hardData, hx])
    simp only [hardReward, hx, hh, ite_false] at hR ⊢
    exact mul_ne_zero (mul_ne_zero hμ (pmLaw_false_ne_zero dh H r hR)) hP

-- The term of the divergence of the reward laws `±1` at `r`.
private noncomputable def klTerm (r : hardU dh H) : ℝ :=
  (pmLaw dh H true r).toReal * Real.log ((pmLaw dh H true r).toReal / (pmLaw dh H false r).toReal)

-- The divergence of the reward laws `±1` with means `t^{-H}` and `0` is at most `t^{-2H}`.
private theorem sum_klTerm_le : ∑ r, klTerm dh H r ≤ ((rt dh ^ H)⁻¹) ^ 2 := by
  have hε0 : 0 ≤ (rt dh ^ H)⁻¹ := by simpa [r0] using r0_nonneg dh H true
  have hε1 : (rt dh ^ H)⁻¹ ≤ 1 := by simpa [r0] using r0_le_one dh H true
  set ε := (rt dh ^ H)⁻¹ with hε
  let g : ℝ → ℝ := fun u => pmVal dh H true u * Real.log (pmVal dh H true u / pmVal dh H false u)
  have hg : ∀ r : hardU dh H, klTerm dh H r = g r := fun r => by
    simp only [klTerm, pmLaw_toReal, g]
  rw [Finset.sum_congr rfl fun r _ => hg r, Finset.sum_coe_sort (hardU dh H) g]
  rw [Finset.sum_eq_add 1 (-1) (by norm_num)
    (fun c _ hc => by simp [g, pmVal, hc.1, hc.2])
    (fun h => absurd (one_mem dh H) h) (fun h => absurd (neg_one_mem dh H) h)]
  simp only [g, pmVal, r0, ite_true, Bool.false_eq_true, ite_false,
    show (-1 : ℝ) ≠ 1 by norm_num, add_zero, sub_zero]
  rw [← hε]
  have hA : (1 + ε) / 2 / (1 / 2) = 1 + ε := by field_simp
  have hB : (1 - ε) / 2 / (1 / 2) = 1 - ε := by field_simp
  rw [hA, hB]
  have h1 : Real.log (1 + ε) ≤ ε := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + ε by linarith)
    linarith
  have h2 : (1 - ε) / 2 * Real.log (1 - ε) ≤ (1 - ε) / 2 * (-ε) := by
    rcases eq_or_lt_of_le hε1 with he | he
    · rw [he]
      simp
    · have := Real.log_le_sub_one_of_pos (show 0 < 1 - ε by linarith)
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h3 : (1 + ε) / 2 * Real.log (1 + ε) ≤ (1 + ε) / 2 * ε :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  nlinarith

-- At the last level, the divergence of the laws of samples is at most `t^{-2H}`.
private theorem klDiv_last_le (h : Fin H) (hh : ¬ h.val + 1 < H) :
    (InformationTheory.klDiv ((hardMDP dh H true).sampleLaw (hardData dh H) h).toMeasure
      ((hardMDP dh H false).sampleLaw (hardData dh H) h).toMeasure).toReal ≤
      ((rt dh ^ H)⁻¹) ^ 2 := by
  have hsupp : ∀ t, (hardMDP dh H false).sampleLaw (hardData dh H) h t = 0 →
      (hardMDP dh H true).sampleLaw (hardData dh H) h t = 0 := fun t ht => by
    by_contra hne
    exact (PMF.mem_support_iff _ _).mp
      (sampleLaw_support dh H h ((PMF.mem_support_iff _ _).mpr hne)) ht
  rw [InformationTheory.toReal_klDiv_toMeasure hsupp]
  have key : ∀ t : Fin (dh + 1) × Bool × hardU dh H × Fin (dh + 1),
      (((hardMDP dh H true).sampleLaw (hardData dh H) h) t).toReal *
        Real.log ((((hardMDP dh H true).sampleLaw (hardData dh H) h) t).toReal /
          (((hardMDP dh H false).sampleLaw (hardData dh H) h) t).toReal) =
      (hardData dh H h (t.1, t.2.1)).toReal * (hardNext dh H h t.1 t.2.1 t.2.2.2).toReal *
        klTerm dh H t.2.2.1 := by
    rintro ⟨x, a, r, x'⟩
    rw [sampleLaw_apply, sampleLaw_apply]
    by_cases hx : x = Fin.last dh
    · simp [hardData, hx]
    · simp only [hardReward, hx, hh, ite_false, ENNReal.toReal_mul, klTerm]
      set m := (hardData dh H h (x, a)).toReal
      set q := (hardNext dh H h x a x').toReal
      set r1 := (pmLaw dh H true r).toReal
      set r2 := (pmLaw dh H false r).toReal
      by_cases hmq : m * q = 0
      · rw [show m * r1 * q = m * q * r1 by ring, hmq]
        simp
      · rw [show m * r1 * q / (m * r2 * q) = r1 / r2 by
          rw [show m * r1 * q = m * q * r1 by ring, show m * r2 * q = m * q * r2 by ring]
          exact mul_div_mul_left r1 r2 hmq]
        ring
  rw [Finset.sum_congr rfl fun t _ => key t]
  have hq : ∀ x a, ∑ x', (hardNext dh H h x a x').toReal = 1 := fun x a => pmf_toReal_sum _
  have hm : ∑ p, (hardData dh H h p).toReal = 1 := pmf_toReal_sum _
  calc ∑ t : Fin (dh + 1) × Bool × hardU dh H × Fin (dh + 1),
        (hardData dh H h (t.1, t.2.1)).toReal * (hardNext dh H h t.1 t.2.1 t.2.2.2).toReal *
          klTerm dh H t.2.2.1
      = ∑ x, ∑ a, (hardData dh H h (x, a)).toReal * ∑ r, klTerm dh H r := by
        simp only [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum, hq, mul_one]
    _ = ∑ r, klTerm dh H r := by
        simp only [← Finset.sum_mul]
        rw [← Fintype.sum_prod_type' (fun x a => (hardData dh H h (x, a)).toReal), hm, one_mul]
    _ ≤ ((rt dh ^ H)⁻¹) ^ 2 := sum_klTerm_le dh H

-- The lower bound on the samples of the last level.
private theorem lower_bound_last [NeZero H] (n : Fin H → ℕ)
    (est : (LayeredMDP.SampleIndex n → Fin (dh + 1) × Bool × hardU dh H × Fin (dh + 1)) → ℝ)
    (h0 : 9 / 10 ≤ ((hardMDP dh H false).dataLaw (hardData dh H) n).real
      {D | |est D - 0| < 1 / 2})
    (h1 : 9 / 10 ≤ ((hardMDP dh H true).dataLaw (hardData dh H) n).real
      {D | |est D - 1| < 1 / 2}) :
    (32 / 25 : ℝ) * (dh : ℝ) ^ H ≤ n ⟨H - 1, Nat.sub_one_lt (NeZero.ne H)⟩ := by
  classical
  set L : Fin H := ⟨H - 1, Nat.sub_one_lt (NeZero.ne H)⟩ with hL
  set P₁ := (hardMDP dh H true).dataLaw (hardData dh H) n with hP₁
  set P₀ := (hardMDP dh H false).dataLaw (hardData dh H) n with hP₀
  have hmeas : ∀ S : Set (LayeredMDP.SampleIndex n → Fin (dh + 1) × Bool × hardU dh H ×
      Fin (dh + 1)), MeasurableSet S := fun S => S.to_countable.measurableSet
  -- Le Cam's bound for the test that chooses the instance `false` when `est < 1 / 2`.
  have hsupp : ∀ D, P₀.toPMF D = 0 → P₁.toPMF D = 0 := by
    intro D hD
    rw [Measure.toPMF_apply] at hD ⊢
    simp only [hP₀, hP₁, LayeredMDP.dataLaw, Measure.pi_singleton] at hD ⊢
    obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp hD
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at hj
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    by_contra hne
    exact (PMF.mem_support_iff _ _).mp
      (sampleLaw_support dh H j.1 ((PMF.mem_support_iff _ _).mpr hne)) hj
  have hlc := lecam_kl P₁.toPMF P₀.toPMF (fun D => decide (est D < 1 / 2)) hsupp
  rw [Measure.toPMF_toMeasure, Measure.toPMF_toMeasure] at hlc
  have hsum : ∀ (P : Measure (LayeredMDP.SampleIndex n → Fin (dh + 1) × Bool × hardU dh H ×
      Fin (dh + 1))) [IsProbabilityMeasure P] (s : Finset _),
      ∑ D ∈ s, (P.toPMF D).toReal = P.real s := by
    intro P _ s
    rw [← ENNReal.toReal_sum (fun D _ => PMF.apply_ne_top _ D), ← PMF.toMeasure_apply_finset,
      Measure.toPMF_toMeasure]
    rfl
  rw [hsum P₁, hsum P₀] at hlc
  have hT : ((Finset.univ.filter fun D => decide (est D < 1 / 2) = true :
      Finset (LayeredMDP.SampleIndex n → Fin (dh + 1) × Bool × hardU dh H × Fin (dh + 1))) :
        Set _) = {D | est D < 1 / 2} := by
    ext D
    simp
  have hF : ((Finset.univ.filter fun D => decide (est D < 1 / 2) = false :
      Finset (LayeredMDP.SampleIndex n → Fin (dh + 1) × Bool × hardU dh H × Fin (dh + 1))) :
        Set _) = {D | est D < 1 / 2}ᶜ := by
    ext D
    simp
  rw [hT, hF] at hlc
  have e1 : P₁.real {D | est D < 1 / 2} ≤ 1 / 10 := by
    have hsub : {D | est D < 1 / 2} ⊆ {D | |est D - 1| < 1 / 2}ᶜ := by
      intro D hD hD'
      simp only [Set.mem_ofPred_eq] at hD hD'
      rw [abs_lt] at hD'
      linarith
    calc P₁.real {D | est D < 1 / 2} ≤ P₁.real {D | |est D - 1| < 1 / 2}ᶜ :=
          measureReal_mono hsub
      _ = 1 - P₁.real {D | |est D - 1| < 1 / 2} := by
          rw [measureReal_compl (hmeas _), probReal_univ]
      _ ≤ 1 / 10 := by linarith
  have e0 : P₀.real {D | est D < 1 / 2}ᶜ ≤ 1 / 10 := by
    have hsub : {D | est D < 1 / 2}ᶜ ⊆ {D | |est D - 0| < 1 / 2}ᶜ := by
      refine Set.compl_subset_compl.mpr fun D hD => ?_
      simp only [Set.mem_ofPred_eq] at hD ⊢
      rw [abs_lt] at hD
      linarith
    calc P₀.real {D | est D < 1 / 2}ᶜ ≤ P₀.real {D | |est D - 0| < 1 / 2}ᶜ :=
          measureReal_mono hsub
      _ = 1 - P₀.real {D | |est D - 0| < 1 / 2} := by
          rw [measureReal_compl (hmeas _), probReal_univ]
      _ ≤ 1 / 10 := by linarith
  -- The divergence of the laws of the datasets.
  have hkl : (InformationTheory.klDiv P₁ P₀).toReal = n L *
      (InformationTheory.klDiv ((hardMDP dh H true).sampleLaw (hardData dh H) L).toMeasure
        ((hardMDP dh H false).sampleLaw (hardData dh H) L).toMeasure).toReal := by
    have h := (InformationTheory.klDiv_pi_eq_sum_and_tv_le.1
      (fun j : LayeredMDP.SampleIndex n => (hardMDP dh H true).sampleLaw (hardData dh H) j.1)
      (fun j => (hardMDP dh H false).sampleLaw (hardData dh H) j.1)
      (fun j => sampleLaw_support dh H j.1)).1
    rw [hP₁, hP₀]
    simp only [LayeredMDP.dataLaw]
    rw [h, Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_eq_single L (fun h _ hhL => ?_) (fun hL' => absurd (Finset.mem_univ L) hL')]
    have hh : h.val + 1 < H := by
      have h1 := h.isLt
      have h2 : h.val ≠ H - 1 := fun e => hhL (Fin.ext e)
      omega
    rw [sampleLaw_eq dh H h hh, InformationTheory.klDiv_self, ENNReal.toReal_zero, mul_zero]
  have hKL : (InformationTheory.klDiv P₁ P₀).toReal ≤ n L * ((rt dh ^ H)⁻¹) ^ 2 := by
    rw [hkl]
    exact mul_le_mul_of_nonneg_left (klDiv_last_le dh H L (by simp only [hL]; omega))
      (Nat.cast_nonneg _)
  have hsq : (4 / 5 : ℝ) ≤ Real.sqrt ((InformationTheory.klDiv P₁ P₀).toReal / 2) := by
    linarith
  have hKL2 : 32 / 25 ≤ (InformationTheory.klDiv P₁ P₀).toReal := by
    have := (Real.le_sqrt' (by norm_num)).mp hsq
    linarith
  have hε : ((rt dh ^ H)⁻¹) ^ 2 * (dh : ℝ) ^ H = 1 := by
    rw [← rt_sq dh, inv_pow, ← pow_mul, ← pow_mul, mul_comm H 2,
      inv_mul_cancel₀ (pow_ne_zero _ (rt_pos dh).ne')]
  have hdpos : 0 < (dh : ℝ) ^ H := pow_pos (Nat.cast_pos.mpr (NeZero.pos dh)) _
  have := mul_le_mul_of_nonneg_right (hKL2.trans hKL) hdpos.le
  rw [mul_assoc, hε, mul_one] at this
  exact this

end OfflineLinearLowerBound

open OfflineLinearLowerBound in
/-- **Linear realizability and feature coverage do not suffice for offline evaluation.** Let
`d̂ ≥ 1` and `H ≥ 1`, and let `d = 2 d̂`. There are a finite set `U ⊆ [-1, 1]` of reward values,
two layered episodic Markov decision processes `M₀` and `M₁` with horizon `H`, `d̂ + 1` states per
level, two actions and reward values in `U`, a feature map `φ` into `ℝ^d` and laws `μ_h` on the
state-action pairs of the levels, such that:
* `M₀` and `M₁` have the same initial state and the same next-state laws, and their transitions are
  deterministic;
* both are linearly realizable in `φ`: for every stochastic policy `π` there are
  `θ_0, …, θ_{H-1} ∈ ℝ^d` with `Q^π_h(x, a) = ⟨θ_h, φ((h, x), a)⟩` for every level `h`, every `x`
  and every action `a`;
* `φ` and the `μ_h` have feature coverage: `‖φ((h, x), a)‖ ≤ 1` for all `h`, `x` and `a`, and for
  every level `h` the minimum of `E_{(x, a) ∼ μ_h}[⟨v, φ((h, x), a)⟩²]` over the unit vectors
  `v ∈ ℝ^d` is `1 / d`;
* every stochastic policy has value `0` in `M₀` and `1` in `M₁`;
* for every stochastic policy `π`, all numbers `n_0, …, n_{H-1}` of samples and every real function
  `est` of the datasets, the families of `n_h` samples `(x, a, r, x')` of the levels `h`, with `x'`
  the next state and `r ∈ U` the reward: if, under the law of the datasets of `M₀` and under that of
  `M₁`, where the samples are independent and each sample of level `h` has the law
  `μ_h(x, a) R_h(x, a)(r) P_h(x' | x, a)` for the reward and next-state laws of the process, the
  estimate `est` is at distance less than `1 / 2` from the value `V^π` of `π` with probability at
  least `9 / 10`, then the last level has `n_{H-1} ≥ (32 / 25) d̂ ^ H` samples, and
  `n_0 + ⋯ + n_{H-1} ≥ (32 / 25) d̂ ^ H`.

Source's version: Wang, Foster and Kakade state that, for an algorithm fixed first that takes a
policy and a feature map as input, there is a Markov decision process with deterministic transitions
satisfying Assumption 1 such that, for any policy, the algorithm needs `Ω((d / 2)^H)` samples to
output its value up to a constant additive error with probability at least `0.9`; their proof takes
`d` even and constructs two such processes, and shows that for every policy the algorithm cannot
succeed on both with fewer samples. Here the two processes are chosen before the policy and the
estimator, the estimator is any function of the datasets, the error is less than `1 / 2`, the
constant is explicit and the rewards take finitely many values.

Source: R. Wang, D. P. Foster and S. M. Kakade, *What are the statistical limits of offline RL with
linear function approximation?*, ICLR 2021: Theorem 4.1, the construction and the proof in
Section 4, and Lemma 4.2 with its proof in Appendix A. The final testing step uses Le Cam's
two-point bound in Kullback–Leibler form with the tensorization of the divergence, in place of the
source's Lemma B.1. -/
theorem exists_offlineEvaluation_lower_bound (dh H : ℕ) [NeZero dh] [NeZero H] :
    ∃ (U : Finset ℝ) (M₀ M₁ : LayeredMDP (Fin (dh + 1)) Bool U H)
      (φ : Fin H × Fin (dh + 1) → Bool → EuclideanSpace ℝ (Fin (dh + dh)))
      (μ : Fin H → PMF (Fin (dh + 1) × Bool)),
      (∀ u ∈ U, |u| ≤ 1) ∧ M₀.init = M₁.init ∧ M₀.next = M₁.next ∧
      M₀.HasDeterministicTransitions ∧ M₁.HasDeterministicTransitions ∧
      M₀.IsLinearlyRealizable φ ∧ M₁.IsLinearlyRealizable φ ∧ HasFeatureCoverage φ μ ∧
      (∀ π, M₀.policyValue π = 0 ∧ M₁.policyValue π = 1) ∧
      ∀ (π : Simplex.StochasticPolicy (Fin H × Fin (dh + 1)) Bool) (n : Fin H → ℕ)
        (est : (LayeredMDP.SampleIndex n → Fin (dh + 1) × Bool × U × Fin (dh + 1)) → ℝ),
        9 / 10 ≤ (M₀.dataLaw μ n).real {D | |est D - M₀.policyValue π| < 1 / 2} →
        9 / 10 ≤ (M₁.dataLaw μ n).real {D | |est D - M₁.policyValue π| < 1 / 2} →
        (32 / 25 : ℝ) * (dh : ℝ) ^ H ≤ n ⟨H - 1, Nat.sub_one_lt (NeZero.ne H)⟩ ∧
          (32 / 25 : ℝ) * (dh : ℝ) ^ H ≤ ∑ h, (n h : ℝ) := by
  refine ⟨hardU dh H, hardMDP dh H false, hardMDP dh H true, hardFeature dh H, hardData dh H,
    abs_le_one_of_mem dh H, rfl, rfl, fun h x a => ⟨_, rfl⟩, fun h x a => ⟨_, rfl⟩,
    isLinearlyRealizable dh H false, isLinearlyRealizable dh H true, hasFeatureCoverage dh H,
    fun π => ⟨policyValue_false dh H π, policyValue_true dh H π⟩, fun π n est h0 h1 => ?_⟩
  rw [policyValue_false] at h0
  rw [policyValue_true] at h1
  have hL := lower_bound_last dh H n est h0 h1
  exact ⟨hL, hL.trans (Finset.single_le_sum (f := fun h => (n h : ℝ))
    (fun h _ => Nat.cast_nonneg _) (Finset.mem_univ _))⟩

end Cslib.Algorithms.Lean.MarkovDecision
