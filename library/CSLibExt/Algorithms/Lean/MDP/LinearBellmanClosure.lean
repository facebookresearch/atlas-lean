/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.FiniteHorizon
public import CSLibExt.Algorithms.Lean.MDP.StochasticPolicy
public import Mathlib.Data.Matrix.Mul
public import MathlibExt.Probability.ProbabilityMassFunction.Expectation
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Bellman closure of linear action values forces linear transitions

Fix one step of an episodic Markov decision process with finitely many states `S`: a reward
`r : S → A → ℝ`, a transition kernel `P : S → A → PMF S` and a feature map
`φ : S → A → Fin d → ℝ`. The linear action values `linearQClass φ` are the functions
`fun x a => φ x a ⬝ᵥ w`, and the Bellman operator of a policy `π : S → A` is
`qPolicyBellman r P π Q x a = r x a + (P x a).expect fun x' => Q x' (π x')`, the expectation
being `PMF.expect`.

* `exists_linear_transition_of_bellman_closed`: if every state has two actions with different
  features and the Bellman operator of every policy maps the linear class into itself, then the
  kernel is linear in the features: `(P x a x').toReal = φ x a ⬝ᵥ μ x'` for some
  `μ : S → Fin d → ℝ`. Two policies that differ only at `x₀` send the same linear function to two
  linear functions whose difference is `fun x a => (P x a x₀).toReal`.
* The closure hypothesis is strictly stronger than linear realizability of the optimal action
  values with `k + 1` steps remaining of the stationary episodic process with reward `r` and
  kernel `P`, `qValue (MDP.ofPMF r P) 1 (FiniteHorizon.finiteHorizonValue (MDP.ofPMF r P) 1 k)`.
  - `optimal_qValue_mem_linearQClass_of_bellman_closed`: closure gives realizability. Closure maps
    the linear function `0` to the reward (`reward_mem_linearQClass_of_bellman_closed`), and a
    policy greedy for the optimal action values with `k + 1` steps remaining carries them to those
    with `k + 2` steps remaining.
  - `exists_realizable_not_linear_transition`: realizability does not give the linear kernel, nor
    therefore closure. With one state, two actions, zero reward and the features `1` and `0` for
    the two actions, every optimal action value is `0`, while a kernel linear in these features
    would give probability `0` to every next state after the action of feature `0`.
* `bellman_closure_forces_linear_transitions` states the three.

Under the hypotheses of the first item every one-step backup `r + P V` is linear
(`backup_mem_linearQClass_of_bellman_closed`), so the optimal action values at the step are,
whatever the later steps.

`MDP.ofPMF r P` reads the kernel as the transition probabilities of a finite Markov decision
process, which is stochastic (`MDP.stochastic_ofPMF`), so that `qPolicyBellman` is the
undiscounted `qValue` of the value `x' ↦ Q x' (π x')` (`qPolicyBellman_eq_qValue`) and the
finite-horizon optimal values of `CSLibExt.Algorithms.Lean.MDP.FiniteHorizon` apply.

## References

C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning with Linear
Function Approximation*, arXiv:1907.05388v2, Section 5, Eq. (8) and Proposition 5.1, proved in
Appendix A.
-/

@[expose] public section

set_option autoImplicit false

universe u v

namespace Cslib.Algorithms.Lean.MarkovDecision

variable {S : Type u} {A : Type v} {d : ℕ}

/-- **Linear action-value functions of a feature map.** For a feature map
$\phi : S \times A \to \mathbb{R}^d$, the class of linear action-value functions is
$\mathcal{Q}_\phi = \{(x, a) \mapsto \phi(x, a)^{\mathsf T} w : w \in \mathbb{R}^d\}$, a set of
functions from $S \times A$ to $\mathbb{R}$.

Source: C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning with
Linear Function Approximation*, arXiv:1907.05388v2, Proposition 5.1. -/
def linearQClass (φ : S → A → Fin d → ℝ) : Set (S → A → ℝ) :=
  Set.range fun w x a => φ x a ⬝ᵥ w

theorem mem_linearQClass {φ : S → A → Fin d → ℝ} {Q : S → A → ℝ} :
    Q ∈ linearQClass φ ↔ ∃ w : Fin d → ℝ, ∀ x a, Q x a = φ x a ⬝ᵥ w := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w, fun _ _ => rfl⟩
  · rintro ⟨w, hw⟩
    exact ⟨w, funext fun x => funext fun a => (hw x a).symm⟩

/-- **Q-form Bellman operator of a policy.** Let $S$ carry a σ-algebra in which
singletons are measurable, let $r : S \times A \to \mathbb{R}$ be a reward, let $P$ assign to
each pair $(x, a)$ a probability mass function $P(\cdot \mid x, a)$ on $S$, and let
$\pi : S \to A$ be a policy. The Bellman operator of $\pi$ sends a function
$Q : S \times A \to \mathbb{R}$ to the function

$$
(\mathbb{T}^\pi Q)(x, a) = r(x, a) + \mathbb{E}_{x' \sim P(\cdot \mid x, a)}[Q(x', \pi(x'))],
$$

where the expectation of a real function under a probability mass function is its integral
against the associated probability measure, taken to be $0$ when the function is not integrable.

Source: C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning with
Linear Function Approximation*, arXiv:1907.05388v2, Section 5, Eq. (8), where the rewards lie in
$[0, 1]$. -/
noncomputable def qPolicyBellman [MeasurableSpace S] [MeasurableSingletonClass S]
    (r : S → A → ℝ) (P : S → A → PMF S) (π : S → A) (Q : S → A → ℝ) : S → A → ℝ :=
  fun x a => r x a + (P x a).expect fun x' => Q x' (π x')

-- The finite Markov decision process with reward `r` whose transition probabilities are the
-- masses `P x a x'` of the kernel `P`, read as real numbers.
noncomputable def MDP.ofPMF (r : S → A → ℝ) (P : S → A → PMF S) : MDP S A ℝ where
  reward := r
  prob x a x' := (P x a x').toReal

-- `MDP.ofPMF r P` is stochastic: its rows `(MDP.ofPMF r P).prob x` are `ofPMF (P x)`. So the
-- finite-horizon results of `CSLibExt.Algorithms.Lean.MDP.FiniteHorizon` apply to it.
theorem MDP.stochastic_ofPMF [Fintype S] (r : S → A → ℝ) (P : S → A → PMF S) :
    (MDP.ofPMF r P).Stochastic :=
  ⟨fun x => (isRowStochastic_ofPMF (P x)).1, fun x => (isRowStochastic_ofPMF (P x)).2⟩

-- On finitely many states, the Bellman operator of `π` is the undiscounted `qValue` of
-- `MDP.ofPMF r P` against the value `x' ↦ Q x' (π x')`.
theorem qPolicyBellman_eq_qValue [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (r : S → A → ℝ) (P : S → A → PMF S) (π : S → A) (Q : S → A → ℝ) (x : S) (a : A) :
    qPolicyBellman r P π Q x a = qValue (MDP.ofPMF r P) 1 (fun x' => Q x' (π x')) x a := by
  simp [qPolicyBellman, qValue, MDP.ofPMF, PMF.expect_eq_sum]

-- The first part of `bellman_closure_forces_linear_transitions`. For a next state `x₀` with
-- `φ x₀ a₀ ≠ φ x₀ b₀`, pick `w₀` with `(φ x₀ a₀ - φ x₀ b₀) ⬝ᵥ w₀ = 1`; the policies that play
-- `a₀` everywhere, and `a₀` except for `b₀` at `x₀`, send `Q₀ = fun x a => φ x a ⬝ᵥ w₀` to two
-- linear functions whose difference is `fun x a => (P x a x₀).toReal`.
theorem exists_linear_transition_of_bellman_closed [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (r : S → A → ℝ) (P : S → A → PMF S) (φ : S → A → Fin d → ℝ)
    (hφ : ∀ x, ∃ a b, φ x a ≠ φ x b)
    (hclosed : ∀ π : S → A, qPolicyBellman r P π '' linearQClass φ ⊆ linearQClass φ) :
    ∃ μ : S → Fin d → ℝ, ∀ x x' a, (P x a x').toReal = φ x a ⬝ᵥ μ x' := by
  classical
  have := Fintype.ofFinite S
  have key : ∀ x₀, ∃ m : Fin d → ℝ, ∀ x a, (P x a x₀).toReal = φ x a ⬝ᵥ m := by
    intro x₀
    obtain ⟨a₀, b₀, hne⟩ := hφ x₀
    obtain ⟨w₀, hw₀⟩ : ∃ w₀ : Fin d → ℝ, (φ x₀ a₀ - φ x₀ b₀) ⬝ᵥ w₀ = 1 := by
      have hvv : (φ x₀ a₀ - φ x₀ b₀) ⬝ᵥ (φ x₀ a₀ - φ x₀ b₀) ≠ 0 :=
        fun h => sub_ne_zero.mpr hne (dotProduct_self_eq_zero.mp h)
      exact ⟨((φ x₀ a₀ - φ x₀ b₀) ⬝ᵥ (φ x₀ a₀ - φ x₀ b₀))⁻¹ • (φ x₀ a₀ - φ x₀ b₀), by
        rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hvv]⟩
    have hQ₀ : (fun x a => φ x a ⬝ᵥ w₀) ∈ linearQClass φ := ⟨w₀, rfl⟩
    obtain ⟨w₁, hw₁⟩ := mem_linearQClass.mp (hclosed (fun _ => a₀) ⟨_, hQ₀, rfl⟩)
    obtain ⟨w₂, hw₂⟩ := mem_linearQClass.mp
      (hclosed (Function.update (fun _ => a₀) x₀ b₀) ⟨_, hQ₀, rfl⟩)
    refine ⟨w₁ - w₂, fun x a => ?_⟩
    rw [dotProduct_sub, ← hw₁, ← hw₂]
    simp only [qPolicyBellman, PMF.expect_eq_sum]
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single_of_mem x₀ (Finset.mem_univ x₀)]
    · rw [Function.update_self, ← mul_sub, ← sub_dotProduct, hw₀, mul_one]
    · intro y _ hy
      simp [Function.update_of_ne hy]
  choose μ hμ using key
  exact ⟨μ, fun x x' a => hμ x' x a⟩

-- Closure for one policy forces a linear reward: the Bellman operator of `π` sends the linear
-- function `0` to `r`.
theorem reward_mem_linearQClass_of_bellman_closed [MeasurableSpace S]
    [MeasurableSingletonClass S] (r : S → A → ℝ) (P : S → A → PMF S) (φ : S → A → Fin d → ℝ)
    (π : S → A) (hclosed : qPolicyBellman r P π '' linearQClass φ ⊆ linearQClass φ) :
    r ∈ linearQClass φ := by
  have h0 : (fun _ _ => (0 : ℝ)) ∈ linearQClass φ :=
    mem_linearQClass.mpr ⟨0, fun _ _ => (dotProduct_zero _).symm⟩
  have h := hclosed ⟨_, h0, rfl⟩
  have hT : qPolicyBellman r P π (fun _ _ => 0) = r := by
    funext x a
    simp [qPolicyBellman, PMF.expect]
  rwa [hT] at h

-- Under the hypotheses of the first part, every one-step backup `r + P V` is linear, with weight
-- `θ + ∑ x', V x' • μ x'` for the reward's weight `θ` and the kernel's vectors `μ`. In particular
-- the optimal action values at the step are linear, whatever the later steps.
theorem backup_mem_linearQClass_of_bellman_closed [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (r : S → A → ℝ) (P : S → A → PMF S) (φ : S → A → Fin d → ℝ)
    (hφ : ∀ x, ∃ a b, φ x a ≠ φ x b)
    (hclosed : ∀ π : S → A, qPolicyBellman r P π '' linearQClass φ ⊆ linearQClass φ)
    (V : S → ℝ) : (fun x a => r x a + (P x a).expect V) ∈ linearQClass φ := by
  classical
  have := Fintype.ofFinite S
  obtain ⟨μ, hμ⟩ := exists_linear_transition_of_bellman_closed r P φ hφ hclosed
  obtain ⟨θ, hθ⟩ := mem_linearQClass.mp
    (reward_mem_linearQClass_of_bellman_closed r P φ (fun x => (hφ x).choose) (hclosed _))
  refine mem_linearQClass.mpr ⟨θ + ∑ x', V x' • μ x', fun x a => ?_⟩
  simp only [PMF.expect_eq_sum, hθ, hμ, dotProduct_add, dotProduct_sum, dotProduct_smul,
    smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun x' _ => mul_comm _ _

-- The third part of `bellman_closure_forces_linear_transitions`, by induction on `k`. With one
-- step remaining the optimal action values are the reward, linear by closure. If those with
-- `k + 1` steps remaining are linear, a policy `g` greedy for them attains the finite-horizon
-- value with `k + 1` steps remaining, so those with `k + 2` steps remaining are their image under
-- the Bellman operator of `g`, linear by closure.
theorem optimal_qValue_mem_linearQClass_of_bellman_closed [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSingletonClass S] (r : S → A → ℝ) (P : S → A → PMF S)
    (φ : S → A → Fin d → ℝ)
    (hclosed : ∀ π : S → A, qPolicyBellman r P π '' linearQClass φ ⊆ linearQClass φ) (k : ℕ) :
    (fun x a => qValue (MDP.ofPMF r P) 1
      (FiniteHorizon.finiteHorizonValue (MDP.ofPMF r P) 1 k) x a) ∈ linearQClass φ := by
  induction k with
  | zero =>
    have hr := reward_mem_linearQClass_of_bellman_closed r P φ (fun _ => Classical.arbitrary A)
      (hclosed _)
    convert hr using 2
    funext a
    simp [qValue, FiniteHorizon.finiteHorizonValue_zero, MDP.ofPMF]
  | succ k ih =>
    set M := MDP.ofPMF r P
    set Qk : S → A → ℝ := fun x a => qValue M 1 (FiniteHorizon.finiteHorizonValue M 1 k) x a
    choose g hg using fun x => Finset.exists_max_image Finset.univ (Qk x) Finset.univ_nonempty
    have hV : FiniteHorizon.finiteHorizonValue M 1 (k + 1) = fun x' => Qk x' (g x') := by
      rw [FiniteHorizon.finiteHorizonValue_succ]
      funext x'
      apply le_antisymm
      · exact Finset.sup'_le _ _ fun b _ => (hg x').2 b (Finset.mem_univ b)
      · exact Finset.le_sup' (qValue M 1 (FiniteHorizon.finiteHorizonValue M 1 k) x')
          (Finset.mem_univ _)
    have h := hclosed g ⟨Qk, ih, rfl⟩
    convert h using 1
    funext x a
    rw [hV, qPolicyBellman_eq_qValue]

-- The second part of `bellman_closure_forces_linear_transitions`. The witness has zero reward,
-- the only kernel on one state, and the features `1` for `true` and `0` for `false`: every
-- finite-horizon value is `0`, so every optimal action value is the linear function `0`, while
-- a kernel linear in these features would give mass `0` to the state after the action `false`.
-- By the first part, the Bellman operators then do not all map the linear class into itself.
theorem exists_realizable_not_linear_transition :
    ∃ (r : Unit → Bool → ℝ) (P : Unit → Bool → PMF Unit) (φ : Unit → Bool → Fin 1 → ℝ),
      (∀ x a, r x a ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ x, ∃ a b, φ x a ≠ φ x b) ∧
      (∀ k : ℕ, (fun x a => qValue (MDP.ofPMF r P) 1
          (FiniteHorizon.finiteHorizonValue (MDP.ofPMF r P) 1 k) x a) ∈ linearQClass φ) ∧
      (¬ ∃ μ : Unit → Fin 1 → ℝ, ∀ x x' a, (P x a x').toReal = φ x a ⬝ᵥ μ x') ∧
      ¬ ∀ π : Unit → Bool, qPolicyBellman r P π '' linearQClass φ ⊆ linearQClass φ := by
  suffices h : ∃ (r : Unit → Bool → ℝ) (P : Unit → Bool → PMF Unit)
      (φ : Unit → Bool → Fin 1 → ℝ),
      (∀ x a, r x a ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ x, ∃ a b, φ x a ≠ φ x b) ∧
      (∀ k : ℕ, (fun x a => qValue (MDP.ofPMF r P) 1
          (FiniteHorizon.finiteHorizonValue (MDP.ofPMF r P) 1 k) x a) ∈ linearQClass φ) ∧
      ¬ ∃ μ : Unit → Fin 1 → ℝ, ∀ x x' a, (P x a x').toReal = φ x a ⬝ᵥ μ x' by
    obtain ⟨r, P, φ, hr, hφ, hreal, hnot⟩ := h
    exact ⟨r, P, φ, hr, hφ, hreal, hnot,
      fun hclosed => hnot (exists_linear_transition_of_bellman_closed r P φ hφ hclosed)⟩
  refine ⟨fun _ _ => 0, fun _ _ => PMF.pure (), fun _ a _ => if a then 1 else 0,
    fun _ _ => ⟨le_rfl, zero_le_one⟩, fun _ => ⟨true, false, ?_⟩, fun k => ?_, ?_⟩
  · intro h
    simpa using congr_fun h 0
  · have hV : ∀ n : ℕ, FiniteHorizon.finiteHorizonValue
        (MDP.ofPMF (fun (_ : Unit) (_ : Bool) => (0 : ℝ)) fun _ _ => PMF.pure ()) 1 n =
          fun _ => 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [FiniteHorizon.finiteHorizonValue_succ, ih]
        funext s
        simp [bellman, qValue, MDP.ofPMF]
    refine mem_linearQClass.mpr ⟨0, fun x a => ?_⟩
    rw [hV]
    simp [qValue, MDP.ofPMF]
  · rintro ⟨μ, hμ⟩
    have h := hμ () () false
    simp [dotProduct] at h

/-- **Bellman closure of linear Q-functions forces linear transitions.** Let $S$ be a finite set
carrying a σ-algebra in which singletons are measurable, $A$ a set of actions and
$d \in \mathbb{N}$, and fix, as at one step of an episodic Markov decision process, a reward
$r : S \times A \to \mathbb{R}$, a transition kernel $P$ assigning to each pair $(x, a)$ a
probability mass function $P(\cdot \mid x, a)$ on $S$, and a feature map
$\phi : S \times A \to \mathbb{R}^d$. Let
$\mathcal{Q} = \{(x, a) \mapsto \phi(x, a)^{\mathsf T} w : w \in \mathbb{R}^d\}$, and for a policy
$\pi : S \to A$ and $Q : S \times A \to \mathbb{R}$ let
$(\mathbb{T}^\pi Q)(x, a) = r(x, a) + \mathbb{E}_{x' \sim P(\cdot \mid x, a)}[Q(x', \pi(x'))]$.
When $A$ is finite and nonempty, let $V_k$ be the finite-horizon optimal value with $k$ steps
remaining ($k$ steps of undiscounted value iteration from the zero terminal value) and
$Q_k(x, a) = r(x, a) + \sum_{x'} P(x' \mid x, a) V_k(x')$, so that $Q_k$ gives the optimal action
values with $k + 1$ steps remaining of the stationary episodic Markov decision process with reward
$r$ and kernel $P$.

1. Suppose that for every $x \in S$ there are actions $a, \bar a$ with
$\phi(x, a) \ne \phi(x, \bar a)$. If $\mathbb{T}^\pi \mathcal{Q} \subseteq \mathcal{Q}$ for every
policy $\pi$, then there are vectors $\mu(x') \in \mathbb{R}^d$, $x' \in S$, with
$P(x' \mid x, a) = \langle \phi(x, a), \mu(x') \rangle$ for all $x, x' \in S$ and $a \in A$, each
mass read as a real number.

2. Linear realizability of the optimal action values alone does not give this. On one state and
two actions there are a reward with values in $[0, 1]$, a transition kernel $P$ and a feature map
$\phi$ into $\mathbb{R}^1$ such that the two actions have different features and
$Q_k \in \mathcal{Q}$ for every $k \in \mathbb{N}$, and yet there are no vectors $\mu(x')$ with
$P(x' \mid x, a) = \langle \phi(x, a), \mu(x') \rangle$ for all $x, x'$ and $a$, nor does
$\mathbb{T}^\pi \mathcal{Q} \subseteq \mathcal{Q}$ hold for every policy $\pi$.

3. The hypothesis gives linear realizability of the optimal action values: if $A$ is finite and
nonempty and $\mathbb{T}^\pi \mathcal{Q} \subseteq \mathcal{Q}$ for every policy $\pi$, then
$Q_k \in \mathcal{Q}$ for every $k \in \mathbb{N}$.

Source: C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning with
Linear Function Approximation*, arXiv:1907.05388v2, Proposition 5.1 with Eq. (8), proved in
Appendix A, for part 1, where the actions are finitely many and the rewards lie in $[0, 1]$. The
source gives neither part 2 nor part 3. -/
theorem bellman_closure_forces_linear_transitions :
    (∀ {S : Type u} {A : Type v} [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
        {d : ℕ} (r : S → A → ℝ) (P : S → A → PMF S) (φ : S → A → Fin d → ℝ),
        (∀ x, ∃ a b, φ x a ≠ φ x b) →
        (∀ π : S → A, qPolicyBellman r P π '' linearQClass φ ⊆ linearQClass φ) →
        ∃ μ : S → Fin d → ℝ, ∀ x x' a, (P x a x').toReal = φ x a ⬝ᵥ μ x') ∧
      (∃ (r : Unit → Bool → ℝ) (P : Unit → Bool → PMF Unit) (φ : Unit → Bool → Fin 1 → ℝ),
        (∀ x a, r x a ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ x, ∃ a b, φ x a ≠ φ x b) ∧
        (∀ k : ℕ, (fun x a => qValue (MDP.ofPMF r P) 1
            (FiniteHorizon.finiteHorizonValue (MDP.ofPMF r P) 1 k) x a) ∈ linearQClass φ) ∧
        (¬ ∃ μ : Unit → Fin 1 → ℝ, ∀ x x' a, (P x a x').toReal = φ x a ⬝ᵥ μ x') ∧
        ¬ ∀ π : Unit → Bool, qPolicyBellman r P π '' linearQClass φ ⊆ linearQClass φ) ∧
      ∀ {S : Type u} {A : Type v} [Fintype S] [Fintype A] [Nonempty A] [MeasurableSpace S]
        [MeasurableSingletonClass S] {d : ℕ} (r : S → A → ℝ) (P : S → A → PMF S)
        (φ : S → A → Fin d → ℝ),
        (∀ π : S → A, qPolicyBellman r P π '' linearQClass φ ⊆ linearQClass φ) →
        ∀ k : ℕ, (fun x a => qValue (MDP.ofPMF r P) 1
          (FiniteHorizon.finiteHorizonValue (MDP.ofPMF r P) 1 k) x a) ∈ linearQClass φ :=
  ⟨fun r P φ hφ hclosed => exists_linear_transition_of_bellman_closed r P φ hφ hclosed,
    exists_realizable_not_linear_transition,
    fun r P φ hclosed k => optimal_qValue_mem_linearQClass_of_bellman_closed r P φ hclosed k⟩

end Cslib.Algorithms.Lean.MarkovDecision
