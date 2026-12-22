/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Values of Markov policies in episodic MDPs with measurable kernels

An episodic Markov decision process with horizon `H`, a measurable state space `S` and a
measurable action space `A` is given, as in `CSLibExt.Algorithms.Lean.MDP.LinearMDP`, by transition
kernels `P : Fin H → ProbabilityTheory.Kernel (S × A) S` and rewards `r : Fin H → S × A → ℝ`. A
deterministic Markov policy `π : Fin H → S → A` takes the action `π h x` in state `x` at stage `h`;
its maps are asked to be measurable, an argument `hπ` of the definitions.

## Main definitions

* `EpisodicKernelMDP.trajectoryLaw P π hπ k h hk x`: for `h + k = H`, the law of the states
  `(x_h, …, x_H)` that `π` generates from `x_h = x`, a kernel from `S` to `Fin (k + 1) → S`.
* `EpisodicKernelMDP.trajectoryReturn r π k h hk ω`: the return
  `∑_{h ≤ h' < H} r_{h'}(x_{h'}, π_{h'}(x_{h'}))` of such a sequence of states.
* `EpisodicKernelMDP.policyValue P r π hπ h x`: the value `V^π_h(x)`, the expected return from
  `x_h = x`, for `h ≤ H`; at `h = H` the return is the empty sum.
* `EpisodicKernelMDP.actionValue P r π hπ h (x, a)`: the action value
  `Q^π_h(x, a) = r_h(x, a) + ∫ V^π_{h+1} dP_h(· | x, a)`, for `h < H`.

## Main results

* `EpisodicKernelMDP.policyValue_castSucc`: the Bellman equation `V^π_h(x) = Q^π_h(x, π_h(x))` for
  `h < H`, when the kernels are Markov and the rewards are measurable with values in `[0, 1]`.

The value is `0` at the last stage (`EpisodicKernelMDP.policyValue_last`).

## Implementation notes

* The trajectory law is defined by backward recursion on the number `k` of remaining stages: the
  Dirac measure at the constant sequence for `k = 0`, and otherwise the law of `(x, y_0, …, y_k)`,
  where `y_0 ∼ P_h(· | x, π_h(x))` and `(y_0, …, y_k)` follows the trajectory law of stage `h + 1`
  from `y_0`.
* The values of `CSLibExt.Algorithms.Lean.MDP.ValueIteration` are for finite state spaces and those
  of `CSLibExt.Algorithms.Lean.MDP.TabularEpisodicMDP` (`CountableEpisodicMDP.trajectoryLaw`) for
  countable ones; this module is their counterpart for measurable state spaces, where the action
  values of a linear MDP live (`CSLibExt.Algorithms.Lean.MDP.LinearMDPActionValues`).

## References

* C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning with Linear
  Function Approximation*, Mathematics of Operations Research 48(3) (2023), 1496–1521 (not read);
  arXiv:1907.05388v2 (the version read): Section 2 and Eq. (1).
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set

namespace Cslib.Algorithms.Lean.MarkovDecision

namespace EpisodicKernelMDP

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}

-- Prepending a state to a sequence of states is measurable.
private theorem measurable_finCons (k : ℕ) :
    Measurable fun p : S × (Fin (k + 1) → S) => (Fin.cons p.1 p.2 : Fin (k + 2) → S) := by
  refine measurable_pi_iff.2 fun j => ?_
  cases j using Fin.cases with
  | zero => simpa using measurable_fst
  | succ j =>
    simp only [Fin.cons_succ]
    exact (measurable_pi_apply j).comp measurable_snd

/-- **Trajectory law of a Markov policy in an episodic MDP with measurable kernels.** Consider an
episodic Markov decision process with a measurable state space $S$, a measurable action space $A$
and stages $h = 0, \dots, H - 1$, given by transition kernels $\mathbb{P}_h$ from $S \times A$ to
$S$, and a deterministic Markov policy $\pi = (\pi_h)_h$ whose maps $\pi_h : S \to A$ are
measurable. For $h + k = H$, the trajectory law of $\pi$ is the kernel from $S$ to $S^{k+1}$ defined
by backward recursion on $k$: from a state $x$, the Dirac measure at the constant sequence $x$ for
$k = 0$, and otherwise the image of the product of the Dirac measure at $x$ with the trajectory law
of stage $h + 1$ integrated against $\mathbb{P}_h(\cdot \mid x, \pi_h(x))$, under
$(x, (y_0, \dots, y_k)) \mapsto (x, y_0, \dots, y_k)$. For Markov kernels it is the law of the
states $(x_h, \dots, x_H)$ that $\pi$ generates from $x_h = x$, where
$x_{h'+1} \sim \mathbb{P}_{h'}(\cdot \mid x_{h'}, \pi_{h'}(x_{h'}))$ for $h \le h' < H$; for other
kernels the construction is still defined but need not be a probability law (the product of two
kernels is taken to be $0$ unless both are s-finite). Stages are numbered
from $0$: stage $h$ here is step $h + 1$ of the source.

Source: introduced here, for the episodes of C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably
Efficient Reinforcement Learning with Linear Function Approximation*, Mathematics of Operations
Research 48(3) (2023), 1496–1521 (not read); numbering of arXiv:1907.05388v2 (the version read):
Section 2, which are stated there for a policy $\pi : \mathcal{S} \times [H] \to \mathcal{A}$ with
no measurability condition.
-/
noncomputable def trajectoryLaw (P : Fin H → Kernel (S × A) S) (π : Fin H → S → A)
    (hπ : ∀ h, Measurable (π h)) : (k h : ℕ) → h + k = H → Kernel S (Fin (k + 1) → S)
  | 0, _, _ => Kernel.deterministic (fun x _ => x) (measurable_pi_iff.2 fun _ => measurable_id)
  | k + 1, h, hk =>
    (Kernel.id ×ₖ (trajectoryLaw P π hπ k (h + 1) (by omega) ∘ₖ
        (P ⟨h, by omega⟩).comap (fun x => (x, π ⟨h, by omega⟩ x))
          (measurable_id.prodMk (hπ _)))).map fun p => (Fin.cons p.1 p.2 : Fin (k + 2) → S)

/-- **Return of a trajectory in an episodic MDP with measurable kernels.** Consider an episodic
Markov decision process with stages $h = 0, \dots, H - 1$ and rewards
$r_h : S \times A \to \mathbb{R}$, and a deterministic Markov policy $\pi = (\pi_h)_h$. For
$h + k = H$ and states $(x_h, \dots, x_H)$, the return of $\pi$ is

$$
\sum_{h'=h}^{H-1} r_{h'}(x_{h'}, \pi_{h'}(x_{h'})) ;
$$

the last state $x_H$ earns no reward, and at $h = H$ the sum is empty.

Source: introduced here, for the sums of rewards of C. Jin, Z. Yang, Z. Wang and M. I. Jordan,
*Provably Efficient Reinforcement Learning with Linear Function Approximation*, Mathematics of
Operations Research 48(3) (2023), 1496–1521 (not read); numbering of arXiv:1907.05388v2 (the
version read): Section 2, which run there over the steps $h, \dots, H$ of $1, \dots, H$.
-/
def trajectoryReturn (r : Fin H → S × A → ℝ) (π : Fin H → S → A) (k h : ℕ) (hk : h + k = H)
    (ω : Fin (k + 1) → S) : ℝ :=
  ∑ i : Fin k, r ⟨h + i, by omega⟩ (ω i.castSucc, π ⟨h + i, by omega⟩ (ω i.castSucc))

/-- **Value of a Markov policy in an episodic MDP with measurable kernels.** Consider an episodic
Markov decision process with a measurable state space $S$, a measurable action space $A$, stages
$h = 0, \dots, H - 1$, transition kernels $\mathbb{P}_h$ and rewards $r_h$, and a deterministic
Markov policy $\pi = (\pi_h)_h$ whose maps $\pi_h$ are measurable. For a stage
$h \in \{0, \dots, H\}$ and a state $x$, the value of $\pi$ is the integral of the return
$\sum_{h'=h}^{H-1} r_{h'}(x_{h'}, \pi_{h'}(x_{h'}))$ of the states $(x_h, \dots, x_H)$ against the
trajectory law of $\pi$ from $x_h = x$. For Markov kernels it is the expected return

$$
V^\pi_h(x) = \mathbb{E}\Big[\sum_{h'=h}^{H-1} r_{h'}(x_{h'}, \pi_{h'}(x_{h'}))
  \,\Big|\, x_h = x\Big].
$$

The integral is $0$ when the return is not integrable, which Markov kernels and bounded measurable
rewards rule out. At $h = H$ the sum is empty. Stages are numbered from $0$: $V^\pi_h$ here is
$V^\pi_{h+1}$ of the source, and $V^\pi_H$ is its $V^\pi_{H+1}$.

Source: introduced here, for the value functions of C. Jin, Z. Yang, Z. Wang and M. I. Jordan,
*Provably Efficient Reinforcement Learning with Linear Function Approximation*, Mathematics of
Operations Research 48(3) (2023), 1496–1521 (not read); numbering of arXiv:1907.05388v2 (the
version read): Section 2, which are stated there for a policy with no measurability condition.
-/
noncomputable def policyValue (P : Fin H → Kernel (S × A) S) (r : Fin H → S × A → ℝ)
    (π : Fin H → S → A) (hπ : ∀ h, Measurable (π h)) (h : Fin (H + 1)) (x : S) : ℝ :=
  ∫ ω, trajectoryReturn r π (H - h) h (by omega) ω ∂trajectoryLaw P π hπ (H - h) h (by omega) x

/-- **Action value of a Markov policy in an episodic MDP with measurable kernels.** Consider an
episodic Markov decision process with a measurable state space $S$, a measurable action space $A$,
stages $h = 0, \dots, H - 1$, transition kernels $\mathbb{P}_h$ and rewards $r_h$, and a
deterministic Markov policy $\pi = (\pi_h)_h$ whose maps $\pi_h$ are measurable. For a stage
$h \in \{0, \dots, H - 1\}$ and a pair $(x, a)$, the action value of $\pi$ is

$$
Q^\pi_h(x, a) = r_h(x, a) + \int_S V^\pi_{h+1}(x') \, \mathbb{P}_h(dx' \mid x, a),
$$

where $V^\pi_{h+1}$ is the value of $\pi$ at stage $h + 1$. The integral is $0$ when
$V^\pi_{h+1}$ is not integrable against $\mathbb{P}_h(\cdot \mid x, a)$, which Markov kernels and
bounded measurable rewards rule out.

Source: introduced here, for the action-value functions of C. Jin, Z. Yang, Z. Wang and
M. I. Jordan, *Provably Efficient Reinforcement Learning with Linear Function Approximation*,
Mathematics of Operations Research 48(3) (2023), 1496–1521 (not read); numbering of
arXiv:1907.05388v2 (the version read): Section 2 and Eq. (1), which define them there as expected
sums of rewards after the action $a$ in the state $x$, and write them as
$Q^\pi_h = r_h + \mathbb{P}_h V^\pi_{h+1}$ in the Bellman equation (1).
-/
noncomputable def actionValue (P : Fin H → Kernel (S × A) S) (r : Fin H → S × A → ℝ)
    (π : Fin H → S → A) (hπ : ∀ h, Measurable (π h)) (h : Fin H) (xa : S × A) : ℝ :=
  r h xa + ∫ x', policyValue P r π hπ h.succ x' ∂P h xa

section Properties

variable {P : Fin H → Kernel (S × A) S} {r : Fin H → S × A → ℝ} {π : Fin H → S → A}

-- With Markov transition kernels, the trajectory laws are Markov kernels.
theorem isMarkovKernel_trajectoryLaw [∀ h, IsMarkovKernel (P h)] (hπ : ∀ h, Measurable (π h)) :
    ∀ k h (hk : h + k = H), IsMarkovKernel (trajectoryLaw P π hπ k h hk)
  | 0, h, hk => by
    rw [trajectoryLaw]
    infer_instance
  | k + 1, h, hk => by
    have := isMarkovKernel_trajectoryLaw hπ k (h + 1) (by omega)
    rw [trajectoryLaw]
    exact Kernel.IsMarkovKernel.map _ (measurable_finCons k)

-- With measurable rewards, the return of a trajectory is measurable.
theorem measurable_trajectoryReturn (hr : ∀ h, Measurable (r h)) (hπ : ∀ h, Measurable (π h))
    (k h : ℕ) (hk : h + k = H) :
    Measurable (trajectoryReturn r π k h hk) := by
  unfold trajectoryReturn
  exact Finset.measurable_sum _ fun i _ =>
    (hr _).comp ((measurable_pi_apply _).prodMk ((hπ _).comp (measurable_pi_apply _)))

omit [MeasurableSpace S] [MeasurableSpace A] in
-- With rewards in `[0, 1]`, the return of a trajectory over `k` stages lies in `[0, k]`.
theorem trajectoryReturn_mem_Icc (hr : ∀ h xa, r h xa ∈ Icc (0 : ℝ) 1) (k h : ℕ)
    (hk : h + k = H) (ω : Fin (k + 1) → S) :
    trajectoryReturn r π k h hk ω ∈ Icc (0 : ℝ) k := by
  refine ⟨Finset.sum_nonneg fun i _ => (hr _ _).1, ?_⟩
  calc trajectoryReturn r π k h hk ω ≤ ∑ _i : Fin k, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => (hr _ _).2
    _ = k := by simp

-- With measurable rewards, the value at each stage is measurable.
theorem measurable_policyValue (hr : ∀ h, Measurable (r h)) (hπ : ∀ h, Measurable (π h))
    (h : Fin (H + 1)) : Measurable (policyValue P r π hπ h) :=
  ((measurable_trajectoryReturn hr hπ _ _ _).stronglyMeasurable.integral_kernel).measurable

-- With Markov transition kernels and rewards in `[0, 1]`, the value at each stage lies in
-- `[0, H]`.
theorem policyValue_mem_Icc [∀ h, IsMarkovKernel (P h)] (hr : ∀ h xa, r h xa ∈ Icc (0 : ℝ) 1)
    (hπ : ∀ h, Measurable (π h)) (h : Fin (H + 1)) (x : S) :
    policyValue P r π hπ h x ∈ Icc (0 : ℝ) H := by
  have := isMarkovKernel_trajectoryLaw (P := P) hπ (H - h) h (by omega)
  have hb := trajectoryReturn_mem_Icc (π := π) hr (H - h) h (by omega)
  unfold policyValue
  refine ⟨integral_nonneg fun ω => (hb ω).1, ?_⟩
  refine le_trans (le_of_eq (Real.norm_of_nonneg (integral_nonneg fun ω => (hb ω).1)).symm) ?_
  calc _ ≤ ((H - h : ℕ) : ℝ) * (trajectoryLaw P π hπ (H - h) h (by omega) x).real univ :=
        norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_of_nonneg (hb ω).1]
          exact (hb ω).2)
    _ ≤ H := by simp

omit [MeasurableSpace S] [MeasurableSpace A] in
-- The return of `(x, y_0, …, y_k)` from stage `h` is the reward at `(x, π_h(x))` plus the return of
-- `(y_0, …, y_k)` from stage `h + 1`.
theorem trajectoryReturn_cons (k h : ℕ) (hk : h + (k + 1) = H) (x : S) (y : Fin (k + 1) → S) :
    trajectoryReturn r π (k + 1) h hk (Fin.cons x y) =
      r ⟨h, by omega⟩ (x, π ⟨h, by omega⟩ x) + trajectoryReturn r π k (h + 1) (by omega) y := by
  unfold trajectoryReturn
  rw [Fin.sum_univ_succ]
  simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.val_zero, add_zero, Fin.val_succ,
    ← Fin.succ_castSucc, Fin.cons_succ]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (h + (i + 1) : ℕ) = h + 1 + i := by omega
  simp only [e]

-- One step of the trajectory law: from `x` at stage `h`, the expected return is the reward at
-- `(x, π_h(x))` plus the expected return from the next state at stage `h + 1`.
theorem integral_trajectoryReturn_succ [∀ h, IsMarkovKernel (P h)] (hr : ∀ h, Measurable (r h))
    (hr01 : ∀ h xa, r h xa ∈ Icc (0 : ℝ) 1) (hπ : ∀ h, Measurable (π h)) (k h : ℕ)
    (hk : h + (k + 1) = H) (x : S) :
    ∫ ω, trajectoryReturn r π (k + 1) h hk ω ∂trajectoryLaw P π hπ (k + 1) h hk x =
      r ⟨h, by omega⟩ (x, π ⟨h, by omega⟩ x) +
        ∫ y, (∫ ω, trajectoryReturn r π k (h + 1) (by omega) ω
          ∂trajectoryLaw P π hπ k (h + 1) (by omega) y)
          ∂P ⟨h, by omega⟩ (x, π ⟨h, by omega⟩ x) := by
  have := isMarkovKernel_trajectoryLaw (P := P) hπ k (h + 1) (by omega)
  have hmeas := measurable_trajectoryReturn (r := r) hr hπ k (h + 1) (by omega)
  have hb := trajectoryReturn_mem_Icc (π := π) hr01 k (h + 1) (by omega)
  rw [trajectoryLaw, Kernel.map_apply _ (measurable_finCons k), Kernel.prod_apply, Kernel.id_apply,
    Measure.dirac_prod, Measure.map_map (measurable_finCons k) measurable_prodMk_left,
    integral_map ((measurable_finCons k).comp measurable_prodMk_left).aemeasurable
      (measurable_trajectoryReturn hr hπ _ _ _).aestronglyMeasurable]
  simp only [Function.comp_def, trajectoryReturn_cons]
  rw [integral_add (integrable_const _) (Integrable.of_bound hmeas.aestronglyMeasurable k
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (hb ω).1]; exact (hb ω).2)),
    integral_const, Kernel.integral_comp (Integrable.of_bound hmeas.aestronglyMeasurable k
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (hb ω).1]; exact (hb ω).2)),
    Kernel.comap_apply]
  simp

-- Equal indices give the same expected return.
theorem integral_trajectoryReturn_congr (hπ : ∀ h, Measurable (π h)) {k k' h h' : ℕ}
    (hk : h + k = H) (hk' : h' + k' = H) (e : k = k') (e' : h = h') (x : S) :
    ∫ ω, trajectoryReturn r π k h hk ω ∂trajectoryLaw P π hπ k h hk x =
      ∫ ω, trajectoryReturn r π k' h' hk' ω ∂trajectoryLaw P π hπ k' h' hk' x := by
  subst e e'
  rfl

-- At the last stage the value is `0`, the empty sum.
theorem policyValue_last (hπ : ∀ h, Measurable (π h)) (x : S) :
    policyValue P r π hπ (Fin.last H) x = 0 := by
  rw [policyValue, integral_trajectoryReturn_congr (P := P) (r := r) hπ _ (by simp : H + 0 = H)
    (by simp) (by simp)]
  simp [trajectoryReturn]

/-- **Bellman equation of a Markov policy in an episodic MDP with measurable kernels.** Let
$\mathbb{P}_0, \dots, \mathbb{P}_{H-1}$ be Markov kernels from $S \times A$ to $S$, for measurable
spaces $S$ and $A$, let the rewards $r_h : S \times A \to [0, 1]$ be measurable, and let
$\pi = (\pi_h)_h$ be a deterministic Markov policy whose maps $\pi_h : S \to A$ are measurable, with
values $V^\pi_h$ and action values $Q^\pi_h = r_h + \mathbb{P}_h V^\pi_{h+1}$. Then for every stage
$h \in \{0, \dots, H - 1\}$ and every state $x$,

$$
V^\pi_h(x) = Q^\pi_h(x, \pi_h(x)).
$$

Source: derived here, for the Bellman equation (1) of C. Jin, Z. Yang, Z. Wang and M. I. Jordan,
*Provably Efficient Reinforcement Learning with Linear Function Approximation*, Mathematics of
Operations Research 48(3) (2023), 1496–1521 (not read), in the numbering of arXiv:1907.05388v2
(the version read), Section 2 (p. 4), which is stated there for a policy and rewards with no
measurability condition.
-/
theorem policyValue_castSucc [∀ h, IsMarkovKernel (P h)] (hr : ∀ h, Measurable (r h))
    (hr01 : ∀ h xa, r h xa ∈ Icc (0 : ℝ) 1) (hπ : ∀ h, Measurable (π h)) (h : Fin H) (x : S) :
    policyValue P r π hπ h.castSucc x = actionValue P r π hπ h (x, π h x) := by
  have hk : (h : ℕ) + ((H - h - 1) + 1) = H := by omega
  rw [policyValue, integral_trajectoryReturn_congr (P := P) (r := r) hπ _ hk (by simp; omega)
      (by simp), integral_trajectoryReturn_succ hr hr01 hπ _ _ hk, actionValue]
  simp only [Fin.eta]
  congr 1

end Properties

end EpisodicKernelMDP

end Cslib.Algorithms.Lean.MarkovDecision
