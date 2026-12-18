/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.TabularEpisodicMDP

/-!
# Law of total variance for episodic returns

Along an episode that a deterministic Markov policy plays in a tabular episodic Markov decision
process from a fixed initial state, the variance of the return, the expected square of its
deviation from the value of the initial state, equals the expected sum over the stages of the
next-state variances of the value of the next stage. Both are at most `H²`, as the rewards lie in
`[0, 1]`.

## Main results

* `return_variance_eq_sum_nextStateVariance`: the identity and the bound `H²`.

The helper `nextStateVariance`, the next-state variance `[𝕍_h V](x, a)` of a function `V` on the
states, has a `--` comment. The other declarations are private.

## Implementation notes

The proof runs over the episodes from stage `h` with `k` stages left, `h + k = H`, by induction on
`k`, along the recursion of `CountableEpisodicMDP.trajectoryLaw`. Write `G'` for the return from
stage `h + 1`, `V_{h+1}` for the value at stage `h + 1` and `m = [P_h V_{h+1}](x, π_h(x))`. The
return from stage `h` is `r_h(x, π_h(x)) + G'` and the value at stage `h` is
`r_h(x, π_h(x)) + m` (`CountableEpisodicMDP.value_bellman`), so the squared deviation of the return
is `(G' - m)²`. Given the next state `y`, the expectation of `G'` is `V_{h+1}(y)`, so the
expectation of `(G' - m)²` is the expectation of `(G' - V_{h+1}(y))²` plus `(V_{h+1}(y) - m)²`,
and the average of `(V_{h+1}(y) - m)²` over `y ∼ P_h(· | x, π_h(x))` is
`[𝕍_h V_{h+1}](x, π_h(x))`. The expected sums of the next-state variances satisfy the same
recursion, with the same first term, and both sides vanish when no stage is left.

## References

* C. Jin, Z. Allen-Zhu, S. Bubeck and M. I. Jordan, *Is Q-learning Provably Efficient?*, full
  version, arXiv:1807.03765v1, Appendix C: the variance operator `𝕍_h` and the first display of
  the proof of Lemma C.5. The NeurIPS 2018 version (not read) refers to the same lemma.
* M. G. Azar, I. Osband and R. Munos, *Minimax Regret Bounds for Reinforcement Learning*,
  ICML 2017, PMLR 70 (published version, not read); arXiv:1703.05449v2, Section 5, Step 3'-b, and
  Eq. (26) of the appendix.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision

open scoped ENNReal

namespace CountableEpisodicMDP

variable {S A : Type*} [Fintype S] [Finite A] {H : ℕ} (M : CountableEpisodicMDP S A H)

-- Helper, stated in the theorem's docstring: the next-state variance
-- `[𝕍_h V](x, a) = ∑_y P_h(y | x, a) V(y)² - (∑_y P_h(y | x, a) V(y))²` of `V` after action `a`
-- in state `x` at stage `h`.
@[nolint docBlame]
noncomputable def nextStateVariance (h : Fin H) (V : S → ℝ) (x : S) (a : A) : ℝ :=
  ∑ y, (M.trans h x a y).toReal * V y ^ 2 - (∑ y, (M.trans h x a y).toReal * V y) ^ 2

-- The expected square of the deviation of the return from the value, over the `k` stages from
-- stage `h`, with `h + k = H`.
private noncomputable def sqDev (π : Fin H → S → A) (k h : ℕ) (hk : h + k = H) (x : S) : ℝ :=
  ∑ ω, (M.trajectoryLaw π k h hk x ω).toReal *
    (M.trajectoryReturn π k h hk ω - M.value π ⟨h, by omega⟩ x) ^ 2

-- The expected sum of the next-state variances of the next value, over the same stages.
private noncomputable def varSum (π : Fin H → S → A) (k h : ℕ) (hk : h + k = H) (x : S) : ℝ :=
  ∑ ω, (M.trajectoryLaw π k h hk x ω).toReal *
    ∑ i : Fin k, M.nextStateVariance ⟨h + i, by omega⟩ (M.value π ⟨h + i + 1, by omega⟩)
      (ω i.castSucc) (π ⟨h + i, by omega⟩ (ω i.castSucc))

-- The masses of a probability mass function on a finite type sum to `1`.
private theorem sum_toReal_apply {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a, (p a).toReal = 1 := by
  have h1 : ∑ a, p a = 1 := (tsum_fintype (fun a => p a)).symm.trans p.tsum_coe
  rw [← ENNReal.toReal_sum fun a _ => p.apply_ne_top a, h1, ENNReal.toReal_one]

-- For weights `q` of sum `1` under which `f` has mean `W`, the mean of `(f - m)²` is the mean of
-- `(f - W)²` plus `(W - m)²`.
private theorem sum_mul_sq_sub {ι : Type*} [Fintype ι] (q f : ι → ℝ) (W m : ℝ)
    (hq : ∑ i, q i = 1) (hW : ∑ i, q i * f i = W) :
    ∑ i, q i * (f i - m) ^ 2 = ∑ i, q i * (f i - W) ^ 2 + (W - m) ^ 2 := by
  have h : ∀ i, q i * (f i - m) ^ 2 =
      q i * (f i - W) ^ 2 + 2 * (W - m) * (q i * f i) + (m ^ 2 - W ^ 2) * q i := fun i => by ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, hq, hW]
  ring

section Proof

variable {M} (π : Fin H → S → A)

-- The value is the mean of the return under the trajectory law, for any number `k` of stages
-- left.
private theorem value_eq_sum (k h : ℕ) (hk : h + k = H) (x : S) :
    M.value π ⟨h, by omega⟩ x =
      ∑ ω, (M.trajectoryLaw π k h hk x ω).toReal * M.trajectoryReturn π k h hk ω := by
  have key : ∀ k' (e : k' = k) (hk' : h + k' = H),
      ∑ ω, (M.trajectoryLaw π k' h hk' x ω).toReal * M.trajectoryReturn π k' h hk' ω =
        ∑ ω, (M.trajectoryLaw π k h hk x ω).toReal * M.trajectoryReturn π k h hk ω := by
    intro k' e hk'
    subst e
    rfl
  exact key (H - h) (by omega) (by omega)

-- The Bellman equation `V_h(x) = r_h(x, π_h(x)) + [P_h V_{h+1}](x, π_h(x))`.
private theorem value_eq_reward_add (h : ℕ) (hh : h < H) (x : S) :
    M.value π ⟨h, by omega⟩ x = M.reward ⟨h, hh⟩ x (π ⟨h, hh⟩ x) +
      ∑ y, (M.trans ⟨h, hh⟩ x (π ⟨h, hh⟩ x) y).toReal * M.value π ⟨h + 1, by omega⟩ y := by
  have h1 := (M.value_bellman π).2.1 ⟨h, hh⟩ x
  have h2 := (M.value_bellman π).1 ⟨h, hh⟩ x (π ⟨h, hh⟩ x)
  exact h1.trans h2

-- One stage of the squared deviation.
private theorem sqDev_succ (k h : ℕ) (hk : h + (k + 1) = H) (x : S) :
    sqDev M π (k + 1) h hk x =
      M.nextStateVariance ⟨h, by omega⟩ (M.value π ⟨h + 1, by omega⟩) x (π ⟨h, by omega⟩ x) +
        ∑ y, (M.trans ⟨h, by omega⟩ x (π ⟨h, by omega⟩ x) y).toReal *
          sqDev M π k (h + 1) (by omega) y := by
  let := (⊤ : MeasurableSpace S)
  have : MeasurableSingletonClass S := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  set P := M.trans ⟨h, by omega⟩ x (π ⟨h, by omega⟩ x) with hP
  set r := M.reward ⟨h, by omega⟩ x (π ⟨h, by omega⟩ x) with hr
  set W := M.value π ⟨h + 1, by omega⟩ with hW
  set m := ∑ y, (P y).toReal * W y with hm
  have hv : M.value π ⟨h, by omega⟩ x = r + m := value_eq_reward_add π h (by omega) x
  -- given the next state `y`, the mean of `(G' - m)²`
  have hinner : ∀ y, ∑ ω, (M.trajectoryLaw π k (h + 1) (by omega) y ω).toReal *
      (M.trajectoryReturn π k (h + 1) (by omega) ω - m) ^ 2 =
      sqDev M π k (h + 1) (by omega) y + (W y - m) ^ 2 := fun y =>
    sum_mul_sq_sub _ _ _ _ (sum_toReal_apply _) (value_eq_sum π k (h + 1) (by omega) y).symm
  have hlhs : sqDev M π (k + 1) h hk x = ∑ y, (P y).toReal *
      ∑ ω, (M.trajectoryLaw π k (h + 1) (by omega) y ω).toReal *
        (M.trajectoryReturn π k (h + 1) (by omega) ω - m) ^ 2 := by
    rw [sqDev, ← PMF.expect_eq_sum, trajectoryLaw, PMF.expect_bind, PMF.expect_eq_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [PMF.expect_map, PMF.expect_eq_sum]
    congr 1
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [Function.comp_apply, trajectoryReturn_cons, hv]
    ring
  rw [hlhs]
  simp_rw [hinner, mul_add, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  rw [nextStateVariance]
  have hexp : ∀ y, (P y).toReal * (W y - m) ^ 2 =
      (P y).toReal * W y ^ 2 - 2 * m * ((P y).toReal * W y) + m ^ 2 * (P y).toReal :=
    fun y => by ring
  simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_toReal_apply P, ← hm]
  ring

-- One stage of the expected sum of the next-state variances.
private theorem varSum_succ (k h : ℕ) (hk : h + (k + 1) = H) (x : S) :
    varSum M π (k + 1) h hk x =
      M.nextStateVariance ⟨h, by omega⟩ (M.value π ⟨h + 1, by omega⟩) x (π ⟨h, by omega⟩ x) +
        ∑ y, (M.trans ⟨h, by omega⟩ x (π ⟨h, by omega⟩ x) y).toReal *
          varSum M π k (h + 1) (by omega) y := by
  let := (⊤ : MeasurableSpace S)
  have : MeasurableSingletonClass S := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  set c := M.nextStateVariance ⟨h, by omega⟩ (M.value π ⟨h + 1, by omega⟩) x
    (π ⟨h, by omega⟩ x) with hc
  -- the sum along `x :: ω` is the first term plus the sum along `ω`
  have hcons : ∀ ω : Fin (k + 1) → S,
      ∑ i : Fin (k + 1), M.nextStateVariance ⟨h + i, by omega⟩ (M.value π ⟨h + i + 1, by omega⟩)
        ((Fin.cons x ω : Fin (k + 2) → S) i.castSucc)
        (π ⟨h + i, by omega⟩ ((Fin.cons x ω : Fin (k + 2) → S) i.castSucc)) =
      c + ∑ i : Fin k, M.nextStateVariance ⟨h + 1 + i, by omega⟩
        (M.value π ⟨h + 1 + i + 1, by omega⟩) (ω i.castSucc)
        (π ⟨h + 1 + i, by omega⟩ (ω i.castSucc)) := by
    intro ω
    rw [Fin.sum_univ_succ]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : (⟨h + (i.succ : ℕ), by omega⟩ : Fin H) = ⟨h + 1 + i, by omega⟩ :=
      Fin.ext (by simp; omega)
    have e2 : (⟨h + (i.succ : ℕ) + 1, by omega⟩ : Fin (H + 1)) = ⟨h + 1 + i + 1, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [e1, e2, ← Fin.succ_castSucc, Fin.cons_succ]
  rw [varSum, ← PMF.expect_eq_sum, trajectoryLaw, PMF.expect_bind, PMF.expect_eq_sum]
  have hinner : ∀ y, (PMF.map (Fin.cons x)
      (M.trajectoryLaw π k (h + 1) (by omega) y)).expect (fun (ω : Fin (k + 2) → S) =>
        ∑ i : Fin (k + 1), M.nextStateVariance ⟨h + i, by omega⟩
          (M.value π ⟨h + i + 1, by omega⟩) (ω i.castSucc) (π ⟨h + i, by omega⟩ (ω i.castSucc))) =
      c + varSum M π k (h + 1) (by omega) y := fun y => by
    rw [PMF.expect_map, Function.comp_def]
    simp_rw [hcons]
    rw [PMF.expect_const_add, varSum, PMF.expect_eq_sum]
  simp only [hinner, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal_apply,
    one_mul]

-- The two sides agree for every number of stages left.
private theorem sqDev_eq_varSum : ∀ (k h : ℕ) (hk : h + k = H) (x : S),
    sqDev M π k h hk x = varSum M π k h hk x
  | 0, h, hk, x => by
    have hlast : (⟨h, by omega⟩ : Fin (H + 1)) = Fin.last H := Fin.ext (by simp; omega)
    simp [sqDev, varSum, trajectoryReturn, hlast, (M.value_bellman π).2.2.1]
  | k + 1, h, hk, x => by
    rw [sqDev_succ, varSum_succ]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [sqDev_eq_varSum k (h + 1) (by omega) y]

end Proof

/-- **Law of total variance for episodic returns.** Let $M$ be an episodic Markov decision process
on a finite set of states $\mathcal{S}$ and a finite set of actions $\mathcal{A}$ with horizon
$H$, whose stages $h = 0, \dots, H - 1$ have deterministic rewards
$r_h : \mathcal{S} \times \mathcal{A} \to [0, 1]$ and transition probabilities
$P_h(\cdot \mid y, a)$, a probability mass function on $\mathcal{S}$ for each pair $(y, a)$. Let
$\pi = (\pi_0, \dots, \pi_{H-1})$ be a deterministic Markov policy, with
$\pi_h : \mathcal{S} \to \mathcal{A}$, fix an initial state $x$, and let $x_0, x_1, \dots, x_H$ be
the states of an episode played by $\pi$ from $x_0 = x$, where
$x_{h+1} \sim P_h(\cdot \mid x_h, \pi_h(x_h))$, and write $\mathbb{E}$ for the expectation under
the joint law of $(x_0, \dots, x_H)$. Let $G = \sum_{h=0}^{H-1} r_h(x_h, \pi_h(x_h))$ be the
return of the episode, and let $V_h^\pi(y)$, for $h \le H$ and $y \in \mathcal{S}$, be the value
of $\pi$, the expectation of the sum of the rewards from stage $h$ on when $x_h = y$, which is $0$
for $h = H$. For $V : \mathcal{S} \to \mathbb{R}$, write the next-state variance

$$
[\mathbb{V}_h V](y, a) = \sum_{z \in \mathcal{S}} P_h(z \mid y, a)\, V(z)^2
  - \Big(\sum_{z \in \mathcal{S}} P_h(z \mid y, a)\, V(z)\Big)^2 .
$$

Then

$$
\mathbb{E}\big[(G - V_0^\pi(x))^2\big]
  = \mathbb{E}\Big[\sum_{h=0}^{H-1} [\mathbb{V}_h V_{h+1}^\pi](x_h, \pi_h(x_h))\Big],
$$

and both sides are at most $H^2$.

Stages are numbered from $0$: with the stages numbered $1, \dots, H$, the states are
$x_1, \dots, x_{H+1}$, the sums run over $h = 1, \dots, H$, and the left side reads
$\mathbb{E}[(G - V_1^\pi(x_1))^2]$.

Source: C. Jin, Z. Allen-Zhu, S. Bubeck and M. I. Jordan, "Is Q-learning Provably Efficient?",
full version, arXiv:1807.03765v1, Appendix C: the variance operator in its Notation and the first
display of the proof of Lemma C.5, which state, for an episodic Markov decision process with
stage-dependent transitions, a fixed policy and an initial state, and with the stages numbered
$1, \dots, H$, this identity and the bound $H^2$.

Source: M. G. Azar, I. Osband and R. Munos, "Minimax Regret Bounds for Reinforcement Learning",
ICML 2017, PMLR 70 (published version, not read); arXiv:1703.05449v2: Section 5, Step 3'-b, which
states the identity and the bound $H^2$, and Eq. (26) of the appendix, which states the identity
from a stage $h$ on; both are for transitions that do not depend on the stage and refer to other
works for the proof. -/
theorem return_variance_eq_sum_nextStateVariance (π : Fin H → S → A) (x : S) :
    (∑ ω, (M.trajectoryLaw π H 0 (by omega) x ω).toReal *
        (M.trajectoryReturn π H 0 (by omega) ω - M.value π 0 x) ^ 2 =
      ∑ ω, (M.trajectoryLaw π H 0 (by omega) x ω).toReal *
        ∑ h : Fin H, M.nextStateVariance h (M.value π h.succ) (ω h.castSucc)
          (π h (ω h.castSucc))) ∧
    ∑ ω, (M.trajectoryLaw π H 0 (by omega) x ω).toReal *
        (M.trajectoryReturn π H 0 (by omega) ω - M.value π 0 x) ^ 2 ≤ (H : ℝ) ^ 2 ∧
    ∑ ω, (M.trajectoryLaw π H 0 (by omega) x ω).toReal *
        ∑ h : Fin H, M.nextStateVariance h (M.value π h.succ) (ω h.castSucc)
          (π h (ω h.castSucc)) ≤ (H : ℝ) ^ 2 := by
  have h0 : (0 : Fin (H + 1)) = ⟨0, by omega⟩ := Fin.ext (by simp)
  -- the identity
  have heq : ∑ ω, (M.trajectoryLaw π H 0 (by omega) x ω).toReal *
        (M.trajectoryReturn π H 0 (by omega) ω - M.value π 0 x) ^ 2 =
      ∑ ω, (M.trajectoryLaw π H 0 (by omega) x ω).toReal *
        ∑ h : Fin H, M.nextStateVariance h (M.value π h.succ) (ω h.castSucc)
          (π h (ω h.castSucc)) := by
    have h := sqDev_eq_varSum (M := M) π H 0 (by omega) x
    rw [sqDev, varSum] at h
    rw [h0, h]
    refine Finset.sum_congr rfl fun ω _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : (⟨0 + (i : ℕ), by omega⟩ : Fin H) = i := Fin.ext (by simp)
    have e2 : (⟨0 + (i : ℕ) + 1, by omega⟩ : Fin (H + 1)) = i.succ := Fin.ext (by simp)
    rw [e1, e2]
  -- the bound: the return and the value both lie in `[0, H]`
  have hle : ∑ ω, (M.trajectoryLaw π H 0 (by omega) x ω).toReal *
        (M.trajectoryReturn π H 0 (by omega) ω - M.value π 0 x) ^ 2 ≤ (H : ℝ) ^ 2 := by
    have hV := (M.value_bellman π).2.2.2 0 x
    simp only [Fin.val_zero, CharP.cast_eq_zero, sub_zero] at hV
    calc ∑ ω, (M.trajectoryLaw π H 0 (by omega) x ω).toReal *
          (M.trajectoryReturn π H 0 (by omega) ω - M.value π 0 x) ^ 2
        ≤ ∑ ω, (M.trajectoryLaw π H 0 (by omega) x ω).toReal * (H : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have hG := M.trajectoryReturn_mem_Icc π H 0 (by omega) ω
          exact sq_le_sq' (by linarith [hG.1, hV.2]) (by linarith [hG.2, hV.1])
      _ = (H : ℝ) ^ 2 := by rw [← Finset.sum_mul, sum_toReal_apply, one_mul]
  exact ⟨heq, hle, heq ▸ hle⟩

end CountableEpisodicMDP

end Cslib.Algorithms.Lean.MarkovDecision
