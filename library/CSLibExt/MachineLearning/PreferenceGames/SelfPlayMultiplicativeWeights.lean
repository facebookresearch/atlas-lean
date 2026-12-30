/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.HedgeHoeffding
public import CSLibExt.MachineLearning.KLRegularizedOptimalPolicy
public import CSLibExt.MachineLearning.PreferenceGames.UnregularizedGame

/-!
# Self-play multiplicative weights in the preference game

Let $Y$ be a finite nonempty set of responses and $P : Y \times Y \to \mathbb{R}$ a preference
with $P \ge 0$ and $P(y, y') + P(y', y) = 1$. In self-play multiplicative weights with step size
$\eta > 0$, the policy starts uniform and each round tilts it by the preference of each response
over it: $\pi_{t+1}(y) \propto \pi_t(y) \exp(\eta\, \mathcal{P}(y \succ \pi_t))$. This is Hedge run
on the losses $1 - \mathcal{P}(y \succ \pi_t)$, so Hoeffding's regret bound for Hedge applies. As
$\mathcal{P}(\pi_t \succ \pi_t) = 1/2$ and the preference is linear in its second argument, the
average $\bar\pi_T$ of the first $T$ iterates is an approximate von Neumann winner:
$\mathcal{P}(\bar\pi_T \succ \pi) \ge 1/2 - \log|Y| / (\eta T) - \eta / 8$ for every policy $\pi$.

## Main results

* `preference_average_le`: the regret of the iterates and the approximate von Neumann winner.
* `preference_average_le_sqrt`: the same with the step size $\sqrt{8 \log |Y| / T}$, for which the
  tolerance is $\sqrt{\log |Y| / (2T)}$.

## Implementation notes

* A step is the tilted policy of the KL-regularized reward module, with the reward
  $y \mapsto \eta\, \mathcal{P}(y \succ \pi_t)$, the reference $\pi_t$ and the coefficient $1$.
* The regret bound is `Hedge.algLoss_le_hoeffding`, applied after numbering the responses: the
  Hedge weights after $t$ rounds are a positive multiple of $\pi_t$, so the Hedge loss of round $t$
  is $1 - \mathcal{P}(\pi_t \succ \pi_t) = 1/2$.
* The rounds are numbered from $0$, so the average of the first $T$ iterates is the average of
  $\pi_0, \dots, \pi_{T-1}$, with $\pi_0$ uniform.

## References

* Y. Freund and R. E. Schapire, *Adaptive game playing using multiplicative weights*, Games and
  Economic Behavior, 1999 (not read; unverified).
* Y. Wu et al., *Self-Play Preference Optimization for Language Model Alignment*, 2024, preprint
  (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.PreferenceGame.SelfPlay

open Finset
open Cslib.MachineLearning.PreferenceGame.Unregularized

variable {Y : Type*} [Fintype Y]

/-! ### The iterates -/

-- The uniform distribution on a finite nonempty type.
@[nolint docBlame]
noncomputable def uniform (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ => (Fintype.card α : ENNReal)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by simp) (by simp))

-- The uniform distribution charges each point `1 / |α|`.
theorem uniform_toReal (α : Type*) [Fintype α] [Nonempty α] (a : α) :
    (uniform α a).toReal = (Fintype.card α : ℝ)⁻¹ := by
  simp [uniform]

-- The preference of the response `y` over the policy `π`: `𝒫(y ≻ π) = ∑ y', π(y') P(y, y')`.
@[nolint docBlame]
noncomputable def gain (P : Y → Y → ℝ) (π : PMF Y) (y : Y) : ℝ :=
  ∑ y', (π y').toReal * P y y'

-- One step of multiplicative weights: `π'(y) ∝ π(y) exp (η 𝒫(y ≻ π))`.
@[nolint docBlame]
noncomputable def step (P : Y → Y → ℝ) (η : ℝ) (π : PMF Y) : PMF Y :=
  KLRegularizedReward.optimalPolicy (fun q : Unit × Y => η * gain P π q.2) (fun _ => π) 1 ()

-- The iterates of self-play multiplicative weights from the uniform policy.
@[nolint docBlame]
noncomputable def iterate [Nonempty Y] (P : Y → Y → ℝ) (η : ℝ) : ℕ → PMF Y
  | 0 => uniform Y
  | t + 1 => step P η (iterate P η t)

-- The average of the first `T` iterates, the uniform mixture of `π_0, …, π_{T-1}`.
@[nolint docBlame]
noncomputable def average [Nonempty Y] (P : Y → Y → ℝ) (η : ℝ) (T : ℕ) [NeZero T] : PMF Y :=
  (uniform (Fin T)).bind fun t => iterate P η t

private theorem sum_toReal (p : PMF Y) : ∑ y, (p y).toReal = 1 := by
  have h := p.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum fun y _ => p.apply_ne_top y, h, ENNReal.toReal_one]

-- The preference of a policy is the average of the preferences of its responses.
theorem preference_eq_sum_gain (P : Y → Y → ℝ) (π π' : PMF Y) :
    preference P π π' = ∑ y, (π y).toReal * gain P π' y := rfl

-- The values of a step.
theorem step_toReal (P : Y → Y → ℝ) (η : ℝ) (π : PMF Y) (y : Y) :
    (step P η π y).toReal = (π y).toReal * Real.exp (η * gain P π y) /
      ∑ y', (π y').toReal * Real.exp (η * gain P π y') := by
  rw [step, KLRegularizedReward.optimalPolicy_toReal]
  simp [KLRegularizedReward.partitionFunction]

private theorem step_denom_pos (P : Y → Y → ℝ) (η : ℝ) (π : PMF Y) :
    0 < ∑ y', (π y').toReal * Real.exp (η * gain P π y') := by
  have := KLRegularizedReward.partitionFunction_pos (fun q : Unit × Y => η * gain P π q.2)
    (fun _ => π) 1 ()
  simpa [KLRegularizedReward.partitionFunction] using this

-- The preference of a response over a policy lies in `[0, 1]`.
theorem gain_mem_Icc {P : Y → Y → ℝ} (hP0 : ∀ y y', 0 ≤ P y y')
    (hP : ∀ y y', P y y' + P y' y = 1) (π : PMF Y) (y : Y) :
    0 ≤ gain P π y ∧ gain P π y ≤ 1 := by
  have hle : ∀ y y', P y y' ≤ 1 := fun y y' => by linarith [hP y y', hP0 y' y]
  refine ⟨sum_nonneg fun y' _ => mul_nonneg ENNReal.toReal_nonneg (hP0 y y'), ?_⟩
  calc gain P π y ≤ ∑ y', (π y').toReal * 1 :=
        sum_le_sum fun y' _ => mul_le_mul_of_nonneg_left (hle y y') ENNReal.toReal_nonneg
    _ = 1 := by simp [sum_toReal]

-- The values of the average.
theorem average_toReal [Nonempty Y] (P : Y → Y → ℝ) (η : ℝ) (T : ℕ) [NeZero T] (y : Y) :
    (average P η T y).toReal = (∑ t : Fin T, (iterate P η t y).toReal) / T := by
  rw [average, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun t _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  simp only [ENNReal.toReal_mul, uniform_toReal, Fintype.card_fin]
  rw [← Finset.mul_sum, inv_mul_eq_div]

-- The preference over the average is the average of the preferences over the iterates.
theorem preference_average [Nonempty Y] (P : Y → Y → ℝ) (η : ℝ) (T : ℕ) [NeZero T] (π : PMF Y) :
    preference P π (average P η T) = (∑ t : Fin T, preference P π (iterate P η t)) / T := by
  simp only [preference, average_toReal, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_comm, mul_div_assoc]
  congr 1
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun y' _ => by
    rw [Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-! ### Self-play is Hedge -/

section Hedge

variable [Nonempty Y] {P : Y → Y → ℝ} {η : ℝ}

-- The Hedge loss of each response in round `t`, the responses being numbered by `e`.
private noncomputable def loss (P : Y → Y → ℝ) (η : ℝ) (e : Y ≃ Fin (Fintype.card Y)) (t : ℕ) :
    Fin (Fintype.card Y) → ℝ :=
  fun i => 1 - gain P (iterate P η t) (e.symm i)

-- The Hedge losses of the first `T` rounds.
private noncomputable def losses (P : Y → Y → ℝ) (η : ℝ) (e : Y ≃ Fin (Fintype.card Y))
    (T : ℕ) : List (Fin (Fintype.card Y) → ℝ) :=
  List.ofFn fun t : Fin T => loss P η e t

private theorem losses_succ (e : Y ≃ Fin (Fintype.card Y)) (T : ℕ) :
    losses P η e (T + 1) = losses P η e T ++ [loss P η e T] := by
  simp only [losses]
  rw [List.ofFn_succ', List.concat_eq_append]
  rfl

-- The Hedge weights after `T` rounds are a positive multiple of the iterate `π_T`.
private theorem weights_losses (e : Y ≃ Fin (Fintype.card Y)) : ∀ T : ℕ, ∃ κ : ℝ, 0 < κ ∧
    ∀ i, Hedge.weights η (losses P η e T) (fun _ => 1) i = κ * (iterate P η T (e.symm i)).toReal
  | 0 => by
      have hc : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.2 Fintype.card_pos
      refine ⟨Fintype.card Y, hc, fun i => ?_⟩
      simp only [losses, List.ofFn_zero, Hedge.weights, iterate, uniform_toReal]
      field_simp
  | T + 1 => by
      obtain ⟨κ, hκ, hw⟩ := weights_losses e T
      have hZ := step_denom_pos P η (iterate P η T)
      refine ⟨κ * Real.exp (-η) *
        ∑ y', (iterate P η T y').toReal * Real.exp (η * gain P (iterate P η T) y'),
        by positivity, fun i => ?_⟩
      rw [losses_succ, Hedge.weights_append]
      simp only [Hedge.weights, Hedge.update, hw, iterate, step_toReal, loss]
      have hexp : Real.exp (-η * (1 - gain P (iterate P η T) (e.symm i))) =
          Real.exp (-η) * Real.exp (η * gain P (iterate P η T) (e.symm i)) := by
        rw [← Real.exp_add]
        ring_nf
      rw [hexp]
      field_simp

-- The Hedge loss of the first `T` rounds is the sum of the round losses.
private theorem algLoss_losses (e : Y ≃ Fin (Fintype.card Y)) : ∀ T : ℕ,
    Hedge.algLoss η (losses P η e T) (fun _ => 1) =
      ∑ t : Fin T, Hedge.roundLoss (Hedge.weights η (losses P η e t) (fun _ => 1)) (loss P η e t)
  | 0 => by simp [losses, Hedge.algLoss]
  | T + 1 => by
      rw [losses_succ, Hedge.algLoss_append, algLoss_losses e T, Fin.sum_univ_castSucc]
      simp [Hedge.algLoss]

-- The Hedge loss of each round is `1 - 𝒫(π_t ≻ π_t) = 1/2`.
private theorem roundLoss_losses (hP : ∀ y y', P y y' + P y' y = 1)
    (e : Y ≃ Fin (Fintype.card Y)) (t : ℕ) :
    Hedge.roundLoss (Hedge.weights η (losses P η e t) (fun _ => 1)) (loss P η e t) = 1 / 2 := by
  obtain ⟨κ, hκ, hw⟩ := weights_losses (P := P) (η := η) e t
  set π := iterate P η t
  have hself : ∑ y, (π y).toReal * gain P π y = 1 / 2 := by
    rw [← preference_eq_sum_gain]
    exact preference_self hP π
  have hnum : ∑ i, Hedge.weights η (losses P η e t) (fun _ => 1) i * loss P η e t i =
      κ * (1 - 1 / 2) := by
    simp only [hw, loss]
    rw [Equiv.sum_comp e.symm (fun y => κ * (π y).toReal * (1 - gain P π y))]
    calc ∑ y, κ * (π y).toReal * (1 - gain P π y)
        = κ * (∑ y, (π y).toReal - ∑ y, (π y).toReal * gain P π y) := by
          rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun y _ => by ring
      _ = κ * (1 - 1 / 2) := by rw [sum_toReal, hself]
  have htot : Hedge.total (Hedge.weights η (losses P η e t) (fun _ => 1)) = κ := by
    simp only [Hedge.total, hw]
    rw [Equiv.sum_comp e.symm (fun y => κ * (π y).toReal), ← Finset.mul_sum, sum_toReal, mul_one]
  rw [Hedge.roundLoss, hnum, htot]
  field_simp
  norm_num

-- The Hedge loss of the expert `i` over the first `T` rounds.
private theorem expertLoss_losses (e : Y ≃ Fin (Fintype.card Y)) (T : ℕ)
    (i : Fin (Fintype.card Y)) :
    Hedge.expertLoss i (losses P η e T) = ∑ t : Fin T, (1 - gain P (iterate P η t) (e.symm i)) := by
  simp [Hedge.expertLoss, losses, loss, List.sum_ofFn]

-- The losses lie in `[0, 1]`.
private theorem bounded_losses (hP0 : ∀ y y', 0 ≤ P y y') (hP : ∀ y y', P y y' + P y' y = 1)
    (e : Y ≃ Fin (Fintype.card Y)) (T : ℕ) : Hedge.Bounded (losses P η e T) := by
  intro ℓ hℓ i
  obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hℓ
  have := gain_mem_Icc hP0 hP (iterate P η t) (e.symm i)
  simp only [loss]
  constructor <;> linarith [this.1, this.2]

-- Hoeffding's regret bound for Hedge, against each response.
private theorem sum_gain_le (hP0 : ∀ y y', 0 ≤ P y y') (hP : ∀ y y', P y y' + P y' y = 1)
    (hη : 0 < η) (T : ℕ) (y : Y) :
    ∑ t : Fin T, gain P (iterate P η t) y ≤
      T / 2 + Real.log (Fintype.card Y) / η + η * T / 8 := by
  let e := Fintype.equivFin Y
  have h := Hedge.algLoss_le_hoeffding hη (losses P η e T) (bounded_losses hP0 hP e T) (e y)
  have h1 : Hedge.algLoss η (losses P η e T) (fun _ => 1) = T / 2 := by
    rw [algLoss_losses]
    simp only [roundLoss_losses hP, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have h2 : Hedge.expertLoss (e y) (losses P η e T) =
      T - ∑ t : Fin T, gain P (iterate P η t) y := by
    rw [expertLoss_losses, Finset.sum_sub_distrib]
    simp
  have h3 : (losses P η e T).length = T := List.length_ofFn
  rw [h1, h2, h3] at h
  linarith

-- The regret of the iterates against every policy.
theorem sum_preference_sub_le (hP0 : ∀ y y', 0 ≤ P y y') (hP : ∀ y y', P y y' + P y' y = 1)
    (hη : 0 < η) (T : ℕ) (π : PMF Y) :
    ∑ t : Fin T, preference P π (iterate P η t) -
        ∑ t : Fin T, preference P (iterate P η t) (iterate P η t) ≤
      Real.log (Fintype.card Y) / η + η * T / 8 := by
  have hself : ∀ t : Fin T, preference P (iterate P η t) (iterate P η t) = 1 / 2 :=
    fun t => preference_self hP _
  have hsum : ∑ t : Fin T, preference P π (iterate P η t) =
      ∑ y, (π y).toReal * ∑ t : Fin T, gain P (iterate P η t) y := by
    simp only [preference_eq_sum_gain, Finset.mul_sum]
    exact Finset.sum_comm
  have hle : ∑ y, (π y).toReal * ∑ t : Fin T, gain P (iterate P η t) y ≤
      T / 2 + Real.log (Fintype.card Y) / η + η * T / 8 := by
    calc ∑ y, (π y).toReal * ∑ t : Fin T, gain P (iterate P η t) y
        ≤ ∑ y, (π y).toReal * (T / 2 + Real.log (Fintype.card Y) / η + η * T / 8) :=
          Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left (sum_gain_le hP0 hP hη T y) ENNReal.toReal_nonneg
      _ = T / 2 + Real.log (Fintype.card Y) / η + η * T / 8 := by
          rw [← Finset.sum_mul, sum_toReal, one_mul]
  simp only [hself, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum]
  linarith

end Hedge

/-! ### The average of the iterates -/

/-- **Self-play multiplicative weights gives an approximate von Neumann winner.** Let $Y$ be a
finite nonempty set of responses, with $|Y|$ elements, and $P : Y \times Y \to \mathbb{R}$ a
preference with $P(y, y') \ge 0$ and $P(y, y') + P(y', y) = 1$ for all responses $y$ and $y'$. For
probability mass functions $\pi$ and $\pi'$ on $Y$ (policies), let
$\mathcal{P}(\pi \succ \pi') = \sum_{y, y'} \pi(y)\, \pi'(y')\, P(y, y')$ and
$\mathcal{P}(y \succ \pi') = \sum_{y'} \pi'(y')\, P(y, y')$. Let $\eta > 0$. Self-play
multiplicative weights starts from the uniform policy $\pi_0$ and sets

$$\pi_{t+1}(y) = \frac{\pi_t(y)\, e^{\eta\, \mathcal{P}(y \succ \pi_t)}}
  {\sum_{y'} \pi_t(y')\, e^{\eta\, \mathcal{P}(y' \succ \pi_t)}}.$$

For $T \ge 1$, let $\bar\pi_T = \frac1T \sum_{t=0}^{T-1} \pi_t$ be the average of the first $T$
iterates and $\varepsilon_T = \frac{\log |Y|}{\eta T} + \frac{\eta}{8}$. Then for every policy
$\pi$:

1. $\sum_{t=0}^{T-1} \mathcal{P}(\pi \succ \pi_t) - \sum_{t=0}^{T-1}
   \mathcal{P}(\pi_t \succ \pi_t) \le \frac{\log |Y|}{\eta} + \frac{\eta T}{8}$;
2. $\mathcal{P}(\pi \succ \bar\pi_T) \le \frac12 + \varepsilon_T$;
3. $\mathcal{P}(\bar\pi_T \succ \pi) \ge \frac12 - \varepsilon_T$: the average is an
   $\varepsilon_T$-approximate von Neumann winner, preferred to every policy with probability at
   least $\frac12 - \varepsilon_T$.

Source: derived here. -/
theorem preference_average_le [Nonempty Y] {P : Y → Y → ℝ} (hP0 : ∀ y y', 0 ≤ P y y')
    (hP : ∀ y y', P y y' + P y' y = 1) {η : ℝ} (hη : 0 < η) (T : ℕ) [NeZero T] (π : PMF Y) :
    ∑ t : Fin T, preference P π (iterate P η t) -
        ∑ t : Fin T, preference P (iterate P η t) (iterate P η t) ≤
      Real.log (Fintype.card Y) / η + η * T / 8 ∧
    preference P π (average P η T) ≤ 1 / 2 + (Real.log (Fintype.card Y) / (η * T) + η / 8) ∧
    1 / 2 - (Real.log (Fintype.card Y) / (η * T) + η / 8) ≤ preference P (average P η T) π := by
  have hreg := sum_preference_sub_le hP0 hP hη T π
  have hself : ∑ t : Fin T, preference P (iterate P η t) (iterate P η t) = T / 2 := by
    simp only [preference_self hP, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have hT : (0 : ℝ) < T := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne T))
  have hup : preference P π (average P η T) ≤
      1 / 2 + (Real.log (Fintype.card Y) / (η * T) + η / 8) := by
    rw [preference_average, div_le_iff₀ hT]
    have hε : (1 / 2 + (Real.log (Fintype.card Y) / (η * T) + η / 8)) * T =
        T / 2 + Real.log (Fintype.card Y) / η + η * T / 8 := by
      field_simp
      ring
    rw [hε]
    linarith
  refine ⟨hreg, hup, ?_⟩
  have := preference_add_preference_swap hP (average P η T) π
  linarith

/-- **Self-play multiplicative weights with the tuned step size.** Let $Y$ be a finite set of at
least two responses, with $|Y|$ elements, and $P : Y \times Y \to \mathbb{R}$ a preference with
$P(y, y') \ge 0$ and $P(y, y') + P(y', y) = 1$ for all responses $y$ and $y'$. For probability mass
functions $\pi$ and $\pi'$ on $Y$ (policies), let
$\mathcal{P}(\pi \succ \pi') = \sum_{y, y'} \pi(y)\, \pi'(y')\, P(y, y')$ and
$\mathcal{P}(y \succ \pi') = \sum_{y'} \pi'(y')\, P(y, y')$. Let $T \ge 1$ and
$\eta = \sqrt{8 \log |Y| / T}$. Self-play multiplicative weights with step size $\eta$ starts from
the uniform policy $\pi_0$ and sets $\pi_{t+1}(y) \propto \pi_t(y)\, e^{\eta\, \mathcal{P}(y \succ
\pi_t)}$; let $\bar\pi_T = \frac1T \sum_{t=0}^{T-1} \pi_t$. Then for every policy $\pi$,

$$\mathcal{P}(\pi \succ \bar\pi_T) \le \frac12 + \sqrt{\frac{\log |Y|}{2T}}
  \quad\text{and}\quad
  \mathcal{P}(\bar\pi_T \succ \pi) \ge \frac12 - \sqrt{\frac{\log |Y|}{2T}}.$$

Source: derived here. -/
theorem preference_average_le_sqrt [Nonempty Y] {P : Y → Y → ℝ} (hP0 : ∀ y y', 0 ≤ P y y')
    (hP : ∀ y y', P y y' + P y' y = 1) (hY : 2 ≤ Fintype.card Y) (T : ℕ) [NeZero T]
    (π : PMF Y) :
    preference P π (average P (Real.sqrt (8 * Real.log (Fintype.card Y) / T)) T) ≤
        1 / 2 + Real.sqrt (Real.log (Fintype.card Y) / (2 * T)) ∧
      1 / 2 - Real.sqrt (Real.log (Fintype.card Y) / (2 * T)) ≤
        preference P (average P (Real.sqrt (8 * Real.log (Fintype.card Y) / T)) T) π := by
  set L := Real.log (Fintype.card Y) with hL
  have hT : (0 : ℝ) < T := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne T))
  have hLpos : 0 < L := Real.log_pos (by exact_mod_cast hY)
  set r := Real.sqrt (L / (2 * T)) with hr
  have hrpos : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = L / (2 * T) := Real.sq_sqrt (by positivity)
  have hη : Real.sqrt (8 * L / T) = 4 * r := by
    rw [hr, show 8 * L / T = 4 ^ 2 * (L / (2 * T)) by field_simp; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hε : L / (Real.sqrt (8 * L / T) * T) + Real.sqrt (8 * L / T) / 8 = r := by
    rw [hη]
    have hL2 : L = 2 * T * r ^ 2 := by rw [hr2]; field_simp
    rw [hL2]
    field_simp
    ring
  obtain ⟨-, hup, hlow⟩ := preference_average_le hP0 hP
    (show 0 < Real.sqrt (8 * L / T) by rw [hη]; positivity) T π
  rw [hε] at hup hlow
  exact ⟨hup, hlow⟩

end Cslib.MachineLearning.PreferenceGame.SelfPlay
