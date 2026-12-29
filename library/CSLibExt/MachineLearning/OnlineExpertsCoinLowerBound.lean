/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.OnlineExperts
public import MathlibExt.Probability.BooleanCubeMoments
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

/-!
# Fair coin losses force regret of order `√T` in the experts setting

Against losses drawn by fair coin flips, every causal online algorithm of `OnlineExperts` has
expected loss at least `T / 2` and expected external regret at least `√T / (2e)`.

## Main results

* `exists_coinLosses_expectedRegret_ge`: the lower bound.

## Implementation notes

* Two actions `a ≠ b` lose `w t` and `1 - w t` in round `t`, for a coin sequence
  `w : Fin T → Bool`, and every other action loses `1`; the expectation over the coins is the
  average over the `2 ^ T` sequences.
* Flipping coin `t` (`BooleanCube.flipCoord`) leaves the decision of round `t` unchanged, as the
  decision reads only the earlier rounds (`decision_congr`), and sends the losses of `a` and `b` in
  that round to their complements. So the algorithm loses at least `1 / 2` per round on average.
* The best action loses at most `(T - |S|) / 2`, for the sign sum `S` of the coins, and
  `MetaMathlibExt.khintchine_lower` bounds the average of `|S|` below by `√(T / 3)`, which is at
  least `√T / e`. `MetaMathlibExt.khintchine_inequality` gives no explicit constant.

## References

* A. Blum and Y. Mansour, *Learning, regret minimization, and equilibria*, Chapter 4 of
  *Algorithmic Game Theory* (2007) (the authors' copy, the version read).
-/

@[expose] public section

set_option autoImplicit false

open Convexity MathlibExt.GameTheory.Regret BooleanCube

namespace Cslib.MachineLearning.OnlineExperts

variable {X : Type*} [Fintype X] [Nonempty X] [DecidableEq X]

-- The losses for the coin sequence `w`: in a round `t < T`, the action `a` loses `w t`, the action
-- `b` loses `1 - w t` and every other action loses `1`; every action loses `0` after round `T`.
private noncomputable def coinLoss (a b : X) {T : ℕ} (w : Fin T → Bool) (t : ℕ) (i : X) :
    Set.Icc (0 : ℝ) 1 :=
  if h : t < T then
    if i = a then (if w ⟨t, h⟩ then 1 else 0)
    else if i = b then (if w ⟨t, h⟩ then 0 else 1)
    else 1
  else 0

omit [Fintype X] [Nonempty X] in
-- The losses take only the values `0` and `1`.
private theorem coinLoss_eq_zero_or_one (a b : X) {T : ℕ} (w : Fin T → Bool) (t : ℕ) (i : X) :
    (coinLoss a b w t i : ℝ) = 0 ∨ (coinLoss a b w t i : ℝ) = 1 := by
  unfold coinLoss
  split_ifs <;> simp

omit [Fintype X] [Nonempty X] in
-- The losses of a round `t < T` as real numbers.
private theorem coinLoss_coe {a b : X} (hab : a ≠ b) {T : ℕ} (w : Fin T → Bool) (t : Fin T)
    (i : X) :
    (coinLoss a b w t i : ℝ) =
      if i = a then (if w t then 1 else 0) else if i = b then (if w t then 0 else 1) else 1 := by
  unfold coinLoss
  rw [dite_eq_left t.isLt]
  by_cases ha : i = a
  · subst ha
    cases w t <;> simp
  · by_cases hb : i = b
    · subst hb
      cases w t <;> simp [ha]
    · simp [ha, hb]

-- Flipping coin `t` leaves the losses of the earlier rounds unchanged, so the decision of round
-- `t` is unchanged.
private theorem decision_flipCoord (a b : X) (H : Policy X) {T : ℕ} (w : Fin T → Bool)
    (t : Fin T) :
    decision H (coinLoss a b (flipCoord w t)) t = decision H (coinLoss a b w) t := by
  refine decision_congr H fun s hs => funext fun i => ?_
  unfold coinLoss
  have hsT : s < T := hs.trans t.isLt
  have hne : (⟨s, hsT⟩ : Fin T) ≠ t := fun h => (Nat.ne_of_lt hs) (congrArg Fin.val h)
  simp only [dite_eq_left hsT, flipCoord_apply_of_ne w hne]

-- The expected loss of `H` in round `t` against the coin sequence `w`.
private noncomputable def roundLoss (a b : X) (H : Policy X) {T : ℕ} (w : Fin T → Bool)
    (t : Fin T) : ℝ :=
  ∑ i, (decision H (coinLoss a b w) t).weights i * (coinLoss a b w t i : ℝ)

-- The weight that a decision gives the two coin actions.
private noncomputable def coinWeight (a b : X) (H : Policy X) {T : ℕ} (w : Fin T → Bool)
    (t : Fin T) : ℝ :=
  (decision H (coinLoss a b w) t).weights a + (decision H (coinLoss a b w) t).weights b

omit [Nonempty X] [DecidableEq X] in
-- The decisions are probability distributions.
private theorem sum_weights (p : StdSimplex ℝ X) : ∑ i, p.weights i = 1 :=
  ((isSimplex_iff _).mp (isSimplex_weights p)).2

-- The two coin actions get weight at most `1`.
private theorem coinWeight_le_one {a b : X} (hab : a ≠ b) (H : Policy X) {T : ℕ}
    (w : Fin T → Bool) (t : Fin T) : coinWeight a b H w t ≤ 1 := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {a, b})
    fun i _ _ => (decision H (coinLoss a b w) t).weights_nonneg i
  rw [Finset.sum_pair hab, sum_weights] at h
  exact h

-- Round `t` against `w` and against `w` with coin `t` flipped: the losses of `a` and of `b` add up
-- to `1`, those of every other action to `2`, and the decision is the same.
private theorem roundLoss_add_flipCoord {a b : X} (hab : a ≠ b) (H : Policy X) {T : ℕ}
    (w : Fin T → Bool) (t : Fin T) :
    roundLoss a b H w t + roundLoss a b H (flipCoord w t) t = 2 - coinWeight a b H w t := by
  unfold roundLoss coinWeight
  rw [decision_flipCoord, ← Finset.sum_add_distrib]
  set p := decision H (coinLoss a b w) t
  have hterm : ∀ i, p.weights i * (coinLoss a b w t i : ℝ) +
      p.weights i * (coinLoss a b (flipCoord w t) t i : ℝ) =
      2 * p.weights i - (if i = a then p.weights i else 0) -
        (if i = b then p.weights i else 0) := by
    intro i
    rw [coinLoss_coe hab, coinLoss_coe hab, flipCoord_apply_self]
    by_cases ha : i = a
    · subst ha
      cases w t <;> simp [hab] <;> ring
    · by_cases hb : i = b
      · subst hb
        cases w t <;> simp [ha] <;> ring
      · simp [ha, hb]
        ring
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sum_weights, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  ring

-- Averaged over the coins, round `t` costs `1 - (weight of the coin actions) / 2`.
private theorem two_mul_sum_roundLoss {a b : X} (hab : a ≠ b) (H : Policy X) {T : ℕ}
    (t : Fin T) :
    2 * ∑ w : Fin T → Bool, roundLoss a b H w t =
      ∑ w : Fin T → Bool, (2 - coinWeight a b H w t) := by
  have hflip := sum_comp_flipCoord (fun w => roundLoss a b H w t) t
  calc 2 * ∑ w : Fin T → Bool, roundLoss a b H w t
      = ∑ w : Fin T → Bool, roundLoss a b H w t +
          ∑ w : Fin T → Bool, roundLoss a b H (flipCoord w t) t := by
        rw [hflip]
        ring
    _ = ∑ w : Fin T → Bool, (2 - coinWeight a b H w t) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun w _ => roundLoss_add_flipCoord hab H w t

-- The number of coin sequences.
private theorem card_coins (T : ℕ) : (Finset.univ : Finset (Fin T → Bool)).card = 2 ^ T := by
  simp

-- The best action loses at most `(T - |S|) / 2`, for the sign sum `S` of the coins.
private theorem bestLoss_le {a b : X} (hab : a ≠ b) {T : ℕ} (w : Fin T → Bool) :
    Finset.univ.inf' Finset.univ_nonempty
        (cumulativeLoss (fun (t : Fin T) i => (coinLoss a b w t i : ℝ))) ≤
      ((T : ℝ) - |∑ t : Fin T, cubeVal (w t)|) / 2 := by
  have hval : ∀ t : Fin T, (if w t then (1 : ℝ) else 0) = (1 + cubeVal (w t)) / 2 ∧
      (if w t then (0 : ℝ) else 1) = (1 - cubeVal (w t)) / 2 := by
    intro t
    cases w t <;> simp [cubeVal]
  have hA : cumulativeLoss (fun (t : Fin T) i => (coinLoss a b w t i : ℝ)) a =
      ((T : ℝ) + ∑ t : Fin T, cubeVal (w t)) / 2 := by
    unfold cumulativeLoss
    simp only [coinLoss_coe hab, ↓reduceIte, (hval _).1]
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    simp
  have hB : cumulativeLoss (fun (t : Fin T) i => (coinLoss a b w t i : ℝ)) b =
      ((T : ℝ) - ∑ t : Fin T, cubeVal (w t)) / 2 := by
    unfold cumulativeLoss
    simp only [coinLoss_coe hab, hab.symm, ↓reduceIte, (hval _).2]
    rw [← Finset.sum_div, Finset.sum_sub_distrib]
    simp
  rcases le_or_gt 0 (∑ t : Fin T, cubeVal (w t)) with hS | hS
  · calc _ ≤ cumulativeLoss (fun (t : Fin T) i => (coinLoss a b w t i : ℝ)) b :=
          Finset.inf'_le _ (Finset.mem_univ b)
      _ = _ := by rw [hB, abs_of_nonneg hS]
  · calc _ ≤ cumulativeLoss (fun (t : Fin T) i => (coinLoss a b w t i : ℝ)) a :=
          Finset.inf'_le _ (Finset.mem_univ a)
      _ = _ := by rw [hA, abs_of_neg hS]; ring

omit [DecidableEq X] in
/-- **Every experts algorithm has expected regret at least $\sqrt{T}/(2e)$ against fair coins.** Let
$X$ be a finite set of $N \ge 2$ actions and $T \ge 0$ a number of rounds. A causal online algorithm
$H$ chooses in each round $t$ a probability distribution $p_t$ on $X$ from the loss vectors
$\ell_0, \dots, \ell_{t-1} \in [0, 1]^X$ of the earlier rounds. For a sequence $\ell$ of loss
vectors, its loss over the first $T$ rounds is
$L_H^T(\ell) = \sum_{t < T} \sum_{i \in X} p_t(i)\, \ell_t(i)$, and
$L_{\min}^T(\ell) = \min_{i \in X} \sum_{t < T} \ell_t(i)$ is the loss of the best single action.
Then there are two actions $a \ne b$ and, for each $w \in \{0, 1\}^T$ (fair coin flips), a sequence
$\ell^w$ of loss vectors with values in $\{0, 1\}$, such that every causal online algorithm $H$
satisfies, with $\mathbb{E}_w$ the average over the $2^T$ sequences $w$:

* $\mathbb{E}_w L_H^T(\ell^w) \ge T/2$, with equality if $H$ plays only the actions $a$ and $b$,
  that is, $p_t(a) + p_t(b) = 1$ in every round $t < T$ for every $w$; and
* $\mathbb{E}_w\left[L_H^T(\ell^w) - L_{\min}^T(\ell^w)\right] \ge \frac{1}{2e}\sqrt{T}$.

Source: derived here, for Theorem 4.8 and its proof in Section 4.3 (pp. 14–15) of A. Blum and Y.
Mansour, "Learning, regret minimization, and equilibria", Chapter 4 of N. Nisan, T. Roughgarden,
É. Tardos and V. V. Vazirani (eds.), Algorithmic Game Theory, Cambridge University Press (2007)
(the authors' copy, the version read), which is stated there for two actions, with a lower bound
of order $\sqrt{T}$. -/
theorem exists_coinLosses_expectedRegret_ge (hX : 2 ≤ Fintype.card X) (T : ℕ) :
    ∃ a b : X, a ≠ b ∧ ∃ ℓ : (Fin T → Bool) → ℕ → X → Set.Icc (0 : ℝ) 1,
      (∀ w t i, (ℓ w t i : ℝ) = 0 ∨ (ℓ w t i : ℝ) = 1) ∧ ∀ H : Policy X,
        (T : ℝ) / 2 ≤ ((2 : ℝ) ^ T)⁻¹ * ∑ w : Fin T → Bool,
            expectedLoss (fun (t : Fin T) i => (decision H (ℓ w) t.val).weights i)
              (fun t i => (ℓ w t.val i : ℝ)) ∧
          ((∀ (w : Fin T → Bool) (t : Fin T),
              (decision H (ℓ w) t.val).weights a + (decision H (ℓ w) t.val).weights b = 1) →
            ((2 : ℝ) ^ T)⁻¹ * ∑ w : Fin T → Bool,
                expectedLoss (fun (t : Fin T) i => (decision H (ℓ w) t.val).weights i)
                  (fun t i => (ℓ w t.val i : ℝ)) = (T : ℝ) / 2) ∧
          Real.sqrt T / (2 * Real.exp 1) ≤ ((2 : ℝ) ^ T)⁻¹ * ∑ w : Fin T → Bool,
            externalRegret (fun (t : Fin T) i => (decision H (ℓ w) t.val).weights i)
              (fun t i => (ℓ w t.val i : ℝ)) := by
  classical
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card X)
  refine ⟨a, b, hab, coinLoss a b, coinLoss_eq_zero_or_one a b, fun H => ?_⟩
  have hpos : (0 : ℝ) < 2 ^ T := by positivity
  -- The total expected loss, summed over the coins.
  have hloss : ∀ w : Fin T → Bool,
      expectedLoss (fun (t : Fin T) i => (decision H (coinLoss a b w) t.val).weights i)
        (fun t i => (coinLoss a b w t.val i : ℝ)) = ∑ t : Fin T, roundLoss a b H w t :=
    fun w => rfl
  have htotal : 2 * ∑ w : Fin T → Bool, ∑ t : Fin T, roundLoss a b H w t =
      ∑ t : Fin T, ∑ w : Fin T → Bool, (2 - coinWeight a b H w t) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => two_mul_sum_roundLoss hab H t
  have hge : (T : ℝ) * 2 ^ T ≤ 2 * ∑ w : Fin T → Bool, ∑ t : Fin T, roundLoss a b H w t := by
    rw [htotal]
    calc (T : ℝ) * 2 ^ T = ∑ _t : Fin T, ∑ _w : Fin T → Bool, (1 : ℝ) := by
          simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun w _ => by
          linarith [coinWeight_le_one hab H w t]
  have hlossge : (T : ℝ) / 2 ≤ ((2 : ℝ) ^ T)⁻¹ * ∑ w : Fin T → Bool,
      expectedLoss (fun (t : Fin T) i => (decision H (coinLoss a b w) t.val).weights i)
        (fun t i => (coinLoss a b w t.val i : ℝ)) := by
    simp only [hloss]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), inv_mul_eq_div, div_mul_eq_mul_div,
      le_div_iff₀ hpos]
    linarith
  refine ⟨hlossge, fun hplay => ?_, ?_⟩
  · -- Equality when only the coin actions are played.
    have heq : 2 * ∑ w : Fin T → Bool, ∑ t : Fin T, roundLoss a b H w t = (T : ℝ) * 2 ^ T := by
      rw [htotal]
      have h1 : ∀ (t : Fin T) (w : Fin T → Bool), 2 - coinWeight a b H w t = 1 := fun t w => by
        unfold coinWeight
        rw [hplay w t]
        norm_num
      simp only [h1]
      simp [mul_comm]
    simp only [hloss]
    field_simp
    linarith
  · -- The regret: the best action loses at most `(T - |S|) / 2`.
    have hreg : ∀ w : Fin T → Bool,
        ∑ t : Fin T, roundLoss a b H w t - ((T : ℝ) - |∑ t : Fin T, cubeVal (w t)|) / 2 ≤
          externalRegret (fun (t : Fin T) i => (decision H (coinLoss a b w) t.val).weights i)
            (fun t i => (coinLoss a b w t.val i : ℝ)) := by
      intro w
      unfold externalRegret
      rw [hloss]
      linarith [bestLoss_le hab w]
    have hkh := MetaMathlibExt.khintchine_lower T
    have hsum : (2 : ℝ) ^ T * (Real.sqrt ((T : ℝ) / 3) / 2) ≤ ∑ w : Fin T → Bool,
        externalRegret (fun (t : Fin T) i => (decision H (coinLoss a b w) t.val).weights i)
          (fun t i => (coinLoss a b w t.val i : ℝ)) := by
      refine le_trans ?_ (Finset.sum_le_sum fun w _ => hreg w)
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_sub_distrib]
      simp only [Finset.sum_const, card_coins, nsmul_eq_mul]
      push_cast
      linarith
    have hsqrt3 : Real.sqrt 3 ≤ Real.exp 1 := by
      have h2 : Real.sqrt 3 ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]
        norm_num
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have hbound : Real.sqrt T / (2 * Real.exp 1) ≤ Real.sqrt ((T : ℝ) / 3) / 2 := by
      rw [Real.sqrt_div (Nat.cast_nonneg T), div_div, mul_comm (Real.sqrt 3) 2]
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _)
        (mul_pos two_pos (Real.sqrt_pos.mpr (by norm_num))) (by linarith)
    calc Real.sqrt T / (2 * Real.exp 1) ≤ Real.sqrt ((T : ℝ) / 3) / 2 := hbound
      _ = ((2 : ℝ) ^ T)⁻¹ * ((2 : ℝ) ^ T * (Real.sqrt ((T : ℝ) / 3) / 2)) := by
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)

end Cslib.MachineLearning.OnlineExperts
