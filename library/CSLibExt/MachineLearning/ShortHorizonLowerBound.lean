/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.OnlineExperts

/-!
# A short-horizon lower bound in the experts setting

In the experts setting with `N` actions and a horizon `T` with `2^T ≤ N`, there is a family of
sequences of losses in `{0, 1}`, indexed by the bit strings `w` of length `T`, such that some
action loses nothing over the first `T` rounds for every `w`, while every causal online algorithm
has, on average over the `2^T` strings, expected loss exactly `T/2` over those rounds. Its
external regret is then `T/2` on average as well.

## Main results

* `exists_losses_mean_expectedLoss_eq`: the family, the action of total loss `0`, and the means
  of the expected loss and of the external regret of every causal online algorithm.

The other declarations are private.

## Implementation notes

As `2^T ≤ N`, the actions can be labelled by the bit strings of length `T` so that every string is
a label. For the string `w`, round `t < T` gives loss `1` to the actions whose label differs from
`w` at `t`, and `0` to the others. An action labelled `w` loses nothing. The distribution that
the algorithm plays in round `t` depends only on the bits of `w` before `t`, so flipping the bit
`t` of `w` keeps it and turns every loss `ℓ` of round `t` into `1 - ℓ`. The expected losses of
round `t` for `w` and for `w` with its bit `t` flipped thus sum to `1`, and the mean over all `w`
of the expected loss of round `t` is `1/2`.

## References

* A. Blum and Y. Mansour, "Learning, Regret Minimization, and Equilibria", in N. Nisan,
  T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*, Cambridge
  University Press (2007), Chapter 4, 79–102, doi:10.1017/CBO9780511800481.006 (published version,
  not read); read as posted by A. Blum, with its numbering: Section 4.3, Theorem 4.7 and its proof.
-/

@[expose] public section

namespace Cslib.MachineLearning.OnlineExperts

open Convexity MathlibExt.GameTheory.Regret Finset

variable {X : Type*} [Fintype X] [Nonempty X]

omit [Nonempty X] in
-- When `2^T ≤ N`, the actions can be labelled by the bit strings of length `T` so that every
-- string is a label.
private theorem exists_surjective_label {T : ℕ} (h : 2 ^ T ≤ Fintype.card X) :
    ∃ lab : X → (Fin T → Bool), Function.Surjective lab := by
  have hcard : Fintype.card (Fin T → Bool) ≤ Fintype.card X := by simpa using h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  exact ⟨Function.invFun e, Function.invFun_surjective e.injective⟩

open scoped Classical in
-- The losses for the string `w`: in round `t < T`, `0` for the actions whose label agrees with `w`
-- at `t` and `1` for the others; `0` from round `T` on.
private noncomputable def stringLoss {T : ℕ} (lab : X → (Fin T → Bool)) (w : Fin T → Bool)
    (t : ℕ) (i : X) : Set.Icc (0 : ℝ) 1 :=
  if h : t < T then
    (if lab i ⟨t, h⟩ = w ⟨t, h⟩ then ⟨0, by norm_num⟩ else ⟨1, by norm_num⟩)
  else ⟨0, by norm_num⟩

-- The string `w` with its bit `k` flipped.
private def flipAt {T : ℕ} (k : Fin T) (w : Fin T → Bool) : Fin T → Bool :=
  Function.update w k (!w k)

private theorem flipAt_involutive {T : ℕ} (k : Fin T) : Function.Involutive (flipAt k) := by
  intro w
  ext j
  by_cases hj : j = k
  · subst hj
    simp [flipAt]
  · simp [flipAt, Function.update_of_ne hj]

omit [Fintype X] [Nonempty X] in
private theorem stringLoss_eq_zero_or_one {T : ℕ} (lab : X → (Fin T → Bool)) (w : Fin T → Bool)
    (t : ℕ) (i : X) : (stringLoss lab w t i : ℝ) = 0 ∨ (stringLoss lab w t i : ℝ) = 1 := by
  unfold stringLoss
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

omit [Fintype X] [Nonempty X] in
-- Flipping the bit `t` keeps the losses of the rounds before `t`.
private theorem stringLoss_flipAt_of_lt {T t : ℕ} (ht : t < T) (lab : X → (Fin T → Bool))
    (w : Fin T → Bool) {s : ℕ} (hs : s < t) :
    stringLoss lab (flipAt ⟨t, ht⟩ w) s = stringLoss lab w s := by
  funext i
  have hne : (⟨s, hs.trans ht⟩ : Fin T) ≠ ⟨t, ht⟩ := fun h => by
    have := congrArg Fin.val h
    simp only at this
    omega
  simp only [stringLoss, hs.trans ht, ↓reduceDIte, flipAt, Function.update_of_ne hne]

omit [Fintype X] [Nonempty X] in
-- Flipping the bit `t` turns every loss `ℓ` of round `t` into `1 - ℓ`.
private theorem stringLoss_flipAt_self {T t : ℕ} (ht : t < T) (lab : X → (Fin T → Bool))
    (w : Fin T → Bool) (i : X) :
    (stringLoss lab (flipAt ⟨t, ht⟩ w) t i : ℝ) = 1 - stringLoss lab w t i := by
  simp only [stringLoss, ht, ↓reduceDIte, flipAt, Function.update_self]
  cases hl : lab i ⟨t, ht⟩ <;> cases hw : w ⟨t, ht⟩ <;> norm_num

-- The expected loss of round `t` for the string `w`.
private noncomputable def roundLoss (H : Policy X) {T : ℕ} (lab : X → (Fin T → Bool))
    (w : Fin T → Bool) (t : ℕ) : ℝ :=
  ∑ i, (decision H (stringLoss lab w) t).weights i * (stringLoss lab w t i : ℝ)

-- The expected losses of round `t` for `w` and for `w` with its bit `t` flipped sum to `1`.
private theorem roundLoss_add_roundLoss_flipAt (H : Policy X) {T t : ℕ} (ht : t < T)
    (lab : X → (Fin T → Bool)) (w : Fin T → Bool) :
    roundLoss H lab w t + roundLoss H lab (flipAt ⟨t, ht⟩ w) t = 1 := by
  have hdec : decision H (stringLoss lab (flipAt ⟨t, ht⟩ w)) t = decision H (stringLoss lab w) t :=
    decision_congr H fun s hs => stringLoss_flipAt_of_lt ht lab w hs
  have hs := ((isSimplex_iff _).mp (isSimplex_weights (decision H (stringLoss lab w) t))).2
  simp only [roundLoss, hdec, stringLoss_flipAt_self ht, ← sum_add_distrib, ← mul_add,
    add_sub_cancel, mul_one]
  exact hs

-- The sum over all strings of the expected loss of round `t < T` is `2^T / 2`.
private theorem sum_roundLoss (H : Policy X) {T t : ℕ} (ht : t < T) (lab : X → (Fin T → Bool)) :
    ∑ w, roundLoss H lab w t = 2 ^ T / 2 := by
  have hperm : ∑ w, roundLoss H lab (flipAt ⟨t, ht⟩ w) t = ∑ w, roundLoss H lab w t :=
    Equiv.sum_comp (flipAt_involutive ⟨t, ht⟩).toPerm (fun w => roundLoss H lab w t)
  have h2 : 2 * ∑ w, roundLoss H lab w t = 2 ^ T := by
    calc 2 * ∑ w, roundLoss H lab w t
        = ∑ w, roundLoss H lab w t + ∑ w, roundLoss H lab (flipAt ⟨t, ht⟩ w) t := by
          rw [hperm]
          ring
      _ = ∑ _w : Fin T → Bool, (1 : ℝ) := by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun w _ => roundLoss_add_roundLoss_flipAt H ht lab w
      _ = 2 ^ T := by simp
  linarith

/-- **Short-horizon lower bound: expected loss $T/2$ with a perfect expert when $2^T \le N$.** In
the experts setting with a finite set $X$ of $N \ge 1$ actions, let $T$ be a horizon with
$2^T \le N$. There is a family of sequences of loss vectors
$\ell^w_0, \ell^w_1, \ldots \in \{0, 1\}^X$, indexed by the bit strings
$w = (w_0, \dots, w_{T-1}) \in \{0, 1\}^T$, with the following properties.

* For every $w$, some action $i$ has total loss $\sum_{t < T} \ell^w_t(i) = 0$, and the least
  total loss $L_{\min}^T(\ell^w) = \min_{j \in X} \sum_{t < T} \ell^w_t(j)$ of a single action is
  $0$.
* Let $H$ be a causal online algorithm, possibly randomized, which assigns to each round $t$ a
  probability distribution $p_t$ on $X$ determined by the loss vectors of the earlier rounds,
  and let $L_H^T(\ell) = \sum_{t < T} \sum_{i \in X} p_t(i)\, \ell_t(i)$ be its expected loss
  over the first $T$ rounds on losses $\ell$. The mean $2^{-T} \sum_w L_H^T(\ell^w)$ over the
  $2^T$ strings $w$, which is the expectation of $L_H^T(\ell^w)$ for $w$ uniform on
  $\{0, 1\}^T$, is $T/2$.
* The mean over the $2^T$ strings $w$ of the external regret $L_H^T(\ell^w) - L_{\min}^T(\ell^w)$
  of $H$ is $T/2$.

Source: derived here, for Theorem 4.7 of A. Blum and Y. Mansour, "Learning, Regret Minimization,
and Equilibria", in N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic
Game Theory*, Cambridge University Press (2007), Chapter 4, 79–102,
doi:10.1017/CBO9780511800481.006 (published version, not read), Section 4.3 (read as posted by
A. Blum, with its numbering), which is stated there for $T < \log_2 N$, with losses in $\{0, 1\}$
drawn at random. -/
theorem exists_losses_mean_expectedLoss_eq {T : ℕ} (hT : 2 ^ T ≤ Fintype.card X) :
    ∃ loss : (Fin T → Bool) → ℕ → X → Set.Icc (0 : ℝ) 1,
      (∀ w t i, (loss w t i : ℝ) = 0 ∨ (loss w t i : ℝ) = 1) ∧
      (∀ w, ∃ i, ∑ t ∈ range T, (loss w t i : ℝ) = 0) ∧
      (∀ w, bestLoss (loss w) T = 0) ∧
      ∀ H : Policy X,
        (∑ w, expectedLoss (fun (t : Fin T) i => (decision H (loss w) t.val).weights i)
            (fun t i => (loss w t.val i : ℝ))) / 2 ^ T = T / 2 ∧
        (∑ w, externalRegret (fun (t : Fin T) i => (decision H (loss w) t.val).weights i)
            (fun t i => (loss w t.val i : ℝ))) / 2 ^ T = T / 2 := by
  obtain ⟨lab, hlab⟩ := exists_surjective_label hT
  -- an action labelled `w` loses nothing over the first `T` rounds
  have hzero : ∀ w, ∃ i, ∀ t < T, (stringLoss lab w t i : ℝ) = 0 := fun w => by
    obtain ⟨i, hi⟩ := hlab w
    exact ⟨i, fun t ht => by simp [stringLoss, ht, hi]⟩
  have hsum0 : ∀ w, ∃ i, ∑ t ∈ range T, (stringLoss lab w t i : ℝ) = 0 := fun w => by
    obtain ⟨i, hi⟩ := hzero w
    exact ⟨i, sum_eq_zero fun t ht => hi t (mem_range.mp ht)⟩
  have hbest : ∀ w, bestLoss (stringLoss lab w) T = 0 := fun w => by
    obtain ⟨i₀, hi₀⟩ := hzero w
    rw [bestLoss]
    refine le_antisymm ((inf'_le _ (mem_univ i₀)).trans_eq ?_) (le_inf' _ _ fun i _ => ?_)
    · exact sum_eq_zero fun t _ => hi₀ t.val t.isLt
    · exact sum_nonneg fun t _ => (stringLoss lab w t.val i).2.1
  -- the mean of the expected loss
  have hexp : ∀ H : Policy X,
      (∑ w, expectedLoss (fun (t : Fin T) i => (decision H (stringLoss lab w) t.val).weights i)
          (fun t i => (stringLoss lab w t.val i : ℝ))) / 2 ^ T = T / 2 := fun H => by
    have h : ∑ w, expectedLoss
        (fun (t : Fin T) i => (decision H (stringLoss lab w) t.val).weights i)
        (fun t i => (stringLoss lab w t.val i : ℝ)) = T * (2 ^ T / 2) := by
      calc ∑ w, expectedLoss
            (fun (t : Fin T) i => (decision H (stringLoss lab w) t.val).weights i)
            (fun t i => (stringLoss lab w t.val i : ℝ))
          = ∑ t : Fin T, ∑ w, roundLoss H lab w t.val := by
            simp only [expectedLoss, roundLoss]
            exact sum_comm
        _ = ∑ _t : Fin T, (2 ^ T / 2 : ℝ) :=
            sum_congr rfl fun t _ => sum_roundLoss H t.isLt lab
        _ = T * (2 ^ T / 2) := by simp
    rw [h]
    field_simp
  refine ⟨stringLoss lab, stringLoss_eq_zero_or_one lab, hsum0, hbest, fun H => ⟨hexp H, ?_⟩⟩
  have hreg : ∀ w, externalRegret
      (fun (t : Fin T) i => (decision H (stringLoss lab w) t.val).weights i)
      (fun t i => (stringLoss lab w t.val i : ℝ)) =
      expectedLoss (fun (t : Fin T) i => (decision H (stringLoss lab w) t.val).weights i)
        (fun t i => (stringLoss lab w t.val i : ℝ)) := fun w => by
    have h := hbest w
    rw [bestLoss] at h
    rw [externalRegret, h, sub_zero]
  simp_rw [hreg]
  exact hexp H

end Cslib.MachineLearning.OnlineExperts
