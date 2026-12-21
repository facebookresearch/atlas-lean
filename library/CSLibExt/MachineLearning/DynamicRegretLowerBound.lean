/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.OnlineExperts

/-!
# No online algorithm competes with the best sequence of actions

In the experts setting with `N` actions, every causal online algorithm `H`, possibly randomized,
has for every horizon `T` a sequence of losses in `{0, 1}` and a sequence of actions of total loss
`0` over the first `T` rounds on which the expected loss of `H` over those rounds is at least
`T (1 - 1/N)`. Its regret against the best sequence of actions is at least `T (1 - 1/N)` as well.

## Main results

* `exists_loss_and_actions_mul_le_expectedLoss`: the losses, the actions, the bound on the
  expected loss of `H` and the bound on its regret against the best sequence of actions.

The other declarations are private.

## Implementation notes

In round `t` the adversary takes the distribution `p_t` that `H` assigns from the losses of the
earlier rounds and an action `g_t` of least probability, whose probability is at most `1/N`. It
gives loss `0` to `g_t` and `1` to the other actions. The expected loss of `H` in round `t` is then
`1 - p_t(g_t) ≥ 1 - 1/N`, while the actions `g_t` lose nothing. The losses of round `t` are defined
from those of the earlier rounds by well-founded recursion on `t`, and do not depend on `T`.

## References

* A. Blum and Y. Mansour, "Learning, Regret Minimization, and Equilibria", in N. Nisan,
  T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*, Cambridge
  University Press (2007), Chapter 4, 79–102, doi:10.1017/CBO9780511800481.006 (published version,
  not read); read as posted by A. Blum, with its numbering: Section 4.3, Theorem 4.1 and its
  proof.
-/

@[expose] public section

namespace Cslib.MachineLearning.OnlineExperts

open Convexity MathlibExt.GameTheory.Regret Finset

variable {X : Type*} [Fintype X] [Nonempty X]

-- An action of least probability under a distribution on `X`.
private noncomputable def minAction (p : StdSimplex ℝ X) : X :=
  Classical.choose (exists_min_image univ (fun j => p.weights j) univ_nonempty)

private theorem weights_minAction_le (p : StdSimplex ℝ X) (j : X) :
    p.weights (minAction p) ≤ p.weights j :=
  (Classical.choose_spec (exists_min_image univ (fun j => p.weights j) univ_nonempty)).2 j
    (mem_univ j)

-- The least probability is at most `1/N`.
private theorem weights_minAction_le_inv (p : StdSimplex ℝ X) :
    p.weights (minAction p) ≤ 1 / Fintype.card X := by
  have hs := ((isSimplex_iff _).mp (isSimplex_weights p)).2
  have h : (Fintype.card X : ℝ) * p.weights (minAction p) ≤ 1 := by
    calc (Fintype.card X : ℝ) * p.weights (minAction p)
        = ∑ _j : X, p.weights (minAction p) := by simp
      _ ≤ ∑ j, p.weights j := sum_le_sum fun j _ => weights_minAction_le p j
      _ = 1 := hs
  have hN : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  rw [le_div_iff₀ hN, mul_comm]
  exact h

open scoped Classical in
-- The adversary's losses in a round where the algorithm plays the distribution `p`: `0` for an
-- action of least probability and `1` for the others.
private noncomputable def roundLoss (p : StdSimplex ℝ X) (i : X) : Set.Icc (0 : ℝ) 1 :=
  if i = minAction p then ⟨0, by norm_num⟩ else ⟨1, by norm_num⟩

-- The adversary's losses: in round `t`, those of `roundLoss` for the distribution that `H`
-- assigns from the losses of the earlier rounds.
private noncomputable def advLoss (H : Policy X) (t : ℕ) : X → Set.Icc (0 : ℝ) 1 :=
  roundLoss (H t fun s => advLoss H s.val)
termination_by t
decreasing_by exact s.isLt

private theorem advLoss_eq (H : Policy X) (t : ℕ) :
    advLoss H t = roundLoss (decision H (advLoss H) t) := by
  rw [advLoss]
  rfl

-- The adversary's action in round `t`.
private noncomputable def advAction (H : Policy X) (t : ℕ) : X :=
  minAction (decision H (advLoss H) t)

private theorem advLoss_eq_zero_or_one (H : Policy X) (t : ℕ) (i : X) :
    (advLoss H t i : ℝ) = 0 ∨ (advLoss H t i : ℝ) = 1 := by
  rw [advLoss_eq, roundLoss]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem advLoss_advAction (H : Policy X) (t : ℕ) :
    (advLoss H t (advAction H t) : ℝ) = 0 := by
  simp [advLoss_eq, roundLoss, advAction]

-- The expected loss of the algorithm in round `t` is at least `1 - 1/N`.
private theorem one_sub_le_sum_weights_mul (H : Policy X) (t : ℕ) :
    1 - 1 / (Fintype.card X : ℝ) ≤
      ∑ i, (decision H (advLoss H) t).weights i * (advLoss H t i : ℝ) := by
  classical
  set p := decision H (advLoss H) t with hp
  have hs := ((isSimplex_iff _).mp (isSimplex_weights p)).2
  have hterm : ∀ i, p.weights i * (advLoss H t i : ℝ) =
      p.weights i - if i = minAction p then p.weights i else 0 := by
    intro i
    rw [advLoss_eq, roundLoss]
    by_cases hi : i = minAction p
    · simp only [← hp, hi, ↓reduceIte, mul_zero, sub_self]
    · simp only [← hp, hi, ↓reduceIte, mul_one, sub_zero]
  rw [sum_congr rfl fun i _ => hterm i, sum_sub_distrib, hs, sum_ite_eq' univ (minAction p)]
  simp only [mem_univ, ↓reduceIte]
  linarith [weights_minAction_le_inv p]

/-- **No online algorithm competes with the best action sequence.** In the experts setting with a
finite set $X$ of $N \ge 1$ actions, let $H$ be a causal online algorithm, possibly randomized,
which assigns to each round $t$ a probability distribution $p_t$ on $X$ determined by the loss
vectors $\ell_0, \dots, \ell_{t-1} \in [0, 1]^X$ of the earlier rounds. For every horizon $T$ there
are a sequence of loss vectors $\ell_0, \ell_1, \ldots \in \{0, 1\}^X$ and a sequence of actions
$g_0, g_1, \ldots \in X$ with $\sum_{t < T} \ell_t(g_t) = 0$ such that the expected loss
$L_H^T = \sum_{t < T} \sum_{i \in X} p_t(i)\, \ell_t(i)$ of $H$ satisfies
$L_H^T \ge T (1 - 1/N)$, and the regret $L_H^T - \min_{g'} \sum_{t < T} \ell_t(g'_t)$ of $H$
against the best sequence of actions, the minimum over all sequences
$g' = (g'_0, \dots, g'_{T-1})$ of actions, is at least $T (1 - 1/N)$.

Source: Theorem 4.1 of A. Blum and Y. Mansour, "Learning, Regret Minimization, and Equilibria", in
N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*,
Cambridge University Press (2007), Chapter 4, 79–102, doi:10.1017/CBO9780511800481.006 (published
version, not read), Section 4.3 (read as posted by A. Blum, with its numbering), which states, for
every online algorithm $H$ and every horizon $T$, a sequence of $T$ loss vectors on which the
regret of $H$ against all sequences of actions is at least $T (1 - 1/N)$; its proof gives the
losses in $\{0, 1\}$, the sequence of actions of total loss $0$ and the bound on $L_H^T$. -/
theorem exists_loss_and_actions_mul_le_expectedLoss (H : Policy X) (T : ℕ) :
    ∃ (loss : ℕ → X → Set.Icc (0 : ℝ) 1) (g : ℕ → X),
      (∀ t i, (loss t i : ℝ) = 0 ∨ (loss t i : ℝ) = 1) ∧
      ∑ t ∈ range T, (loss t (g t) : ℝ) = 0 ∧
      (T : ℝ) * (1 - 1 / Fintype.card X) ≤
        expectedLoss (fun (t : Fin T) i => (decision H loss t.val).weights i)
          (fun t i => (loss t.val i : ℝ)) ∧
      (T : ℝ) * (1 - 1 / Fintype.card X) ≤
        expectedLoss (fun (t : Fin T) i => (decision H loss t.val).weights i)
            (fun t i => (loss t.val i : ℝ)) -
          univ.inf' univ_nonempty (fun g' : Fin T → X => ∑ t, (loss t.val (g' t) : ℝ)) := by
  have hexp : (T : ℝ) * (1 - 1 / Fintype.card X) ≤
      expectedLoss (fun (t : Fin T) i => (decision H (advLoss H) t.val).weights i)
        (fun t i => (advLoss H t.val i : ℝ)) := by
    rw [expectedLoss]
    calc (T : ℝ) * (1 - 1 / Fintype.card X) = ∑ _t : Fin T, (1 - 1 / (Fintype.card X : ℝ)) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun t _ => one_sub_le_sum_weights_mul H t.val
  have hmin : univ.inf' univ_nonempty
      (fun g' : Fin T → X => ∑ t, (advLoss H t.val (g' t) : ℝ)) ≤ 0 := by
    refine (inf'_le _ (mem_univ fun t => advAction H t.val)).trans_eq ?_
    exact sum_eq_zero fun t _ => advLoss_advAction H t.val
  refine ⟨advLoss H, advAction H, advLoss_eq_zero_or_one H,
    sum_eq_zero fun t _ => advLoss_advAction H t, hexp, ?_⟩
  linarith

end Cslib.MachineLearning.OnlineExperts
