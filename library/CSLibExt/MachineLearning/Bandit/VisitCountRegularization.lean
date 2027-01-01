/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Field
import CSLibExt.Algorithms.Lean.MDP.MCTSRegularizedPolicy
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue

/-!
# Visit counts of a regularized tree-search selection rule

At a node of a search tree with $K$ actions, a prior $\rho$ with $\rho(a) > 0$ and $\sum_a \rho(a) =
1$, fixed action values $q$ and visit counts $n(a)$, the selection rule of AlphaZero simulates an
action that maximizes $q(a) + c\,\rho(a)\sqrt N/(1 + n(a))$, where $c > 0$ and $N = \sum_b n(b)$.
More generally the factor $c\sqrt N$ may be any exploration factor $g(N) > 0$. The empirical visit
distribution with one extra visit for each action, $\hat\pi_N(a) = (1 + n_N(a))/(K + N)$, is
compared with a target $\bar\pi_N$, the only maximizer of $\sum_a q(a) y(a) - \lambda_N \sum_a
\rho(a) \log(\rho(a)/y(a))$ over the positive probability vectors $y$, with $\lambda_N = g(N)/(K +
N) > 0$. This maximization property motivates the target; it is not part of the theorem below.

* `visit_counts_near_regularized_target`: if $g$ is positive and nondecreasing and $g(N)/(K + N)$ is
  nonincreasing, the target is $\bar\pi_N(a) = \lambda_N \rho(a)/(\alpha_N - q(a))$ for a unique
  normalizer $\alpha_N > \max q$; the visit counts are at most $(K + N)\bar\pi_N(a) + C$,
  $\hat\pi_N$ stays within $(K - 1)(1 + C)/(K + N)$ of $\bar\pi_N$, and the cumulative regret
  $\sum_a n_N(a)(\max q - q(a))$ is at most $g(N) + C \sum_a (\max q - q(a))$, where $C \ge 0$
  bounds the excess of the initial counts over their targets ($C = 0$ when the counts start at
  zero). The target may move with $N$.

## Implementation notes

The counts are a sequence $n_N$ of functions from the actions to the natural numbers, given with the
rule as hypotheses: from $N_0$ on, each step adds one visit to an action of largest score, ties
being broken in any way. The normalizer and the target are those of the regularized policy of
`MCTSRegularizedPolicy` with $\lambda = g(N)/(K + N)$. The proof of the bounds is an induction on
$N$: the selected action is visited less than its target count, and the target counts do not
decrease, because $\alpha_{N+1} \le \alpha_N$ when $\lambda_{N+1} \le \lambda_N$. The target
$\bar\pi_N$ is the helper `target`.

## References

* [J.-B. Grill, F. Altché, Y. Tang, T. Hubert, M. Valko, I. Antonoglou and R. Munos, *Monte-Carlo
  Tree Search as Regularized Policy Optimization*, ICML 2020, Section 3, Proposition 2, and
  Appendices B.3 and D.3, arXiv version of 24 July 2020][grill2020montecarlo]
-/

@[expose] public section

namespace Cslib.MachineLearning.Bandit.VisitCountRegularization

open Finset
open Cslib.Algorithms.Lean.MarkovDecision

variable {A : Type*} [Fintype A]

/-- **Target of a regularized selection rule.** For a finite set of $K$ actions, real weights
$\rho(a)$, real action values $q(a)$, real numbers $g$ and $\alpha$ and $N \in \mathbb N$,
$\bar\pi(a) = g\,\rho(a)/((K + N)(\alpha - q(a)))$, read as $0$ when the denominator is $0$. When
$\rho$ is a positive probability vector, $g > 0$, $\sum_a \bar\pi(a) = 1$ and $\alpha > \max_a
q(a)$, this is the regularized policy with $\lambda = g/(K + N)$.

Source: J.-B. Grill, F. Altché, Y. Tang, T. Hubert, M. Valko, I. Antonoglou and R. Munos,
*Monte-Carlo Tree Search as Regularized Policy Optimization*, ICML 2020, Section 3, where the
regularized policy has this form; here with $\lambda = g/(K + N)$. -/
noncomputable def target (ρ q : A → ℝ) (g α : ℝ) (N : ℕ) (a : A) : ℝ :=
  g * ρ a / ((Fintype.card A + N) * (α - q a))

variable [Nonempty A]

/-! ### The normalizer -/

omit [Nonempty A] in
-- `∑ a, g ρ(a) / (β - q(a)) = L` says that `β` is the normalizer of the regularized policy for
-- `λ = g / L`.
private lemma sum_div_eq_iff {ρ q : A → ℝ} {g L : ℝ} (hL : 0 < L) (β : ℝ) :
    ∑ a, g / L * ρ a / (β - q a) = 1 ↔ ∑ a, g * ρ a / (β - q a) = L := by
  have e : ∀ a, g / L * ρ a / (β - q a) = g * ρ a / (β - q a) / L := fun a => by ring
  simp only [e, ← sum_div]
  exact div_eq_one_iff_eq hL.ne'

-- For `g > 0` and `L > 0` there is exactly one `β > max q` with `∑ a, g ρ(a) / (β - q(a)) = L`.
private lemma exists_unique_normalizer {ρ q : A → ℝ} (hρ : ∀ a, 0 < ρ a) (hρ1 : ∑ a, ρ a = 1)
    {g L : ℝ} (hg : 0 < g) (hL : 0 < L) :
    ∃ β, (∀ a, q a < β) ∧ ∑ a, g * ρ a / (β - q a) = L ∧
      ∀ β', (∀ a, q a < β') → ∑ a, g * ρ a / (β' - q a) = L → β' = β := by
  obtain ⟨β, ⟨hq, hs⟩, hu⟩ :=
    (MCTSRegularizedPolicy.exists_unique_normalizer (div_pos hg hL) hρ hρ1 q).1
  exact ⟨β, hq, (sum_div_eq_iff hL β).1 hs, fun β' h h' => hu β' ⟨h, (sum_div_eq_iff hL β').2 h'⟩⟩

omit [Nonempty A] in
-- For the normalizer `α`, the target is the regularized policy for `λ = g / L`: a positive
-- probability vector.
private lemma target_spec {ρ q : A → ℝ} (hρ : ∀ a, 0 < ρ a) {g L α : ℝ} (hg : 0 < g)
    (hL : 0 < L) (hα : ∀ a, q a < α) (hsum : ∑ a, g * ρ a / (α - q a) = L) :
    (∀ a, 0 < g * ρ a / (L * (α - q a))) ∧ ∑ a, g * ρ a / (L * (α - q a)) = 1 := by
  have h := MCTSRegularizedPolicy.regularizedPolicy_isMax (div_pos hg hL) hρ q hα
    ((sum_div_eq_iff hL α).2 hsum)
  have e : ∀ a, MCTSRegularizedPolicy.regularizedPolicy (g / L) ρ q α a =
      g * ρ a / (L * (α - q a)) := fun a => by
    rw [MCTSRegularizedPolicy.regularizedPolicy, div_mul_eq_mul_div, div_div]
  simp only [e] at h
  exact ⟨h.1, h.2.1⟩

/-! ### The selection rule -/

-- The selected action is visited less than its target count: if `b` maximizes
-- `q(a) + g ρ(a) / (1 + n(a))`, `∑ a, n(a) = N` and `∑ a, g ρ(a) / (α - q(a)) = K + N` with
-- `α > max q`, then `1 + n(b) ≤ g ρ(b) / (α - q(b))`.
private lemma selected_le {ρ q : A → ℝ} {g α : ℝ} {n : A → ℕ} {N : ℕ} (hn : ∑ a, n a = N)
    (hα : ∀ a, q a < α)
    (hsum : ∑ a, g * ρ a / (α - q a) = Fintype.card A + N) {b : A}
    (hb : ∀ a, q a + g * ρ a / (1 + n a) ≤ q b + g * ρ b / (1 + n b)) :
    1 + (n b : ℝ) ≤ g * ρ b / (α - q b) := by
  by_contra h
  push Not at h
  have hd : ∀ a, 0 < α - q a := fun a => by linarith [hα a]
  have hn1 : ∀ a, (0 : ℝ) < 1 + n a := fun a => by positivity
  -- The score of `b` is below `α`, so every score is.
  have hb' : g * ρ b / (1 + n b) < α - q b := by
    rw [div_lt_iff₀ (hn1 b)]
    rw [div_lt_iff₀ (hd b)] at h
    linarith
  have hall : ∀ a, g * ρ a / (α - q a) < 1 + n a := fun a => by
    have h1 : g * ρ a / (1 + n a) < α - q a := by linarith [hb a]
    rw [div_lt_iff₀ (hd a)]
    rw [div_lt_iff₀ (hn1 a)] at h1
    linarith
  have hlt := sum_lt_sum_of_nonempty univ_nonempty fun a (_ : a ∈ univ) => hall a
  rw [hsum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] at hlt
  have : (∑ a, (n a : ℝ)) = N := by exact_mod_cast hn
  linarith

/-! ### The theorem -/

/-- **Visit counts of a regularized selection rule.** Let $A$ be a finite nonempty set of $K$
actions, $\rho$ a prior with $\rho(a) > 0$ and $\sum_a \rho(a) = 1$, $q(a)$ real action values,
and $g(N)$ real numbers, the exploration factors. Let $N_0$ be a natural number, and let
$n_N(a)$ be natural numbers, the visit counts, with $\sum_a n_{N_0}(a) = N_0$, such that for every
$N \ge N_0$ the counts $n_{N+1}$ are obtained from $n_N$ by adding one visit to an action $a_N$
that maximizes $q(a) + g(N)\rho(a)/(1 + n_N(a))$. Assume that for every $N \ge N_0$,
$g(N) > 0$, $g(N) \le g(N + 1)$ and $g(N + 1)/(K + N + 1) \le g(N)/(K + N)$. Write
$\lambda_N = g(N)/(K + N)$ and $M = \max_a q(a)$. Then for every $N \ge N_0$:

1. There is exactly one $\alpha_N > M$ with $\sum_a g(N)\rho(a)/(\alpha_N - q(a)) = K + N$, and the
   target $\bar\pi_N(a) = g(N)\rho(a)/((K + N)(\alpha_N - q(a)))$ is a positive probability vector.
2. Let $C \ge 0$ be such that $n_{N_0}(a) \le (K + N_0)\bar\pi_{N_0}(a) + C$ for every $a$; this
   holds with $C = 0$ when $N_0 = 0$. Then $n_N(a) \le (K + N)\bar\pi_N(a) + C$ for every action
   $a$, and the visit distribution with one extra visit for each action,
   $\hat\pi_N(a) = (1 + n_N(a))/(K + N)$, satisfies
   $-(K - 1)(1 + C)/(K + N) \le \hat\pi_N(a) - \bar\pi_N(a) \le (1 + C)/(K + N)$.
3. Under the same condition, $n_N(a)(M - q(a)) \le g(N)\rho(a) + C(M - q(a))$ for every action
   $a$, and the cumulative regret $\sum_a n_N(a)(M - q(a))$ is at most
   $g(N) + C\sum_a (M - q(a))$, that is, at most $g(N)$ when $C = 0$.

The factor $g(N) = c\sqrt{K + N}$ with $c > 0$ satisfies the assumptions from $N_0 = 0$, and the
factor $g(N) = c\sqrt N$ of AlphaZero satisfies them from $N_0 = K$, with $C = K$; in both cases the
cumulative regret is at most of order $\sqrt N$. The target $\bar\pi_N$ may change with $N$.

Source: [J.-B. Grill, F. Altché, Y. Tang, T. Hubert, M. Valko, I. Antonoglou and R. Munos,
*Monte-Carlo Tree Search as Regularized Policy Optimization*, ICML 2020, Section 3, Proposition 2,
and Appendices B.3 and D.3, arXiv version of 24 July 2020][grill2020montecarlo], who define the
target as the maximizer of $\sum_a q(a) y(a) - \lambda_N \sum_a \rho(a)\log(\rho(a)/y(a))$ over the
probability vectors $y$, give it in the form above, show that the selected action satisfies $1 +
n_N(a_N) \le (K + N)\bar\pi_N(a_N)$ (Proposition 2), and bound $|\hat\pi_N - \bar\pi_N|$ by $(K -
1)/(K + N)$ when the target does not depend on $N$ (Appendix D.3). Derived here: the bounds of items
2 and 3 for a target that may change with $N$, the conditions on $g$ and the constant $C$, with
their proofs. -/
theorem visit_counts_near_regularized_target [DecidableEq A] {ρ q : A → ℝ} {g : ℕ → ℝ}
    {n : ℕ → A → ℕ} {N₀ : ℕ} (hρ : ∀ a, 0 < ρ a) (hρ1 : ∑ a, ρ a = 1)
    (hg : ∀ N, N₀ ≤ N → 0 < g N ∧ g N ≤ g (N + 1) ∧
      g (N + 1) / (Fintype.card A + (N + 1 : ℕ)) ≤ g N / (Fintype.card A + N))
    (hn₀ : ∑ a, n N₀ a = N₀)
    (hstep : ∀ N, N₀ ≤ N → ∃ b, (∀ a, q a + g N * ρ a / (1 + n N a) ≤
        q b + g N * ρ b / (1 + n N b)) ∧ ∀ a, n (N + 1) a = n N a + if a = b then 1 else 0) :
    ∃ α : ℕ → ℝ,
      (∀ N, N₀ ≤ N → (∀ a, q a < α N) ∧
        ∑ a, g N * ρ a / (α N - q a) = Fintype.card A + N ∧
        (∀ β, (∀ a, q a < β) → ∑ a, g N * ρ a / (β - q a) = Fintype.card A + N → β = α N) ∧
        (∀ a, 0 < target ρ q (g N) (α N) N a) ∧ ∑ a, target ρ q (g N) (α N) N a = 1) ∧
      ∀ C : ℝ, 0 ≤ C → (∀ a, (n N₀ a : ℝ) ≤
          (Fintype.card A + N₀) * target ρ q (g N₀) (α N₀) N₀ a + C) →
        ∀ N, N₀ ≤ N →
          (∀ a, (n N a : ℝ) ≤ (Fintype.card A + N) * target ρ q (g N) (α N) N a + C ∧
            -((Fintype.card A - 1) * (1 + C) / (Fintype.card A + N)) ≤
              (1 + n N a) / (Fintype.card A + N) - target ρ q (g N) (α N) N a ∧
            (1 + n N a) / (Fintype.card A + N) - target ρ q (g N) (α N) N a ≤
              (1 + C) / (Fintype.card A + N) ∧
            (n N a : ℝ) * (univ.sup' univ_nonempty q - q a) ≤
              g N * ρ a + C * (univ.sup' univ_nonempty q - q a)) ∧
          ∑ a, (n N a : ℝ) * (univ.sup' univ_nonempty q - q a) ≤
            g N + C * ∑ a, (univ.sup' univ_nonempty q - q a) := by
  set K : ℝ := (Fintype.card A : ℝ) with hK
  have hK1 : (1 : ℝ) ≤ K := by rw [hK]; exact_mod_cast Fintype.card_pos
  have hKN : ∀ N : ℕ, 0 < K + N := fun N => by positivity
  -- The normalizers.
  have hex : ∀ N, N₀ ≤ N → ∃ β, (∀ a, q a < β) ∧ ∑ a, g N * ρ a / (β - q a) = K + N ∧
      ∀ β', (∀ a, q a < β') → ∑ a, g N * ρ a / (β' - q a) = K + N → β' = β := fun N hN =>
    exists_unique_normalizer hρ hρ1 (hg N hN).1 (hKN N)
  classical
  let α : ℕ → ℝ := fun N => if h : N₀ ≤ N then Classical.choose (hex N h) else 0
  have hαspec : ∀ N (hN : N₀ ≤ N), (∀ a, q a < α N) ∧ ∑ a, g N * ρ a / (α N - q a) = K + N ∧
      ∀ β', (∀ a, q a < β') → ∑ a, g N * ρ a / (β' - q a) = K + N → β' = α N := by
    intro N hN
    have h := Classical.choose_spec (hex N hN)
    simp only [α, hN, ↓reduceDIte]
    exact h
  -- The target counts `Φ N a = (K + N) π̄_N(a) = g ρ(a) / (α - q(a))`.
  have hΦ : ∀ N a, (K + N) * target ρ q (g N) (α N) N a = g N * ρ a / (α N - q a) :=
    fun N a => by
      unfold target
      rw [← hK]
      have := (hKN N).ne'
      field_simp
  refine ⟨α, fun N hN => ?_, ?_⟩
  · obtain ⟨hq, hsum, huniq⟩ := hαspec N hN
    have ht := target_spec hρ (hg N hN).1 (hKN N) hq hsum
    refine ⟨hq, hsum, huniq, ?_⟩
    have e : ∀ a, target ρ q (g N) (α N) N a = g N * ρ a / ((K + N) * (α N - q a)) :=
      fun a => rfl
    simp only [e]
    exact ht
  intro C hC0 hC
  set M := univ.sup' univ_nonempty q with hM
  have hqM : ∀ a, q a ≤ M := fun a => le_sup' q (mem_univ a)
  set Φ : ℕ → A → ℝ := fun N a => g N * ρ a / (α N - q a) with hΦdef
  -- The target counts do not decrease.
  have hmono : ∀ N, N₀ ≤ N → ∀ a, Φ N a ≤ Φ (N + 1) a := by
    intro N hN a
    obtain ⟨hq, hsum, -⟩ := hαspec N hN
    obtain ⟨hq', hsum', -⟩ := hαspec (N + 1) (Nat.le_succ_of_le hN)
    obtain ⟨hgN, hgle, hratio⟩ := hg N hN
    have hd : ∀ b, 0 < α N - q b := fun b => by linarith [hq b]
    have hd' : ∀ b, 0 < α (N + 1) - q b := fun b => by linarith [hq' b]
    have hαle : α (N + 1) ≤ α N := by
      by_contra hlt
      push Not at hlt
      have hterm : ∀ b, g (N + 1) * ρ b / (α (N + 1) - q b) / (K + (N + 1 : ℕ)) <
          g N * ρ b / (α N - q b) / (K + N) := fun b => by
        have e1 : g (N + 1) * ρ b / (α (N + 1) - q b) / (K + (N + 1 : ℕ)) =
            g (N + 1) / (K + (N + 1 : ℕ)) * (ρ b / (α (N + 1) - q b)) := by
          have := (hKN (N + 1)).ne'
          have := (hd' b).ne'
          field_simp
        have e2 : g N * ρ b / (α N - q b) / (K + N) = g N / (K + N) * (ρ b / (α N - q b)) := by
          have := (hKN N).ne'
          have := (hd b).ne'
          field_simp
        rw [e1, e2]
        have h1 : ρ b / (α (N + 1) - q b) < ρ b / (α N - q b) :=
          div_lt_div_of_pos_left (hρ b) (hd b) (by linarith)
        have h2 : 0 < g N / (K + N) := div_pos hgN (hKN N)
        calc g (N + 1) / (K + (N + 1 : ℕ)) * (ρ b / (α (N + 1) - q b))
            ≤ g N / (K + N) * (ρ b / (α (N + 1) - q b)) :=
              mul_le_mul_of_nonneg_right hratio (div_pos (hρ b) (hd' b)).le
          _ < g N / (K + N) * (ρ b / (α N - q b)) := mul_lt_mul_of_pos_left h1 h2
      have hlt' := sum_lt_sum_of_nonempty univ_nonempty fun b (_ : b ∈ univ) => hterm b
      rw [← sum_div, ← sum_div, hsum, hsum', div_self (hKN (N + 1)).ne',
        div_self (hKN N).ne'] at hlt'
      exact lt_irrefl _ hlt'
    exact div_le_div₀ (mul_nonneg (hgN.trans_le hgle).le (hρ a).le)
      (mul_le_mul_of_nonneg_right hgle (hρ a).le) (hd' a) (by linarith)
  -- The induction.
  have hind : ∀ N, N₀ ≤ N → ∑ a, n N a = N ∧ ∀ a, (n N a : ℝ) ≤ Φ N a + C := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
      refine ⟨hn₀, fun a => ?_⟩
      have h := hC a
      rw [hΦ N₀ a] at h
      exact h
    | succ N hN ih =>
      obtain ⟨hsumN, hbound⟩ := ih
      obtain ⟨b, hb, hnext⟩ := hstep N hN
      obtain ⟨hq, hsum, -⟩ := hαspec N hN
      refine ⟨?_, fun a => ?_⟩
      · simp only [hnext, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte, hsumN]
      · have hsel := selected_le hsumN hq hsum hb
        rw [hnext a]
        by_cases hab : a = b
        · subst hab
          simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]
          have := hmono N hN a
          change (n N a : ℝ) + 1 ≤ Φ (N + 1) a + C
          change 1 + (n N a : ℝ) ≤ Φ N a at hsel
          linarith
        · simp only [hab, ↓reduceIte, add_zero]
          have := hmono N hN a
          linarith [hbound a]
  intro N hN
  obtain ⟨hsumN, hbound⟩ := hind N hN
  obtain ⟨hq, hsum, -⟩ := hαspec N hN
  have hd : ∀ a, 0 < α N - q a := fun a => by linarith [hq a]
  have ht : ∀ a, target ρ q (g N) (α N) N a = Φ N a / (K + N) := fun a => by
    change target ρ q (g N) (α N) N a = g N * ρ a / (α N - q a) / (K + N)
    rw [← hΦ N a]
    have := (hKN N).ne'
    field_simp
  have hupper : ∀ a, (1 + n N a) / (K + N) - target ρ q (g N) (α N) N a ≤ (1 + C) / (K + N) :=
    fun a => by
      rw [ht, ← sub_div]
      exact div_le_div_of_nonneg_right (by linarith [hbound a]) (hKN N).le
  have hMα : M < α N := by
    obtain ⟨a₀, -, ha₀⟩ := exists_mem_eq_sup' univ_nonempty q
    rw [hM, ha₀]
    exact hq a₀
  have hregret : ∀ a, (n N a : ℝ) * (M - q a) ≤ g N * ρ a + C * (M - q a) := fun a => by
    have h0 : 0 ≤ M - q a := by linarith [hqM a]
    have h1 : Φ N a * (M - q a) ≤ g N * ρ a := by
      change g N * ρ a / (α N - q a) * (M - q a) ≤ g N * ρ a
      rw [div_mul_eq_mul_div, div_le_iff₀ (hd a)]
      exact mul_le_mul_of_nonneg_left (by linarith)
        (mul_pos (hg N hN).1 (hρ a)).le
    have h2 := mul_le_mul_of_nonneg_right (hbound a) h0
    linarith
  refine ⟨fun a => ⟨by rw [hΦ]; exact hbound a, ?_, hupper a, hregret a⟩, ?_⟩
  · -- The lower bound: the deviations sum to `0`.
    set f : A → ℝ := fun b => (1 + n N b) / (K + N) - target ρ q (g N) (α N) N b with hf
    have hf0 : ∑ b, f b = 0 := by
      have h1 : ∑ b, (1 + (n N b : ℝ)) / (K + N) = 1 := by
        rw [← sum_div, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
        have : (∑ b, (n N b : ℝ)) = N := by exact_mod_cast hsumN
        rw [this, ← hK]
        exact div_self (hKN N).ne'
      have h2 : ∑ b, target ρ q (g N) (α N) N b = 1 := by
        simp only [ht, ← sum_div]
        change (∑ b, g N * ρ b / (α N - q b)) / (K + N) = 1
        rw [hsum]
        exact div_self (hKN N).ne'
      rw [hf, sum_sub_distrib, h1, h2, sub_self]
    have hsplit := add_sum_erase univ f (mem_univ a)
    rw [hf0] at hsplit
    have hle : ∑ b ∈ univ.erase a, f b ≤ ∑ _b ∈ univ.erase a, (1 + C) / (K + N) :=
      sum_le_sum fun b _ => hupper b
    rw [sum_const, card_erase_of_mem (mem_univ a), card_univ, nsmul_eq_mul,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one, ← hK] at hle
    have e : -((K - 1) * (1 + C) / (K + N)) = -((K - 1) * ((1 + C) / (K + N))) := by ring
    change -((K - 1) * (1 + C) / (K + N)) ≤ f a
    rw [e]
    linarith
  · calc ∑ a, (n N a : ℝ) * (M - q a) ≤ ∑ a, (g N * ρ a + C * (M - q a)) :=
          sum_le_sum fun a _ => hregret a
      _ = g N + C * ∑ a, (M - q a) := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, hρ1, mul_one]

end Cslib.MachineLearning.Bandit.VisitCountRegularization
