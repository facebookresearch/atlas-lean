/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.OffPolicyEvaluation
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Plurality-vote rewards

Without a verifier, a policy over finitely many answers can be trained with a reward computed from
its own samples: `N` independent answers are drawn, and an answer is rewarded when it is the strict
winner of the vote, with more votes than every other answer. This is a plurality vote, often called
a majority vote. For a law `x` on the answers, `w_N(y; x)` (`winProb`) is the probability that `y`
is the strict winner of `N` independent draws from `x`: the expected reward of the answer `y` when
it is compared with a fresh vote, independent of the answer that is rewarded.

With the rewards `w_N(·; x)` frozen at the present policy `x`, the objective is the linear function
`q ↦ ∑_y q(y) w_N(y; x)` of the policy `q`, whose gradient is `w_N(·; x)`, and an
exponentiated-gradient step of size `η` from `x` gives the replicator update
`x⁺(y) = x(y) e^{η w_N(y; x)} / ∑_a x(a) e^{η w_N(a; x)}` (`pluralityStep`).

* `winProb_lt_winProb_iff`: for nonnegative weights `x` and `N ≥ 1`, `w_N(z; x) < w_N(y; x)`
  exactly when `x(z) < x(y)`, and `w_N(z; x) = w_N(y; x)` exactly when `x(z) = x(y)`: the reward
  orders the answers as the policy does.
* `tendsto_pluralityStep_iterate`: for `N ≥ 1` and `η > 0`, from a law `x₀` with full support, the
  iterates keep the order of the probabilities, the ratio `x_t(z)/x_t(y)` decreases strictly when
  `x₀(z) < x₀(y)`, and the iterates tend to the uniform law on the most probable answers of `x₀`.

So the update reinforces the answers that are already the most probable. The statements do not refer
to which answer is correct: a wrong answer that starts as the unique favourite tends to probability
`1`.

## Proof outline

* **Symmetry of the votes.** Exchanging the names of `y` and `z` in the votes is a bijection that
  exchanges the votes won by `y` and those won by `z`. It gives `w_N(y; x) - w_N(z; x)` as the sum,
  over the votes `v` won by `z`, of the probability of the exchanged votes minus that of `v`. The
  probability of `v` is `∏_a x(a)^{c_a}`, with `c_a` the votes for `a`, so each term is
  `R (x(y) x(z))^{c_y} (x(y)^d - x(z)^d)` with `d = c_z - c_y > 0` and `R ≥ 0`, and the term of the
  votes all for `z` is `x(y)^N - x(z)^N`.
* **Dynamics.** One step multiplies the ratio `x_t(z)/x_t(y)` by
  `e^{η (w_N(z; x_t) - w_N(y; x_t))}`. When `x₀(y)` is largest, the ratios to `y` decrease to
  limits, so the iterates converge, and the reward is continuous in the law. If a limit ratio of a
  less probable answer were positive, the limit law would give it the same reward as `y` with a
  smaller probability, against the first theorem.
-/

@[expose] public section

open Finset Filter Topology

namespace Cslib.MachineLearning.VerifiableRewards.PluralityVote

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **Number of votes for an answer.** Let $Y$ be a set of answers and $v = (v_1, \dots, v_N)$ a
sequence of $N$ votes in $Y$. The number of votes for an answer $y$ is the number of indices $i$
with $v_i = y$. It is another name for `Cslib.MachineLearning.Bandit.OffPolicyEvaluation.count`.

Source: introduced here as notation. -/
abbrev votes {N : ℕ} (v : Fin N → Y) (y : Y) : ℕ := Bandit.OffPolicyEvaluation.count v y

/-- **Strict winner of a vote.** Let $Y$ be a finite set of answers and $v = (v_1, \dots, v_N)$ a
sequence of votes in $Y$. An answer $y$ is the strict winner of $v$ when every other answer has
fewer votes than $y$. With no votes, $N = 0$, this holds only when $y$ is the only answer.

Source: introduced here. -/
def IsStrictWinner {N : ℕ} (v : Fin N → Y) (y : Y) : Prop := ∀ z, z ≠ y → votes v z < votes v y

/-- **It can be decided whether an answer is the strict winner of finitely many votes.** Let $Y$ be
a finite set of answers with decidable equality and $v_1, \dots, v_N$ votes in $Y$. For every answer
$y$, the statement that every other answer has fewer votes than $y$ is a finite conjunction of
comparisons of numbers of votes, hence decidable.

Source: introduced here. -/
instance decidableIsStrictWinner {N : ℕ} (v : Fin N → Y) (y : Y) :
    Decidable (IsStrictWinner v y) := by
  unfold IsStrictWinner
  infer_instance

/-- **Plurality-vote winning polynomial for real answer weights.** Let $Y$ be a finite set of
answers, $N$ a natural number and $x$ real weights on $Y$. For an answer $y$, $w_N(y; x)$ is the sum
of $x(v_1) \cdots x(v_N)$ over the sequences $v = (v_1, \dots, v_N)$ in $Y^N$ of which $y$ is the
strict winner, that is, in which $y$ has more votes than every other answer. When $x$ is a law on
$Y$, it is the probability that $y$ is the strict winner of $N$ independent draws from $x$.

Source: introduced here. -/
noncomputable def winProb (N : ℕ) (x : Y → ℝ) (y : Y) : ℝ :=
  ∑ v : Fin N → Y, if IsStrictWinner v y then ∏ i, x (v i) else 0

/-- **Replicator step for the plurality-vote rewards.** Let $Y$ be a finite set of answers, $N$ a
natural number, $\eta$ a real number and $x$ real weights on $Y$, and let $w_N(y; x)$ be the sum of
$x(v_1) \cdots x(v_N)$ over the sequences $v \in Y^N$ in which $y$ has more votes than every other
answer. The step is $$x^+(y) = \frac{x(y)\, e^{\eta w_N(y; x)}}{\sum_{a \in Y} x(a)\, e^{\eta w_N(a;
x)}},$$ read as $0$ when the denominator is $0$.

Source: introduced here. -/
noncomputable def pluralityStep (N : ℕ) (η : ℝ) (x : Y → ℝ) : Y → ℝ :=
  fun y ↦ x y * Real.exp (η * winProb N x y) / ∑ a, x a * Real.exp (η * winProb N x a)

/-! ### The symmetry of the votes -/

section Symmetry

variable {N : ℕ}

omit [Fintype Y] in
private theorem votes_swap_comp (y z : Y) (v : Fin N → Y) (a : Y) :
    votes (Equiv.swap y z ∘ v) a = votes v (Equiv.swap y z a) := by
  unfold votes Bandit.OffPolicyEvaluation.count
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, Function.comp_apply]
  constructor
  · intro h
    rw [← h, Equiv.swap_apply_self]
  · intro h
    rw [h, Equiv.swap_apply_self]

omit [Fintype Y] in
-- Exchanging the names of `y` and `z` in the votes exchanges their wins.
private theorem isStrictWinner_swap_comp {y z : Y} (v : Fin N → Y) :
    IsStrictWinner (Equiv.swap y z ∘ v) y ↔ IsStrictWinner v z := by
  unfold IsStrictWinner
  simp only [votes_swap_comp, Equiv.swap_apply_left]
  constructor
  · intro h a ha
    have := h (Equiv.swap y z a) fun h' ↦
      ha ((Equiv.swap y z).injective (h'.trans (Equiv.swap_apply_right y z).symm))
    rwa [Equiv.swap_apply_self] at this
  · intro h a ha
    exact h _ fun h' ↦ ha ((Equiv.swap y z).injective (h'.trans (Equiv.swap_apply_left y z).symm))

-- The probability of the votes `v` is `∏_a x(a)^{votes v a}`.
private theorem prod_eq_prod_pow (x : Y → ℝ) (v : Fin N → Y) :
    ∏ i, x (v i) = ∏ a, x a ^ votes v a := by
  rw [← Finset.prod_fiberwise Finset.univ v (fun i ↦ x (v i))]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [Finset.prod_congr rfl (fun i hi ↦ by rw [(Finset.mem_filter.1 hi).2]), Finset.prod_const]
  rfl

private theorem prod_swap_comp (x : Y → ℝ) (y z : Y) (v : Fin N → Y) :
    ∏ i, x ((Equiv.swap y z ∘ v) i) = ∏ a, x (Equiv.swap y z a) ^ votes v a := by
  rw [prod_eq_prod_pow]
  conv_lhs => rw [← Equiv.prod_comp (Equiv.swap y z)]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [votes_swap_comp, Equiv.swap_apply_self]

private theorem prod_split (f : Y → ℝ) {y z : Y} (hyz : y ≠ z) :
    ∏ a, f a = f y * f z * ∏ a ∈ (univ.erase y).erase z, f a := by
  rw [mul_assoc, Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hyz.symm, Finset.mem_univ z⟩),
    Finset.mul_prod_erase _ _ (Finset.mem_univ y)]

-- If `x z ≤ x y` and `y` has at most as many votes as `z`, exchanging the names of `y` and `z`
-- does not decrease the probability of the votes.
omit [Fintype Y] in
private theorem prod_le_prod_swap [Finite Y] {x : Y → ℝ} (hx : ∀ a, 0 ≤ x a) {y z : Y}
    (hyz : y ≠ z) (hxyz : x z ≤ x y) {v : Fin N → Y} (hv : votes v y ≤ votes v z) :
    ∏ i, x (v i) ≤ ∏ i, x ((Equiv.swap y z ∘ v) i) := by
  have := Fintype.ofFinite Y
  rw [prod_eq_prod_pow, prod_swap_comp, prod_split _ hyz, prod_split _ hyz]
  have hrest : ∏ a ∈ (univ.erase y).erase z, x (Equiv.swap y z a) ^ votes v a =
      ∏ a ∈ (univ.erase y).erase z, x a ^ votes v a :=
    prod_congr rfl fun a ha ↦ by
      rw [Equiv.swap_apply_of_ne_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha))
        (Finset.ne_of_mem_erase ha)]
  rw [hrest, Equiv.swap_apply_left, Equiv.swap_apply_right]
  set R := ∏ a ∈ (univ.erase y).erase z, x a ^ votes v a
  have hR : 0 ≤ R := prod_nonneg fun a _ ↦ pow_nonneg (hx a) _
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hv
  rw [hd, pow_add, pow_add]
  have hd' : x z ^ d ≤ x y ^ d := pow_le_pow_left₀ (hx z) hxyz d
  have h1 : 0 ≤ x y ^ votes v y * x z ^ votes v y * R :=
    mul_nonneg (mul_nonneg (pow_nonneg (hx y) _) (pow_nonneg (hx z) _)) hR
  calc x y ^ votes v y * (x z ^ votes v y * x z ^ d) * R
      = (x y ^ votes v y * x z ^ votes v y * R) * x z ^ d := by ring
    _ ≤ (x y ^ votes v y * x z ^ votes v y * R) * x y ^ d := mul_le_mul_of_nonneg_left hd' h1
    _ = x z ^ votes v y * (x y ^ votes v y * x y ^ d) * R := by ring

-- `w_N(y; x) - w_N(z; x)` is the sum, over the votes that `z` wins, of the probability of the votes
-- with `y` and `z` exchanged minus their own probability.
private theorem winProb_sub_eq (x : Y → ℝ) (y z : Y) :
    winProb N x y - winProb N x z = ∑ v : Fin N → Y,
      if IsStrictWinner v z then ∏ i, x ((Equiv.swap y z ∘ v) i) - ∏ i, x (v i) else 0 := by
  have hinv : Function.Involutive (fun v : Fin N → Y ↦ Equiv.swap y z ∘ v) := fun v ↦ by
    funext i
    simp [Equiv.swap_apply_self]
  have hy : winProb N x y = ∑ v : Fin N → Y,
      if IsStrictWinner v z then ∏ i, x ((Equiv.swap y z ∘ v) i) else 0 := by
    unfold winProb
    rw [← hinv.bijective.sum_comp (fun v ↦ if IsStrictWinner v y then ∏ i, x (v i) else 0)]
    refine sum_congr rfl fun v _ ↦ ?_
    simp only [isStrictWinner_swap_comp]
  rw [hy, winProb, ← sum_sub_distrib]
  refine sum_congr rfl fun v _ ↦ ?_
  split_ifs <;> simp

private theorem winProb_le_winProb {x : Y → ℝ} (hx : ∀ a, 0 ≤ x a) {y z : Y} (hxyz : x z ≤ x y) :
    winProb N x z ≤ winProb N x y := by
  by_cases hyz : y = z
  · rw [hyz]
  refine sub_nonneg.1 ?_
  rw [winProb_sub_eq]
  refine sum_nonneg fun v _ ↦ ?_
  split_ifs with hv
  · exact sub_nonneg.2 (prod_le_prod_swap hx hyz hxyz (hv y hyz).le)
  · exact le_rfl

private theorem winProb_lt_winProb (hN : 1 ≤ N) {x : Y → ℝ} (hx : ∀ a, 0 ≤ x a) {y z : Y}
    (hxyz : x z < x y) : winProb N x z < winProb N x y := by
  have hyz : y ≠ z := fun h ↦ by rw [h] at hxyz; exact lt_irrefl _ hxyz
  refine sub_pos.1 ?_
  rw [winProb_sub_eq]
  set F : (Fin N → Y) → ℝ := fun v ↦
    if IsStrictWinner v z then ∏ i, x ((Equiv.swap y z ∘ v) i) - ∏ i, x (v i) else 0
  have hF : ∀ v, 0 ≤ F v := fun v ↦ by
    simp only [F]
    split_ifs with hv
    · exact sub_nonneg.2 (prod_le_prod_swap hx hyz hxyz.le (hv y hyz).le)
    · exact le_rfl
  have hwin : IsStrictWinner (fun _ : Fin N ↦ z) z := by
    intro a ha
    unfold votes Bandit.OffPolicyEvaluation.count
    rw [Finset.filter_false_of_mem fun i _ ↦ fun h ↦ ha h.symm, Finset.filter_true_of_mem
      fun i _ ↦ rfl, Finset.card_empty, Finset.card_univ, Fintype.card_fin]
    omega
  have hval : F (fun _ ↦ z) = x y ^ N - x z ^ N := by
    simp only [F, hwin, ↓reduceIte, Function.comp_apply, Equiv.swap_apply_right, prod_const,
      card_univ, Fintype.card_fin]
  have hpos : 0 < F (fun _ ↦ z) := by
    rw [hval]
    exact sub_pos.2 (pow_lt_pow_left₀ hxyz (hx z) (by omega))
  exact hpos.trans_le (Finset.single_le_sum (fun v _ ↦ hF v) (Finset.mem_univ _))

end Symmetry

/-- **For $N \ge 1$ votes and nonnegative weights $x$, the plurality-vote reward $w_N(\cdot; x)$
orders the answers as the weights do.** Let $Y$ be a finite set of answers, $x$ nonnegative weights
on $Y$ and $N \ge 1$. For an answer $y$ let $w_N(y; x)$ be the sum, over the sequences $v = (v_1,
\dots, v_N)$ of answers in which $y$ appears more often than every other answer, of $x(v_1) \cdots
x(v_N)$; when $x$ is a law on $Y$, $w_N(y; x)$ is the probability that $y$ is the strict winner of
the vote of $N$ independent draws from $x$, and it is the expected reward of $y$ when an answer is
rewarded for winning a fresh vote. Then, for all answers $y$ and $z$, $$w_N(z; x) < w_N(y; x) \iff
x(z) < x(y), \qquad w_N(z; x) = w_N(y; x) \iff x(z) = x(y).$$

Source: derived here. -/
theorem winProb_lt_winProb_iff {N : ℕ} (hN : 1 ≤ N) {x : Y → ℝ} (hx : ∀ a, 0 ≤ x a) (y z : Y) :
    (winProb N x z < winProb N x y ↔ x z < x y) ∧
      (winProb N x z = winProb N x y ↔ x z = x y) := by
  constructor
  · refine ⟨fun h ↦ ?_, winProb_lt_winProb hN hx⟩
    by_contra h'
    push Not at h'
    exact (winProb_le_winProb hx h').not_gt h
  · refine ⟨fun h ↦ ?_, fun h ↦
      le_antisymm (winProb_le_winProb hx h.le) (winProb_le_winProb hx h.ge)⟩
    rcases lt_trichotomy (x z) (x y) with h' | h' | h'
    · exact absurd h (winProb_lt_winProb hN hx h').ne
    · exact h'
    · exact absurd h (winProb_lt_winProb hN hx h').ne'

/-! ### The replicator step -/

section Step

variable {N : ℕ} {η : ℝ}

private theorem winProb_eq_sum_filter (x : Y → ℝ) (y : Y) :
    winProb N x y = ∑ v ∈ univ.filter (fun v : Fin N → Y ↦ IsStrictWinner v y), ∏ i, x (v i) := by
  rw [winProb, Finset.sum_filter]

-- The reward `w_N(y; x)` is continuous in `x`.
private theorem continuous_winProb (y : Y) : Continuous fun x : Y → ℝ ↦ winProb N x y := by
  simp only [winProb_eq_sum_filter]
  exact continuous_finsetSum _ fun v _ ↦ continuous_finsetProd _ fun i _ ↦ continuous_apply _

private theorem normalizer_pos {x : Y → ℝ} (hx : ∀ a, 0 < x a) [Nonempty Y] :
    0 < ∑ a, x a * Real.exp (η * winProb N x a) :=
  Finset.sum_pos (fun a _ ↦ mul_pos (hx a) (Real.exp_pos _)) univ_nonempty

private theorem pluralityStep_pos {x : Y → ℝ} (hx : ∀ a, 0 < x a) (y : Y) :
    0 < pluralityStep N η x y := by
  have : Nonempty Y := ⟨y⟩
  exact div_pos (mul_pos (hx y) (Real.exp_pos _)) (normalizer_pos hx)

private theorem sum_pluralityStep {x : Y → ℝ} (hx : ∀ a, 0 < x a) [Nonempty Y] :
    ∑ a, pluralityStep N η x a = 1 := by
  simp only [pluralityStep, ← Finset.sum_div]
  exact div_self (normalizer_pos (N := N) (η := η) hx).ne'

-- The ratio of two probabilities after one step.
private theorem pluralityStep_div {x : Y → ℝ} (hx : ∀ a, 0 < x a) (y z : Y) :
    pluralityStep N η x z / pluralityStep N η x y =
      x z / x y * Real.exp (η * (winProb N x z - winProb N x y)) := by
  have : Nonempty Y := ⟨y⟩
  have hZ := (normalizer_pos (N := N) (η := η) hx).ne'
  have hy := (hx y).ne'
  simp only [pluralityStep]
  rw [mul_sub, Real.exp_sub]
  field_simp

-- One step keeps the order of the probabilities.
private theorem pluralityStep_lt_iff (hN : 1 ≤ N) (hη : 0 < η) {x : Y → ℝ} (hx : ∀ a, 0 < x a)
    (y z : Y) :
    (pluralityStep N η x z < pluralityStep N η x y ↔ x z < x y) ∧
      (pluralityStep N η x z = pluralityStep N η x y ↔ x z = x y) := by
  have : Nonempty Y := ⟨y⟩
  have hZ := normalizer_pos (N := N) (η := η) hx
  have hx0 : ∀ a, 0 ≤ x a := fun a ↦ (hx a).le
  have key : ∀ y z, x z < x y → pluralityStep N η x z < pluralityStep N η x y := fun y z h ↦ by
    simp only [pluralityStep]
    refine div_lt_div_of_pos_right ?_ hZ
    have hw := (winProb_lt_winProb_iff hN hx0 y z).1.2 h
    exact mul_lt_mul h (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _) (hx y).le
  have keq : ∀ y z, x z = x y → pluralityStep N η x z = pluralityStep N η x y := fun y z h ↦ by
    have hw := (winProb_lt_winProb_iff hN hx0 y z).2.2 h
    simp only [pluralityStep, h, hw]
  constructor
  · refine ⟨fun h ↦ ?_, key y z⟩
    rcases lt_trichotomy (x z) (x y) with h' | h' | h'
    · exact h'
    · exact absurd (keq y z h') h.ne
    · exact absurd (key z y h') h.not_gt
  · refine ⟨fun h ↦ ?_, keq y z⟩
    rcases lt_trichotomy (x z) (x y) with h' | h' | h'
    · exact absurd h (key y z h').ne
    · exact h'
    · exact absurd h (key z y h').ne'

end Step

/-- **For $N \ge 1$ votes, a step size $\eta > 0$ and a start with full support, the replicator
steps with the plurality-vote rewards keep the order of the probabilities and tend to the uniform
law on the most probable answers of the start.** Let $Y$ be a finite set of answers, $N \ge 1$ and
$\eta > 0$. For a law $x$ on $Y$ let $w_N(y; x)$ be the probability that $y$ has more votes than
every other answer in a vote of $N$ independent draws from $x$, and let the replicator step with
step size $\eta$ be $$x^+(y) = \frac{x(y)\, e^{\eta w_N(y; x)}}{\sum_{a \in Y} x(a)\, e^{\eta w_N(a;
x)}},$$ the exponentiated-gradient step from $x$ for the linear objective $q \mapsto \sum_y q(y)\,
w_N(y; x)$, in which the rewards are frozen at $x$. Let $x_0$ be a law on $Y$ with $x_0(a) > 0$ for
every $a$, and $x_{t+1} = x_t^+$. Then:

1. every $x_t$ is a law on $Y$ with $x_t(a) > 0$ for every $a$;
2. the update keeps the order of the probabilities: $x_t(z) < x_t(y)$ if and only if
   $x_0(z) < x_0(y)$, and $x_t(z) = x_t(y)$ if and only if $x_0(z) = x_0(y)$;
3. if $x_0(z) < x_0(y)$, the ratio $x_t(z)/x_t(y)$ decreases strictly with $t$;
4. if $y$ is a most probable answer of $x_0$ and $M$ is the set of the answers $z$ with
   $x_0(z) = x_0(y)$, then $x_t(y) \to 1/|M|$, and $x_t(z) \to 0$ for every $z \notin M$; when the
   most probable answer $y$ of $x_0$ is unique, $x_t(y) \to 1$.

Source: derived here. -/
theorem tendsto_pluralityStep_iterate {N : ℕ} (hN : 1 ≤ N) {η : ℝ} (hη : 0 < η) {x₀ : Y → ℝ}
    (hx₀ : ∀ a, 0 < x₀ a) (hsum : ∑ a, x₀ a = 1) :
    (∀ t, (∀ a, 0 < (pluralityStep N η)^[t] x₀ a) ∧ ∑ a, (pluralityStep N η)^[t] x₀ a = 1) ∧
    (∀ t y z, ((pluralityStep N η)^[t] x₀ z < (pluralityStep N η)^[t] x₀ y ↔ x₀ z < x₀ y) ∧
      ((pluralityStep N η)^[t] x₀ z = (pluralityStep N η)^[t] x₀ y ↔ x₀ z = x₀ y)) ∧
    (∀ t y z, x₀ z < x₀ y →
      (pluralityStep N η)^[t + 1] x₀ z / (pluralityStep N η)^[t + 1] x₀ y <
        (pluralityStep N η)^[t] x₀ z / (pluralityStep N η)^[t] x₀ y) ∧
    (∀ y, (∀ z, x₀ z ≤ x₀ y) →
      Tendsto (fun t ↦ (pluralityStep N η)^[t] x₀ y) atTop (𝓝 (1 / #{z | x₀ z = x₀ y})) ∧
        ∀ z, x₀ z < x₀ y → Tendsto (fun t ↦ (pluralityStep N η)^[t] x₀ z) atTop (𝓝 0)) := by
  have hne : Nonempty Y := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  set X : ℕ → Y → ℝ := fun t ↦ (pluralityStep N η)^[t] x₀ with hXdef
  have hsucc : ∀ t, X (t + 1) = pluralityStep N η (X t) := fun t ↦
    Function.iterate_succ_apply' _ t x₀
  have hpos : ∀ t a, 0 < X t a := by
    intro t
    induction t with
    | zero => exact hx₀
    | succ t ih =>
      intro a
      rw [hsucc]
      exact pluralityStep_pos ih a
  have hsumX : ∀ t, ∑ a, X t a = 1 := by
    intro t
    cases t with
    | zero => exact hsum
    | succ t =>
      rw [hsucc]
      exact sum_pluralityStep (hpos t)
  have horder : ∀ t y z, (X t z < X t y ↔ x₀ z < x₀ y) ∧ (X t z = X t y ↔ x₀ z = x₀ y) := by
    intro t
    induction t with
    | zero => exact fun y z ↦ ⟨Iff.rfl, Iff.rfl⟩
    | succ t ih =>
      intro y z
      rw [hsucc]
      obtain ⟨h1, h2⟩ := pluralityStep_lt_iff hN hη (hpos t) y z
      exact ⟨h1.trans (ih y z).1, h2.trans (ih y z).2⟩
  have hratio : ∀ t y z, X (t + 1) z / X (t + 1) y =
      X t z / X t y * Real.exp (η * (winProb N (X t) z - winProb N (X t) y)) := fun t y z ↦ by
    rw [hsucc]
    exact pluralityStep_div (hpos t) y z
  have hdec : ∀ t y z, x₀ z < x₀ y → X (t + 1) z / X (t + 1) y < X t z / X t y := by
    intro t y z h
    rw [hratio]
    have hlt := ((horder t y z).1).2 h
    have hw := (winProb_lt_winProb_iff hN (fun a ↦ (hpos t a).le) y z).1.2 hlt
    have he : Real.exp (η * (winProb N (X t) z - winProb N (X t) y)) < 1 :=
      Real.exp_lt_one_iff.2 (by nlinarith)
    have hr : 0 < X t z / X t y := div_pos (hpos t z) (hpos t y)
    calc _ < X t z / X t y * 1 := mul_lt_mul_of_pos_left he hr
      _ = _ := mul_one _
  refine ⟨fun t ↦ ⟨hpos t, hsumX t⟩, horder, hdec, fun y hy ↦ ?_⟩
  -- the ratios to a most probable answer `y`
  set ρ : ℕ → Y → ℝ := fun t a ↦ X t a / X t y with hρdef
  have hρ0 : ∀ t a, 0 < ρ t a := fun t a ↦ div_pos (hpos t a) (hpos t y)
  have hρM : ∀ t a, x₀ a = x₀ y → ρ t a = 1 := fun t a h ↦ by
    simp only [ρ]
    rw [((horder t y a).2).2 h, div_self (hpos t y).ne']
  have hanti : ∀ a, Antitone fun t ↦ ρ t a := fun a ↦ antitone_nat_of_succ_le fun t ↦ by
    rcases (hy a).lt_or_eq with h | h
    · exact (hdec t y a h).le
    · rw [hρM t a h, hρM (t + 1) a h]
  set L : Y → ℝ := fun a ↦ ⨅ t, ρ t a with hLdef
  have hbdd : ∀ a, BddBelow (Set.range fun t ↦ ρ t a) := fun a ↦
    ⟨0, by rintro _ ⟨t, rfl⟩; exact (hρ0 t a).le⟩
  have hL : ∀ a, Tendsto (fun t ↦ ρ t a) atTop (𝓝 (L a)) := fun a ↦
    tendsto_atTop_ciInf (hanti a) (hbdd a)
  have hL0 : ∀ a, 0 ≤ L a := fun a ↦ le_ciInf fun t ↦ (hρ0 t a).le
  have hLle : ∀ a, L a ≤ ρ 0 a := fun a ↦ ciInf_le (hbdd a) 0
  have hLM : ∀ a, x₀ a = x₀ y → L a = 1 := fun a h ↦ by
    simp only [L, hρM _ a h, ciInf_const]
  have hsumρ : ∀ t, (∑ a, ρ t a)⁻¹ = X t y := fun t ↦ by
    simp only [ρ, ← Finset.sum_div, hsumX t, one_div, inv_inv]
  set S := ∑ a, L a with hSdef
  have hS : 1 ≤ S := (hLM y rfl).symm.le.trans (single_le_sum (fun a _ ↦ hL0 a) (mem_univ y))
  have hS0 : 0 < S := one_pos.trans_le hS
  have hXy : Tendsto (fun t ↦ X t y) atTop (𝓝 S⁻¹) :=
    ((tendsto_finsetSum univ fun a _ ↦ hL a).inv₀ hS0.ne').congr hsumρ
  have hXa : ∀ a, Tendsto (fun t ↦ X t a) atTop (𝓝 (L a / S)) := fun a ↦ by
    have h := (hL a).mul hXy
    rw [← div_eq_mul_inv] at h
    refine h.congr fun t ↦ ?_
    simp only [ρ]
    rw [div_mul_cancel₀ _ (hpos t y).ne']
  set xinf : Y → ℝ := fun a ↦ L a / S with hxinf
  have hXinf : Tendsto X atTop (𝓝 xinf) := tendsto_pi_nhds.2 hXa
  have hw : ∀ a, Tendsto (fun t ↦ winProb N (X t) a) atTop (𝓝 (winProb N xinf a)) := fun a ↦
    ((continuous_winProb a).tendsto xinf).comp hXinf
  -- the ratios of the less probable answers tend to `0`
  have hLz : ∀ a, x₀ a < x₀ y → L a = 0 := by
    intro a ha
    by_contra hne'
    have hLpos : 0 < L a := lt_of_le_of_ne (hL0 a) (Ne.symm hne')
    have h1 : Tendsto (fun t ↦ ρ (t + 1) a) atTop (𝓝 (L a)) :=
      (tendsto_add_atTop_iff_nat 1).2 (hL a)
    have h2 : Tendsto (fun t ↦ ρ (t + 1) a) atTop
        (𝓝 (L a * Real.exp (η * (winProb N xinf a - winProb N xinf y)))) := by
      have e : (fun t ↦ ρ (t + 1) a) = fun t ↦
          ρ t a * Real.exp (η * (winProb N (X t) a - winProb N (X t) y)) :=
        funext fun t ↦ hratio t y a
      rw [e]
      exact (hL a).mul ((Real.continuous_exp.tendsto _).comp (((hw a).sub (hw y)).const_mul η))
    have heq := tendsto_nhds_unique h1 h2
    have hlt : xinf a < xinf y := by
      simp only [xinf]
      rw [hLM y rfl]
      refine div_lt_div_of_pos_right ?_ hS0
      have h0 : ρ 0 a < 1 := by
        simp only [ρ]
        rw [div_lt_one (hpos 0 y)]
        exact ha
      linarith [hLle a]
    have hw' := (winProb_lt_winProb_iff hN (fun b ↦ div_nonneg (hL0 b) hS0.le) y a).1.2 hlt
    have he : Real.exp (η * (winProb N xinf a - winProb N xinf y)) < 1 :=
      Real.exp_lt_one_iff.2 (by nlinarith)
    have := mul_lt_of_lt_one_right hLpos he
    linarith
  have hSM : S = #{z | x₀ z = x₀ y} := by
    rw [hSdef, Finset.card_filter]
    push_cast
    refine sum_congr rfl fun a _ ↦ ?_
    split_ifs with h
    · exact hLM a h
    · exact hLz a (lt_of_le_of_ne (hy a) h)
  refine ⟨by rw [one_div, ← hSM]; exact hXy, fun z hz ↦ ?_⟩
  have h := hXa z
  rw [hLz z hz, zero_div] at h
  exact h

end Cslib.MachineLearning.VerifiableRewards.PluralityVote
