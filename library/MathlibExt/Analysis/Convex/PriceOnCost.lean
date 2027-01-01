/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteDist
public import Mathlib.Data.Matrix.Mul
import MathlibExt.Analysis.Convex.LinearProgrammingDuality

/-!
# A price on the cost and a budget

Each of finitely many options, such as ways of answering or prompts, has a cost, such as a mean
number of tokens, and a reward. One can subtract a price per unit of cost from the reward, or fix a
budget for the cost. Do both lead to the same choices?

**Setting.** There are $n \ge 1$ options $j$ with fixed real costs $c_j$ and rewards $r_j$; they may
be the mean cost and reward of the option $j$ over the questions. A mixture is a law $w$ on the
options; for every question an option is drawn from $w$, afresh and independently of the question,
so the mixture has expected cost $\sum_j w_j c_j$ and expected reward $\sum_j w_j r_j$. A budget $B$
bounds the expected cost, not the cost of each question and not the average cost over a finite set
of questions. With a price $\mu$ one takes an option $i$ that is best at $\mu$:
$r_j - \mu c_j \le r_i - \mu c_i$ for every $j$.

* `IsBestAt`: the option $i$ is best at the price $\mu$.
* `priceValue`: the price bound $\varphi_B(\mu) = \mu B + \max_j (r_j - \mu c_j)$.
* `reward_le_priceValue`: for $\mu \ge 0$, every mixture of cost at most $B$ has reward at most
  $\varphi_B(\mu)$; an option best at $\mu$ has the largest reward among the mixtures of cost at
  most its own, and for $\mu > 0$ the smallest cost among the mixtures of reward at least its own.
* `budget_duality`: for a budget $B \ge \min_j c_j$, the largest reward of a mixture of cost at most
  $B$ equals the smallest value of $\varphi_B$ on the prices $\mu \ge 0$, and it is reached by a
  mixture of at most two options both best at a price where this smallest value is attained.
* `exists_isBestAt_iff`: an option $i$ is best at some price $\mu \ge 0$ exactly when no mixture of
  cost at most $c_i$ has a reward above $r_i$, and exactly when no mixture of at most two options
  does.
* `cost_le_of_isBestAt`: for prices $\mu < \mu'$, an option best at $\mu'$ costs at most an option
  best at $\mu$, and for $\mu \ge 0$ has at most its reward.

**Reading.** For $n \ge 1$ options with known costs and rewards, a price $\mu \ge 0$ takes only
options that no mixture of the same or a smaller cost beats in reward, and every such option is
among the best ones at some price $\mu \ge 0$; to take this very option can need a tie broken in its
favour. The best single option for a budget $B$, the largest reward among the options with
$c_i \le B$, can be missed by every price: with costs $(100, 200, 400)$ and rewards
$(1/2, 11/20, 4/5)$, the second option is the best single option for the budget $200$, but it is
best at no price $\mu \ge 0$, since the mixture $2/3, 1/3$ of the first and the third option costs
$200$ and earns $3/5$. For a budget $B$ at least the smallest cost, some best mixture uses at most
two options, both best at the same price; when it uses two, a question may get either of them, and
the costlier one may cost more than $B$. For prices $\mu < \mu'$, an option taken at $\mu'$ costs at
most an option taken at $\mu$, whichever ties are taken, and for $\mu \ge 0$ has at most its reward.
With finitely many options the cost and the reward of the option taken change only at the finitely
many prices where two options with different costs have the same reward minus price times cost (not
formalized beyond this inequality).

**Not claimed:** noisy estimates of the costs and rewards, how to learn the price, infinitely many
options, mixtures that depend on the question, and a budget that holds for every question.

## References

* S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004, §5.1.3,
  eq. (5.2), §5.2.2, eq. (5.23), and §5.2.3 (Slater's theorem) (not read; unverified).
* George B. Dantzig, *Linear Programming and Extensions*, Princeton University Press, 1963, strong
  duality theorem (not read; unverified).
* Background: H. Everett III, *Generalized Lagrange multiplier method for solving problems of
  optimum allocation of resources*, Operations Research 11 (1963), 399–417 (not read;
  unverified).
-/

@[expose] public section

namespace MathlibExt.Analysis.Convex.PriceOnCost

open Finset Matrix MathlibExt.Probability.FiniteDist

variable {n : ℕ}

/-- **For real costs $c_j$ and rewards $r_j$ of the options $j$ and a real price $\mu$, the option
$i$ is best at $\mu$ when its priced reward $r_i - \mu c_i$ is the largest.** That is,
$r_j - \mu c_j \le r_i - \mu c_i$ for every option $j$; several options can be best at the same
price.

Source: introduced here. -/
def IsBestAt (c r : Fin n → ℝ) (μ : ℝ) (i : Fin n) : Prop :=
  ∀ j, r j - μ * c j ≤ r i - μ * c i

/-- **For $n \ge 1$ options $j$ with real costs $c_j$ and rewards $r_j$, a real budget $B$ and a
real price $\mu$, the price bound is $\varphi_B(\mu) = \mu B + \max_j (r_j - \mu c_j)$.** For
$\mu \ge 0$ it bounds the reward of every mixture of cost at most $B$.

Source: introduced here. -/
noncomputable def priceValue [NeZero n] (c r : Fin n → ℝ) (B μ : ℝ) : ℝ :=
  μ * B + univ.sup' univ_nonempty fun j => r j - μ * c j

-- The reward of a mixture minus the price times its cost is a mixture of the priced rewards.
private theorem priced_reward_dot (c r w : Fin n → ℝ) (μ : ℝ) :
    w ⬝ᵥ r - μ * (w ⬝ᵥ c) = ∑ j, w j * (r j - μ * c j) := by
  simp only [dotProduct, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

-- A mixture of the priced rewards is at most their largest value.
private theorem sum_mul_le_sup' [NeZero n] {w : Fin n → ℝ} (hw : IsDist w) (g : Fin n → ℝ) :
    ∑ j, w j * g j ≤ univ.sup' univ_nonempty g := by
  calc ∑ j, w j * g j ≤ ∑ j, w j * univ.sup' univ_nonempty g :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le_sup' g (mem_univ j)) (hw.1 j)
    _ = univ.sup' univ_nonempty g := by rw [← sum_mul, hw.2, one_mul]

/-- **For $n \ge 1$ options with real costs and rewards and a price $\mu \ge 0$, every mixture of
cost at most $B$ has reward at most $\mu B + \max_j (r_j - \mu c_j)$, an option best at $\mu$ has
the largest reward among the mixtures of cost at most its own, and for $\mu > 0$ the smallest cost
among the mixtures of reward at least its own.**

Let the options $j$ have real costs $c_j$ and rewards $r_j$. A mixture is a law $w$ on the
options, with cost $\sum_j w_j c_j$ and reward $\sum_j w_j r_j$. The option $i$ is best at $\mu$
when $r_j - \mu c_j \le r_i - \mu c_i$ for every $j$. For $\mu \ge 0$:

1. for every real $B$, every mixture of cost at most $B$ has reward at most
   $\mu B + \max_j (r_j - \mu c_j)$;
2. if $i$ is best at $\mu$, every mixture of cost at most $c_i$ has reward at most $r_i$;
3. if $i$ is best at $\mu$ and $\mu > 0$, every mixture of reward at least $r_i$ has cost at least
   $c_i$.

Source: derived here, except that item 1 is a case of the lower bound property of the dual function,
with the mixtures as domain, minus the reward as objective and the one constraint cost minus $B$,
that item 2 is its case $B = c_i$, and that item 3 is also a case, for the program that minimizes
the cost subject to a reward at least $r_i$, with the multiplier $1/\mu$: S. Boyd and L.
Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004, §5.1.3, eq. (5.2) (not read;
unverified). -/
theorem reward_le_priceValue [NeZero n] (c r : Fin n → ℝ) {μ : ℝ} (hμ : 0 ≤ μ) :
    (∀ B w, IsDist w → w ⬝ᵥ c ≤ B → w ⬝ᵥ r ≤ priceValue c r B μ) ∧
    ∀ i, IsBestAt c r μ i →
      (∀ w, IsDist w → w ⬝ᵥ c ≤ c i → w ⬝ᵥ r ≤ r i) ∧
      (0 < μ → ∀ w, IsDist w → r i ≤ w ⬝ᵥ r → c i ≤ w ⬝ᵥ c) := by
  have key : ∀ w, IsDist w → w ⬝ᵥ r - μ * (w ⬝ᵥ c) ≤ univ.sup' univ_nonempty fun j =>
      r j - μ * c j := fun w hw => by
    rw [priced_reward_dot]
    exact sum_mul_le_sup' hw _
  refine ⟨fun B w hw hB => ?_, fun i hi => ?_⟩
  · have h1 := key w hw
    have h2 := mul_le_mul_of_nonneg_left hB hμ
    rw [priceValue]
    linarith
  · have hsup : (univ.sup' univ_nonempty fun j => r j - μ * c j) = r i - μ * c i :=
      le_antisymm (sup'_le _ _ fun j _ => hi j) (le_sup' (fun j => r j - μ * c j) (mem_univ i))
    refine ⟨fun w hw hc => ?_, fun hμ' w hw hr => ?_⟩
    · have h1 := key w hw
      have h2 := mul_le_mul_of_nonneg_left hc hμ
      rw [hsup] at h1
      linarith
    · have h1 := key w hw
      rw [hsup] at h1
      by_contra h
      push Not at h
      have := mul_lt_mul_of_pos_left h hμ'
      linarith

-- The constraints of the budget problem as a matrix: the cost, the total mass, minus the total
-- mass.
private def budgetMatrix (c : Fin n → ℝ) : Matrix (Fin 3) (Fin n) ℝ :=
  Matrix.of fun k j => ![c j, 1, -1] k

-- The rows of the constraint matrix applied to a vector.
private theorem budgetMatrix_mulVec (c x : Fin n → ℝ) :
    (budgetMatrix c *ᵥ x) 0 = x ⬝ᵥ c ∧ (budgetMatrix c *ᵥ x) 1 = ∑ j, x j ∧
      (budgetMatrix c *ᵥ x) 2 = -∑ j, x j := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [budgetMatrix, mulVec, dotProduct, mul_comm]

-- The columns of the constraint matrix against a dual vector.
private theorem budgetMatrix_transpose_mulVec (c : Fin n → ℝ) (y : Fin 3 → ℝ) (j : Fin n) :
    ((budgetMatrix c)ᵀ *ᵥ y) j = c j * y 0 + y 1 - y 2 := by
  simp [budgetMatrix, mulVec, dotProduct, Fin.sum_univ_three]
  ring

-- A best answer at a price attains the largest priced reward.
private theorem sup'_eq_of_isBestAt [NeZero n] {c r : Fin n → ℝ} {μ : ℝ} {i : Fin n}
    (hi : IsBestAt c r μ i) :
    (univ.sup' univ_nonempty fun j => r j - μ * c j) = r i - μ * c i :=
  le_antisymm (sup'_le _ _ fun j _ => hi j) (le_sup' (fun j => r j - μ * c j) (mem_univ i))

/-- **For $n \ge 1$ options with real costs and rewards and a real budget $B$ at least the
smallest cost, the largest reward of a mixture of cost at most $B$ equals the smallest value of
$\mu B + \max_j (r_j - \mu c_j)$ over the prices $\mu \ge 0$, and it is reached by a mixture of at
most two options that are both best at a price where this smallest value is attained.**

Let the options $j$ have real costs $c_j$ and rewards $r_j$. A mixture is a law $w$ on the
options, with cost $\sum_j w_j c_j$ and reward $\sum_j w_j r_j$; the option $k$ is best at $\mu$
when $r_l - \mu c_l \le r_k - \mu c_k$ for every $l$; and
$\varphi_B(\nu) = \nu B + \max_l (r_l - \nu c_l)$. If $B \ge \min_l c_l$, there are a price
$\mu \ge 0$, options $i$ and $j$ (possibly equal) and $s \in [0, 1]$ such that:

1. $i$ and $j$ are both best at $\mu$;
2. the mixture of $i$ with weight $s$ and $j$ with weight $1 - s$ has cost
   $s c_i + (1 - s) c_j \le B$ and reward $s r_i + (1 - s) r_j = \varphi_B(\mu)$;
3. $\varphi_B(\mu)$ is the largest reward of a mixture of cost at most $B$;
4. $\varphi_B(\mu)$ is the smallest value of $\varphi_B$ on the prices $\nu \ge 0$.

Source: derived here, except that the inequality between the values in items 3 and 4 is weak
duality, S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
§5.2.2, eq. (5.23) (not read; unverified); that for every $B \ge \min_l c_l$ the equality of these
values, with a mixture attaining the largest reward and a price attaining the smallest value of
$\varphi_B$, is a case of strong linear programming duality, with the constraints cost at most $B$,
total mass at most $1$ and minus the total mass at most $-1$, the price being the dual variable of
the first constraint: George B. Dantzig, *Linear Programming and Extensions*, Princeton University
Press, 1963, strong duality theorem (not read; unverified); and that for $B > \min_l c_l$ the
equality with a price attaining the smallest value is also a case of strong duality and dual
attainment under Slater's condition, with the mixtures as domain, minus the reward as objective and
the one constraint cost minus $B$: S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge
University Press, 2004, §5.2.3 (Slater's theorem) (not read; unverified). Items 1 and 2, a best
mixture of at most two options that are best at the same price, are derived here. -/
theorem budget_duality [NeZero n] (c r : Fin n → ℝ) {B : ℝ} (hB : ∃ i, c i ≤ B) :
    ∃ μ, 0 ≤ μ ∧ ∃ i j : Fin n, ∃ s : ℝ, IsBestAt c r μ i ∧ IsBestAt c r μ j ∧
      0 ≤ s ∧ s ≤ 1 ∧ s * c i + (1 - s) * c j ≤ B ∧
      s * r i + (1 - s) * r j = priceValue c r B μ ∧
      IsGreatest {v | ∃ w, IsDist w ∧ w ⬝ᵥ c ≤ B ∧ w ⬝ᵥ r = v}
        (priceValue c r B μ) ∧
      IsLeast (priceValue c r B '' Set.Ici 0) (priceValue c r B μ) := by
  obtain ⟨i₀, hi₀⟩ := hB
  have hfeas : ∃ x : Fin n → ℝ, (∀ j, 0 ≤ x j) ∧ ∀ k, (budgetMatrix c *ᵥ x) k ≤ ![B, 1, -1] k := by
    refine ⟨Pi.single i₀ 1, fun j => ?_, fun k => ?_⟩
    · by_cases h : j = i₀
      · subst h; simp
      · simp [h]
    · obtain ⟨h0, h1, h2⟩ := budgetMatrix_mulVec c (Pi.single i₀ 1)
      fin_cases k
      · simpa [h0] using hi₀
      · simp [h1]
      · simp [h2]
  have hbdd : ∃ M : ℝ, ∀ x : Fin n → ℝ, (∀ j, 0 ≤ x j) →
      (∀ k, (budgetMatrix c *ᵥ x) k ≤ ![B, 1, -1] k) → r ⬝ᵥ x ≤ M := by
    refine ⟨∑ j, |r j|, fun x hx hA => ?_⟩
    have hsum : ∑ j, x j ≤ 1 := by
      have := hA 1
      rwa [(budgetMatrix_mulVec c x).2.1] at this
    have hle : ∀ j, x j ≤ 1 := fun j =>
      (single_le_sum (fun j _ => hx j) (mem_univ j)).trans hsum
    calc r ⬝ᵥ x = ∑ j, r j * x j := rfl
      _ ≤ ∑ j, |r j| := sum_le_sum fun j _ => by
          calc r j * x j ≤ |r j| * x j := mul_le_mul_of_nonneg_right (le_abs_self _) (hx j)
            _ ≤ |r j| * 1 := mul_le_mul_of_nonneg_left (hle j) (abs_nonneg _)
            _ = |r j| := mul_one _
  obtain ⟨x, y, hx, hAx, hy, hAy, hval⟩ :=
    LPDuality.strong_linear_programming_duality (budgetMatrix c) ![B, 1, -1] r hfeas hbdd
  obtain ⟨h0, h1, h2⟩ := budgetMatrix_mulVec c x
  have hcost : x ⬝ᵥ c ≤ B := by simpa [h0] using hAx 0
  have hmass : ∑ j, x j = 1 := by
    have a := hAx 1
    have b := hAx 2
    rw [h1] at a
    rw [h2] at b
    simp at a b
    linarith
  have hdist : IsDist x := ⟨hx, hmass⟩
  set μ := y 0 with hμdef
  have hμ : 0 ≤ μ := hy 0
  set M := univ.sup' univ_nonempty fun j => r j - μ * c j with hM
  have hMle : M ≤ y 1 - y 2 := sup'_le _ _ fun j _ => by
    have := hAy j
    rw [budgetMatrix_transpose_mulVec] at this
    linarith
  have hby : ![B, 1, -1] ⬝ᵥ y = B * μ + y 1 - y 2 := by
    simp [dotProduct, Fin.sum_univ_three, hμdef]
    ring
  have hweak := (reward_le_priceValue c r hμ).1 B x hdist hcost
  have hrx : x ⬝ᵥ r = r ⬝ᵥ x := dotProduct_comm _ _
  have heq : x ⬝ᵥ r = priceValue c r B μ := by
    refine le_antisymm hweak ?_
    rw [priceValue, hrx, hval, hby]
    linarith
  -- Complementary slackness: the mixture `x` puts its mass on best answers.
  have hsplit : priceValue c r B μ - x ⬝ᵥ r =
      ∑ j, x j * (M - (r j - μ * c j)) + μ * (B - x ⬝ᵥ c) := by
    have h := priced_reward_dot c r x μ
    have hM' : ∑ j, x j * (M - (r j - μ * c j)) = M - ∑ j, x j * (r j - μ * c j) := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hmass, one_mul]
    rw [hM', priceValue]
    linarith
  have hnn1 : 0 ≤ ∑ j, x j * (M - (r j - μ * c j)) := sum_nonneg fun j _ =>
    mul_nonneg (hx j) (sub_nonneg.2 (le_sup' (fun j => r j - μ * c j) (mem_univ j)))
  have hnn2 : 0 ≤ μ * (B - x ⬝ᵥ c) := mul_nonneg hμ (sub_nonneg.2 hcost)
  have hz1 : ∑ j, x j * (M - (r j - μ * c j)) = 0 := by linarith
  have hz2 : μ * (B - x ⬝ᵥ c) = 0 := by linarith
  have hbest : ∀ j, 0 < x j → IsBestAt c r μ j := fun j hj k => by
    have hzj := (sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hx j)
      (sub_nonneg.2 (le_sup' (fun j => r j - μ * c j) (mem_univ j)))).1 hz1 j (mem_univ j)
    have hMj : M = r j - μ * c j := by
      rcases mul_eq_zero.1 hzj with h | h
      · exact absurd h hj.ne'
      · linarith
    have := le_sup' (fun j => r j - μ * c j) (mem_univ k)
    rw [← hM] at this
    linarith
  -- Some answer in the support costs at most `B`, and, at a positive price, some at least `B`.
  have hpos : (univ.filter fun j => 0 < x j).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at h
    have : ∑ j, x j = 0 := sum_eq_zero fun j _ => le_antisymm (not_lt.1 (h (mem_univ j))) (hx j)
    linarith
  have hsupp : ∀ g : Fin n → ℝ, ∑ j ∈ univ.filter (fun j => 0 < x j), x j * g j = x ⬝ᵥ g := by
    intro g
    rw [sum_filter, dotProduct]
    refine sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rfl
    · rw [le_antisymm (not_lt.1 h) (hx j), zero_mul]
  have hmassS : ∑ j ∈ univ.filter (fun j => 0 < x j), x j = 1 := by
    rw [sum_filter, ← hmass]
    refine sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rfl
    · exact (le_antisymm (not_lt.1 h) (hx j)).symm
  obtain ⟨i, hiS, hic⟩ : ∃ i ∈ univ.filter (fun j => 0 < x j), x i * c i ≤ x i * B := by
    refine exists_le_of_sum_le hpos ?_
    rw [hsupp c, ← sum_mul, hmassS, one_mul]
    exact hcost
  have hxi : 0 < x i := (mem_filter.1 hiS).2
  have hci : c i ≤ B := le_of_mul_le_mul_left hic hxi
  have hbi := hbest i hxi
  have hri : r i = M + μ * c i := by rw [hM, sup'_eq_of_isBestAt hbi]; ring
  have hgreat : IsGreatest {v | ∃ w, IsDist w ∧ w ⬝ᵥ c ≤ B ∧ w ⬝ᵥ r = v}
      (priceValue c r B μ) := ⟨⟨x, hdist, hcost, heq⟩, by
        rintro v ⟨w, hw, hwc, rfl⟩
        exact (reward_le_priceValue c r hμ).1 B w hw hwc⟩
  have hleast : IsLeast (priceValue c r B '' Set.Ici 0) (priceValue c r B μ) :=
    ⟨⟨μ, Set.mem_Ici.2 hμ, rfl⟩, by
      rintro v ⟨ν, hν, rfl⟩
      rw [← heq]
      exact (reward_le_priceValue c r (Set.mem_Ici.1 hν)).1 B x hdist hcost⟩
  have hPV : priceValue c r B μ = μ * B + M := rfl
  rcases eq_or_lt_of_le hμ with h0 | hμpos
  · refine ⟨μ, hμ, i, i, 1, hbi, hbi, zero_le_one, le_rfl, by simpa using hci, ?_, hgreat,
      hleast⟩
    rw [hPV, hri, ← h0]
    ring
  · have hcB : x ⬝ᵥ c = B := by
      have := (mul_eq_zero.1 hz2).resolve_left hμpos.ne'
      linarith
    obtain ⟨j, hjS, hjc⟩ : ∃ j ∈ univ.filter (fun j => 0 < x j), x j * B ≤ x j * c j := by
      refine exists_le_of_sum_le hpos ?_
      rw [hsupp c, ← sum_mul, hmassS, one_mul]
      exact hcB.ge
    have hxj : 0 < x j := (mem_filter.1 hjS).2
    have hcj : B ≤ c j := le_of_mul_le_mul_left hjc hxj
    have hbj := hbest j hxj
    have hrj : r j = M + μ * c j := by rw [hM, sup'_eq_of_isBestAt hbj]; ring
    by_cases hlt : c i < c j
    · have hd : 0 < c j - c i := sub_pos.2 hlt
      have hcostEq : (c j - B) / (c j - c i) * c i + (1 - (c j - B) / (c j - c i)) * c j = B := by
        field_simp
        ring
      refine ⟨μ, hμ, i, j, (c j - B) / (c j - c i), hbi, hbj,
        div_nonneg (sub_nonneg.2 hcj) hd.le, (div_le_one hd).2 (by linarith), hcostEq.le, ?_,
        hgreat, hleast⟩
      rw [hPV, hri, hrj]
      linear_combination μ * hcostEq
    · have hcie : c i = B := le_antisymm hci (hcj.trans (not_lt.1 hlt))
      refine ⟨μ, hμ, i, j, 1, hbi, hbj, zero_le_one, le_rfl, by simpa using hci, ?_, hgreat,
        hleast⟩
      rw [hPV, hri, hcie]
      ring

-- A mixture of two answers.
private theorem pair_isDist {j k : Fin n} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    IsDist (s • Pi.single j 1 + (1 - s) • Pi.single k 1 : Fin n → ℝ) := by
  refine ⟨fun l => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    have : 0 ≤ 1 - s := by linarith
    split_ifs <;> positivity
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
      sum_pi_single', mem_univ, ite_true]
    ring

-- The cost or reward of a mixture of two answers.
private theorem pair_dot (j k : Fin n) (s : ℝ) (v : Fin n → ℝ) :
    (s • Pi.single j 1 + (1 - s) • Pi.single k 1 : Fin n → ℝ) ⬝ᵥ v = s * v j + (1 - s) * v k := by
  simp [add_dotProduct, smul_dotProduct, single_dotProduct]

/-- **For $n \ge 1$ options with real costs and rewards, an option $i$ is best at some price
$\mu \ge 0$ exactly when no mixture of cost at most $c_i$ has a reward above $r_i$, and exactly when
no mixture of at most two options does.**

Let the options $j$ have real costs $c_j$ and rewards $r_j$. A mixture is a law $w$ on the
options, with cost $\sum_j w_j c_j$ and reward $\sum_j w_j r_j$; the option $i$ is best at $\mu$
when $r_j - \mu c_j \le r_i - \mu c_i$ for every $j$. For every option $i$ the following are
equivalent:

1. $i$ is best at some price $\mu \ge 0$;
2. every mixture of cost at most $c_i$ has reward at most $r_i$;
3. for all options $j$, $k$ and every $s \in [0, 1]$ with $s c_j + (1 - s) c_k \le c_i$, the
   reward $s r_j + (1 - s) r_k$ is at most $r_i$.

Source: derived here, except that 1 implies 2 is the case $B = c_i$ of the lower bound property of
the dual function, S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press,
2004, §5.1.3, eq. (5.2) (not read; unverified), and that 2 implies 1 follows, with the budget
$B = c_i$, from the dual optimal price given by strong linear programming duality: George B.
Dantzig, *Linear Programming and Extensions*, Princeton University Press, 1963, strong duality
theorem (not read; unverified); for $c_i > \min_j c_j$ it is also a case of strong duality with dual
attainment under Slater's condition: S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge
University Press, 2004, §5.2.3 (Slater's theorem) (not read; unverified). The equivalence with 3 is
derived here. -/
theorem exists_isBestAt_iff [NeZero n] (c r : Fin n → ℝ) (i : Fin n) :
    ((∃ μ, 0 ≤ μ ∧ IsBestAt c r μ i) ↔
      ∀ w, IsDist w → w ⬝ᵥ c ≤ c i → w ⬝ᵥ r ≤ r i) ∧
    ((∀ w, IsDist w → w ⬝ᵥ c ≤ c i → w ⬝ᵥ r ≤ r i) ↔
      ∀ (j k : Fin n) (s : ℝ), 0 ≤ s → s ≤ 1 → s * c j + (1 - s) * c k ≤ c i →
        s * r j + (1 - s) * r k ≤ r i) := by
  obtain ⟨μ, hμ, j₀, k₀, s₀, -, -, hs0, hs1, hcost, hval, hgreat, -⟩ :=
    budget_duality c r (B := c i) ⟨i, le_rfl⟩
  have hbest : priceValue c r (c i) μ ≤ r i → IsBestAt c r μ i := fun h j => by
    have := le_sup' (fun j => r j - μ * c j) (mem_univ j)
    rw [priceValue] at h
    linarith
  refine ⟨⟨fun ⟨ν, hν, hi⟩ => ((reward_le_priceValue c r hν).2 i hi).1, fun h => ?_⟩,
    ⟨fun h j k s hs0 hs1 hc => ?_, fun h w hw hwc => ?_⟩⟩
  · refine ⟨μ, hμ, hbest ?_⟩
    obtain ⟨w, hw, hwc, hwr⟩ := hgreat.1
    rw [← hwr]
    exact h w hw hwc
  · have := h _ (pair_isDist hs0 hs1) (by rwa [pair_dot])
    rwa [pair_dot] at this
  · have hle : priceValue c r (c i) μ ≤ r i := by
      rw [← hval]
      exact h j₀ k₀ s₀ hs0 hs1 hcost
    exact (hgreat.2 ⟨w, hw, hwc, rfl⟩).trans hle

/-- **For real costs and rewards and real prices $\mu < \mu'$, an option best at $\mu'$ costs at
most an option best at $\mu$, and, when $\mu \ge 0$, has at most its reward.**

Let the options $j$ have real costs $c_j$ and rewards $r_j$; the option $i$ is best at $\mu$ when
$r_j - \mu c_j \le r_i - \mu c_i$ for every $j$. If $\mu < \mu'$, $i$ is best at $\mu$ and $j$ is
best at $\mu'$, then $c_j \le c_i$, and if moreover $\mu \ge 0$, then $r_j \le r_i$. This holds
whichever of several options best at the same price are taken.

Source: derived here. -/
theorem cost_le_of_isBestAt (c r : Fin n → ℝ) {μ μ' : ℝ} {i j : Fin n} (hlt : μ < μ')
    (hi : IsBestAt c r μ i) (hj : IsBestAt c r μ' j) :
    c j ≤ c i ∧ (0 ≤ μ → r j ≤ r i) := by
  have h1 := hi j
  have h2 := hj i
  have hc : c j ≤ c i := by
    by_contra h
    push Not at h
    nlinarith [mul_lt_mul_of_pos_left h (sub_pos.2 hlt)]
  refine ⟨hc, fun hμ => ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hc hμ]

end MathlibExt.Analysis.Convex.PriceOnCost
