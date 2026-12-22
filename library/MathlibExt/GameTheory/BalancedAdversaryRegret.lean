/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.Tuple.Take
public import MathlibExt.GameTheory.Regret
public import MathlibExt.GameTheory.InteractiveEpistemology.BayesRationality
public import MathlibExt.Probability.ProbabilityMassFunction.Expectation

/-!
# Regret against a balanced adversary

**What the decider knows.** Before round $t$ the decider sees the earlier loss rows but not
row $t$. Balance is a condition on the adversary's law on entire binary loss arrays: on each
positive-probability past the conditional expected loss is the same for every action. Under a
balanced law, every causal policy has the same expected regret. The best fixed action in hindsight,
by contrast, is chosen separately on each complete array.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §18.5.2, pp. 324–325, formula (18.16), and §18.5.3, p. 325.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Regret.BalancedAdversary

open Finset Convexity InteractiveEpistemology

variable {K : Type*} {T : ℕ}

/-- **Causal action probabilities.** At each round, a policy assigns a finitely supported
probability distribution on the actions to each history of earlier binary loss rows.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §18.5.2, p. 324, for finitely many actions. The definition
here also allows an arbitrary action type. -/
abbrev Policy (K : Type*) (T : ℕ) := (t : Fin T) → (Fin t.val → K → Bool) → StdSimplex ℝ K

/-- **Binary losses.** The real loss of action $i$ in round $t$ is one when its entry is true
and zero otherwise.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §18.5.2, p. 324.
The book uses losses taking values zero and one; the Boolean-to-real encoding for an arbitrary
action type is defined here. -/
def loss (x : Fin T → K → Bool) (t : Fin T) (i : K) : ℝ := if x t i then 1 else 0

variable [Fintype K]

/-- **Regret on a loss array.** Given the binary losses $x$, the decider's policy-weighted loss
minus the least cumulative loss among the fixed actions is its external regret on $x$.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §18.5.2, p. 324. -/
noncomputable def policyRegret [Nonempty K] (π : Policy K T) (x : Fin T → K → Bool) : ℝ :=
  externalRegret (fun t => (π t (Fin.take (α := fun _ => K → Bool) t.val t.isLt.le x)).weights)
    (loss x)

variable [DecidableEq K] {μ : PMF (Fin T → K → Bool)}

/-- **Balance after every possible past.** For each round $t$ and each history cell of positive
probability under $\mu$, the conditional mean losses of all actions are equal. No condition is
imposed at null histories, and independence of rounds or coordinates is not assumed.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §18.5.2, p. 324.
The book equates conditional means given the observed past. The finite history-cell condition,
explicitly vacuous at zero cell mass, is the formulation used here. -/
def IsBalanced (μ : PMF (Fin T → K → Bool)) : Prop :=
  ∀ (t : Fin T) x,
    0 < ∑ y ∈ cellFinset (Setoid.ker (Fin.take (α := fun _ => K → Bool) t.val t.isLt.le)) x,
      (μ y).toReal → ∀ i j : K,
      condExpCell (fun y => (μ y).toReal)
        (Setoid.ker (Fin.take (α := fun _ => K → Bool) t.val t.isLt.le)) (fun y => loss y t i) x =
      condExpCell (fun y => (μ y).toReal)
        (Setoid.ker (Fin.take (α := fun _ => K → Bool) t.val t.isLt.le)) (fun y => loss y t j) x

/-- **Removing the history normalization.** A balanced law gives equal unnormalized
probability-weighted losses to every pair of actions on each history cell. The equality also holds
for histories of probability zero.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §18.5.2, p. 324, for conditional balance;
the unnormalized identity, including null histories, is proved here. -/
theorem IsBalanced.sum_cell_loss (hb : IsBalanced μ) (t : Fin T) (x : Fin T → K → Bool) (i j : K) :
    ∑ y ∈ cellFinset (Setoid.ker (Fin.take (α := fun _ => K → Bool) t.val t.isLt.le)) x,
      (μ y).toReal * loss y t i =
      ∑ y ∈ cellFinset (Setoid.ker (Fin.take (α := fun _ => K → Bool) t.val t.isLt.le)) x,
        (μ y).toReal * loss y t j := by
  let C := cellFinset (Setoid.ker (Fin.take (α := fun _ => K → Bool) t.val t.isLt.le)) x
  have hn : 0 ≤ ∑ y ∈ C, (μ y).toReal := sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  rcases hn.lt_or_eq with hp | hz
  · exact (div_left_inj₀ hp.ne').mp (hb t x hp i j)
  · have h0 := (sum_eq_zero_iff_of_nonneg (s := C) fun y _ => (μ y).toReal_nonneg).mp hz.symm
    change ∑ y ∈ C, _ = ∑ y ∈ C, _
    exact sum_congr rfl fun y hy => by simp [h0 y hy]

private theorem round_loss_eq_fixed (hb : IsBalanced μ) (π : Policy K T) (t : Fin T) (i : K) :
    ∑ x, (μ x).toReal *
        ∑ j, (π t (Fin.take (α := fun _ => K → Bool) t.val t.isLt.le x)).weights j * loss x t j =
      ∑ x, (μ x).toReal * loss x t i := by
  rw [← sub_eq_zero, ← sum_sub_distrib]
  apply sum_eq_zero_of_forall_sum_cell_eq_zero
    (Setoid.ker (Fin.take (α := fun _ => K → Bool) t.val t.isLt.le))
  intro z
  rw [sum_sub_distrib, sub_eq_zero]
  let C := cellFinset (Setoid.ker (Fin.take (α := fun _ => K → Bool) t.val t.isLt.le)) z
  let q := π t (Fin.take (α := fun _ => K → Bool) t.val t.isLt.le z)
  calc ∑ x ∈ C, (μ x).toReal *
          ∑ j, (π t (Fin.take (α := fun _ => K → Bool) t.val t.isLt.le x)).weights j * loss x t j =
      ∑ x ∈ C, ∑ j, q.weights j * ((μ x).toReal * loss x t j) := by
        refine sum_congr rfl fun x hx => ?_
        have he : Fin.take (α := fun _ => K → Bool) t.val t.isLt.le x =
            Fin.take (α := fun _ => K → Bool) t.val t.isLt.le z := mem_cellFinset.mp hx
        simp_rw [he, mul_sum]
        exact sum_congr rfl fun _ _ => mul_left_comm ..
    _ = ∑ j, q.weights j * ∑ x ∈ C, (μ x).toReal * loss x t j := by
      rw [sum_comm]; simp_rw [mul_sum]
    _ = ∑ x ∈ C, (μ x).toReal * loss x t i := by
      simp_rw [show ∀ j, (∑ x ∈ C, (μ x).toReal * loss x t j) = _ from
        fun j => hb.sum_cell_loss t z j i]
      rw [← sum_mul, q.total_of_fintype, one_mul]

/-- **Expected regret under a balanced adversary.** For any law on binary loss arrays over a
finite nonempty action set, if the law is balanced conditional on the observed past, every
causal policy has expected external regret $\mathbb{E}[\frac{1}{n}\sum_i L_i-\min_i L_i]$, where
$n$ is the number of actions and $L_i$ is the total loss of action $i$. The right side is
independent of the policy, and the minimum is inside the expectation.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §18.5.2, pp. 324–325, formula (18.16). -/
theorem expected_regret_eq_mean_sub_min [Nonempty K] (hb : IsBalanced μ) (π : Policy K T) :
    μ.expect (policyRegret π) = μ.expect fun x =>
      (∑ i, cumulativeLoss (loss x) i) / Fintype.card K -
        univ.inf' univ_nonempty (cumulativeLoss (loss x)) := by
  let play := fun x t => (π t (Fin.take (α := fun _ => K → Bool) t.val t.isLt.le x)).weights
  have hfix (i : K) : ∑ x, (μ x).toReal * expectedLoss (fun t => play x t) (loss x) =
      ∑ x, (μ x).toReal * cumulativeLoss (loss x) i := by
    simp only [expectedLoss, cumulativeLoss, mul_sum]
    rw [sum_comm, sum_comm (f := fun x t => (μ x).toReal * loss x t i)]
    refine sum_congr rfl fun t _ => ?_
    simpa only [play, mul_sum] using round_loss_eq_fixed hb π t i
  simp only [PMF.expect_eq_sum, policyRegret, externalRegret, mul_sub, sum_sub_distrib]
  apply congrArg (· - _)
  calc _ = (∑ i : K, ∑ x, (μ x).toReal * cumulativeLoss (loss x) i) / Fintype.card K := by
        simp_rw [← hfix]; simp [Nat.cast_ne_zero.mpr Fintype.card_ne_zero, nsmul_eq_mul, play]
    _ = _ := by rw [sum_comm, sum_div]; simp only [← mul_sum, mul_div_assoc]

/-- **Expected regret for two actions is half the expected absolute loss gap.** For a balanced
law on binary losses with two actions and any causal policy,
the expected regret is $\mathbb{E}|L_0-L_1|/2$, where
$L_0,L_1$ are the two cumulative losses.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §18.5.3, p. 325, specialization of (18.16).
The finite-law expected half-gap identity is proved here with the expectation explicit. -/
theorem expected_regret_two {ν : PMF (Fin T → Fin 2 → Bool)} (hb : IsBalanced ν)
    (π : Policy (Fin 2) T) : ν.expect (policyRegret π) =
      ν.expect (fun x => |cumulativeLoss (loss x) 0 - cumulativeLoss (loss x) 1|) / 2 := by
  rw [expected_regret_eq_mean_sub_min hb, PMF.expect_eq_sum, PMF.expect_eq_sum, sum_div]
  refine sum_congr rfl fun x _ => ?_
  let L := cumulativeLoss (loss x)
  have hm : univ.inf' univ_nonempty L = min (L 0) (L 1) := by
    apply le_antisymm
    · exact le_min (inf'_le _ (mem_univ 0)) (inf'_le _ (mem_univ 1))
    · apply le_inf'
      intro i _
      fin_cases i <;> simp
  change (ν x).toReal * ((∑ i, L i) / (Fintype.card (Fin 2) : ℝ) - _) = _
  rw [Fin.sum_univ_two, Fintype.card_fin, hm]
  rcases le_total (L 0) (L 1) with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

end MathlibExt.GameTheory.Regret.BalancedAdversary
