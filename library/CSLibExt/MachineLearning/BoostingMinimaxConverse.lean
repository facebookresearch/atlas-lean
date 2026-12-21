/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.BoostingMinimax

/-!
# Weak learnability is exactly a margin

In the setting of `CSLibExt.MachineLearning.BoostingMinimax` (finitely many hypotheses `H j` and
a target `c` on `n > 0` instances), `weakLearnability_tfae` shows that the following are
equivalent:

1. every distribution `Q` on the instances admits a hypothesis of `Q`-weighted error at most
   `1 / 2 - γ` (γ-weak learnability);
2. some distribution `P` on the hypotheses misclassifies every instance with probability at most
   `1 / 2 - γ`;
3. some distribution `P` on the hypotheses has margin at least `2 γ` at every instance, the
   margin at `x` being `∑ⱼ P(j) (±1)`, with `+1` when `H j x = c x` and `-1` otherwise.

The implication from 1 to 2 is `exists_forall_mistake_le`, and for `γ > 0` the implication from 1
to 3 is the first conclusion of `exists_weightedVote_eq`, in the form of a correct weight of at
least `1 / 2 + γ` at every instance.

## Implementation notes

For 2 ⇒ 1, averaging the bound of 2 over `Q` shows that the `P`-average of the hypotheses'
`Q`-weighted errors is at most `1 / 2 - γ`, so some hypothesis with positive weight has error at
most `1 / 2 - γ`. Items 2 and 3 are the same condition, since the margin at `x` is one minus twice
the probability of a mistake.

## References

* Y. Freund and R. E. Schapire, "Game theory, on-line prediction and boosting", *Proceedings of the
  Ninth Annual Conference on Computational Learning Theory* (COLT 1996), Section 4.1, the
  argument following equation (6) (not read; unverified), for the implication from 1 to 2, and
  Section 4.1 (not read; unverified), for the implication from 1 to 3 when `γ > 0`.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.BoostingMinimax

open Convexity

variable {n k : ℕ}

-- A `P`-average of values is at most `b` only if some value is at most `b`.
private theorem exists_le_of_weighted_sum_le (P : StdSimplex ℝ (Fin k)) (e : Fin k → ℝ) {b : ℝ}
    (h : ∑ j, P.weights j * e j ≤ b) : ∃ j, e j ≤ b := by
  by_contra hne
  simp only [not_exists, not_le] at hne
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (by rw [P.total_of_fintype]; exact one_ne_zero : ∑ j, P.weights j ≠ 0)
  have hlt : ∑ j, P.weights j * b < ∑ j, P.weights j * e j :=
    Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hne i).le (P.weights_nonneg i))
      ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_left (hne j)
        ((P.weights_nonneg j).lt_of_ne (Ne.symm hj))⟩
  rw [← Finset.sum_mul, P.total_of_fintype, one_mul] at hlt
  linarith

-- The margin of `P` at `x` is one minus twice its probability of a mistake at `x`.
private theorem margin_eq (P : StdSimplex ℝ (Fin k)) (H : Fin k → Fin n → Bool)
    (c : Fin n → Bool) (x : Fin n) :
    ∑ j, P.weights j * (if H j x = c x then 1 else -1) =
      1 - 2 * ∑ j, P.weights j * (if H j x = c x then 0 else 1) := by
  have h : ∑ j, P.weights j * (if H j x = c x then 1 else -1) =
      ∑ j, (P.weights j - 2 * (P.weights j * (if H j x = c x then 0 else 1))) :=
    Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  rw [h, Finset.sum_sub_distrib, ← Finset.mul_sum, P.total_of_fintype]

/-- **Weak learnability is exactly a margin.** Let $H_1, \dots, H_k$ be hypotheses and $c$ a
target on a finite set of $n > 0$ instances, all with values in $\{0, 1\}$, and let $\gamma$ be a
real number. Write $[H_j(x) \ne c(x)]$ for $1$ if $H_j(x) \ne c(x)$ and $0$ otherwise. The
following are equivalent:

1. for every probability distribution $Q$ on the instances there is a hypothesis $H_j$ with
   $\sum_x Q(x)\,[H_j(x) \ne c(x)] \le \frac12 - \gamma$;
2. there is a probability distribution $P$ on the hypotheses with
   $\sum_j P(j)\,[H_j(x) \ne c(x)] \le \frac12 - \gamma$ for every instance $x$;
3. there is a probability distribution $P$ on the hypotheses whose margin
   $\sum_j P(j)\,s_j(x)$ is at least $2\gamma$ at every instance $x$, where $s_j(x) = 1$ if
   $H_j(x) = c(x)$ and $s_j(x) = -1$ otherwise.

Source: derived here, except that 1 implies 2 is Y. Freund and R. E. Schapire, "Game theory,
on-line prediction and boosting", *Proceedings of the Ninth Annual Conference on Computational
Learning Theory* (COLT 1996), Section 4.1, the argument following equation (6) (not read;
unverified), and that 1 implies 3 when $\gamma > 0$, written as a correct weight of at least
$\frac12 + \gamma$ at every instance, is the same work, Section 4.1 (not read; unverified). -/
theorem weakLearnability_tfae (hn : 0 < n) (H : Fin k → Fin n → Bool) (c : Fin n → Bool)
    (γ : ℝ) :
    List.TFAE
      [∀ Q : StdSimplex ℝ (Fin n),
          ∃ j, ∑ x, Q.weights x * (if H j x = c x then 0 else 1) ≤ 1 / 2 - γ,
        ∃ P : StdSimplex ℝ (Fin k),
          ∀ x, ∑ j, P.weights j * (if H j x = c x then 0 else 1) ≤ 1 / 2 - γ,
        ∃ P : StdSimplex ℝ (Fin k),
          ∀ x, 2 * γ ≤ ∑ j, P.weights j * (if H j x = c x then 1 else -1)] := by
  tfae_have 1 → 2 := exists_forall_mistake_le hn H c
  tfae_have 2 → 1 := by
    rintro ⟨P, hP⟩ Q
    refine exists_le_of_weighted_sum_le P _ ?_
    calc ∑ j, P.weights j * ∑ x, Q.weights x * (if H j x = c x then 0 else 1)
        = ∑ x, Q.weights x * ∑ j, P.weights j * (if H j x = c x then 0 else 1) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ x, Q.weights x * (1 / 2 - γ) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hP x) (Q.weights_nonneg x)
      _ = 1 / 2 - γ := by rw [← Finset.sum_mul, Q.total_of_fintype, one_mul]
  tfae_have 2 ↔ 3 := by
    refine exists_congr fun P => forall_congr' fun x => ?_
    rw [margin_eq]
    constructor <;> intro h <;> linarith
  tfae_finish

end Cslib.MachineLearning.BoostingMinimax
