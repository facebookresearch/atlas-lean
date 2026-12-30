/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Logic.RepeatedSquaringCertificate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-! # The first two repeated-squaring certificates

At length one there is only a terminal equation. At length two there is one link,
weighted by $-4$, and the terminal multiplier has grown to $-16$.
-/

public section

open MvPolynomial MathlibExt.Logic.SumOfSquaresCertificateWanted
open MathlibExt.Logic.SumOfSquaresCertificateWanted.RepeatedSquaring

namespace MathlibExtTest.Logic.RepeatedSquaring

/-- **One pair of variables.** The three signed equation multipliers are $-1,2,-4$. -/
theorem onePairMultipliers : multiplier 1 0 = -1 ∧ multiplier 1 1 = 2 ∧ multiplier 1 2 = -4 := by
  decide

/-- **Two pairs of variables.** Coupling weights $2,4$ precede the two weights $-4,-16$. -/
theorem twoPairMultipliers : multiplier 2 2 = 2 ∧ multiplier 2 3 = 4 ∧
    multiplier 2 4 = -4 ∧ multiplier 2 5 = -16 := by decide

/-- **One-pair identity.** There is no interior link in the certificate for $p_1$. -/
theorem onePairIdentity : objective 0 =
    (x (0 : Fin 1) - 2 * y 0) ^ 2 - (x 0 ^ 2 - x 0) +
    2 * (2 * x 0 * y 0 - y 0) - 4 * y 0 ^ 2 := by
  have hid := identity 0 x y
  norm_num [objective, weight, Fin.sum_univ_succ] at hid ⊢
  exact hid

/-- **Two-pair identity.** The link has weight $-4$ and the terminal square has weight $-16$. -/
theorem twoPairIdentity : objective 1 =
    ((x (0 : Fin 2) - 2 * y 0) ^ 2 + (x 1 - 4 * y 1) ^ 2) -
    ((x 0 ^ 2 - x 0) + (x 1 ^ 2 - x 1)) +
    (2 * (2 * x 0 * y 0 - y 0) + 4 * (2 * x 1 * y 1 - y 1)) -
    4 * (y 0 ^ 2 - y 1) - 16 * y 1 ^ 2 := by
  have hid := identity 1 x y
  norm_num [objective, weight, Fin.sum_univ_succ] at hid ⊢
  linear_combination hid

/-- **Evaluation of the first identity.** At $x_0=y_0=3$, the certificate evaluates to $-3$. -/
theorem onePairEvaluation : eval (fun _ ↦ (3 : ℝ)) (objective 0) = -3 := by
  rw [onePairIdentity]
  norm_num [x, y]

/-- **Evaluation of the second identity.** At $(1,2,3,4)$ the certificate evaluates to $-3$. -/
theorem twoPairEvaluation : eval (fun j ↦ (j.val : ℝ) + 1) (objective 1) = -3 := by
  rw [twoPairIdentity]
  norm_num [x, y]

/-- **One-pair certificates.** The two box inequalities may be included for both objectives. -/
theorem onePairCertificates :
    let cert := (sum_of_squares_certificate 2 3 2 (equations 0) (fun j ↦ 1 - X j ^ 2)).1 2
    cert (objective 0) ∧ cert (objective 0 + C (1 / 100 : ℝ)) :=
  ⟨degreeTwo 0, shiftedDegreeTwo 0⟩

/-- **Two-pair certificates.** The four box inequalities may be included for both objectives. -/
theorem twoPairCertificates :
    let cert := (sum_of_squares_certificate 4 6 4 (equations 1) (fun j ↦ 1 - X j ^ 2)).1 2
    cert (objective 1) ∧ cert (objective 1 + C (1 / 100 : ℝ)) :=
  ⟨degreeTwo 1, shiftedDegreeTwo 1⟩

end MathlibExtTest.Logic.RepeatedSquaring
