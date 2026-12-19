/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.VCG
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Group.MinMax

public section

/-! # Computing Clarke payments with two outcomes

With Boolean outcomes and finitely many agents with real valuations, a Clarke payment is the
positive part of the change in the other agents' welfare if the decision is reversed. For two
agents, the total welfare at any outcome is the sum of their two valuations.

For any two alternatives `a` and `b`, `welfareChoice a b` chooses `a` unless `b` has strictly
larger reported welfare, so ties go to `a`. When every alternative is `a` or `b`, it maximizes
reported welfare at every profile (`welfare_le_welfareChoice`), which is the hypothesis of the
VCG theorem `isIncentiveCompatible_groves`.

## References

* Noam Nisan, "Introduction to mechanism design (for computer scientists)", Chapter 9 of
  *Algorithmic Game Theory*, Cambridge University Press, 2007, Definition 9.19 (Clarke pivot rule).
-/

namespace MathlibExt.GameTheory.MechanismDesign.VCG

/-- **Welfare of two agents.** At any alternative `a`, the welfare of the real-valued profile
`v` of two agents is `v 0 a + v 1 a`. -/
theorem welfare_fin_two {A : Type*} (v : Fin 2 → A → ℝ) (a : A) :
    welfare v a = v 0 a + v 1 a := by
  rw [welfare, Fin.sum_univ_two]

/-- **Clarke payments for two outcomes.** For finitely many agents with decidable equality,
real valuations (of either sign) and Boolean outcomes, let `a = f v` be the chosen outcome for
report profile `v`. The Clarke pivot payment of agent `i` is the maximum of zero and the
increase in others' welfare from switching from `a` to `!a`. At each outcome `b`, this others'
welfare is expressed as `welfare v b - v i b`. The rule `f` need not maximize welfare. -/
theorem grovesPayment_clarke_bool {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool → ℝ) → Bool) (v : ι → Bool → ℝ) (i : ι) :
    grovesPayment f clarkePivot v i =
      max 0 ((welfare v (!(f v)) - v i (!(f v))) - (welfare v (f v) - v i (f v))) := by
  suffices h : grovesPayment f clarkePivot v i =
      max 0 (othersWelfare v i (!(f v)) - othersWelfare v i (f v)) by
    simpa only [welfare_eq v i, add_sub_cancel_left] using h
  simp only [grovesPayment, clarkePivot, Fintype.univ_bool,
    Finset.sup'_insert (Finset.singleton_nonempty false), Finset.sup'_singleton]
  change max (othersWelfare v i true) (othersWelfare v i false) - othersWelfare v i (f v) = _
  rw [← max_sub_sub_right]
  cases f v
  · simp only [Bool.not_false, sub_self, max_comm _ (0 : ℝ)]
  · simp only [Bool.not_true, sub_self]

/-- **Welfare-maximizing choice between two alternatives, ties to the first.** For finitely
many agents with real reports `v` and two alternatives `a` and `b`, the choice is `a` if
`welfare v b ≤ welfare v a` and `b` otherwise. -/
noncomputable def welfareChoice {ι A : Type*} [Fintype ι] (a b : A) (v : ι → A → ℝ) : A :=
  if welfare v b ≤ welfare v a then a else b

/-- **The first alternative wins ties.** If `b` has at most the welfare of `a`, the choice is
`a`. -/
theorem welfareChoice_eq_left {ι A : Type*} [Fintype ι] {a b : A} {v : ι → A → ℝ}
    (h : welfare v b ≤ welfare v a) : welfareChoice a b v = a :=
  ite_eq_left h

/-- **The second alternative wins when its welfare is strictly larger.** If `a` has strictly less
welfare than `b`, the choice is `b`. -/
theorem welfareChoice_eq_right {ι A : Type*} [Fintype ι] {a b : A} {v : ι → A → ℝ}
    (h : welfare v a < welfare v b) : welfareChoice a b v = b :=
  ite_eq_right (not_le.2 h)

/-- **The two-alternative choice maximizes welfare.** If every alternative is `a` or `b`, then at
every real report profile `v` the chosen alternative has at least the welfare of every
alternative `c`. -/
theorem welfare_le_welfareChoice {ι A : Type*} [Fintype ι] {a b : A}
    (hab : ∀ c : A, c = a ∨ c = b) (v : ι → A → ℝ) (c : A) :
    welfare v c ≤ welfare v (welfareChoice a b v) := by
  by_cases h : welfare v b ≤ welfare v a
  · rw [welfareChoice_eq_left h]
    rcases hab c with rfl | rfl
    · exact le_rfl
    · exact h
  · rw [welfareChoice_eq_right (lt_of_not_ge h)]
    rcases hab c with rfl | rfl
    · exact (lt_of_not_ge h).le
    · exact le_rfl

end MathlibExt.GameTheory.MechanismDesign.VCG
