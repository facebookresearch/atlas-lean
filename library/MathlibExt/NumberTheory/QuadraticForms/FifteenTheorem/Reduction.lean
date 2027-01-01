/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Escalation
public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Interface

/-!
# The fifteen theorem: reduction to the four-dimensional escalators

A positive definite integral form `Q` that represents `1, …, 15` contains vectors whose Gram
matrix is one of the 207 four-dimensional escalators (`exists_gram_escalators4`). If every such
escalator represents every positive integer except the one recorded for it in `exceptional4`
(`Univ4Statement`), then `Q` represents every positive integer: the escalator's values are
values of `Q`, and the recorded exceptions `10` and `15` are among `1, …, 15`.

## References

* M. Bhargava, *On the Conway–Schneeberger fifteen theorem*, in *Quadratic forms and their
  applications* (Dublin, 1999), Contemp. Math. 272, Amer. Math. Soc., 2000, 27–37.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.FifteenTheorem

/-- **Bhargava's escalation.** Given the universality statement for the four-dimensional
escalators, a positive definite integral form representing `1, …, 15` represents every positive
integer. -/
theorem reps_of_univ4 (H : Univ4Statement) {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) (hQ : Q.PosDef)
    (h15 : ∀ k ∈ Finset.Icc (1 : ℤ) 15, Represents Q k) : ∀ m : ℕ, 0 < m → Represents Q m := by
  intro m hm
  obtain ⟨j, hj, w, hw⟩ := exists_gram_escalators4 hQ h15
  by_cases hex : ∃ e ∈ exceptional4, e.1 = j ∧ m = e.2
  · obtain ⟨e, he, -, rfl⟩ := hex
    have hval : ∀ e ∈ exceptional4, e.2 = 10 ∨ e.2 = 15 := by decide
    refine h15 _ (Finset.mem_Icc.mpr ?_)
    rcases hval e he with h | h <;> rw [h] <;> norm_num
  · push Not at hex
    have hrep := H j hj m hm fun e he hej => hex e he hej
    rw [← hw] at hrep
    exact Represents.of_gram hrep

end MathlibExt.NumberTheory.FifteenTheorem
