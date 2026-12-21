/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Weak and cyclic monotonicity of social choice rules

A social choice rule maps a profile of admissible valuations to an alternative. Both
notions compare reports of one agent at a time, with the other reports fixed. Weak
monotonicity compares two reports. Cyclic monotonicity compares successive reports along
any finite closed sequence, using the valuation at the destination of each step. Repeated
reports are allowed. A cycle of length two gives the weak monotonicity inequality.

## References

* N. Nisan, "Introduction to mechanism design (for computer scientists)", *Algorithmic Game Theory*,
  Cambridge University Press, 2007, §9.5.2, Definition 9.28 (weak monotonicity).
* I. Ashlagi, M. Braverman, A. Hassidim, and D. Monderer, "Monotonicity and implementability",
  *Econometrica* 78(5) (2010), 1749–1772, p. 1752, equations (2)–(3). For a deterministic
  outcome the inner product with the allocation vector evaluates the valuation at that outcome.
-/

namespace MathlibExt.GameTheory.MechanismDesign.SocialChoiceMonotonicity

variable {ι A : Type*} [DecidableEq ι] {V : ι → Set (A → ℝ)}

/-- A social choice rule is weakly monotone if, after a unilateral change of report, the
new report's gain from the outcome change is at least the old report's gain. -/
def IsWeaklyMonotone (f : (∀ i, V i) → A) : Prop :=
  ∀ i (v : ∀ j, V j) (r : V i),
    (v i).val (f (Function.update v i r)) - (v i).val (f v) ≤
      r.val (f (Function.update v i r)) - r.val (f v)

/-- A social choice rule is cyclically monotone if, for each finite cycle of one agent's
reports, the gains from the successive outcome changes sum to a nonnegative number.
Each gain is measured by the report at the end of its step, with the other reports fixed.
The finite sequence has `n` steps and includes the repeated endpoint. -/
def IsCyclicallyMonotone (f : (∀ i, V i) → A) : Prop :=
  ∀ i (v : ∀ j, V j) (n : ℕ) (c : Fin (n + 1) → V i), c (Fin.last n) = c 0 →
    0 ≤ ∑ k : Fin n,
      ((c k.succ).val (f (Function.update v i (c k.succ))) -
        (c k.succ).val (f (Function.update v i (c k.castSucc))))

/-- The cycle from the original report to the alternative report and back shows that
cyclic monotonicity implies weak monotonicity. -/
theorem IsCyclicallyMonotone.isWeaklyMonotone {f : (∀ i, V i) → A}
    (h : IsCyclicallyMonotone f) : IsWeaklyMonotone f := by
  intro i v r
  let c : Fin 3 → V i := fun j ↦ if j = 1 then r else v i
  have hc := h i v 2 c (by rfl)
  rw [Fin.sum_univ_two] at hc
  change 0 ≤
    (r.val (f (Function.update v i r)) - r.val (f (Function.update v i (v i)))) +
    ((v i).val (f (Function.update v i (v i))) - (v i).val (f (Function.update v i r))) at hc
  rw [Function.update_eq_self] at hc
  linarith only [hc]

end MathlibExt.GameTheory.MechanismDesign.SocialChoiceMonotonicity
