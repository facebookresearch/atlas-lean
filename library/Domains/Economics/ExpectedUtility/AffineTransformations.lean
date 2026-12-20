/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.ExpectedUtility.VonNeumannMorgenstern
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Expected utility under affine and increasing transformations

For any finite outcome type, if `u` represents a preference over lotteries by expected utility,
so does `a * u + b` for any positive real `a` and any real `b`. Strict increase alone does not
suffice: cubing the utilities `0, 1, 2` breaks the tie between a fair lottery on the outer
outcomes and the sure middle outcome.

## References

* Ariel Rubinstein, *Lecture Notes in Microeconomic Theory*, Princeton University Press (2006),
  Lecture 8, “The Uniqueness of vNM Utilities”, p. 93. The cubic example is from the ATLAS page
  “Expected utility is preserved by positive affine but not by all increasing transformations”.
-/

namespace MathlibExt.Economics.ExpectedUtility

open Convexity

/-- **Positive affine invariance and a cubic counterexample.** Let `u : X → ℝ` represent a
relation `R` on lotteries over a finite outcome type `X` by `R p q ↔ E_q[u] ≤ E_p[u]`.
For every `a > 0` and real `b`, `a * u + b` represents the same relation, and on every lottery
`p` its expected utility is `a * E_p[u] + b`. No nonemptiness or nondegeneracy is assumed;
there are no lotteries on an empty outcome type. See Ariel Rubinstein, *Lecture Notes in
Microeconomic Theory* (2006), Lecture 8, “The Uniqueness of vNM Utilities”, p. 93.

In the ATLAS page's counterexample, the outcomes `0, 1, 2` of `Fin 3` have utilities `0, 1, 2`.
The equal mixture `p` of outcomes `0` and `2` and the sure outcome `q` at `1` both have expected
utility `1`. The strictly increasing, non-affine map `f(t) = t ^ 3` gives expected utilities
`4` and `1`, respectively, so `f ∘ u` does not represent the preference induced by `u`. -/
public theorem expectedUtility_affine_invariance_and_cubic_counterexample :
    (∀ {X : Type*} [Fintype X] {R : StdSimplex ℝ X → StdSimplex ℝ X → Prop} {u : X → ℝ},
      IsExpectedUtilityRepresentation R u → ∀ {a : ℝ}, 0 < a → ∀ b : ℝ,
        IsExpectedUtilityRepresentation R (fun x => a * u x + b) ∧
        ∀ p, expectedUtility (fun x => a * u x + b) p = a * expectedUtility u p + b) ∧
    (let u : Fin 3 → ℝ := ![0, 1, 2]
     let f : ℝ → ℝ := fun t => t ^ 3
     let p : StdSimplex ℝ (Fin 3) := mix (1 / 2) (by norm_num) (by norm_num)
       (StdSimplex.single 0) (StdSimplex.single 2)
     let q : StdSimplex ℝ (Fin 3) := StdSimplex.single 1
     StrictMono f ∧ (¬ ∃ a b : ℝ, ∀ t, f t = a * t + b) ∧
       expectedUtility u p = 1 ∧ expectedUtility u q = 1 ∧
       expectedUtility (f ∘ u) p = 4 ∧ expectedUtility (f ∘ u) q = 1 ∧
       ¬ IsExpectedUtilityRepresentation (fun r s => expectedUtility u s ≤ expectedUtility u r)
         (f ∘ u)) := by
  constructor
  · intro X _ R u hu a ha b
    have affine (p : StdSimplex ℝ X) :
        expectedUtility (fun x => a * u x + b) p = a * expectedUtility u p + b := by
      unfold expectedUtility
      calc
        ∑ x, p.weights x * (a * u x + b)
            = (∑ x, a * (p.weights x * u x)) + ∑ x, p.weights x * b := by
          simp only [mul_add, mul_left_comm (p.weights _) a, Finset.sum_add_distrib]
        _ = a * (∑ x, p.weights x * u x) + b := by
          rw [← Finset.mul_sum, ← Finset.sum_mul, p.total_of_fintype, one_mul]
    refine ⟨?_, affine⟩
    intro p q
    rw [hu p q, affine p, affine q, add_le_add_iff_right, mul_le_mul_iff_of_pos_left ha]
  · intro u f p q
    have hup : expectedUtility u p = 1 := by
      norm_num [p, u, expectedUtility_mix, expectedUtility_single]
    have huq : expectedUtility u q = 1 := by
      norm_num [q, u, expectedUtility_single]
    have hfp : expectedUtility (f ∘ u) p = 4 := by
      norm_num [p, u, f, expectedUtility_mix, expectedUtility_single]
    have hfq : expectedUtility (f ∘ u) q = 1 := by
      norm_num [q, u, f, expectedUtility_single]
    refine ⟨(show Odd (3 : ℕ) by decide).strictMono_pow, ?_, hup, huq, hfp, hfq, ?_⟩
    · rintro ⟨a, b, h⟩
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      norm_num [f] at h0 h1 h2
      linarith
    · intro h
      have htie : expectedUtility u p ≤ expectedUtility u q := by rw [hup, huq]
      have hqp := (h q p).mp htie
      rw [hfp, hfq] at hqp
      norm_num at hqp

end MathlibExt.Economics.ExpectedUtility
