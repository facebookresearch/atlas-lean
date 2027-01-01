/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Real.GoldenRatio
import MathlibExt.NumberTheory.HurwitzGoldenRatio
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # Sharpness of the Hurwitz constant at the conjugate golden ratio -/

namespace MetaMathlibExt
open Real

/-- **Only finitely many rationals improve the Hurwitz constant at the conjugate golden ratio.**
Put $\alpha=(1-\sqrt5)/2$. For any $0<C<1/\sqrt5$, only finitely many reduced rationals $p/q$
satisfy $|\alpha-p/q|<C/q^2$, with positive denominator $q$.

Source: [P. L. Clark, *Supplementary Lecture Notes on Elliptic Curves*
(§14.1, Theorem 14.2(c), p. 80)][clark8430elliptic]. -/
public theorem hurwitz_conjugate_golden_finite_improvements (C : ℝ) (hC : 0 < C)
    (hsmall : C < 1 / √5) : {r : ℚ | |goldenConj - r| < C / (r.den : ℝ)^2}.Finite := by
  -- Corollary of `Real.finite_goldenRatio_approximants` with `c = 1 / C`: the reduced
  -- rational `p / q` goes to the pair `(q - p, q)`, and `φ - (q - p) / q = -(ψ - p / q)`.
  have hc : √5 < 1 / C := (lt_one_div hC (by positivity)).mp hsmall
  let f (r : ℚ) : ℤ × ℤ := ((r.den : ℤ) - r.num, r.den)
  have hf : Function.Injective f := fun r s h ↦ by
    simp only [f, Prod.mk.injEq] at h
    have hd : r.den = s.den := by exact_mod_cast h.2
    exact Rat.ext (by omega) hd
  refine ((finite_goldenRatio_approximants hc).preimage hf.injOn).subset fun r hr ↦ ?_
  have den : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have e : goldenRatio - (((r.den : ℤ) - r.num : ℤ) : ℝ) / ((r.den : ℤ) : ℝ) =
      -(goldenConj - r) := by
    rw [Rat.cast_def]; push_cast
    rw [sub_div, div_self den.ne']; linear_combination goldenRatio_add_goldenConj
  have hb : 1 / (1 / C * (r.den : ℝ) ^ 2) = C / (r.den : ℝ) ^ 2 := by field_simp
  refine ⟨show (0 : ℤ) < r.den by exact_mod_cast r.den_pos, ?_⟩
  change |goldenRatio - (((r.den : ℤ) - r.num : ℤ) : ℝ) / ((r.den : ℤ) : ℝ)| <
    1 / (1 / C * ((r.den : ℤ) : ℝ) ^ 2)
  rw [e, abs_neg, Int.cast_natCast, hb]; exact hr

end MetaMathlibExt
