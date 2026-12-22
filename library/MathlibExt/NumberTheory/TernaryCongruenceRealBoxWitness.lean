/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import MathlibExt.NumberTheory.GeometryOfNumbers.MixedModulusBox
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! # A nonzero ternary congruence solution in a closed box -/

namespace MetaMathlibExt

/-- **A box of sufficient size contains a nonzero solution of a ternary linear congruence.**
Let $m$ be a positive integer and $a,b,c$ integer coefficients. If three positive real bounds
$u,v,w$ satisfy $uvw\ge m$, some nonzero integer triple $(x,y,z)$ satisfies
$ax+by+cz\equiv0\pmod m$ and $|x|\le u$, $|y|\le v$, $|z|\le w$.

Source: P. L. Clark, [*Quadratic Forms over Global Fields*](https://web.archive.org/web/20210107203231id_/http://math.uga.edu/~pete/qforms-global.pdf),
§2.4, Lemma 13, p. 7. Its proof is assigned as an exercise; here it is derived from
`Int.exists_vector_mixed_congruence_box`. -/
public theorem ternary_congruence_real_box_witness (m : ℕ) (hm : 0 < m) (a b c : ℤ)
    (u v w : ℝ) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (h : m ≤ u * v * w) :
    ∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ (m : ℤ) ∣ a*x+b*y+c*z ∧
      |(x : ℝ)| ≤ u ∧ |(y : ℝ)| ≤ v ∧ |(z : ℝ)| ≤ w := by
  obtain ⟨x,hx,hd,hb,-⟩ := Int.exists_vector_mixed_congruence_box (fun (_ : Fin 1) => ![a,b,c])
    (fun _ => m) (fun _ => hm) ![u,v,w] (fun j => by fin_cases j <;> assumption) 0
    (by simpa [Fin.prod_univ_three,mul_assoc] using h)
  refine ⟨x 0,x 1,x 2,?_,by simpa [Fin.sum_univ_three] using hd 0,hb 0,hb 1,hb 2⟩
  by_contra! H; apply hx; funext j; fin_cases j <;> simp [H.1,H.2.1,H.2.2]

end MetaMathlibExt
