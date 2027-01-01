/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.MvPolynomial.Stable

/-! # Testing stability on lines of strictly positive direction -/

namespace UpperLine

/-- **Testing stability on lines of strictly positive direction.** Let $n \in \mathbb{N}$ and let
$p$ be a complex polynomial in $n$ variables. Then $p$ is nonzero whenever all coordinates have
positive imaginary part if and only if, for every $a,v \in \mathbb R^n$ with $v_j > 0$ for
all $j$, the polynomial $t \mapsto p(a + vt)$ is not identically zero and has no zero with
$\operatorname{Im} t > 0$. The cited lemma takes $n \ge 1$; the equivalence also holds at
$n = 0$ (where both sides say the constant polynomial $p$ is nonzero).

Source: [Julius Borcea and Petter Brändén, *Multivariate Pólya-Schur classification problems
in the Weyl algebra* (arXiv:math/0606360v6, 2009,
§2, Lemma 2.1, p. 8)][borcea2009multivariatev6] (not read; unverified). -/
public theorem test {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    p.IsStable ↔ ∀ a v : Fin n → ℝ, (∀ j, 0 < v j) →
      let q : Polynomial ℂ := MvPolynomial.aeval
        (fun j => Polynomial.C (a j : ℂ) + Polynomial.C (v j : ℂ) * Polynomial.X) p
      q ≠ 0 ∧ ∀ t : ℂ, 0 < t.im → q.eval t ≠ 0 := by
  constructor
  · intro hp a v hv q
    have h (t : ℂ) (ht : 0 < t.im) : q.eval t ≠ 0 := by
      unfold q
      rw [← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply]
      apply hp
      intro j
      simpa using mul_pos (hv j) ht
    refine ⟨?_, h⟩
    intro hzero
    exact h Complex.I (by simp) (by rw [hzero, Polynomial.eval_zero])
  · intro h z hz
    have hI := (h (fun j => (z j).re) (fun j => (z j).im) hz).2 Complex.I (by simp)
    rw [← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply] at hI
    simpa using hI

end UpperLine
