/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# A nonzero constant composite has a constant outer polynomial
-/

public section

namespace Polynomial

/-- **A nonzero constant composite has constant outer polynomial.** Let $K$ be a field and let
$h \in K[x]$ be nonconstant. If $b \in K[T]$ and the composite $b(h)$, `b.comp h`, is the
nonzero constant $c$, then $b$ is a nonzero constant $d$.

Source: the ATLAS roadmap page *A nonzero constant composite has constant outer polynomial*,
after [Robert M. Beals, Joseph L. Wetherell and Michael E. Zieve, *Polynomials with a common
composite*, *Israel Journal of Mathematics* **174** (2009), 93–117][beals2009polynomials]
(not read; unverified); read in arXiv:0707.1552v2, whose numbering and pages are used: first
proof of Theorem 3.1, §3, p. 4, second paragraph, the deduction that $b$ is constant from
$\deg(b \circ h) = 0$. -/
theorem exists_ne_zero_eq_C_of_comp_eq_C {K : Type*} [Field K] {b h : K[X]}
    (hh : 0 < h.natDegree) {c : K} (hc : c ≠ 0) (hbh : b.comp h = C c) :
    ∃ d : K, d ≠ 0 ∧ b = C d := by
  have hdeg : b.natDegree * h.natDegree = 0 := by
    rw [← natDegree_comp, hbh, natDegree_C]
  have hb : b.natDegree = 0 := (mul_eq_zero.mp hdeg).resolve_right hh.ne'
  refine ⟨b.coeff 0, fun h0 => hc ?_, eq_C_of_natDegree_eq_zero hb⟩
  have hb0 : b = 0 := by rw [eq_C_of_natDegree_eq_zero hb, h0, C_0]
  rw [hb0, zero_comp] at hbh
  exact C_eq_zero.mp hbh.symm

end Polynomial
