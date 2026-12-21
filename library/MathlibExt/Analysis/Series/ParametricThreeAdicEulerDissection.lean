/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Series.ParametricTwoAdicEulerDissection

/-!
# Parametric three-adic dissection of the Euler product

At level `j`, write `r = q ^ (3 ^ j)`. The positive indices `3k + 1` and `3k + 2`,
with `k` starting at zero, give the two numerator products. The multiples `3k + 3`
give the Euler product at the next level. The general dissection uses summable
logarithms, so the products are unconditional even for negative `p`.
-/

namespace MetaMathlibExt

/-- **Parametric $3$-adic dissection of the Euler function.** For real numbers $x$ and $y$ with
$0 < y < 1$ write $(x; y)_\infty = \prod_{k \ge 0} (1 - x y^k)$. For all real numbers $q$ and $p$
with $0 < q < 1$,
$\prod_{j \ge 0} \bigl((q^{3^j}; q^{3^{j+1}})_\infty\, (q^{2 \cdot 3^j}; q^{3^{j+1}})_\infty /
(q^{3^{j+1}}; q^{3^{j+1}})_\infty^{\,p - 1}\bigr)^{p^j} = (q; q)_\infty$.

Source: Christophe Vignat and Michael Milgram, *Curious Multisection Identities by
Index Factorization*, Journal of Integer Sequences 27 (2024), Article 24.5.5,
Proposition 19, third display, real case (`jis-2024-24.5.5-prop-19`). -/
public theorem tprod_qPochhammer_threeAdic_parametric (q p : ℝ) (hq₀ : 0 < q)
    (hq₁ : q < 1) :
    ∏' j : ℕ, ((∏' k : ℕ, (1 - q ^ 3 ^ j * (q ^ 3 ^ (j + 1)) ^ k))
        * (∏' k : ℕ, (1 - q ^ (2 * 3 ^ j) * (q ^ 3 ^ (j + 1)) ^ k))
        / (∏' k : ℕ, (1 - q ^ 3 ^ (j + 1) * (q ^ 3 ^ (j + 1)) ^ k)) ^ (p - 1)) ^ (p ^ j)
      = ∏' k : ℕ, (1 - q * q ^ k) := by
  simpa only [show 3 - 1 = (1 + 1 : ℕ) by decide, Finset.prod_range_succ, Finset.prod_range_zero,
    one_mul, zero_add] using tprod_qPochhammer_baseAdic_parametric 3 (by decide) q p hq₀ hq₁

end MetaMathlibExt
