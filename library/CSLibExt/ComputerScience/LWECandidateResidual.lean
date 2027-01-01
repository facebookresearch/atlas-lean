/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Defs
public import MathlibExt.Probability.FiniteProbability

/-!
# Residual spread for an LWE secret candidate

For LWE samples `(A, b)` with rows `a_i` of `A`, the residual of a candidate secret `s'` on row
`i` is `b i - a_i ⬝ᵥ s'` in `ZMod q`. A candidate is checked by the sample standard deviation of
integer representatives of its residuals, with the divisor `N - 1` for `N` samples.

## Main definitions

* `RestrictedSecret.candidateResidual`: the residuals `b - A *ᵥ s'` of a candidate.
* `RestrictedSecret.residualSpread`: the sample standard deviation of integer residuals.

## References

* [E. Wenger, M. Chen, F. Charton and K. Lauter, *SALSA: Attacking Lattice Cryptography with
  Transformers* (§§4.1 and 4.4, pp. 5–6)][wenger2022salsa]
* [C. Li, J. Sotáková, E. Wenger, M. Malhou, E. Garcelon, F. Charton and K. Lauter, *Salsa
  Picante: a machine learning attack on LWE with binary secrets* (§4.3, p. 7, and Appendix A.2,
  p. 15)][li2023salsapicante]
-/

public section

namespace Cslib.Crypto.PublicKey.Assumptions.RestrictedSecret

open MathlibExt.Probability.FiniteProbability
open scoped Matrix

/-- **Residuals of an LWE secret candidate.** For LWE samples given by a matrix
$A \in \mathbb Z_q^{m \times n}$ with rows $a_i$ and a vector $b \in \mathbb Z_q^m$, as in the
samples `(A, A *ᵥ s + e)` of `Cslib.Crypto.PublicKey.Assumptions.RestrictedSecret.secretLaw`,
the residual of a candidate $s' \in \mathbb Z_q^n$ on row $i$ is $R_i = b_i - a_i \cdot s'$ in
$\mathbb Z_q$, so the residual vector is $b - A s'$.
Rows are numbered from $0$. This is the sign of SALSA §4.1 and of SALSA PICANTE Appendix A.2;
SALSA §4.4 and SALSA PICANTE §4.3 use $-R_i$ instead.

Source: [E. Wenger, M. Chen, F. Charton and K. Lauter, *SALSA: Attacking Lattice Cryptography with
Transformers* (§4.1, p. 5, and §4.4, p. 6)][wenger2022salsa], and [C. Li, J. Sotáková, E. Wenger,
M. Malhou, E. Garcelon, F. Charton and K. Lauter, *Salsa Picante: a machine learning attack on LWE
with binary secrets* (§4.3, p. 7, and Appendix A.2, p. 15)][li2023salsapicante]. -/
def candidateResidual {n m q : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod q)) (b : Fin m → ZMod q)
    (s' : Fin n → ZMod q) : Fin m → ZMod q :=
  b - A *ᵥ s'

/-- The residual on row `i` is `b i - A i ⬝ᵥ s'`, with `A i` the `i`-th row of `A`. -/
theorem candidateResidual_apply {n m q : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod q))
    (b : Fin m → ZMod q) (s' : Fin n → ZMod q) (i : Fin m) :
    candidateResidual A b s' i = b i - A i ⬝ᵥ s' := by
  rw [candidateResidual, Pi.sub_apply]
  rfl

/-- **Residual spread.** For integers $r_0, \dots, r_{N-1}$, such as integer representatives of the
residuals `candidateResidual A b s'` of a candidate, the verification statistic is their sample
standard deviation
$$\sigma_{\mathrm{emp}} = \sqrt{\frac{1}{N-1} \sum_{i} (r_i - \bar r)^2},
\qquad \bar r = \frac{1}{N} \sum_i r_i,$$
the square root of `sampleVarUnbiased`; it is meant for $N \ge 2$ samples. SALSA PICANTE takes the
original $N = 4n$ samples and does not say which integer representatives to use.

Source: [C. Li, J. Sotáková, E. Wenger, M. Malhou, E. Garcelon, F. Charton and K. Lauter, *Salsa
Picante: a machine learning attack on LWE with binary secrets* (Appendix A.2,
p. 15)][li2023salsapicante], and, for verification by the spread of the residuals, [E. Wenger,
M. Chen, F. Charton and K. Lauter, *SALSA: Attacking Lattice Cryptography with Transformers* (§4.4,
p. 6)][wenger2022salsa]. -/
noncomputable def residualSpread {N : ℕ} (r : Fin N → ℤ) : ℝ :=
  Real.sqrt (sampleVarUnbiased fun i => (r i : ℝ))

/-- The residual spread as the explicit formula
`√((∑ i, (r i - (∑ j, r j) / N) ^ 2) / (N - 1))`. -/
theorem residualSpread_eq {N : ℕ} (r : Fin N → ℤ) :
    residualSpread r =
      Real.sqrt ((∑ i, ((r i : ℝ) - (∑ j, (r j : ℝ)) / N) ^ 2) / ((N : ℝ) - 1)) := by
  rw [residualSpread, sampleVarUnbiased_eq_sum_div, sampleMean_eq_sum_div, Fintype.card_fin]

end Cslib.Crypto.PublicKey.Assumptions.RestrictedSecret
