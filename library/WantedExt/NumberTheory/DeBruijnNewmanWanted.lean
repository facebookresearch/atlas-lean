/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.DeBruijnNewman

@[expose] public section

namespace MathlibExt.NumberTheory.DeBruijnNewmanWanted

open MathlibExt.NumberTheory.DeBruijnNewman

/-!
# Catalogue bounds for the de Bruijn--Newman constant

The published endpoint bounds from Optimization Problems record 21a, in
their atomic zero-reality form against `H` and `ZerosAllReal`. The 2026
certified record rows (`0.1965`, `0.1875`) are recorded in the Sources
entry and omitted here. Newman's threshold theorem, which converts
these into bounds on `deBruijnNewmanConstant`, is not formalized.
-/

/-- **Nonreal zeros of the de Bruijn–Newman deformation at negative times.** For every real
$\lambda < 0$, not every zero of the de Bruijn–Newman deformation $H_\lambda$ is real: there is
a complex $z$ with $H_\lambda(z) = 0$ and nonzero imaginary part.

Source: Rodgers and Tao, *The de Bruijn--Newman constant is
non-negative*, Forum Math. Pi 8 (2020): at every negative deformation
time, `H` has a nonreal zero. Known literature result; its proof is
not supplied here. -/
theorem_wanted rodgersTaoNegativeTime_wanted :
    ∀ lam : ℝ, lam < 0 → ¬ ZerosAllReal lam

/-- **All zeros of the de Bruijn–Newman deformation are real at time 1/5.** Every zero of the
de Bruijn–Newman deformation $H_{1/5}$ is real: every complex $z$ with $H_{1/5}(z) = 0$ has
imaginary part $0$.

Source: Platt and Trudgian, *The Riemann hypothesis is true up to
3·10¹²*, Bull. Lond. Math. Soc. 53 (2021), via the Polymath15
criterion: at time `1 / 5` all zeros of `H` are real (catalogue upper
bound `0.2`). Known literature result; its proof and computation are
not supplied here. -/
theorem_wanted plattTrudgianUpperBound_wanted :
    ZerosAllReal (1 / 5 : ℝ)

/-- **All zeros of the de Bruijn–Newman deformation are real at time zero.** Every complex zero
$z$ of $H_0(z) = \int_0^\infty \Phi(u) \cos(zu)\,du$ has imaginary part $0$ (`ZerosAllReal 0`).

Stating `ZerosAllReal 0` follows the atomic zero-reality form of this module and avoids the
totalized `Real.sInf ∅ = 0` convention on `deBruijnNewmanConstant`. Classically, Newman's
real-zero ray theorem identifies `ZerosAllReal 0` with $\Lambda \le 0$, identifying $H_0$ with the
completed Riemann $\xi$-function makes it equivalent to the Riemann Hypothesis, and combining it
with Rodgers and Tao's theorem ($\Lambda \ge 0$, recorded separately as the wanted target
`rodgersTaoNegativeTime_wanted` rather than proved here) yields $\Lambda = 0$.

As of 13 December 2026, *Optimization Constants in Mathematics* (constant 21a, commit
`e43a740f04d2439fee8818e1def909ad3f679ae9`) records $0.2$ (Platt and Trudgian,
2021) as the best refereed upper bound and notes Levent Alpöge's unrefereed claimed Lean 4
formalization of Mathlib's `RiemannHypothesis` (20 November 2026), together with kernel-check
reports on that external `RiemannHypothesis` development by the Lean FRO and Mathlib Initiative
(21 November 2026) and A. Sutherland (updated 27 November 2026). This `theorem_wanted` target
neither proves nor assumes the statement.

Source: C. M. Newman, *Fourier transforms with only real zeros*, Proc. Amer. Math. Soc. **61**(2)
(1976), 245–251; B. Rodgers and T. Tao, *The de Bruijn–Newman constant is non-negative*, Forum
Math. Pi **8** (2020), e6, arXiv:1801.05914; D. Platt and T. Trudgian, *The Riemann hypothesis is
true up to $3 \cdot 10^{12}$*, Bull. Lond. Math. Soc. **53**(3) (2021), 792–797,
arXiv:2004.09765; L. Alpöge, announcement of a Lean formalization of the Riemann hypothesis
(20 November 2026), https://alpo.ge/remark.pdf; Lean FRO and Mathlib Initiative, *Lean
verification of the Riemann Hypothesis* (21 November 2026),
https://leanprover-community.github.io/blog/posts/riemann-hypothesis/; A. Sutherland, *RH Lean
proof: verification files* (updated 27 November 2026), https://math.mit.edu/~drew/grh/; D. Davis,
P. Ivanisvili, T. Tao and contributors, *Optimization Constants in Mathematics* (2026), constant
21a at commit `e43a740f04d2439fee8818e1def909ad3f679ae9`,
https://github.com/teorth/optimizationproblems/blob/e43a740f04d2439fee8818e1def909ad3f679ae9/constants/21a.md. -/
public theorem_wanted deBruijnNewmanConjecture_zero_allReal :
    ZerosAllReal (0 : ℝ)

end MathlibExt.NumberTheory.DeBruijnNewmanWanted
