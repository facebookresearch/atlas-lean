/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Popa–Tao conjecture for commutators close to the identity

Records the conjecture that on every infinite-dimensional complex Hilbert space $H$, the identity
operator can be approximated to error $\varepsilon$ by commutators $[D, X] = DX - XD$ with
$\|D\| \|X\| = O_\delta((\log(1/\varepsilon))^{1 + \delta})$ for every $\delta > 0$
(optimization constant `85a`, equivalent to $C_{85} = 1$ given Popa's lower bound).
-/

@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.CommutatorsCloseToIdentityWanted

/-- **Popa–Tao exponent-one conjecture for commutators close to the identity.** Let $H$ be an
infinite-dimensional complex Hilbert space (`¬ Module.Finite ℂ H`, universe-polymorphic). For
every $\delta > 0$, there exists $C > 0$ such that for every $\varepsilon \in (0, 1/2]$, there
exist bounded linear operators $D, X \in B(H)$ (`H →L[ℂ] H`) satisfying
$\|DX - XD - 1\| \le \varepsilon$ and $\|D\| \|X\| \le C (\log(1/\varepsilon))^{1 + \delta}$.

Writing $m_H(\varepsilon) = \inf \{\|D\| \|X\| : \|DX - XD - 1\| \le \varepsilon\}$ and
$C_{85} = \limsup_{\varepsilon \to 0^+} (\log m_H(\varepsilon)) / (\log \log(1/\varepsilon))$,
Popa's quantitative Wintner–Wielandt lower bound $m_H(\varepsilon) \ge \frac{1}{2}
\log(1/\varepsilon)$
gives $C_{85} \ge 1$, so this statement for all $\delta > 0$ is equivalent to $C_{85} = 1$
(raised by Popa, 1982, Remark 2.9, and reiterated by Tao, 2019). The infinite-dimensionality
hypothesis is essential because on any nonzero finite-dimensional space every commutator has trace
$0$ and therefore $\|[D, X] - 1\| \ge 1$. As of 13 December 2026, *Optimization Constants in
Mathematics* (constant 85a, commit `e43a740f04d2439fee8818e1def909ad3f679ae9`) records
the published upper bound $5$ (Tao, 2019) and 2026 unrefereed notes and preprints down to $4$,
$3$, and $2$, while $C_{85} = 1$ remains open; this `theorem_wanted` target neither proves nor
assumes it.

Source: A. Brown and C. Pearcy, *Structure of commutators of operators*, Ann. of Math. **82**
(1965), 112–127; S. Popa, *On commutators in properly infinite $W^*$-algebras*, Operator Theory:
Adv. Appl. **6**, Birkhäuser (1982), 195–207; T. Tao, *Commutators close to the identity*,
J. Operator Theory **82**(2) (2019), 369–382, arXiv:1805.11131; D. Davis, P. Ivanisvili, T. Tao
and contributors, *Optimization Constants in Mathematics* (2026), constant 85a at commit
`e43a740f04d2439fee8818e1def909ad3f679ae9`,
https://github.com/teorth/optimizationproblems/blob/e43a740f04d2439fee8818e1def909ad3f679ae9/constants/85a.md. -/
public theorem_wanted commutatorCloseToIdentityExponent_eq_one
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hinf : ¬ Module.Finite ℂ H) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      ∃ D X : H →L[ℂ] H,
        ‖D * X - X * D - 1‖ ≤ ε ∧
        ‖D‖ * ‖X‖ ≤ C * (Real.log (1 / ε)) ^ (1 + δ)

end MathlibExt.Analysis.InnerProductSpace.CommutatorsCloseToIdentityWanted
