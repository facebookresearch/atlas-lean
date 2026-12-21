/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
# Cumulative Elliott–Halberstam conjecture

Records the cumulative Elliott–Halberstam conjecture for $\psi(x; q, a)$ (optimization constant
`66a`, asserting that every $\vartheta \in (0, 1)$ is an admissible level of distribution, so
$C_{66} = 1$). This is distinct from the dyadic Polymath8b predicate in
`MathlibExt.NumberTheory.PrimeGapBoundsHypothesesDefs`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ElliottHalberstamConjectureWanted

/-- **Chebyshev function in arithmetic progressions.** For a real number $x$ and natural numbers
$q, a$, `psiAP x q a` is the sum $\psi(x; q, a) = \sum_{1 \le n \le \lfloor x \rfloor,\ n \equiv
a \pmod q} \Lambda(n)$
of the von Mangoldt function (`ArithmeticFunction.vonMangoldt`) over positive integers up to
$\lfloor x \rfloor$ congruent to $a$ modulo $q$. -/
noncomputable def psiAP (x : ℝ) (q a : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % q = a % q),
    ArithmeticFunction.vonMangoldt n

/-- **Maximum $\psi$-discrepancy modulo $q$.** For a real number $x$ and a positive integer $q$,
`maxPsiAPError x q` is $\max_{(a, q) = 1} |\psi(x; q, a) - x / \varphi(q)|$, taken over the
finite nonempty set of residues $a \in \{0, \dots, q - 1\}$ coprime to $q$ (with
$\varphi(q) =$ `Nat.totient q`). -/
noncomputable def maxPsiAPError (x : ℝ) (q : ℕ) : ℝ :=
  sSup ((fun a : ℕ => |psiAP x q a - x / (Nat.totient q : ℝ)|) ''
    {a : ℕ | a < q ∧ Nat.Coprime a q})

/-- **Cumulative Elliott–Halberstam conjecture.** Every real $\vartheta \in (0, 1)$ is an
admissible level of distribution for the primes in arithmetic progressions: for every $A > 0$ there
exist $B \in \mathbb{R}$ and $C > 0$ such that for all sufficiently large $x$ and every
$Q \le x^\vartheta (\log x)^{-B}$,
$$\sum_{1 \le q \le Q} \max_{(a, q) = 1} \left|\psi(x; q, a) - \frac{x}{\varphi(q)}\right| \le
\frac{C x}{(\log x)^A}.$$

This is equivalent to the cumulative level-of-distribution exponent $C_{66}$ equaling $1$. As of
13 December 2026, *Optimization Constants in Mathematics* (constant 66a, commit
`e43a740f04d2439fee8818e1def909ad3f679ae9`) records the Bombieri–Vinogradov lower
bound $C_{66} \ge 1/2$ (Bombieri, 1965; Vinogradov, 1965) as the best unconditional bound over
all moduli $q \le Q$, and the Elliott–Halberstam conjecture $C_{66} = 1$ remains open; this
`theorem_wanted` target neither proves nor assumes it.

Source: E. Bombieri, *On the large sieve*, Mathematika **12** (1965), 201–225,
https://doi.org/10.1112/S0025579300005313; A. I. Vinogradov, *The density hypothesis for Dirichlet
$L$-series*, Izv. Akad. Nauk SSSR Ser. Mat. **29**(4) (1965), 903–934; P. D. T. A. Elliott and
H. Halberstam, *A conjecture in prime number theory*, Symposia Mathematica **IV** (1970), 59–72;
D. Davis, P. Ivanisvili, T. Tao and contributors, *Optimization Constants in Mathematics* (2026),
constant 66a at commit `e43a740f04d2439fee8818e1def909ad3f679ae9`,
https://github.com/teorth/optimizationproblems/blob/e43a740f04d2439fee8818e1def909ad3f679ae9/constants/66a.md. -/
public theorem_wanted elliottHalberstamConjecture (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, ∃ C : ℝ, 0 < C ∧
      ∀ᶠ x : ℝ in Filter.atTop, ∀ Q : ℕ,
        (Q : ℝ) ≤ x ^ θ * (Real.log x) ^ (-B) →
        ∑ q ∈ Finset.Icc 1 Q, maxPsiAPError x q ≤ C * x / (Real.log x) ^ A

end MathlibExt.NumberTheory.ElliottHalberstamConjectureWanted
