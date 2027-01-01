/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.ComputerScience.AjtaiRelaxedBinding
public import Mathlib.Algebra.Field.ZMod

/-!
# Short elements are invertible in partially splitting cyclotomic rings

For powers of two `d ≥ κ > 1` and a prime `q ≡ 2κ + 1 (mod 4κ)`, the polynomial `X^d + 1`
factors over `ZMod q` into `κ` irreducible polynomials of degree `d / κ`, every nonzero element
of `(ZMod q)[X]/(X^d + 1)` whose centered coefficients all have absolute value below
`q^(1/κ) / √κ` is a unit, and a finite set whose differences are all that short is a strong
sampling set.

## References

* [Vadim Lyubashevsky, Gregor Seiler, "Short, Invertible Elements in Partially Splitting
  Cyclotomic Rings and Applications to Lattice-Based Zero-Knowledge Proofs", EUROCRYPT (2018),
  version of February 16, 2018][lyubashevsky2018short]
-/

public section

open Polynomial UniqueFactorizationMonoid

namespace Cslib.Crypto.Protocols.LatticeFolding

/-- **Short elements are invertible in partially splitting cyclotomic rings.** Let $d = 2^j$ and
$\kappa = 2^k$ be powers of two with $d \ge \kappa > 1$, and let $q$ be a prime with
$q \equiv 2\kappa + 1 \pmod{4\kappa}$. Let $R_q = \mathbb{Z}_q[X]/(X^d + 1)$, where
$\mathbb{Z}_q$ is the field of integers modulo $q$. For $y \in R_q$, write $\|y\|_\infty$ for the
largest absolute value of the coefficients of the representative of $y$ of degree less than $d$,
each coefficient taken as the congruent integer of least absolute value, which lies in
$[-(q-1)/2, (q-1)/2]$ as $q$ is odd. Then:

* $X^d + 1$ factors over $\mathbb{Z}_q$ into exactly $\kappa$ irreducible polynomials of degree
  $d/\kappa$: its monic irreducible factors, counted with multiplicity, are $\kappa$ in number
  and each has degree $d/\kappa$;
* every nonzero $y \in R_q$ with $\|y\|_\infty < q^{1/\kappa}/\sqrt{\kappa}$ is a unit of $R_q$;
* every finite set $C \subseteq R_q$ with $\|a - b\|_\infty < q^{1/\kappa}/\sqrt{\kappa}$ for all
  $a, b \in C$ is a strong sampling set: $a - b$ is a unit of $R_q$ for all distinct
  $a, b \in C$.

Here $q^{1/\kappa}$ is the real power, $\sqrt{\kappa}$ the real square root, and $d/\kappa$ is
exact since $\kappa$ divides $d$.

Source: [Vadim Lyubashevsky, Gregor Seiler, "Short, Invertible Elements in Partially Splitting
Cyclotomic Rings and Applications to Lattice-Based Zero-Knowledge Proofs", EUROCRYPT (2018),
version of February 16, 2018][lyubashevsky2018short]: Corollary 1.2 (Section 1.2, p. 5, proved at
the end of Section 3.2, p. 14) states the first two clauses, with the norm of Section 2.4
(p. 10). The source does not state the third clause; it applies the second directly to a
difference of challenges in Section 1.2, right after Corollary 1.2 (p. 5). Section 3.3
(pp. 14–15), on challenge sets built case by case so that their nonzero differences are
invertible, is related context. -/
public theorem_wanted partialSplitting_and_isUnit_of_short {j k : ℕ} (hkj : 2 ^ k ≤ 2 ^ j)
    (hk : 1 < 2 ^ k) {q : ℕ} [Fact q.Prime] (hq : q ≡ 2 * 2 ^ k + 1 [MOD 4 * 2 ^ k]) :
    ((normalizedFactors (X ^ (2 ^ j) + 1 : (ZMod q)[X])).card = 2 ^ k ∧
      ∀ g ∈ normalizedFactors (X ^ (2 ^ j) + 1 : (ZMod q)[X]), g.natDegree = 2 ^ j / 2 ^ k) ∧
    (∀ y : AjtaiRing q j, y ≠ 0 →
      AdjoinRoot.coeffSupNorm (ajtaiMonic j) (ajtaiLift y) <
        (q : ℝ) ^ ((1 : ℝ) / 2 ^ k) / √(2 ^ k) → IsUnit y) ∧
    ∀ C : Finset (AjtaiRing q j),
      (∀ a ∈ C, ∀ b ∈ C, AdjoinRoot.coeffSupNorm (ajtaiMonic j) (ajtaiLift (a - b)) <
        (q : ℝ) ^ ((1 : ℝ) / 2 ^ k) / √(2 ^ k)) →
      IsStrongSamplingSet C

end Cslib.Crypto.Protocols.LatticeFolding
