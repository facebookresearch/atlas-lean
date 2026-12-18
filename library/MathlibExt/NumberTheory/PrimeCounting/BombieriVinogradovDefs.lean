/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.NumberTheory.PrimeCounting.ResidueClassPsi

/-!
# Bombieri–Vinogradov theorem: definitions

The residue-class error terms of Chebyshev's function and the Bombieri–Vinogradov sum used by the
statement of the Bombieri–Vinogradov theorem, and that statement as a proposition,
`BombieriVinogradovBound`.
-/

@[expose] public section

namespace MetaMathlibExt.NumberTheory.PrimeCounting

/-- **Residue-class error of Chebyshev's function.** For natural numbers $y$, $q$ and $a$, the
residue-class error is $E(y; q, a) = \left|\psi(y; q, a) - y/\varphi(q)\right|$, where
$\psi(y; q, a)$ is Chebyshev's function in the residue class of $a$ modulo $q$ and $\varphi$ is
Euler's totient function.

Source: S. Baier and L. Zhao, *Bombieri-Vinogradov Type Theorem for Sparse Sets
of Moduli*, arXiv:math/0602116, classical theorem display (1.1). -/
public noncomputable def bombieriVinogradovResidueError (y q a : ℕ) : ℝ :=
  |Chebyshev.psiResidueClass (a : ZMod q) (y : ℝ) -
    (y : ℝ) / (Nat.totient q : ℝ)|

open Classical in
/-- **Maximal residue-class error.** For natural numbers $y$ and $q$, $E^{\ast}(y; q)$ is the
maximum of the residue-class error $E(y; q, a)$ over the natural numbers $a < q$ coprime to $q$,
and $0$ if there is no such $a$.

Source: S. Baier and L. Zhao, *Bombieri-Vinogradov Type Theorem for Sparse Sets
of Moduli*, arXiv:math/0602116, inner maximum of display (1.1). -/
public noncomputable def bombieriVinogradovMaxResidueError (y q : ℕ) : ℝ :=
  (((Finset.range q).filter fun a => Nat.Coprime a q).image
    fun a => bombieriVinogradovResidueError y q a).max.unbotD 0

open Classical in
/-- **Maximal residue-class error up to a level.** For natural numbers $x$ and $q$,
$E^{\ast\ast}(x; q)$ is the maximum of the maximal residue-class error $E^{\ast}(y; q)$ over the
natural numbers $y \le x$.

Source: S. Baier and L. Zhao, *Bombieri-Vinogradov Type Theorem for Sparse Sets
of Moduli*, arXiv:math/0602116, maximum over `y ≤ x` in display (1.1). -/
public noncomputable def bombieriVinogradovMaxUpToError (x q : ℕ) : ℝ :=
  ((Finset.range (x + 1)).image
    fun y => bombieriVinogradovMaxResidueError y q).max.unbotD 0

open Classical in
/-- **Bombieri–Vinogradov sum.** For a natural number $x$ and a real number $A$, the
Bombieri–Vinogradov sum $S(x, A)$ is the sum of the maximal residue-class error
$E^{\ast\ast}(x; q)$ up to $x$ over the integers $q$ with $1 \le q \le x$ and
$q \le \sqrt{x} / (\log x)^{A + 5}$.

When $A > -5$ and $x \ge 3$, the condition $q \le x$ follows from the other one.

Source: S. Baier and L. Zhao, *Bombieri-Vinogradov Type Theorem for Sparse Sets
of Moduli*, arXiv:math/0602116, outer sum of display (1.1). -/
public noncomputable def bombieriVinogradovSum (x : ℕ) (A : ℝ) : ℝ :=
  ∑ q ∈ Finset.range (x + 1),
    if 0 < q ∧ (q : ℝ) ≤ Real.sqrt (x : ℝ) / (Real.log (x : ℝ)) ^ (A + 5)
    then bombieriVinogradovMaxUpToError x q else 0

/-- **Bombieri–Vinogradov bound.** For every real number $A > 0$ there are a real number $C > 0$
and a natural number $x_0$ such that every natural number $x \ge x_0$ satisfies
$S(x, A) \le C x / (\log x)^A$, where $S(x, A)$ is the Bombieri–Vinogradov sum
`bombieriVinogradovSum`.

Source: [S. Baier and L. Zhao, *Bombieri-Vinogradov Type Theorem for Sparse Sets of Moduli*
(§1, (1.1))][baier2006sparsemoduli]. -/
def BombieriVinogradovBound : Prop :=
  ∀ A : ℝ, 0 < A → ∃ (C : ℝ) (x₀ : ℕ), 0 < C ∧ ∀ x : ℕ, x₀ ≤ x →
    bombieriVinogradovSum x A ≤
      C * (x : ℝ) / (Real.log (x : ℝ)) ^ A

end MetaMathlibExt.NumberTheory.PrimeCounting
