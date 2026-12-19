/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Logic.Function.Iterate

@[expose] public section

noncomputable section

namespace WantedExt.Analysis.AssociatedLegendreWanted

-- Internal helper for $P_n$, defined inline in the statement below.
private def legendrePoly (n : ℕ) : Polynomial ℝ :=
  Polynomial.C (((2 : ℝ) ^ n * ↑(Nat.factorial n))⁻¹) *
    Polynomial.derivative^[n] ((Polynomial.X ^ 2 - 1) ^ n)

/-- **Associated Legendre functions on the interval.** For integers $0 \le m \le n$ and
$-1 < x < 1$, the associated Legendre function $P_n^m(x)$ is defined by
$P_n^m(x) = \frac{(-1)^m}{2^n n!}(1-x^2)^{m/2}\frac{d^{n+m}}{dx^{n+m}}(x^2-1)^n$,
where $(1-x^2)^{m/2}$ means $(\sqrt{1-x^2})^m$ and the last factor is the value at $x$
of the $(n+m)$-th derivative of the polynomial $(x^2-1)^n$. Also,
$P_n^m(x) = (-1)^m(1-x^2)^{m/2}P_n^{(m)}(x)$, where $P_n=\frac{1}{2^n n!}\frac{d^n}{dx^n}(x^2-1)^n$
is the ordinary Legendre
polynomial and the superscript in parentheses denotes differentiation.

Sources: John K. Hunter and Bruno Nachtergaele, *Applied Analysis*, Chapter 10, World Scientific,
§10.5, Example 10.32, p. 272; Victor Ivrii, *Partial Differential Equations*, §8.1.1,
(8.1.11) and (8.1.13), p. 271. -/
def_wanted associatedLegendre (n m : ℕ) (hmn : m ≤ n) :
    { f : ℝ → ℝ // ∀ x : ℝ, -1 < x → x < 1 →
      f x = ((-1 : ℝ) ^ m / ((2 : ℝ) ^ n * ↑(Nat.factorial n))) *
        (Real.sqrt (1 - x ^ 2)) ^ m *
        Polynomial.eval x
          (Polynomial.derivative^[n + m] ((Polynomial.X ^ 2 - 1) ^ n)) ∧
      f x = (-1 : ℝ) ^ m * (Real.sqrt (1 - x ^ 2)) ^ m *
        Polynomial.eval x (Polynomial.derivative^[m] (legendrePoly n)) }

end WantedExt.Analysis.AssociatedLegendreWanted
