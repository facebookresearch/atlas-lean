/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.NumberTheory.SmoothNumbers

/-!
# Smooth-number counting function `Ψ(x, y)`

For real `x ≥ 1` and `y ≥ 1`, `Ψ(x, y)` counts the positive integers `n ≤ x` whose prime factors
are all at most `y`. It is the cardinality of Mathlib's `Nat.smoothNumbersUpTo ⌊x⌋₊ (⌊y⌋₊ + 1)`:
that finset takes an inclusive bound on the integers and a strict bound on their prime factors,
and excludes `0`.

## References

* A. Hildebrand and G. Tenenbaum, *Integers without large prime factors*, J. Théor. Nombres
  Bordeaux 5 (1993), no. 2, 411–484, §0 (Introduction), p. 412.
-/

@[expose] public section

namespace MetaMathlibExt

/-- **Smooth-number counting function $\Psi(x, y)$.** For real numbers $x \ge 1$ and $y \ge 1$,
$\Psi(x, y)$ is the number of integers $n$ in $[1, x]$ whose largest prime factor $P^+(n)$ is at
most $y$ (with the convention $P^+(1) = 1$):
$$\Psi(x, y) = \#\{n : 1 \le n \le x,\ P^+(n) \le y\},$$
computed as the number of positive integers $n \le \lfloor x \rfloor$ whose prime factors are all
less than $\lfloor y \rfloor + 1$ (`Nat.smoothNumbersUpTo ⌊x⌋₊ (⌊y⌋₊ + 1)`).

Sources: A. Hildebrand and G. Tenenbaum, *Integers without large prime factors*,
J. Théor. Nombres Bordeaux 5 (1993), no. 2, 411–484, §0 (Introduction), p. 412,
<https://doi.org/10.5802/jtnb.101>; G. Tenenbaum, *Introduction to Analytic and Probabilistic
Number Theory*, 3rd ed., AMS Graduate Studies in Mathematics 163 (2015), Chapter III.5,
Section 5.1, p. 512, <https://doi.org/10.1090/gsm/163>. -/
noncomputable def smoothNumberCountingPsi (x y : ℝ) (_hx : 1 ≤ x) (_hy : 1 ≤ y) : ℕ :=
  (Nat.smoothNumbersUpTo ⌊x⌋₊ (⌊y⌋₊ + 1)).card

end MetaMathlibExt
