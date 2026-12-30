/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Numerical.FloatingPoint

/-!
# Kahan compensated summation

Kahan's compensated summation adds the entries of a list, in order, keeping a running sum and a
correction, with every operation rounded by `fl p`: to nearest, ties to even, at precision `p`,
with an unbounded exponent range.

## Main definitions

* `kahanState p xs`: the running sum and the correction after the entries of `xs`, for any
  precision `p` and any entries; `(0, 0)` for the empty list.
* `kahanSum p _ xs _ _`: the sum that Kahan's compensated summation computes for a nonempty list
  `xs` of floating-point numbers with `p`-bit significands, `1 ≤ p`.

## Main results

* `kahanState_singleton`: one entry `x` gives the running sum `x` and the correction `0`.
* `kahanState_append_singleton`: appending an entry updates the running sum and the correction
  by one step of the recurrence.

## Implementation notes

For summands `x₁, …, x_N`, the running sum `s_j` and the correction `c_j` are the two components
of `kahanState p` at the prefix of length `j`, and the corrected summand of step `j ≥ 2` is
`y_j = fl p (x_j - c_{j-1})`. The first entry starts the running sum unrounded, `s₁ = x₁`.
`kahanSum` takes the assumptions `1 ≤ p`, `xs ≠ []` and that every entry is a floating-point
number with `p`-bit significand, which its formula does not use.

## References

* [D. Goldberg, *What Every Computer Scientist Should Know About Floating-Point
  Arithmetic*][goldberg1991floating]
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Numerical.Summation

open Cslib.Algorithms.Lean.FloatingPoint

variable {K : Type*} [Field K] [LinearOrder K] [FloorRing K]

/-- **Running sum and correction of Kahan's compensated summation.** Let $p$ be a natural number,
let $K$ be a field with a linear order and a floor function, and let $\mathrm{fl}_p$ be rounding to
nearest, ties to even, at precision $p$, with an unbounded exponent range. For a list of entries
$x_1, \dots, x_N$ of $K$ with $N \ge 1$, set $s_1 = x_1$ and $c_1 = 0$, and for
$j = 2, \dots, N$ set $y_j = \mathrm{fl}_p(x_j - c_{j-1})$, $s_j = \mathrm{fl}_p(s_{j-1} + y_j)$
and $c_j = \mathrm{fl}_p(\mathrm{fl}_p(s_j - s_{j-1}) - y_j)$. The value is the pair
$(s_N, c_N)$ of the running sum and the correction; for the empty list it is $(0, 0)$.

Source: introduced here, for the algorithm of the Kahan summation formula in [D. Goldberg,
*What Every Computer Scientist Should Know About Floating-Point Arithmetic* (Theorem 8,
p. 34)][goldberg1991floating], which is stated there as a program run in the
floating-point arithmetic of an even base and a precision $p$ (§1.1, p. 6), with round to even
(§1.5, p. 13). -/
def kahanState (p : ℕ) : List K → K × K
  | [] => (0, 0)
  | x :: xs =>
    xs.foldl
      (fun sc xj =>
        let y := fl p (xj - sc.2)
        let s := fl p (sc.1 + y)
        (s, fl p (fl p (s - sc.1) - y)))
      (x, 0)

/-- **Kahan's compensated summation.** Let $p \ge 1$ be a natural number, let $K$ be a field with a
linear order and a floor function, let $\mathrm{fl}_p$ be rounding to nearest, ties to even, at
precision $p$, with an unbounded exponent range, and let $x_1, \dots, x_N$, with $N \ge 1$, be
the entries of a list of binary floating-point numbers of $K$ with $p$-bit significands. Kahan's
compensated summation of $x_1, \dots, x_N$ computes running sums $s_j$, corrected summands $y_j$
and corrections $c_j$: it starts from $s_1 = x_1$ and $c_1 = 0$, and for $j = 2, \dots, N$ it
sets $y_j = \mathrm{fl}_p(x_j - c_{j-1})$, $s_j = \mathrm{fl}_p(s_{j-1} + y_j)$ and
$c_j = \mathrm{fl}_p(\mathrm{fl}_p(s_j - s_{j-1}) - y_j)$. The value is the computed sum $s_N$.
The formula does not use the assumptions $p \ge 1$, $N \ge 1$ and that the summands are
floating-point numbers, which the definition keeps.

Source: [D. Goldberg, *What Every Computer Scientist Should Know About Floating-Point Arithmetic*
(Theorem 8, p. 34)][goldberg1991floating], which is stated there as a program run in the
floating-point arithmetic of an even base and a precision $p$ (§1.1, p. 6), with round to even
(§1.5, p. 13). -/
def kahanSum (p : ℕ) (_hp : 1 ≤ p) (xs : List K) (_hxs : xs ≠ [])
    (_hfl : ∀ x ∈ xs, IsFloat p x) : K :=
  (kahanState p xs).1

/-- **Kahan's compensated summation of one summand.** For every natural number $p$ and every
element $x$ of a field $K$ with a linear order and a floor function, Kahan's compensated summation
of the one-entry list $x$ has the running sum $x$ and the correction $0$.

Source: derived here. -/
@[simp]
theorem kahanState_singleton (p : ℕ) (x : K) : kahanState p [x] = (x, 0) :=
  rfl

/-- **One step of Kahan's compensated summation.** Let $p$ be a natural number, let $K$ be a field
with a linear order and a floor function, let $\mathrm{fl}_p$ be rounding to nearest, ties to
even, at precision $p$, with an unbounded exponent range, let $l$ be a nonempty list of elements
of $K$, and let $x \in K$. If Kahan's compensated summation of $l$ has the running sum $s$ and the
correction $c$, then that of $l$ followed by $x$ has the running sum $t = \mathrm{fl}_p(s + y)$
and the correction $\mathrm{fl}_p(\mathrm{fl}_p(t - s) - y)$, where $y = \mathrm{fl}_p(x - c)$.

Source: derived here. -/
theorem kahanState_append_singleton (p : ℕ) {l : List K} (hl : l ≠ []) {s c : K}
    (h : kahanState p l = (s, c)) (x : K) :
    kahanState p (l ++ [x]) =
      (fl p (s + fl p (x - c)), fl p (fl p (fl p (s + fl p (x - c)) - s) - fl p (x - c))) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a l =>
    simp only [kahanState, List.cons_append, List.foldl_append, List.foldl_cons,
      List.foldl_nil] at h ⊢
    rw [h]

end Cslib.Algorithms.Lean.Numerical.Summation
