/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import Cslib.Foundations.Data.Nat.PolynomialBound
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! # Output time for writing a binary exponential

The model formalised here records a computation as a trace: a list of actions, each of which
appends one bit to an initially empty, append-only output stream or appends nothing. This
trace model is chosen for the lower bound below; it is not the machine definition of the
source. Writing the binary encoding of $2^x$, which has $x+1$ bits, takes at least $x+1$
actions. On the input $x=2^n$, whose binary encoding has length $n+1$, the required output
therefore needs at least $2^n+1$ actions, and no polynomial in the input length bounds this for
every $n$. This is an obstruction in the trace model, not by itself a proof that $x\mapsto2^x$
lies outside the class FP of the source.
-/

@[expose] public section

namespace OutputWrites

open MetaMathlibExt

/-- **Visible bits in the output trace.**
In the trace model formalised here, an action appends one bit (`some b`) or nothing (`none`)
to an initially empty, append-only output. The output of a trace is the list of the appended
bits, in order; the actions that append nothing are skipped.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 6.1, p. 236, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
This is the one-bit output convention for the lower bound proved here. -/
abbrev output (t : List (Option Bool)) : List Bool := t.reduceOption

/-- **Output-length bound for the binary exponential.**
For every natural number $x$ and every trace whose output equals the canonical binary
encoding of $2^x$ (Mathlib's `Computability.encodeNat`, which has $x+1$ bits), the trace has
at least $x+1$ actions.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 6.1, p. 236, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The output-cost argument is supplied here for the exercise's function. -/
theorem write_floor (x : Nat) (t : List (Option Bool))
    (h : output t = Computability.encodeNat (2 ^ x)) : x+1 ≤ t.length := by
  have hl := List.length_filterMap_le (f := (id : Option Bool → Option Bool)) (l := t)
  change (output t).length ≤ t.length at hl
  simpa [h,BinaryNatEncoding.length_encodeNat,Nat.size_pow] using hl

/-- **No polynomial input-length bound suffices on all powers of two.**
Let a family of traces give, for every natural number $x$, a trace whose output is the
canonical binary encoding of $2^x$. Then no polynomially bounded function $f$ satisfies, for
every $n$, that the trace for the input $x=2^n$ has at most $f(\ell)$ actions, where $\ell=n+1$
is the length of the binary encoding of $2^n$. This is an obstruction in the trace model, not
by itself a proof of nonmembership in FP.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 6.1, p. 236, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
This isolates the output obstruction, not a characterization of FP. -/
theorem no_poly (tr : Nat → List (Option Bool))
    (prints : ∀ x, output (tr x) = Computability.encodeNat (2 ^ x)) :
    ¬∃ f : Nat → Nat, Cslib.PolynomiallyBounded f ∧
      ∀ n, (tr (2^n)).length ≤ f (Computability.encodeNat (2^n)).length := by
  rintro ⟨f,pf,ub⟩
  obtain ⟨C,d,hf⟩ := Cslib.polynomiallyBounded_iff_le.mp pf
  let B := C * 3^d
  have lim := (tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1:ℝ)<2)).const_mul (B:ℝ)
  have z : Filter.Tendsto (fun n : Nat => (B:ℝ)*((n:ℝ)^d / 2^n)) Filter.atTop (nhds 0) := by
    simpa using lim
  obtain ⟨n,hn,hn'⟩ := ((Filter.eventually_ge_atTop 1).and
    (z.eventually_lt_const (show (0:ℝ)<1 by norm_num))).exists
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hn'
  have big : B*n^d < 2^n := by exact_mod_cast hn'
  have out := write_floor _ _ (prints (2^n))
  have cap := (ub n).trans (hf _)
  rw [BinaryNatEncoding.length_encodeNat,Nat.size_pow] at cap
  have cmp := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (show n+1+1 ≤ 3*n by omega) d)
  rw [mul_pow,←Nat.mul_assoc] at cmp
  dsimp [B] at big; omega

end OutputWrites
