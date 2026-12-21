/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Numerical.FloatingPoint
public import Mathlib.Basic.Real.Basic

/-!
# Nearest rounding of binary sums and differences

The result uses the existing unbounded-exponent binary model. It applies to every nearest
representable value, so it does not depend on a tie-breaking rule.

Source: J. R. Shewchuk, *Adaptive Precision Floating-Point Arithmetic and Fast Robust
Geometric Predicates*, report CMU-CS-96-140R (1997), §2.2, Lemma 1 and Corollary 2,
[printed p. 5](https://people.eecs.berkeley.edu/~jrs/papers/robustr.pdf#page=9).
-/

namespace Cslib.Algorithms.Lean.FloatingPoint

/-- **The roundoff error of a binary sum or difference is small and representable.** For
$p$-bit floats $a,b$, the signed error of any nearest $p$-bit rounding of $a+b$ has magnitude
at most $\min(|a|,|b|)$ and is itself a $p$-bit float. The same holds for $a-b$. Exponents
are unbounded, and either nearest value is allowed in a tie. -/
public theorem_wanted abs_nearest_roundoff_le_min_and_isFloat (p : ℕ) (hp : 1 ≤ p)
    (a b : ℝ) (ha : IsFloat p a) (hb : IsFloat p b) :
    (∀ r : ℝ, IsFloat p r →
      (∀ f : ℝ, IsFloat p f → |r - (a + b)| ≤ |f - (a + b)|) →
        |r - (a + b)| ≤ min |a| |b| ∧ IsFloat p (r - (a + b))) ∧
    (∀ r : ℝ, IsFloat p r →
      (∀ f : ℝ, IsFloat p f → |r - (a - b)| ≤ |f - (a - b)|) →
        |r - (a - b)| ≤ min |a| |b| ∧ IsFloat p (r - (a - b)))

end Cslib.Algorithms.Lean.FloatingPoint
