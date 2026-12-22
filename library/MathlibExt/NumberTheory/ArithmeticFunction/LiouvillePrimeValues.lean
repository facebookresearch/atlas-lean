/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.CompletelyMultiplicative
public import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.Data.Nat.Factorization.Induction

/-!
# Prime values determine a completely multiplicative function

## References

* P. Haukkanen, J. K. Merikoski and T. Tossavainen, *The arithmetic derivative and Leibniz-additive
  functions*, Theorem 1.1, <https://arxiv.org/pdf/1803.06849v1>.
* P. Borwein, S. K. K. Choi and M. Coons, *Completely multiplicative functions taking values in
  $\{-1,1\}$*, §1, <https://www.sfu.ca/~schoia/paper/multiplicative.pdf>.
-/

namespace ArithmeticFunction

/-- **Uniqueness from prime values.** Two normalized, completely multiplicative arithmetic
functions with values in a monoid with zero agree everywhere if and only if they agree at
every prime.

Source: P. Haukkanen, J. K. Merikoski and T. Tossavainen, *The arithmetic derivative and
Leibniz-additive functions*, §1, paragraph before Theorem 1.1 and Theorem 1.1, pp. 2–3,
<https://arxiv.org/pdf/1803.06849v1>. The normalized prime-value determination principle is stated
there for numerical arithmetic functions. The monoid-with-zero version, using the built-in value
zero at zero, is derived here. -/
public theorem IsCompletelyMultiplicative.eq_iff_eq_on_primes {R : Type*} [MonoidWithZero R]
    {f g : ArithmeticFunction R} (hf : f.IsCompletelyMultiplicative)
    (hg : g.IsCompletelyMultiplicative) (hf1 : f 1 = 1) (hg1 : g 1 = 1) :
    f = g ↔ ∀ p : ℕ, p.Prime → f p = g p := by
  refine ⟨fun h p _ => congrArg (fun v : ArithmeticFunction R => v p) h, fun H => ?_⟩
  ext n
  induction n using induction_on_primes with
  | zero => simp
  | one => rw [hf1, hg1]
  | prime_mul p a hp ih => rw [hf p a, hg p a, H p hp, ih]

/-- **Prime-value characterization of the Liouville function.** An integer-valued normalized
completely multiplicative arithmetic function equals $\lambda$ exactly when it takes the value
$-1$ at every prime.

Source: P. Borwein, S. K. K. Choi and M. Coons, *Completely multiplicative functions taking values
in $\{-1,1\}$*, §1, first paragraph, p. 1 of the authors' manuscript,
<https://www.sfu.ca/~schoia/paper/multiplicative.pdf>. The source gives $\lambda(p)=-1$ and complete
multiplicativity; the stated equivalence is derived here by uniqueness from the prime values. -/
public theorem eq_liouville_iff_prime_values {f : ArithmeticFunction ℤ}
    (hf : f.IsCompletelyMultiplicative) (h1 : f 1 = 1) :
    f = liouville ↔ ∀ p : ℕ, p.Prime → f p = -1 := by
  rw [hf.eq_iff_eq_on_primes liouville_apply_mul h1 liouville_apply_one]
  apply forall_congr'; intro p
  apply forall_congr'; intro hp
  simp only [liouville_apply hp.ne_zero, cardFactors_apply_prime hp, pow_one]

end ArithmeticFunction
