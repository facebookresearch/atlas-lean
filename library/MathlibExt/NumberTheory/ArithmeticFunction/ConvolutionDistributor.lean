/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.CompletelyMultiplicative
public import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Tactic.Ring

/-!
# Complete multiplicativity detected by Dirichlet convolution

## References

* E. D. Schwab, *Characterizations of some class of formal power series via Möbius categories of
  full binomial type*, Theorem 1.1, <https://arxiv.org/pdf/math/0501271>.
-/

namespace ArithmeticFunction
open Finset

private def spike {R : Type*} [Zero R] (n : ℕ) (hn : n ≠ 0) (r : R) : ArithmeticFunction R :=
  ⟨fun i => if i = n then r else 0, by simp [Ne.symm hn]⟩

private lemma spike_mul_at {R : Type*} [Semiring R] {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (r t : R) : (spike m hm r * spike n hn t) (m*n) = r*t := by
  rw [ArithmeticFunction.mul_apply, sum_eq_single (m,n)]
  · simp [spike]
  · rintro ⟨i,j⟩ _ h
    by_cases hi : i=m <;> by_cases hj : j=n <;> simp_all [spike]
  · simp [Nat.mem_divisorsAntidiagonal, hm, hn]

/-- **Pointwise distributors of Dirichlet convolution.** An arithmetic function $h$ over a
commutative semiring satisfies $h(mn)=h(m)h(n)$ for every $m,n$ if and only if pointwise
multiplication by $h$ preserves every Dirichlet product. This equivalence does not assume
$h(1)=1$ and includes the zero function.

Source: E. D. Schwab, *Characterizations of some class of formal power series via Möbius
categories of full binomial type*, Theorem 1.1, (1)⇔(2), p. 1 (Lambek's characterization),
<https://arxiv.org/pdf/math/0501271>. The version for an arbitrary commutative semiring, without
imposing $h(1)=1$ and including $h=0$, is derived here. -/
public theorem completelyMultiplicative_iff_distributes {R : Type*} [CommSemiring R]
    (h : ArithmeticFunction R) : h.IsCompletelyMultiplicative ↔
      ∀ f g : ArithmeticFunction R, h.pmul (f*g) = h.pmul f * h.pmul g := by
  constructor
  · intro hh f g
    ext n
    rw [pmul_apply, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, mul_sum]
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨he, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    rw [← he, hh]; simp only [pmul_apply]; ring
  · intro hh m n
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    have hsp (i : ℕ) (hi : i ≠ 0) : h.pmul (spike i hi 1) = spike i hi (h i) := by
      ext j
      change h j * (if j = i then 1 else 0) = if j = i then h i else 0
      split_ifs with e <;> simp [*]
    have he := congrArg (fun v : ArithmeticFunction R => v (m*n))
      (hh (spike m hm 1) (spike n hn 1))
    simpa only [pmul_apply, hsp, spike_mul_at, one_mul, mul_one] using he

end ArithmeticFunction
