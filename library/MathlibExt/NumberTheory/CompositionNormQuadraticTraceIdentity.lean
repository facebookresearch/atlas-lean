/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Tactic.LinearCombination

/-! # The quadratic equation of a composition algebra element -/

namespace MetaMathlibExt

/-- **An element of a composition algebra satisfies its trace–norm quadratic equation.**
Let $A$ be a unital, not necessarily associative ring that is also a vector space over a field $F$,
and let $N$ be a quadratic form on $A$ over $F$ that is multiplicative, $N(xy)=N(x)N(y)$, and whose
unhalved polar form $B(x,y)=N(x+y)-N(x)-N(y)$ is nondegenerate. With the trace $T(x)=B(x,1)$,
every element satisfies $x x-T(x)x+N(x)1=0$.

Source: P. L. Clark, [*Supplementary Lecture Notes on Elliptic Curves*](https://web.archive.org/web/20210107203142id_/http://math.uga.edu/~pete/8430Elliptic_Curves.pdf),
§7.2, Theorem 7.6, pp. 47–48. -/
public theorem composition_norm_quadratic_trace_identity (F A : Type*) [Field F]
    [NonAssocRing A] [Module F A]
    (N : QuadraticForm F A) (nd : N.polarBilin.Nondegenerate)
    (hm : ∀ x y, N (x * y) = N x * N y) (x : A) :
    x * x - (N.polarBilin x 1) • x + N x • (1 : A) = 0 := by
  let B := N.polarBilin
  have sim (a b t : A) : B (a*t) (b*t) = B a b * N t := by
    change N (a*t+b*t) - N (a*t) - N (b*t) = (N (a+b) - N a - N b)*N t
    rw [← add_mul,hm,hm,hm]; ring
  have mixed (a b t : A) : B (a*t) b + B a (b*t) = B a b * B t 1 := by
    have H := sim a b (t+1)
    simp only [mul_add,mul_one,map_add,LinearMap.add_apply] at H
    change _ = B a b * (N (t+1)-N t-N 1)
    linear_combination (norm := ring) H - sim a b t - (by simpa using sim a b (1:A) :
      B a b = B a b * N 1)
  apply nd.1; intro y
  simp only [map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    smul_eq_mul]
  have H := mixed x y x
  have G := sim (1:A) y x
  simp only [one_mul] at G
  change B (x*x) y - B x 1 * B x y + N x * B 1 y = 0
  linear_combination (norm := ring) H - G

end MetaMathlibExt
