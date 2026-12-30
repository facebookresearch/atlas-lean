/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.FieldTheory.Finite.Basic
import MathlibExt.Analysis.AbsoluteValue.Nonarchimedean

@[expose] public section

namespace AbsoluteValue

variable {K : Type*}

/-- **Absolute values in positive characteristic are nonarchimedean.** Let $K$ be a commutative
semiring (for example a field) of characteristic $p > 0$. Then every real-valued absolute value
$v$ on $K$ is nonarchimedean: $v(x + y) \le \max(v(x), v(y))$ for all $x, y \in K$.

The usual statement for a field of characteristic $p > 0$ is the special case where $K$ is a
field. -/
public theorem isNonarchimedean_of_charP [CommSemiring K] {p : ℕ} [CharP K p] [NeZero p]
    (v : AbsoluteValue K ℝ) : IsNonarchimedean v := by
  refine v.isNonarchimedean_of_natCast_le_one fun n => ?_
  rcases subsingleton_or_nontrivial K with hK | hK
  · rw [Subsingleton.elim (n : K) 0, v.map_zero]; exact zero_le_one
  set B := ∑ r ∈ Finset.range p, v (r : K) with hB
  have hbound : ∀ m : ℕ, v (m : K) ≤ B := by
    intro m
    rw [CharP.natCast_eq_natCast' K p (Nat.mod_modEq m p).symm]
    exact Finset.single_le_sum (f := fun r : ℕ => v (r : K)) (fun r _ => v.nonneg _)
      (Finset.mem_range.mpr (Nat.mod_lt m (Nat.pos_of_ne_zero (NeZero.ne p))))
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt B hlt
  have := hbound (n ^ k)
  rw [Nat.cast_pow, v.map_pow] at this
  linarith

/-- **Absolute values on finite semirings are trivial.** Let $K$ be a finite semiring (for example
a finite field) and $v$ a real-valued absolute value on $K$. Then $v(x) = 1$ for every nonzero
$x \in K$.

The usual statement for a finite field is the special case where $K$ is a field. -/
public theorem eq_one_of_ne_zero_of_finite [Semiring K] [Finite K] (v : AbsoluteValue K ℝ)
    {x : K} (hx : x ≠ 0) : v x = 1 := by
  have : Nontrivial K := ⟨⟨x, 0, hx⟩⟩
  obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => x ^ n)
  have hv : v x ^ a = v x ^ b := by
    have := congrArg v he
    simpa [v.map_pow] using this
  have hpos : 0 < v x := v.pos hx
  by_contra hne
  exact hab (pow_right_injective₀ hpos hne hv)

end AbsoluteValue

end
