/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.LinearCombination

/-! # Changing generators and multiplying two-generated ideals in quadratic orders -/

namespace MetaMathlibExt.QuadraticIdealPairs
open Ideal

public abbrev L {S : Type*} [CommRing S] (w : S) (m k : ℤ) := span ({(m:S),w-k}:Set S)
public lemma shift {S : Type*} [CommRing S] (w : S) (m k j c : ℤ) (h : k - j = c * m) :
    L w m j=L w m k := by
  have T : w-j=(w-k)+(c:S)*m := by
    have E := congrArg (Int.cast : ℤ → S) h; push_cast at E; linear_combination E
  dsimp only [L]; rw [T,Ideal.span_pair_add_mul_left]

public lemma pairI {A : Type*} [CommRing A] (s p q a b : A) (h : a * p + b * q = 1) :
    span ({p,s}:Set A)*span ({q,s}:Set A)=span {p*q,s} := by
  let I := span ({p,s}:Set A); let J := span ({q,s}:Set A); let L := span ({p*q,s}:Set A)
  have S : s∈L := subset_span (by simp)
  apply le_antisymm
  · rw [span_pair_mul_span_pair]; apply span_le.mpr; intro x hx; rcases hx with rfl|rfl|rfl|hx
    · exact subset_span (by simp)
    · exact L.mul_mem_left _ S
    · exact L.mul_mem_right _ S
    · obtain rfl := Set.mem_singleton_iff.mp hx; exact L.mul_mem_left _ S
  · apply span_le.mpr; rintro x (rfl|hx)
    · exact mul_mem_mul (subset_span (by simp)) (subset_span (by simp))
    · have xs := Set.mem_singleton_iff.mp hx; subst x
      have X : p*s∈I*J := mul_mem_mul (subset_span (by simp)) (subset_span (by simp))
      have Y : s*q∈I*J := mul_mem_mul (subset_span (by simp)) (subset_span (by simp))
      change s∈I*J
      have eqn : s=a*(p*s)+b*(s*q) := by linear_combination -s*h
      exact eqn.symm ▸ (I*J).add_mem ((I*J).mul_mem_left a X) ((I*J).mul_mem_left b Y)

end MetaMathlibExt.QuadraticIdealPairs
