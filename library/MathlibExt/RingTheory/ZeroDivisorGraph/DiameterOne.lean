/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.ZeroDivisorGraph
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.ZMod.Defs
import MathlibExt.RingTheory.ProductRings
import Mathlib.Algebra.Ring.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Diameter one for the zero-divisor graph

Let `A` be a commutative ring with identity with at least two nonzero zero divisors. Its
zero-divisor graph has diameter one exactly when `A` is isomorphic to `ZMod 2 × ZMod 2` or the
product of any two zero divisors of `A` is zero.

## Main results

* `ZeroDivisorGraph.ediam_eq_one_iff`: the zero-divisor graph of `A` has diameter one if and only
  if `A ≃+* ZMod 2 × ZMod 2` or `x * y = 0` for all zero divisors `x` and `y` of `A`.

## References

* D. F. Anderson and P. S. Livingston, *The zero-divisor graph of a commutative ring*, Journal of
  Algebra 217 (1999), 434–447 (not read; unverified).
-/

public section

namespace ZeroDivisorGraph

universe u

variable {A : Type u} [CommRing A]

-- If distinct vertices multiply to zero, a vertex with nonzero square is idempotent: otherwise
-- `x + x * x` would be a vertex other than `x` with `x * (x + x * x) = x * x`.
private theorem isIdempotentElem_of_mul_self_ne_zero
    (hc : ∀ v w : Vertex A, v ≠ w → (v : A) * w = 0) (x : Vertex A) (hx : (x : A) * x ≠ 0) :
    IsIdempotentElem (x : A) := by
  obtain ⟨s, hs, hs0⟩ := notMem_nonZeroDivisors_iff_right.mp x.2.2
  by_contra hne
  have hx2 : (x : A) * x ∉ nonZeroDivisors A :=
    notMem_nonZeroDivisors_iff_right.mpr ⟨s, by linear_combination (x : A) * hs, hs0⟩
  have hx3 : (x : A) * (x * x) = 0 :=
    hc x ⟨x * x, hx, hx2⟩ fun h => hne (congrArg Subtype.val h).symm
  have hy0 : (x : A) + x * x ≠ 0 := fun h => hx (by linear_combination (x : A) * h - hx3)
  have hy : (x : A) + x * x ∉ nonZeroDivisors A :=
    notMem_nonZeroDivisors_iff_right.mpr ⟨s, by linear_combination (1 + (x : A)) * hs, hs0⟩
  have hyx : x ≠ ⟨x + x * x, hy0, hy⟩ := fun h => hx (by
    have h' : (x : A) = x + x * x := congrArg Subtype.val h
    linear_combination -h')
  have h4 : (x : A) * (x + x * x) = 0 := hc x ⟨x + x * x, hy0, hy⟩ hyx
  exact hx (by linear_combination h4 - hx3)

-- Distinct vertices multiply to zero after transport along a ring isomorphism.
private theorem mul_eq_zero_of_ringEquiv {B : Type*} [Ring B] (φ : A ≃+* B)
    (hc : ∀ v w : Vertex A, v ≠ w → (v : A) * w = 0) {p q t : B} (hp : p ≠ 0) (hq : q ≠ 0)
    (hpq : p ≠ q) (ht : t ≠ 0) (htp : t * p = 0) (htq : t * q = 0) : p * q = 0 := by
  have ht' : φ.symm t ≠ 0 := by simpa using ht
  have key := hc
    ⟨φ.symm p, by simpa using hp, notMem_nonZeroDivisors_iff_right.mpr
      ⟨φ.symm t, by rw [← map_mul, htp, map_zero], ht'⟩⟩
    ⟨φ.symm q, by simpa using hq, notMem_nonZeroDivisors_iff_right.mpr
      ⟨φ.symm t, by rw [← map_mul, htq, map_zero], ht'⟩⟩
    fun h => hpq (φ.symm.injective (congrArg Subtype.val h))
  simpa using congrArg φ key

-- A nontrivial ring whose elements are all `0` or `1` is isomorphic to `ZMod 2`.
private theorem nonempty_ringEquiv_zmod_two {R : Type*} [Ring R] [Nontrivial R]
    (hR : ∀ r : R, r = 0 ∨ r = 1) : Nonempty (ZMod 2 ≃+* R) := by
  classical
  have hbij : Function.Bijective fun b : Bool => if b then (1 : R) else 0 := by
    refine ⟨fun b c h => ?_, fun r => ?_⟩
    · cases b <;> cases c <;> simp_all
    · rcases hR r with h | h
      · exact ⟨false, by simp [h]⟩
      · exact ⟨true, by simp [h]⟩
  let _ : Fintype R := Fintype.ofBijective _ hbij
  exact ⟨ZMod.ringEquivOfPrime R Nat.prime_two
    ((Fintype.card_of_bijective hbij).symm.trans Fintype.card_bool)⟩

/-- **Diameter one for the zero-divisor graph.** Let $A$ be a commutative ring with identity with
at least two nonzero zero divisors, where $x \in A$ is a zero divisor when $sx = 0$ for some
nonzero $s \in A$. Its zero-divisor graph has the nonzero zero divisors of $A$ as vertices, two
distinct vertices being joined when their product is $0$, and its diameter is the supremum of the
distances between its vertices. The graph has diameter one if and only if either $A$ is
isomorphic to the product $\mathbb F_2 \times \mathbb F_2$ of two copies of the field
$\mathbb F_2 = \mathbb Z/2\mathbb Z$ with two elements, or $xy = 0$ for all zero divisors $x$ and
$y$ of $A$, including $x = y$. Every field with two elements is isomorphic to $\mathbb F_2$;
stating the first condition with $\mathbb F_2 \times \mathbb F_2$ is introduced here.

Source: as stated on the repository page *Diameter one for the zero-divisor graph*
(`diameter-one-criterion.md` in `diameters-under-content-extensions` under
`graph/roadmap/RingTheory/ideals-and-constructions/zero-divisor-graph`), which credits
D. F. Anderson and P. S. Livingston, *The zero-divisor graph of a commutative ring*, Journal of
Algebra 217 (1999), 434–447, Theorem 2.8, p. 440, for the classification of complete
zero-divisor graphs (not read; unverified). -/
theorem ediam_eq_one_iff [Nontrivial (Vertex A)] :
    (zeroDivisorGraph A).ediam = 1 ↔
      Nonempty (A ≃+* ZMod 2 × ZMod 2) ∨
        ∀ x y : A, x ∉ nonZeroDivisors A → y ∉ nonZeroDivisors A → x * y = 0 := by
  have hne1 : ∀ v : Vertex A, (v : A) ≠ 1 := fun v h => v.2.2 (h ▸ one_mem _)
  rw [SimpleGraph.ediam_eq_one, SimpleGraph.eq_top_iff_forall_ne_adj]
  constructor
  · intro hadj
    have hc : ∀ v w : Vertex A, v ≠ w → (v : A) * w = 0 := fun v w hvw =>
      ((adj_iff A).mp (hadj v w hvw)).2
    by_cases hsq : ∀ v : Vertex A, (v : A) * v = 0
    · refine Or.inr fun x y hx hy => ?_
      by_cases hx0 : x = 0
      · rw [hx0, zero_mul]
      by_cases hy0 : y = 0
      · rw [hy0, mul_zero]
      by_cases hxy : x = y
      · subst hxy
        exact hsq ⟨x, hx0, hx⟩
      · exact hc ⟨x, hx0, hx⟩ ⟨y, hy0, hy⟩ fun h => hxy (congrArg Subtype.val h)
    · push Not at hsq
      obtain ⟨x, hx⟩ := hsq
      obtain ⟨R, S, _, _, _, _, ⟨φ⟩⟩ := (ProductRings.ring_product_iff_nontrivial_idempotent A).mpr
        ⟨x, isIdempotentElem_of_mul_self_ne_zero hc x hx, x.2.1, hne1 x⟩
      have hR : ∀ r : R, r = 0 ∨ r = 1 := by
        intro r
        by_contra! hr
        have := mul_eq_zero_of_ringEquiv φ hc (p := ((1 : R), (0 : S))) (q := (r, 0))
          (t := (0, 1)) (by simp) (by simp [hr.1]) (by simp [Ne.symm hr.2]) (by simp) (by simp)
          (by simp)
        exact hr.1 (by simpa using this)
      have hS : ∀ s : S, s = 0 ∨ s = 1 := by
        intro s
        by_contra! hs
        have := mul_eq_zero_of_ringEquiv φ hc (p := ((0 : R), (1 : S))) (q := (0, s))
          (t := (1, 0)) (by simp) (by simp [hs.1]) (by simp [Ne.symm hs.2]) (by simp) (by simp)
          (by simp)
        exact hs.1 (by simpa using this)
      obtain ⟨eR⟩ := nonempty_ringEquiv_zmod_two hR
      obtain ⟨eS⟩ := nonempty_ringEquiv_zmod_two hS
      exact Or.inl ⟨φ.trans (RingEquiv.prodCongr eR.symm eS.symm)⟩
  · intro h v w hvw
    refine (adj_iff A).mpr ⟨hvw, ?_⟩
    rcases h with hφ | h
    · obtain ⟨φ⟩ := hφ
      have key : ∀ p q : ZMod 2 × ZMod 2, p ≠ 0 → q ≠ 0 → p ≠ 1 → q ≠ 1 → p ≠ q → p * q = 0 := by
        decide
      apply φ.injective
      rw [map_mul, map_zero]
      exact key _ _ (by simpa using v.2.1) (by simpa using w.2.1) (by simpa using hne1 v)
        (by simpa using hne1 w) fun h => hvw (Subtype.ext (φ.injective h))
    · exact h v w v.2.2 w.2.2

end ZeroDivisorGraph
