/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

/-!
# Equal sums of ordered tuples

## References

* B. Green, *Additive Combinatorics*, Oxford C3.10 (2025), §9.1, Lemma 9.4.
-/

namespace Finset
open scoped BigOperators

/-- **Higher additive energy and its sumset bound.**
Let $A$ be a finite subset of a commutative additive monoid $G$ and $k$ a natural number.
Let $T=A^k$ be its ordered tuples, let $f:T\to G$ sum the coordinates, and write $S=f(T)$.
For $z\in S$ put $r(z)=|f^{-1}(z)|$. If $E$ counts ordered pairs of tuples with equal sum,
then $E=\sum_{z\in S}r(z)^2$ and $|A|^{2k}\le |S|E$. For $k=0$ the empty sum is zero.

Source: B. Green, [*Additive Combinatorics*](https://people.maths.ox.ac.uk/greenbj/papers/C3.10-Oxford-2025.pdf), Oxford C3.10 (2025), §9.1, Lemma 9.4, p. 44, for a finite subset of an abelian group and $k\ge 2$. The cases $k=0$ and $k=1$, and the setting of commutative additive monoids, are derived here by the same counting argument. -/
public theorem sumset_card_mul_higher_energy {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (A : Finset G) (k : ℕ) :
    let T := (univ : Finset (Fin k → A))
    let f := fun x : Fin k → A => ∑ i, (x i : G)
    let S := T.image f
    let r := fun z => (T.filter fun x => f x = z).card
    let E := ((T ×ˢ T).filter fun p => f p.1 = f p.2).card
    E = ∑ z ∈ S, r z ^ 2 ∧ A.card ^ (2 * k) ≤ S.card * E := by
  intro T f S r E
  let R := (T ×ˢ T).filter fun p => f p.1 = f p.2
  have eqn : E = ∑ z ∈ S, r z ^ 2 := by
    have ht : (R : Set _).MapsTo (fun p : (Fin k → A) × (Fin k → A) => f p.1) S := fun _ hp =>
      mem_image_of_mem f (mem_product.mp (mem_filter.mp hp).1).1
    change R.card = _; rw [card_eq_sum_card_fiberwise ht]
    refine sum_congr rfl fun z _ => ?_
    have hh : R.filter (fun p => f p.1 = z) = (T.filter (fun x => f x = z)) ×ˢ
        (T.filter (fun x => f x = z)) := by ext p; simp only [R, mem_filter, mem_product]; grind
    rw [hh,card_product,pow_two]
  refine ⟨eqn, ?_⟩
  have hsum : T.card = ∑ z ∈ S, r z := card_eq_sum_card_image f T
  have hcard : T.card = A.card ^ k := by simp [T]
  rw [mul_comm 2 k, pow_mul, ← hcard, hsum, eqn]
  simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℕ)) r

end Finset
