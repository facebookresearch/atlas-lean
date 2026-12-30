/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.CharP.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic

/-!
# Restriction to fixed points in characteristic two

For a permutation whose fourth power is the identity, the moving indices occur in orbits
of size two or four. In characteristic two their contributions cancel in pairs when computing
a matrix product at two fixed indices.
-/

namespace MathlibExt.GroupTheory.SimpleGroupQuaternionSylow

private theorem sum_fixed {k X : Type*} [CommRing k] [CharP k 2] [Fintype X]
    (τ : X → X) [Fintype {x // τ x = x}] (ht : Function.Involutive τ) (f : X → k)
    (hf : ∀ x, f (τ x) = f x) :
    ∑ x, f x = ∑ x : {x // τ x = x}, f x := by
  classical
  let U := Finset.univ.filter fun x ↦ τ x = x
  have h2 : (2 : k) = 0 := by simpa only [Nat.cast_ofNat] using CharP.cast_eq_zero k 2
  have hs : ∑ x ∈ Uᶜ, f x = 0 := by
    apply Finset.sum_involution (fun x _ ↦ τ x)
    · intro x _
      rw [hf, ← two_mul, h2, zero_mul]
    · intro x hx _
      simpa [U] using hx
    · intro x hx
      simpa [U, ht x, eq_comm] using hx
    · exact fun x _ ↦ ht x
  have hsplit := Finset.sum_add_sum_compl U f
  rw [hs, add_zero] at hsplit
  rw [← hsplit]
  exact Finset.sum_subtype U (by simp [U]) f

private theorem sum_fixed_four {k X : Type*} [CommRing k] [CharP k 2] [Fintype X]
    (τ : X → X) [Fintype {x // τ x = x}] (ht : ∀ x, τ (τ (τ (τ x))) = x) (f : X → k)
    (hf : ∀ x, f (τ x) = f x) : ∑ x, f x = ∑ x : {x // τ x = x}, f x := by
  classical
  let d (x : X) := if τ (τ x) = x then τ x else τ (τ x)
  have hd : Function.Involutive d := by
    intro x
    by_cases hx : τ (τ x) = x
    · have hx' := congrArg τ hx
      simp only [d, ite_eq_left hx, ite_eq_left hx', hx]
    · have hn : τ (τ (τ (τ x))) ≠ τ (τ x) := by rw [ht]; exact Ne.symm hx
      simp only [d, ite_eq_right hx, ite_eq_right hn, ht]
  have hfix (x : X) : d x = x ↔ τ x = x := by
    by_cases hx : τ (τ x) = x
    · simp only [d, ite_eq_left hx]
    · have hn : τ x ≠ x := fun h ↦ hx ((congrArg τ h).trans h)
      simp only [d, ite_eq_right hx, hx, hn]
  let e := Equiv.subtypeEquivRight hfix
  have hsum := sum_fixed d hd f (fun x ↦ by dsimp only [d]; split <;> simp only [hf])
  exact hsum.trans (Equiv.sum_comp e (fun a ↦ f a.val))

/-- **Fixed-index restriction of a product.** In a commutative ring of characteristic two, let
$A,B$ be matrices indexed by a finite set $X$ carrying a permutation $\tau$ with $\tau^4=1$.
Assume both matrices
are invariant under applying $\tau$ to their row and column indices simultaneously. Then
restriction of $AB$ to the fixed indices is the product of the restricted matrices, even when
the fixed set is empty. For the regular group algebra this is the orbit-pairing argument behind
the Brauer restriction map.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§13, Proposition 13.2, equation (13.3) and Corollary 13.4, pp. 301–302)][dade1971simple]. -/
public theorem restrict_mul_fourth_power {k X : Type*} [CommRing k] [CharP k 2] [Fintype X]
    (τ : X → X) [Fintype {x // τ x = x}] (ht : ∀ x, τ (τ (τ (τ x))) = x) (A B : Matrix X X k)
    (hA : ∀ i j, A (τ i) (τ j) = A i j) (hB : ∀ i j, B (τ i) (τ j) = B i j) :
    let ι := @Subtype.val X (fun x ↦ τ x = x)
    (A * B).submatrix ι ι = A.submatrix ι ι * B.submatrix ι ι := by
  intro ι
  ext i j
  change (∑ x : X, A i x * B x j) = _
  apply sum_fixed_four τ ht
  intro x
  exact congrArg₂ (· * ·) (by simpa only [i.property] using hA i x)
    (by simpa only [j.property] using hB x j)

/-- **Parity of the odd-order set.** In a finite group $G$ the number of elements of odd order,
including the identity, is odd. Inversion pairs the remaining elements of odd order.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§13, fixed-point count in Proposition 13.2, equation (13.3), pp. 301–302)][dade1971simple]. -/
public theorem odd_card_odd_elements {G : Type*} [Group G] [Fintype G] :
    Odd (Finset.univ.filter fun x : G ↦ Odd (orderOf x)).card := by
  classical
  let f (x : G) : ZMod 2 := if Odd (orderOf x) then 1 else 0
  have he := sum_fixed (Inv.inv : G → G) inv_involutive f (fun x ↦ by simp [f])
  have hu (x : {x : G // x⁻¹ = x}) (hx : Odd (orderOf (x : G))) : (x : G) = 1 := by
    have hx2 : (x : G) ^ 2 = 1 := by
      simpa only [sq, x.property] using inv_mul_cancel (x : G)
    have hd := orderOf_dvd_of_pow_eq_one hx2
    apply orderOf_eq_one_iff.mp
    exact (Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_right (fun e ↦ by
      rw [e] at hx
      exact (by decide : ¬ Odd 2) hx)
  let one' : {x : G // x⁻¹ = x} := ⟨1, inv_one⟩
  have hs : ∑ x : {x : G // x⁻¹ = x}, f x = 1 := by
    rw [Finset.sum_eq_single one']
    · simp [one', f]
    · intro b _ hne
      exact ite_eq_right fun hb ↦ hne (Subtype.ext (hu b hb))
    · simp
  rw [hs] at he
  simp only [f, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at he
  exact ZMod.natCast_eq_one_iff_odd.mp he

end MathlibExt.GroupTheory.SimpleGroupQuaternionSylow
