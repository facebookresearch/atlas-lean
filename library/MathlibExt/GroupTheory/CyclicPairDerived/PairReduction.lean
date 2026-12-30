/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.CyclicPairDerived.QuadraticActions
import Mathlib.Tactic

/-!
# Products of two commutator differences

Suppose each commutator in a quadratic action acts as one plus a
square-zero element. For two such differences `u` and `v`, the
quadratic relation for the product of the commutators gives
`u * v * u = v * u * v`. Inverting one commutator shows twice either
product is zero. When all these products vanish, we obtain formulas
for commutators and anticommutators in the action ring.
-/

open scoped commutatorElement

namespace MathlibExt.GroupTheory.CyclicPairDerived

variable {G R S : Type*} [Group G] [Ring R] [Ring S] {ρ : G →* R}

/-- The difference between the image of a group element and one. -/
@[expose] public def diff (ρ : G →* R) (x : G) : R := ρ x - 1

/-- The square-zero condition for differences of commutators. -/
@[expose] public def SquareZero (ρ : G →* R) : Prop :=
  ∀ x ∈ commutatorSet G, diff ρ x * diff ρ x = 0

/-- A quadratic action with square-zero commutator differences for which
the product of any three such differences with equal outer factors vanishes. -/
public structure Reduced (ρ : G →* R) : Prop where
  quadratic : Quadratic ρ
  square : SquareZero ρ
  triple : ∀ x ∈ commutatorSet G, ∀ y ∈ commutatorSet G, diff ρ x * diff ρ y * diff ρ x = 0

/-- The quadratic identities are preserved by applying a ring homomorphism. -/
public theorem Quadratic.map (q : Quadratic ρ) (π : R →+* S) :
    Quadratic (π.toMonoidHom.comp ρ) := by
  intro x
  obtain ⟨r, hr⟩ := q x
  refine ⟨r, ?_⟩
  change π (ρ x) * (π (ρ x) - 1) = r • (π (ρ x) - 1)
  simpa only [map_mul, map_sub, map_one, map_zsmul] using congrArg π hr

private theorem inv_eq {x : G} (hx : diff ρ x * diff ρ x = 0) :
    ρ x⁻¹ = 1 - diff ρ x := by
  apply ((Group.isUnit x).map ρ).mul_right_inj.mp
  rw [← map_mul, mul_inv_cancel, map_one]
  unfold diff at *
  linear_combination (norm := noncomm_ring) hx

private theorem pair_eq (q : Quadratic ρ) {x y : G}
    (hx : diff ρ x * diff ρ x = 0) (hy : diff ρ y * diff ρ y = 0) :
    ∃ t : ℤ, diff ρ x * diff ρ y + ((1 + t : ℤ) • (diff ρ y * diff ρ x)) =
      t • (diff ρ x + diff ρ y) := by
  obtain ⟨r, hr⟩ := q.trace (x * y)
  rw [map_mul, mul_inv_rev, map_mul, inv_eq hx, inv_eq hy] at hr
  refine ⟨r - 1, ?_⟩
  rw [add_sub_cancel, sub_smul, one_smul]
  generalize hu : diff ρ x = u at *
  generalize hv : diff ρ y = v at *
  have ex : ρ x = 1 + u := by rw [← hu, diff]; abel
  have ey : ρ y = 1 + v := by rw [← hv, diff]; abel
  rw [ex, ey] at hr
  simp only [mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, smul_add, smul_sub] at hr ⊢
  linear_combination (norm := abel) hr

private theorem sandwich {u v : R} {t : ℤ} (hu : u * u = 0) (hv : v * v = 0)
    (h : u * v + (1 + t) • (v * u) = t • (u + v)) :
    u * v * u = t • (v * u) ∧ v * u * v = t • (v * u) := by
  constructor
  · have he := congrArg (fun z ↦ z * u) h
    rwa [add_mul, smul_mul_assoc, mul_assoc v, hu, mul_zero, smul_zero, add_zero,
      smul_mul_assoc, add_mul, hu, zero_add] at he
  · have he := congrArg (fun z ↦ v * z) h
    rwa [mul_add, mul_smul_comm, ← mul_assoc v v, hv, zero_mul, smul_zero, add_zero,
      mul_smul_comm, mul_add, hv, add_zero, ← mul_assoc] at he

private theorem swap_triple (q : Quadratic ρ) (z : SquareZero ρ)
    {x y : G} (hx : x ∈ commutatorSet G) (hy : y ∈ commutatorSet G) :
    diff ρ x * diff ρ y * diff ρ x = diff ρ y * diff ρ x * diff ρ y := by
  obtain ⟨_, he⟩ := pair_eq q (z _ hx) (z _ hy)
  obtain ⟨hu, hv⟩ := sandwich (z _ hx) (z _ hy) he
  exact hu.trans hv.symm

/-- If the commutator differences in a quadratic action have square zero,
twice each alternating product of length three is zero. -/
public theorem twice_triple (q : Quadratic ρ) (z : SquareZero ρ)
    {x y : G} (hx : x ∈ commutatorSet G) (hy : y ∈ commutatorSet G) :
    (2 : ℤ) • (diff ρ x * diff ρ y * diff ρ x) = 0 := by
  have hi : x⁻¹ ∈ commutatorSet G := by
    obtain ⟨a, b, rfl⟩ := hx
    rw [commutatorElement_inv]
    exact ⟨b, a, rfl⟩
  have he := swap_triple q z hi hy
  have hv : diff ρ x⁻¹ = -diff ρ x := by rw [diff, inv_eq (z _ hx)]; abel
  rw [hv, neg_mul, neg_mul, mul_neg, neg_neg, mul_neg, neg_mul, ← swap_triple q z hx hy] at he
  rw [two_smul ℤ]
  exact eq_neg_iff_add_eq_zero.mp he

/-- In a reduced action the anticommutator of two commutator differences
is an integer multiple of their sum and is annihilated by that integer. -/
public theorem Reduced.anticommutator (q : Reduced ρ) {x y : G}
    (hx : x ∈ commutatorSet G) (hy : y ∈ commutatorSet G) :
    let u := diff ρ x
    let v := diff ρ y
    ∃ t : ℤ, u * v + v * u = t • (u + v) ∧ t • (u * v + v * u) = 0 := by
  obtain ⟨t, he⟩ := pair_eq q.quadratic (q.square _ hx) (q.square _ hy)
  have hv := (sandwich (q.square _ hx) (q.square _ hy) he).1.symm.trans
    (q.triple _ hx _ hy)
  rw [add_smul, one_smul, hv, add_zero] at he
  refine ⟨t, he, ?_⟩
  have hu := congrArg (fun a ↦ diff ρ x * a) he
  rw [mul_add, ← mul_assoc, q.square _ hx, zero_mul, ← mul_assoc, q.triple _ hx _ hy,
    add_zero, mul_smul_comm, mul_add, q.square _ hx, zero_add] at hu
  rw [smul_add, hv, ← hu, add_zero]

/-- In a reduced action the difference for the commutator of two
commutators is the ring commutator of their differences. -/
public theorem Reduced.bracket (q : Reduced ρ) {x y : G}
    (hx : x ∈ commutatorSet G) (hy : y ∈ commutatorSet G) :
    diff ρ ⁅x, y⁆ = diff ρ x * diff ρ y - diff ρ y * diff ρ x := by
  rw [diff, commutatorElement_def, map_mul, map_mul, map_mul, inv_eq (q.square _ hx),
    inv_eq (q.square _ hy)]
  have h (g : G) : ρ g = 1 + diff ρ g := by rw [diff]; abel
  rw [h x, h y]
  let u := diff ρ x
  let v := diff ρ y
  have e : (1 + u) * (1 + v) * (1 - u) = 1 + v + u * v - v * u := by
    linear_combination (norm := noncomm_ring) -(q.square _ hx) - q.triple _ hx _ hy
  rw [e]
  linear_combination (norm := noncomm_ring) -(q.square _ hy) -
    u * q.square _ hy + q.triple _ hy _ hx

end MathlibExt.GroupTheory.CyclicPairDerived
