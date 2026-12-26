/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import MathlibExt.FieldTheory.Finite.NormOneCount

/-!
# Affine Hermitian evaluation points over a quadratic finite field extension

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.23(1), equation (5.5), p. 111, asks for the $p^3$
affine points over $\mathbb F_{p^2}$ for prime $p$. For a quadratic extension of any finite
base field, the vertical and horizontal fiber counts and the bijection preserving the first
coordinate are proved here.
-/

public section

namespace FiniteField

open Module Finset

variable (K E : Type*) [Field K] [Field E] [Algebra K E] [Finite E]

private lemma equation_iff (h : finrank K E = 2) (x y : E) :
    y ^ Nat.card K + y = x ^ (Nat.card K + 1) ↔ Algebra.trace K E y = Algebra.norm K x := by
  have ht := algebraMap_trace_eq_sum_pow K E y
  have hn := algebraMap_norm_eq_pow_sum K E x
  simp only [h, sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one] at ht hn
  rw [← (algebraMap K E).injective.eq_iff, ht, hn, add_comm (Nat.card K) 1, add_comm (y ^ _)]

private noncomputable def ordinateEquiv (h : finrank K E = 2) (x : E) :
    {y : E // y ^ Nat.card K + y = x ^ (Nat.card K + 1)} ≃ K := by
  let T := Algebra.trace K E
  let witness := Algebra.trace_surjective K E (Algebra.norm K x)
  let a := witness.choose
  have ha : T a = Algebra.norm K x := witness.choose_spec
  have he : {y : E // y ^ Nat.card K + y = x ^ (Nat.card K + 1)} ≃
      {y : E // T y = T a} := Equiv.subtypeEquivRight fun y ↦ by
    rw [equation_iff K E h, show T a = _ from ha]
  have hk := LinearMap.finrank_range_add_finrank_ker T
  have ht : T.range = ⊤ := LinearMap.range_eq_top.mpr (Algebra.trace_surjective K E)
  rw [ht, finrank_top, finrank_self, h] at hk
  exact (he.trans (T.toAddMonoidHom.fiberEquivKer a)).trans
    (LinearEquiv.ofFinrankEq (R := K) T.ker K (by rw [finrank_self]; omega)).toEquiv

/-- **Affine point indexing and vertical fibers of the Hermitian equation.**
Let $E$ be a finite field of dimension two over a subfield $K$, and let $q=|K|$. For every
$x\in E$, precisely $q$ ordinates satisfy $y^q+y=x^{q+1}$. The set of affine solutions is in
bijection with $E\times K$ by a bijection preserving the first coordinate, and therefore has
$q^3$ elements.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.23(1), equation (5.5), p. 111. The exercise asks for
the total point count for a prime base field. The extension to arbitrary finite base fields,
the vertical fiber count and the first-coordinate-preserving bijection are proved here. -/
theorem hermitian_affine_grid (h : finrank K E = 2) :
    let q := Nat.card K
    let P := {p : E × E // p.2 ^ q + p.2 = p.1 ^ (q + 1)}
    (∀ x : E, Nat.card {y : E // y ^ q + y = x ^ (q + 1)} = q) ∧
      (∃ e : P ≃ E × K, ∀ z, (e z).1 = z.val.1) ∧ Nat.card P = q ^ 3 := by
  intro q P
  let e : P ≃ E × K := (Equiv.subtypeProdEquivSigmaSubtype _).trans
    (Equiv.sigmaEquivProdOfEquiv (ordinateEquiv K E h))
  refine ⟨fun x ↦ Nat.card_congr (ordinateEquiv K E h x), ⟨e, fun _ ↦ rfl⟩, ?_⟩
  rw [Nat.card_congr e, Nat.card_prod, Module.natCard_eq_pow_finrank (K := K), h]
  exact (pow_succ q 2).symm

/-- **Horizontal fibers of the affine Hermitian equation.**
Let $E/K$ be a quadratic extension of finite fields and $q=|K|$. At a prescribed ordinate
$y\in E$, the number of $x\in E$ satisfying $y^q+y=x^{q+1}$ is one if the field trace of $y$
is zero, and $q+1$ otherwise.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.23(1), equation (5.5), p. 111. This refines the
point count by ordinate and generalizes the prime base field to any finite field. -/
theorem hermitian_horizontal_count (h : finrank K E = 2) (y : E) [DecidableEq K] :
    let q := Nat.card K
    Nat.card {x : E // y ^ q + y = x ^ (q + 1)} =
      if Algebra.trace K E y = 0 then 1 else q + 1 := by
  classical
  intro q
  let := Fintype.ofFinite E
  have : Finite K := Finite.of_injective _ (algebraMap K E).injective
  let := Fintype.ofFinite K
  let b := Algebra.trace K E y
  let P := {x : E // y ^ q + y = x ^ (q + 1)}
  have he : P ≃ {x : E // Algebra.norm K x = b} := Equiv.subtypeEquivRight fun x ↦
    (equation_iff K E h x y).trans eq_comm
  rw [Nat.card_congr he]
  split_ifs with hb
  · change b = 0 at hb
    rw [hb]
    simp [Nat.card_eq_fintype_card, Algebra.norm_eq_zero_iff]
  · change b ≠ 0 at hb
    obtain ⟨a, ha⟩ := norm_surjective K E b
    have h₀ : a ≠ 0 := fun hz ↦ hb (by simpa [hz] using ha.symm)
    let e : {z : E // Algebra.norm K z = 1} ≃ {x : E // Algebra.norm K x = b} :=
      (Equiv.mulLeft₀ a h₀).subtypeEquiv fun z ↦ by
        simp only [Equiv.mulLeft₀_apply, map_mul, ha]
        conv_rhs => rhs; rw [← mul_one b]
        exact (mul_right_inj' hb).symm
    have hcard : Fintype.card E = q ^ 2 := by
      rw [Fintype.card_eq_nat_card, Module.natCard_eq_pow_finrank (K := K), h]
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact card_norm_eq_one_of_card_eq_sq Fintype.card_eq_nat_card hcard

end FiniteField
