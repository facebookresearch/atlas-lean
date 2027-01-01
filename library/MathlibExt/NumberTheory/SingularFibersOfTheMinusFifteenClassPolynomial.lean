/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib

/-! # The singular-modulus order inside the quadratic ring of discriminant five -/

namespace MetaMathlibExt
open Polynomial Finset
private abbrev O :=
  QuadraticAlgebra ℤ 1 1

private abbrev gen : O :=
  ⟨-138510, 85995⟩

private noncomputable abbrev ord :=
  Algebra.adjoin ℤ ({ gen } : Set O)

private theorem member (x : O) : x ∈ ord ↔ (85995 : ℤ) ∣ x.im := by
  constructor
  · intro h;
    induction h using Algebra.adjoin_induction with
    | mem y hy => obtain rfl := Set.mem_singleton_iff.mp hy; exact dvd_rfl
    | algebraMap r => exact dvd_zero _
    | add x y _ _ hx hy => exact dvd_add hx hy
    | mul x y _ _ hx hy =>
      rw [QuadraticAlgebra.im_mul]
      exact
        dvd_add (dvd_add (dvd_mul_of_dvd_right hy _) (dvd_mul_of_dvd_left hx _))
          (dvd_mul_of_dvd_right hy _)
  · rintro ⟨t, h⟩; have gj : gen ∈ ord := Algebra.subset_adjoin (Set.mem_singleton _)
    have e : x = (algebraMap ℤ O (x.re + 138510 * t)) + (algebraMap ℤ O t) * gen := by
      apply QuadraticAlgebra.ext
      · change x.re = x.re + 138510 * t + (t * (-138510) + 0); ring
      · change x.im = 0 + (t * 85995 + 0 * (-138510) + 1 * 0 * 85995); rw [h]; ring
    rw [e]; exact ord.add_mem (ord.algebraMap_mem _) (ord.mul_mem (ord.algebraMap_mem _) gj)

private def residue : O →+ ZMod 85995
    where
  toFun x := x.im
  map_zero' := by change ((0 : ℤ) : ZMod 85995) = 0; norm_num
  map_add' x y := Int.cast_add _ _

private theorem index : ord.toSubring.toAddSubgroup.index = 85995 := by
  have eq : ord.toSubring.toAddSubgroup = residue.ker := by
    ext x
    exact (member x).trans (ZMod.intCast_zmod_eq_zero_iff_dvd x.im 85995).symm
  have sur : Function.Surjective residue := by
    intro y
    obtain ⟨t, ht⟩ := ZMod.intCast_surjective y; exact ⟨⟨0, t⟩, ht⟩
  rw [eq, AddSubgroup.index_eq_card];
  exact
    (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective residue sur).toEquiv).trans
      (Nat.card_zmod _)

private noncomputable def H {R : Type*} [CommRing R] : R[X] :=
  X ^ 2 + 191025 * X - 121287375

private theorem monicH : (H : ℤ[X]).Monic := by unfold H; monicity!

private theorem irr : Irreducible (H : ℚ[X]) := by
  have red (R : Type) [Field R] : (H : ℤ[X]).map (algebraMap ℤ R) = (H : R[X]) := by simp [H]
  rw [← red ℚ]; apply (monicH.irreducible_iff_irreducible_map_fraction_map).mp
  apply Polynomial.Monic.irreducible_of_irreducible_map (algebraMap ℤ (ZMod 2)) _ monicH
  rw [red]; apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · have deg : (H : (ZMod 2)[X]).natDegree = 2 := by unfold H; compute_degree!
    rw [deg]; decide
  · intro z; rw [Polynomial.IsRoot.def];
    simp only [H, eval_sub, eval_add, eval_pow, eval_X, eval_mul, eval_ofNat];
    exact (by decide +kernel : ∀ z : ZMod 2, z ^ 2 + 191025 * z - 121287375 ≠ 0) z

private def hval {R : Type*} [CommRing R] (z : R) :=
  z ^ 2 + 191025 * z - 121287375

private theorem relation {R : Type*} [CommRing R] (x : R) :
    hval (-138510 + 85995 * x) = 85995 ^ 2 * (x ^ 2 - x - 1) := by unfold hval; ring

private theorem good (p : ℕ) [Fact p.Prime] (hp : p ∉ ({ 3, 5, 7, 13 } : Finset ℕ)) :
    Set.BijOn (fun x : ZMod p ↦ -138510 + 85995 * x) {x | x ^ 2 - x - 1 = 0}
      {x | hval x = 0} := by
  have nz : (85995 : ZMod p) ≠ 0 := by
    have hn : ¬p ∣ 85995 := by
      intro dvd; have pp : p.Prime := Fact.out
      rw [show (85995 : ℕ) = 3 * 3 * 3 * 5 * 7 * 7 * 13 by decide] at dvd
      simp only [pp.dvd_mul, Nat.dvd_prime (by decide : Nat.Prime 3),
        Nat.dvd_prime (by decide : Nat.Prime 5), Nat.dvd_prime (by decide : Nat.Prime 7),
        Nat.dvd_prime (by decide : Nat.Prime 13), pp.ne_one, false_or] at dvd
      apply hp; simp only [mem_insert, mem_singleton]; tauto
    exact_mod_cast (ZMod.natCast_eq_zero_iff 85995 p).not.mpr hn
  refine ⟨?_, ?_, ?_⟩
  · intro x hx; change hval _ = 0; rw [relation, show x ^ 2 - x - 1 = 0 from hx, mul_zero]
  · intro x _ y _ e; change -138510 + 85995 * x = -138510 + 85995 * y at e;
    exact mul_left_cancel₀ nz (add_left_cancel e)
  · intro y hy; let x : ZMod p := (y + 138510) / 85995;
    have e : -138510 + 85995 * x = y := by dsimp [x]; field_simp; ring
    have h := relation x; rw [e, show hval y = 0 from hy] at h;
    exact ⟨x, (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ nz), e⟩

private theorem collision (p : ℕ) (h : (p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 13)) :
    ∃ r : ZMod p,
      (∀ x : ZMod p, hval x = (x - r) ^ 2) ∧
        r.val = (if p = 3 ∨ p = 5 then 0 else if p = 7 then 6 else 5) :=
  by rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem sol (p : ℕ) [Fact p.Prime] :
    (∃ r : ZMod p, ∀ x : ZMod p, hval x = (x - r) ^ 2) ↔ p ∈ ({ 3, 5, 7, 13 } : Finset ℕ) := by
  constructor
  · rintro ⟨r, hr⟩; by_contra notin
    have z := hr 0; have o := hr 1; unfold hval at z o
    have eq : (2 : ZMod p) * r = -191025 := by linear_combination o - z
    have d : (36975700125 : ZMod p) = 0 := by linear_combination (191025 - 2 * r) * eq - 4 * z
    have hd : p ∣ 36975700125 := (ZMod.natCast_eq_zero_iff _ p).mp (by exact_mod_cast d)
    have pp : p.Prime := Fact.out
    rw [show (36975700125 : ℕ) = 5 * 85995 * 85995 by decide] at hd
    have fac : p ∣ 5 ∨ p ∣ 85995 := by simp only [pp.dvd_mul] at hd; tauto
    rcases fac with q | q
    · rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp q with e | e
      · exact pp.ne_one e
      · exact notin (by simp [e])
    · rw [show (85995 : ℕ) = 3 * 3 * 3 * 5 * 7 * 7 * 13 by decide] at q
      simp only [pp.dvd_mul, Nat.dvd_prime (by decide : Nat.Prime 3),
        Nat.dvd_prime (by decide : Nat.Prime 5), Nat.dvd_prime (by decide : Nat.Prime 7),
        Nat.dvd_prime (by decide : Nat.Prime 13), pp.ne_one, false_or] at q
      apply notin; simp only [mem_insert, mem_singleton]; tauto
  · intro h; simp only [mem_insert, mem_singleton] at h; obtain ⟨r, hr, _⟩ := collision p h;
    exact ⟨r, hr⟩

/-- **Singular reductions of the class polynomial of discriminant minus fifteen**

The CM values $(-191025\pm85995\sqrt5)/2$ have polynomial $H(T)=T^2+191025T-121287375$.
For $w=(1+\sqrt5)/2$, the larger value $j=-138510+85995w$ generates the order
$\mathbb Z[j]=\mathbb Z+85995\mathbb Zw$. Its index is $85995=3^3\cdot5\cdot7^2\cdot13$
and $\operatorname{disc}H=5\cdot85995^2$. For primes $p$ other than $3,5,7,13$, the
map $x\mapsto -138510+85995x$ bijects the roots of $x^2-x-1$ with those of $H$ modulo $p$.
At $3,5,7,13$ the double roots are respectively $0,0,6,5$. At $19$ the roots are
$5,15$, at $31$ they are $11,17$, and at $2,37,43$ there are none. Only 5 divides the
field discriminant 5. The input identifying the Hilbert class field of $\mathbb Q(\sqrt{-15})$
as $\mathbb Q(\sqrt{-15},j)$ is the CM theorem; the calculation here concerns the order
generated by $j$, not a new proof of that identification.

Source: Henri Cohen, [An Introduction to Modular Forms](https://arxiv.org/pdf/1809.10907#page=28),
§3.9, Theorem 3.35 and the example of discriminant $-15$, pp. 27–28. -/
public theorem singular_fibers_of_the_minus_fifteen_class_polynomial :
    let O := QuadraticAlgebra ℤ 1 1
    let j : QuadraticAlgebra ℤ 1 1 := ⟨-138510, 85995⟩
    let A := Algebra.adjoin ℤ ({ j } : Set O)
    let H (p : ℕ) (x : ZMod p) := x ^ 2 + 191025 * x - 121287375
    Irreducible (X ^ 2 + 191025 * X - 121287375 : ℚ[X]) ∧
      j ^ 2 + 191025 * j - 121287375 = 0 ∧
        (∀ x : O, x ∈ A ↔ (85995 : ℤ) ∣ x.im) ∧
          A.toSubring.toAddSubgroup.index = 85995 ∧
            (191025 ^ 2 + 4 * 121287375 : ℤ) = 5 * 85995 ^ 2 ∧
              (∀ p : ℕ,
                  ∀ _ : Fact p.Prime,
                    p ∉ ({ 3, 5, 7, 13 } : Finset ℕ) →
                      Set.BijOn (fun x : ZMod p ↦ -138510 + 85995 * x) {x | x ^ 2 - x - 1 = 0}
                        {x | H p x = 0}) ∧
                (∀ p : ℕ,
                    ∀ _ : Fact p.Prime,
                      (∃ r : ZMod p, ∀ x, H p x = (x - r) ^ 2) ↔
                        p ∈ ({ 3, 5, 7, 13 } : Finset ℕ)) ∧
                  (∀ p ∈ ({ 3, 5, 7, 13 } : Finset ℕ),
                      ∃ r : ZMod p,
                        (∀ x, H p x = (x - r) ^ 2) ∧
                          r.val = if p = 3 ∨ p = 5 then 0 else if p = 7 then 6 else 5) ∧
                    univ.filter (fun x : ZMod 19 ↦ H 19 x = 0) = { 5, 15 } ∧
                      univ.filter (fun x : ZMod 31 ↦ H 31 x = 0) = { 11, 17 } ∧
                        (∀ x : ZMod 2, H 2 x ≠ 0) ∧
                          (∀ x : ZMod 37, H 37 x ≠ 0) ∧ (∀ x : ZMod 43, H 43 x ≠ 0) := by
  intro o j a h;
  refine ⟨irr, ?_, member, index, by decide, fun p _ ↦ good p, fun p _ ↦ sol p, ?_, ?_⟩
  · apply QuadraticAlgebra.ext <;> decide +kernel
  · intro p hp; simp only [mem_insert, mem_singleton] at hp; exact collision p hp
  · dsimp only [h]; decide +kernel

end MetaMathlibExt
