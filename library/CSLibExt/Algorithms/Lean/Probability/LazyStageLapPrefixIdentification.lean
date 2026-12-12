/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic

/-! # Identifying geometric stage delays from an early completion histogram -/

@[expose] public section
namespace LapStall
open Polynomial

/-- **The excess-clock series convolves the geometric hold counts of the stages.**
A stage with hold probability $q$ contributes weight $q^k$ at $k$ extra clocks.
For independent stages with hold probabilities in $[0,1)$, the omitted successful-advance
factors multiply to the positive probability of no holds. The coefficients are then the
completion probabilities normalized by this zero-stall mass.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite probabilistic paths, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies finite random
paths. The normalized stage series is local. Defined here. -/
noncomputable def excess (s : List ℚ) : PowerSeries ℚ :=
  (s.map (fun q => PowerSeries.mk (fun k => q^k))).prod

private noncomputable def den (s : List ℚ) : Polynomial ℚ := (s.map (fun q => 1-C q*X)).prod

private theorem degOne (q : ℚ) : (1-C q*X).natDegree ≤ 1 := by
  apply (natDegree_sub_le _ _).trans
  apply max_le <;> first | simp | exact (natDegree_mul_le).trans (by simp)

private theorem degree (s : List ℚ) : (den s).natDegree ≤ s.length := by
  induction s with
  | nil => simp [den]
  | cons a s ih => change ((1-C a*X)*den s).natDegree ≤ _
                   have h := natDegree_mul_le (p:=1-C a*X) (q:=den s); simp only [List.length_cons]
                   have := degOne a; omega

private theorem geometric (q : ℚ) : ((1-C q*X : Polynomial ℚ) : PowerSeries ℚ)*
    PowerSeries.mk (fun k => q^k)=1 := by
  let a : PowerSeries ℚ := PowerSeries.mk (fun k => q^k)
  change _*a=_
  rw [Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_X]
  rw [sub_mul,one_mul,
    show (PowerSeries.C q*PowerSeries.X)*a=PowerSeries.C q*(a*PowerSeries.X) by ring]
  apply PowerSeries.ext; intro k; cases k with
  | zero => simp [a]
  | succ k => simp [a,PowerSeries.coeff_C_mul,PowerSeries.coeff_succ_mul_X,pow_succ]; ring

private theorem inverse (s : List ℚ) : (den s : PowerSeries ℚ)*excess s=1 := by
  induction s with
  | nil => simp [den,excess]
  | cons a s ih =>
    change (((1-C a*X)*den s : Polynomial ℚ) : PowerSeries ℚ)*
      (PowerSeries.mk (fun k => a^k)*excess s)=1
    rw [Polynomial.coe_mul,mul_mul_mul_comm,geometric,ih,one_mul]

private theorem reflected (s : List ℚ) : (den s).reflect s.length=
    ((s : Multiset ℚ).map (fun q => X-C q)).prod := by
  induction s with
  | nil => simp [den]
  | cons q s ih =>
    rw [List.length_cons,Nat.add_comm s.length 1]
    change ((1-C q*X)*den s).reflect (1+s.length)=(X-C q)*_
    rw [reflect_mul _ _ (degOne q) (degree s),ih,reflect_sub,reflect_one]
    have t : (C q*X).reflect 1=C q := by
      rw [reflect_C_mul]; simp
    rw [t,pow_one]; simp [Multiset.map_coe,Multiset.prod_coe,List.prod_eq_foldr]

/-- **The first stage-count-plus-one normalized masses identify the multiset of all hold rates.**
The stage count is known. Multiplication by the finite denominator removes every
geometric stage factor. If prefixes through the stage count agree, the denominators
differ by a multiple of a higher power of the clock variable than their degrees, so
they coincide. Reflecting them at the known length gives monic polynomials whose
roots are the rates, with all multiplicities, including zero rates. Stage order is
invisible. The algebraic statement also applies to arbitrary rational parameters.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite probabilistic paths, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives finite random
computations. The prefix identification is local. Proved here. -/
theorem identify (s t : List ℚ) (len : s.length = t.length) :
    (∀ k ≤ s.length,PowerSeries.coeff k (excess s)=PowerSeries.coeff k (excess t)) ↔ s.Perm t := by
  constructor
  · intro eq
    have div : (PowerSeries.X : PowerSeries ℚ)^(s.length+1) ∣ excess s-excess t := by
      apply PowerSeries.X_pow_dvd_iff.mpr; intro k hk; rw [map_sub,eq k (by omega),sub_self]
    have prod : ((den s-den t : Polynomial ℚ) : PowerSeries ℚ)=
        -((den s : PowerSeries ℚ)*(den t : PowerSeries ℚ))*(excess s-excess t) := by
      rw [Polynomial.coe_sub]; have l := inverse s; have r := inverse t
      linear_combination (den t : PowerSeries ℚ)*l - (den s : PowerSeries ℚ)*r
    have z := dvd_mul_of_dvd_right div (-((den s : PowerSeries ℚ)*(den t : PowerSeries ℚ)))
    rw [←prod] at z; have zero := PowerSeries.X_pow_dvd_iff.mp z
    have de : den s=den t := by
      apply sub_eq_zero.mp; ext k; by_cases small : k ≤ s.length
      · simpa only [coeff_zero,Polynomial.coeff_coe] using zero k (by omega)
      · have bound := (natDegree_sub_le (den s) (den t)).trans (max_le (degree s) (len ▸ degree t))
        simp only [coeff_zero]; exact coeff_eq_zero_of_natDegree_lt (by omega)
    have h := congrArg (fun p : Polynomial ℚ => (p.reflect s.length).roots) de
    change ((den s).reflect s.length).roots=((den t).reflect s.length).roots at h
    rw [reflected,len,reflected,roots_multiset_prod_X_sub_C,roots_multiset_prod_X_sub_C] at h
    exact Quotient.exact h
  · intro p k _; have e := (p.map (fun q : ℚ => PowerSeries.mk (fun j => q^j))).prod_eq
    exact congrArg (PowerSeries.coeff k) e

end LapStall
