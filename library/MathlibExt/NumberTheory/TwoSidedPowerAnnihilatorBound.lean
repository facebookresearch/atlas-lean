/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

/-!
# A bounded integral equation from two power presentations

## References

* J. S. Milne, *Algebraic Number Theory*, Exercise 2-5.
-/

open Polynomial Finset
namespace Algebra

private lemma characteristicWitness {A B : Type*} [CommRing A] [Nontrivial A] [CommRing B]
    [Algebra A B] {s : ℕ} (v : Fin s → B) (i₀ : Fin s) (h₀ : v i₀ = 1) (x : B)
    (h : ∀ i, x * v i ∈ Submodule.span A (Set.range v)) :
    ∃ f : A[X], f.Monic ∧ f.natDegree = s ∧ aeval x f = 0 := by
  classical
  let b := Pi.basisFun A (Fin s)
  let l := b.constr A v
  have lb (i : Fin s) : l (b i) = v i := b.constr_basis ..
  have incl : Submodule.span A (Set.range v) ≤ l.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨b i, lb i⟩
  choose w hw using fun i => incl (h i)
  let F := b.constr A w
  have commute : l.comp F = (Algebra.lmul A B x).comp l := by
    apply b.ext
    intro i
    change l (F (b i)) = x * l (b i)
    rw [lb, show F (b i) = w i from b.constr_basis .., hw]
  have pw (k : ℕ) (a) : l ((F ^ k) a) = x ^ k * l a := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ']; change l (F ((F ^ k) a)) = _
      rw [show l (F ((F ^ k) a)) = x * l ((F ^ k) a) from LinearMap.congr_fun commute _,
        ih, mul_assoc]
  refine ⟨F.charpoly, F.charpoly_monic, ?_, ?_⟩
  · rw [F.charpoly_natDegree]; simp
  · have H :=
      congrArg (fun f : Module.End A (Fin s → A) => l (f (b i₀))) F.aeval_self_charpoly
    change l (((aeval F) F.charpoly) (b i₀)) = l 0 at H
    rw [map_zero] at H
    rw [aeval_endomorphism] at H
    simp only [Polynomial.sum_def, map_sum, map_smul, pw, lb, h₀, mul_one] at H
    simpa only [Algebra.smul_def, aeval_def, eval₂_eq_sum, Polynomial.sum_def] using H

private lemma bounded {A B : Type*} [CommRing A] [Nontrivial A] [CommRing B] [Algebra A B]
    (u : Bˣ) (P Q : A[X]) {m n : ℕ} (hm : P.natDegree ≤ m) (hn : Q.natDegree ≤ n)
    (pos : 0 < m + n) (eq : aeval (u : B) P = aeval (u⁻¹ : Bˣ).val Q) :
    ∃ f : A[X], f.Monic ∧ f.natDegree = m + n ∧ aeval (aeval (u : B) P) f = 0 := by
  classical
  let v (i : Fin (m + n)) : B := (u : B) ^ i.val
  let S := Submodule.span A (Set.range v)
  have mem (k : ℕ) (hk : k < m + n) : (u : B) ^ k ∈ S :=
    Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
  apply characteristicWitness v ⟨0, pos⟩ (pow_zero _) _
  intro i
  by_cases lo : i.val < n
  · rw [aeval_eq_sum_range' (n := m + 1) (by omega), Finset.sum_mul]
    apply S.sum_mem
    intro j hj
    rw [smul_mul_assoc]; apply S.smul_mem
    change (u : B) ^ j * (u : B) ^ i.val ∈ S
    rw [← pow_add]; apply mem; have := Finset.mem_range.mp hj; omega
  · rw [eq, aeval_eq_sum_range' (n := n + 1) (by omega), Finset.sum_mul]
    apply S.sum_mem
    intro j hj
    rw [smul_mul_assoc]; apply S.smul_mem
    have hjle : j ≤ i.val := by have := Finset.mem_range.mp hj; omega
    change ((u⁻¹ : Bˣ) : B) ^ j * (u : B) ^ i.val ∈ S
    have split : (u : B) ^ i.val = (u : B) ^ j * (u : B) ^ (i.val - j) := by
      rw [← pow_add]; congr 1; omega
    rw [split, ← mul_assoc, ← mul_pow, u.inv_mul, one_pow, one_mul]; apply mem; omega

private lemma twoIrred (n : ℕ) (hn : 0 < n) : Irreducible ((X : ℚ[X]) ^ n - C 2) := by
  let f := (X : ℤ[X]) ^ n - C 2
  have mon : f.Monic := monic_X_pow_sub_C _ hn.ne'
  let I := Ideal.span {(2 : ℤ)}
  have pr : I.IsPrime :=
    (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr Int.prime_two
  have deg : f.natDegree = n := natDegree_X_pow_sub_C (2 : ℤ)
  have eis : f.IsEisensteinAt I := by
    apply mon.isEisensteinAt_of_mem_of_notMem pr.ne_top
    · intro i hi
      rw [deg] at hi
      rw [Ideal.mem_span_singleton]
      simp only [f, coeff_sub, coeff_X_pow, ite_eq_right (by omega : i ≠ n), coeff_C]
      split <;> norm_num
    · change f.coeff 0 ∉ Ideal.span {(2 : ℤ)} ^ 2
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      norm_num [f, coeff_X_pow, Ne.symm hn.ne']
  have ir :=
    (mon.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp
      (eis.irreducible pr mon.isPrimitive (deg ▸ hn))
  change Irreducible (Polynomial.map (algebraMap ℤ ℚ) ((X : ℤ[X]) ^ n - C (2 : ℤ))) at ir
  rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C] at ir
  exact ir

/-- **A sharp degree bound from positive and negative powers.**
Let $A$ be a nonzero commutative ring, $B$ a commutative $A$-algebra, $u\in B^\times$, and $x\in B$
with $x=f(u)=g(u^{-1})$ for polynomials $f,g$ over $A$ of degrees at most $m,n\ge1$. Then $x$ is a
root of a monic polynomial over $A$ of degree $m+n$, without assuming that the powers of the unit
are independent. The bound is attained for $m=1$ in every degree: a root of $T^{n+1}-2$ over the
rationals is twice its own inverse to the $n$th power and has degree $n+1$.

Source: posed as an exercise in J. S. Milne,
[*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), v3.08,
Exercise 2-5, p. 44, with Milne’s solution on p. 154. The degree bound and sharp examples
are derived here. -/
public theorem two_sided_power_presentations_monic_annihilator_degree_bound {A B : Type*}
    [CommRing A] [Nontrivial A] [CommRing B] [Algebra A B] (u : Bˣ) (P Q : A[X]) (m n : ℕ)
    (hm : 0 < m) (hn : 0 < n) (hP : P.natDegree ≤ m) (hQ : Q.natDegree ≤ n)
    (heq : aeval (u : B) P = aeval ((u⁻¹ : Bˣ) : B) Q) :
    (∃ f : A[X], f.Monic ∧ f.natDegree = m + n ∧ aeval (aeval (u : B) P) f = 0) ∧
      ∀ r : ℕ,
        0 < r →
          let f := (X : ℚ[X]) ^ (r + 1) - C 2
          let z := AdjoinRoot.root f
          Irreducible f ∧
            minpoly ℚ z = f ∧
              ∃ w : (AdjoinRoot f)ˣ,
                (w : AdjoinRoot f) = z ∧
                  z = 2 * ((w⁻¹ : (AdjoinRoot f)ˣ) : AdjoinRoot f) ^ r := by
  refine ⟨bounded u P Q hP hQ (by omega) heq, ?_⟩
  intro r _ f z
  have mon : f.Monic := monic_X_pow_sub_C _ (Nat.succ_ne_zero r)
  have ir : Irreducible f := twoIrred _ (Nat.succ_pos _)
  let twoSidedRadicalIrreducible : Fact (Irreducible f) := ⟨ir⟩
  have eq : z ^ (r + 1) = 2 := by
    have h := AdjoinRoot.eval₂_root f
    change eval₂ (algebraMap ℚ (AdjoinRoot f)) z (X ^ (r + 1) - C 2) = 0 at h
    apply sub_eq_zero.mp
    simpa using h
  have zn : z ≠ 0 := by
    intro e; rw [e, zero_pow (Nat.succ_ne_zero _)] at eq
    exact (by norm_num : (0 : AdjoinRoot f) ≠ 2) eq
  refine ⟨ir, ?_, Units.mk0 z zn, rfl, ?_⟩
  · rw [AdjoinRoot.minpoly_root mon.ne_zero, mon.leadingCoeff]; simp
  · change z = 2 * (z⁻¹) ^ r
    rw [← eq, pow_succ', mul_assoc, ← mul_pow, mul_inv_cancel₀ zn, one_pow, mul_one]


end Algebra
