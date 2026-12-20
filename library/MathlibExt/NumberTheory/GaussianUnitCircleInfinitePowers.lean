/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Tactic

/-!
# A Gaussian rational on the unit circle with infinitely many powers

## References

* J. S. Milne, *Algebraic Number Theory*, v3.08, Remark 5.7.
-/

namespace Complex
open Polynomial
open scoped ComplexConjugate

/-- **A Gaussian rational on the unit circle with infinitely many powers.**
Both $z=(3+4i)/5$ and its conjugate have complex absolute value one. The number $z$ is
not an algebraic integer, and its nonnegative powers are pairwise distinct.

Source: J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), version 3.08, Remark 5.7, p. 87, gives the unit-circle counterexample and infinitude of its powers. The rational minimal polynomial and injective parametrization are derived here. -/
public theorem gaussian_unit_circle_infinite_powers :
    let z : ℂ := (3+4*I)/5
    ‖z‖=1 ∧ ‖conj z‖=1 ∧ minpoly ℚ z = X^2-C (6/5 : ℚ)*X+1 ∧ ¬ IsIntegral ℤ z ∧
      Function.Injective (fun n : ℕ => z^n) ∧ (Set.range fun n : ℕ => z^n).Infinite := by
  intro z
  have norm : ‖z‖=1 := by
    have e : ‖z‖^2=1 := by
      rw [Complex.sq_norm]; norm_num [z,normSq_apply,Complex.mul_re,Complex.mul_im]
    nlinarith [norm_nonneg z]
  let f : ℚ[X] := X^2-C (6/5)*X+1
  have nd : f.natDegree=2 := by dsimp [f]; compute_degree!
  have ir : Irreducible f := irreducible_of_degree_le_three_of_not_isRoot (by simp [nd]) (by
    intro t ht; change eval t f=0 at ht; simp [f] at ht; nlinarith [sq_nonneg (t-3/5)])
  have hm : f.Monic := by dsimp [f]; monicity!
  have eval : aeval z f=0 := by
    apply Complex.ext <;> norm_num [f,z,Complex.mul_re,Complex.mul_im,pow_two]
  have tr : z+conj z=((6/5 : ℚ) : ℂ) := by
    apply Complex.ext <;> norm_num [z,Complex.mul_re,Complex.mul_im,map_ofNat]
  have nonint : ¬ IsIntegral ℤ z := by
    intro h
    have h' : IsIntegral ℤ (conj z) := h.map Complex.conjAe
    have rat : IsIntegral ℤ (6/5 : ℚ) := isIntegral_ratCast_iff.mp (tr ▸ h.add h')
    obtain ⟨m,hm⟩ := (isIntegrallyClosed_iff ℚ).mp (inferInstance : IsIntegrallyClosed ℤ) rat
    change (m : ℚ) = 6/5 at hm
    have : m*5=6 := by exact_mod_cast (eq_div_iff (by norm_num : (5:ℚ)≠0)).mp hm
    omega
  have inj : Function.Injective (fun n : ℕ => z^n) := by
    intro i j e; wlog le : i≤j generalizing i j
    · exact (this e.symm (by omega)).symm
    by_contra ne
    have nz : z≠0 := fun H => by simp [H] at norm
    have H : z^(j-i)=1 := by
      apply mul_left_cancel₀ (pow_ne_zero i nz)
      rw [←pow_add,Nat.add_sub_of_le le,mul_one]; exact e.symm
    exact nonint (IsIntegral.of_pow (by omega : 0 < j-i) (H ▸ isIntegral_one))
  exact ⟨norm,by simpa using norm,(minpoly.eq_of_irreducible_of_monic ir eval hm).symm,
    nonint,inj,Set.infinite_range_of_injective inj⟩

end Complex
