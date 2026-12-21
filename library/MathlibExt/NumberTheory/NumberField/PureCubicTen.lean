/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# A missing integer in the cube-root-of-ten order

## References

* K. Conrad, *The ring of integers in a radical extension*, Example 3.6.
-/

namespace NumberField
open Polynomial

private lemma irred_ten : Irreducible (X^3 - 10 : ℤ[X]) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  apply Polynomial.Monic.irreducible_of_irreducible_map (φ := Int.castRingHom (ZMod 7))
  · apply monic_of_natDegree_le_of_coeff_eq_one 3 <;> compute_degree!
  · simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_ofNat]
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [Finset.mem_Icc, show (X^3 - 10 : (ZMod 7)[X]).natDegree = 3 by compute_degree!]
      decide
    · intro x
      simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_ofNat]
      exact (by decide +revert : ∀ y : ZMod 7, y ^ 3 - 10 ≠ 0) x

/-- **An algebraic integer missing from the cube-root-of-ten order.** For $\theta^3=10$ in a
field of characteristic zero, $(1+\theta+\theta^2)/3$ is integral over $\mathbb Z$ but does not
belong to $\mathbb Z[\theta]$. Thus the ordinary power order is not the full ring of integers.

Source: K. Conrad, [*The ring of integers in a radical extension*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/integersradical.pdf), Example 3.6, p. 3. -/
public theorem integral_notMem_cubeRootTen {K : Type*} [Field K] [CharZero K] {θ : K}
    (hθ : θ ^ 3 = 10) : let u := (1 + θ + θ^2) / 3
      IsIntegral ℤ u ∧ u ∉ Algebra.adjoin ℤ {θ} := by
  let u := (1 + θ + θ^2) / 3
  change IsIntegral ℤ u ∧ _
  have h3 : 3 * u = 1 + θ + θ^2 := by dsimp [u]; ring
  constructor
  · refine ⟨X^3 - X^2 - 3*X - 3, ?_, ?_⟩
    · apply monic_of_natDegree_le_of_coeff_eq_one 3 <;> compute_degree!
    · change aeval u (X^3 - X^2 - 3*X - 3 : ℤ[X]) = 0
      simp only [map_sub, map_pow, aeval_X, map_mul, map_ofNat]
      dsimp [u]
      linear_combination (θ^3 + 3*θ^2 + 3*θ + 11) / 27 * hθ
  · intro hu
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hu
    obtain ⟨g, hg⟩ := hu
    change aeval θ g = u at hg
    have hr : aeval θ (X^3 - 10 : ℤ[X]) = 0 := by
      simp only [map_sub, map_pow, aeval_X, map_ofNat, hθ, sub_self]
    have hm : (X^3 - 10 : ℤ[X]).Monic := by
      apply monic_of_natDegree_le_of_coeff_eq_one 3 <;> compute_degree!
    have hi : IsIntegral ℤ θ := ⟨_, hm, hr⟩
    have ha := (minpoly.irreducible hi).associated_of_dvd irred_ten
      (minpoly.isIntegrallyClosed_dvd hi hr)
    have hd : (X^3 - 10 : ℤ[X]) ∣ 1 + X + X^2 - 3*g := by
      apply ha.dvd_iff_dvd_left.mp
      apply minpoly.isIntegrallyClosed_dvd hi
      simp only [map_sub, map_add, map_one, aeval_X, map_pow, map_mul, map_ofNat]
      rw [hg]; exact sub_eq_zero.mpr h3.symm
    have h := (Polynomial.mapRingHom (Int.castRingHom (ZMod 3))).map_dvd hd
    change (X^3 - 10 : ℤ[X]).map _ ∣ (1 + X + X^2 - 3*g).map _ at h
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add, map_X,
      Polynomial.map_one, Polynomial.map_mul, Polynomial.map_ofNat] at h
    have h3p : (3 : (ZMod 3)[X]) = 0 := by exact CharP.cast_eq_zero _ 3
    rw [h3p, zero_mul, sub_zero] at h
    have h₂ : (1 + X + X^2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    have h₃ : (X^3 - 10 : (ZMod 3)[X]).natDegree = 3 := by compute_degree!
    have := natDegree_le_of_dvd h (fun e => by simp [e] at h₂)
    omega

end NumberField
