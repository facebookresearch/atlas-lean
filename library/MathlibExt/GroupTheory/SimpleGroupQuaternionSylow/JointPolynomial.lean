/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.OddSpectrum
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# A common polynomial for the principal two-block of two groups

The same polynomial in the odd-order sum realizes the principal indicator in both groups.
It is zero at zero and one at every principal scalar of either group, over the localization.
-/

namespace MathlibExt.GroupTheory.SimpleGroupQuaternionSylow

open BurnsidePaqb Polynomial

private theorem separator {R : Type*} [CommRing R] (S : Finset R) (hS : ∀ x ∈ S, IsUnit x) :
    ∃ p : R[X], p.eval 0 = 0 ∧ ∀ x ∈ S, p.eval x = 1 := by
  classical
  let q (a : R) := 1 - C (Ring.inverse a) * X
  refine ⟨1 - ∏ a ∈ S, q a, ?_, fun x hx ↦ ?_⟩
  · simp [q, eval_prod]
  · have hz : (∏ a ∈ S, (q a).eval x) = 0 :=
      Finset.prod_eq_zero hx (by simp [q, Ring.inverse_mul_cancel x (hS x hx)])
    simp only [eval_sub, eval_one, eval_prod, hz, sub_zero]

private noncomputable abbrev weight {G : Type} [Group G] [Fintype G]
    (I : Ideal (integralClosure ℤ ℂ)) [I.IsPrime] (c : Irr G) : Localization.AtPrime I :=
  algebraMap _ _ (oddClassScalar c)

open Classical in
/-- **Simultaneous principal-block polynomial.** For any two finite groups $G,H$ and the same
maximal ideal $I$ above two, there exists one polynomial over the local ring at $I$ with zero
constant term. For each of $G,H$, evaluation at the scalar of the odd-order class sum gives one
on the principal congruence class and zero elsewhere. This also covers a trivial group and
requires no inclusion between the groups.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§13, principal-block comparison of Theorem 13.27)][dade1971simple]. -/
public theorem common_principal_polynomial (G H : Type) [Group G] [Fintype G] [Group H] [Fintype H]
    (I : Ideal (integralClosure ℤ ℂ)) [I.IsMaximal] [I.LiesOver (Ideal.span ({2} : Set ℤ))] :
    ∃ p : Polynomial (Localization.AtPrime I), p.eval 0 = 0 ∧
      (∀ c : Irr G, p.eval (algebraMap _ _ (oddClassScalar c)) =
        if c ∈ principalCongruenceClass G I then 1 else 0) ∧
      ∀ d : Irr H, p.eval (algebraMap _ _ (oddClassScalar d)) =
        if d ∈ principalCongruenceClass H I then 1 else 0 := by
  classical
  let S (K : Type) [Group K] [Fintype K] := (principalCongruenceClass K I).image (weight I)
  have hu (K : Type) [Group K] [Fintype K] (x : Localization.AtPrime I) (hx : x ∈ S K) :
      IsUnit x := by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
    exact IsLocalization.map_units (Localization.AtPrime I)
      (⟨oddClassScalar c, oddClassScalar_notMem I hc⟩ : I.primeCompl)
  obtain ⟨p, h0, h1⟩ := separator (S G ∪ S H) (fun x hx ↦
    (Finset.mem_union.mp hx).elim (hu G x) (hu H x))
  have hval (K : Type) [Group K] [Fintype K] (hK : S K ⊆ S G ∪ S H) (c : Irr K) :
      p.eval (weight I c) = if c ∈ principalCongruenceClass K I then 1 else 0 := by
    by_cases hc : c ∈ principalCongruenceClass K I
    · exact (h1 _ (hK (Finset.mem_image_of_mem _ hc))).trans (ite_eq_left hc).symm
    · simpa only [weight, oddClassScalar_eq_zero_of_notMem I hc, map_zero, ite_eq_right hc] using h0
  exact ⟨p, h0, hval G Finset.subset_union_left, hval H Finset.subset_union_right⟩

end MathlibExt.GroupTheory.SimpleGroupQuaternionSylow
