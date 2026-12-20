/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.Algebra.CubicDiscriminant
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A cubic of discriminant 124 squared and Galois group of order three

## References
* Robert B. Ash, [*Abstract Algebra: The Basic Graduate Year*, Chapter 6](https://web.archive.org/web/20210519211936id_/https://faculty.math.illinois.edu/~r-ash/Algebra/Chapter6.pdf),
  Example 6.6.4, p. 18.
-/

namespace MetaMathlibExt
open Polynomial AdjoinRoot Ideal
noncomputable section
private abbrev g (R : Type*) [CommRing R] : R[X] := X^3 - C 31*X + C 62
private lemma irr : Irreducible (g ℚ) := by
  have M : (g ℤ).Monic := by unfold g; monicity!
  have D : (g ℤ).degree = 3 := by unfold g; compute_degree!
  have e : (g ℤ).map (Int.castRingHom ℚ) = g ℚ := by simp [g,map_ofNat]
  rw [←e,← IsPrimitive.Int.irreducible_iff_irreducible_map_cast M.isPrimitive]
  apply irreducible_of_eisenstein_criterion (P := span {(31 : ℤ)}) _ _ _ _ _ M.isPrimitive
  · rw [span_singleton_prime (by decide)]; exact Int.prime_iff_natAbs_prime.mpr (by decide)
  · rw [M.leadingCoeff,mem_span_singleton]; decide
  · intro n hn; rw [D] at hn; norm_cast at hn; rw [mem_span_singleton]
    interval_cases n <;> norm_num [g,coeff_X_pow,coeff_C_mul,coeff_X,coeff_C]
  · rw [D]; decide
  · rw [span_singleton_pow,mem_span_singleton]; norm_num [g]
private lemma group_card : Nat.card (g ℚ).Gal = 3 := by
  let : Fact (Irreducible (g ℚ)) := ⟨irr⟩
  let E := AdjoinRoot (g ℚ)
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
  let x : E := root (g ℚ)
  have he : aeval x (g ℚ) = 0 := aeval_eq .. |>.trans mk_self
  have H : x^3-31*x+62=0 := by simpa [g,map_ofNat] using he
  let y := (3*x^2+7*x-62)/4; let z := -x-y
  have s : y+z = -x := by dsimp [z]; ring
  have p : y*z = x^2-31 := by
    dsimp [y,z]; linear_combination (norm := field_simp) ((-9*x-54)/16)*H
    ring
  have split : ((g ℚ).map (algebraMap ℚ E)).Splits := by
    have fac : (g ℚ).map (algebraMap ℚ E) = (X-C x)*(X-C y)*(X-C z) := by
      have h1 := congrArg (C : E →+* E[X]) s; have h2 := congrArg (C : E →+* E[X]) p
      have h3 := congrArg (C : E →+* E[X]) H
      simp only [map_add,map_mul,map_pow,map_sub,map_neg,map_zero,map_ofNat] at h1 h2 h3
      simp [g,map_ofNat]; linear_combination X*(X-C x)*h1 - (X-C x)*h2 + h3
    rw [fac]; exact ((Splits.X_sub_C x).mul (Splits.X_sub_C y)).mul (Splits.X_sub_C z)
  let : (g ℚ).IsSplittingField ℚ E := ⟨split,by
    exact top_unique ((AdjoinRoot.adjoinRoot_eq_top (f := g ℚ)).ge.trans
      (Algebra.adjoin_mono (Set.singleton_subset_iff.mpr
        ((mem_rootSet_of_ne irr.ne_zero).mpr he))))⟩
  rw [Gal.card_of_separable irr.separable,
    ← (IsSplittingField.algEquiv E (g ℚ)).toLinearEquiv.finrank_eq,
    (powerBasis irr.ne_zero).finrank,powerBasis_dim]; unfold g; compute_degree!

/-- **The cubic with linear coefficient −31 and constant term 62 has cyclic Galois group.**
The rational polynomial $X^3-31X+62$ is irreducible. Its polynomial discriminant is
$15376=124^2$, and the Galois group of its splitting field is cyclic of order three.

Source: R. B. Ash, [*Abstract Algebra: The Basic Graduate Year*, Chapter 6](https://web.archive.org/web/20210519211936id_/https://faculty.math.illinois.edu/~r-ash/Algebra/Chapter6.pdf),
Example 6.6.4, p. 18, gives the discriminant and identifies the group as $A_3$. -/
public theorem cyclic_cubic_thirty_one_sixty_two :
    let f : ℚ[X] := X ^ 3 - C 31 * X + C 62
    Irreducible f ∧ (⟨1,0,-31,62⟩ : Cubic ℚ).discr = 124 ^ 2 ∧
      Nat.card f.Gal = 3 ∧ IsCyclic f.Gal := by
  exact ⟨irr,by norm_num [Cubic.discr],group_card,isCyclic_of_prime_card group_card⟩

end
end MetaMathlibExt
