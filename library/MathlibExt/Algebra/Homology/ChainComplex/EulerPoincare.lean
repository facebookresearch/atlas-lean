/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import MathlibExt.RingTheory.Length.ExactEulerChain

/-!
# Euler–Poincaré for bounded chain complexes

In each degree the difference between the chain rank and the homology rank counts the incoming
and outgoing boundaries. These boundary ranks cancel in the alternating sum.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §2.2,
  proof of Theorem 2.44, pp. 146–147. Page numbers here are those of that edition.
-/

public section

open CategoryTheory Limits Module HomologicalComplex

universe u v

namespace ChainComplex

variable {R : Type u} [CommRing R] [IsDomain R]

private theorem shortRanks (S : ShortComplex (ModuleCat.{v} R)) [Module.Finite R S.X₂] :
    finrank R S.X₂ = finrank R S.homology + finrank R S.f.hom.range + finrank R S.g.hom.range := by
  let Z := S.g.hom.ker
  let B := S.moduleCatToCycles.range
  have eq : B.map Z.subtype = S.f.hom.range := by
    rw [← LinearMap.range_comp]
    rfl
  have hb : finrank R B = finrank R S.f.hom.range :=
    (Submodule.finrank_map_subtype_eq Z B).symm.trans (congrArg (fun s : Submodule R S.X₂ =>
      finrank R s) eq)
  have hh : finrank R S.homology = finrank R (Z ⧸ B) :=
    S.moduleCatHomologyIso.toLinearEquiv.finrank_eq
  -- The cycles have finite rank but need not be finitely generated over a non-Noetherian domain.
  have hZ := Z.rank_le.trans_lt (rank_lt_aleph0 R S.X₂)
  have hz := congrArg Cardinal.toNat B.rank_quotient_add_rank
  rw [Cardinal.toNat_add ((rank_quotient_le B).trans_lt hZ) (B.rank_le.trans_lt hZ)] at hz
  have ht := S.g.hom.finrank_range_add_finrank_ker
  change finrank R (Z ⧸ B) + finrank R B = finrank R Z at hz
  change finrank R S.g.hom.range + finrank R Z = _ at ht
  omega

private theorem zeroRangeRank {A B : ModuleCat.{v} R} (f : A ⟶ B) (hf : f = 0) :
    finrank R f.hom.range = 0 := by
  subst f
  change finrank R (LinearMap.range (0 : A →ₗ[R] B)) = 0
  rw [LinearMap.range_zero]
  exact finrank_zero_of_subsingleton

variable (K : ChainComplex (ModuleCat.{v} R) ℕ) [∀ i, Module.Finite R (K.X i)]

private theorem ranks (n : ℕ) :
    finrank R (K.X n) = finrank R (K.homology n) + finrank R (K.d (n + 1) n).hom.range +
      finrank R (K.d n (n - 1)).hom.range := by
  have hp : (ComplexShape.down ℕ).prev n = n + 1 := by simp
  have hn : (ComplexShape.down ℕ).next n = n - 1 := by cases n <;> simp
  let S := K.sc' (n + 1) n (n - 1)
  have : Module.Finite R S.X₂ := inferInstanceAs (Module.Finite R (K.X n))
  have hh := (K.homologyIsoSc' (n + 1) n (n - 1) hp hn).toLinearEquiv.finrank_eq
  change finrank R (K.homology n) = finrank R S.homology at hh
  rw [hh]
  exact shortRanks S

/-- **Euler–Poincaré rank formula for a finite chain complex.** For a nonnegative chain complex
of finitely generated modules over an integral domain, zero above some finite degree,
the alternating sum of the chain ranks equals the alternating sum of its homology ranks.
Neither the chain modules nor the homology modules need be free.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, proof of Theorem 2.44, pp. 146–147, for finitely generated abelian groups.
The rank argument here also applies to modules over integral domains. -/
theorem eulerChar_eq_homologyEulerChar_of_bounded (N : ℕ) (hN : ∀ i, N < i → IsZero (K.X i)) :
    K.eulerChar = K.homologyEulerChar := by
  let c (i : ℕ) : ℤ := finrank R (K.X i)
  let h (i : ℕ) : ℤ := finrank R (K.homology i)
  let b (i : ℕ) : ℤ := finrank R (K.d (i + 1) i).hom.range
  have bottom : c 0 - h 0 = b 0 := by
    have e := ranks K 0
    rw [zeroRangeRank _ (K.shape 0 (0 - 1) (by decide)), add_zero] at e
    have hc : c 0 = h 0 + b 0 := by
      dsimp only [c, h, b]
      exact_mod_cast e
    omega
  have step (i : ℕ) : c (i + 1) - h (i + 1) = b i + b (i + 1) := by
    have e : c (i + 1) = h (i + 1) + b (i + 1) + b i := by
      dsimp only [c, h, b]
      exact_mod_cast ranks K (i + 1)
    omega
  have top : b N = 0 := by
    dsimp only [b]
    exact_mod_cast zeroRangeRank _
      ((hN (N + 1) (Nat.lt_succ_self N)).eq_zero_of_src (K.d (N + 1) N))
  have total := Module.alternating_sum_of_consecutive_ranges (fun i => c i - h i) b N bottom
    (fun i _ => step i)
  simp only [top, mul_zero, mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at total
  let I := Finset.range (N + 1)
  have hc : GradedObject.finrankSupport K.X ⊆ I := by
    apply (GradedObject.finrankSupport_subset_iff _ _).mpr
    intro i hi
    have hn : N < i := by simpa [I, Nat.succ_le_iff] using hi
    have := ModuleCat.isZero_iff_subsingleton.mp (hN i hn)
    exact finrank_zero_of_subsingleton
  have hh : GradedObject.finrankSupport (fun i => K.homology i) ⊆ I := by
    apply (GradedObject.finrankSupport_subset_iff _ _).mpr
    intro i hi
    have hn : N < i := by simpa [I, Nat.succ_le_iff] using hi
    have exactAt : K.ExactAt i := .of_isZero (hN i hn)
    have := ModuleCat.isZero_iff_subsingleton.mp exactAt.isZero_homology
    exact finrank_zero_of_subsingleton
  rw [K.eulerChar_eq_sum_finSet_of_finrankSupport_subset I hc,
    K.homologyEulerChar_eq_sum_finSet_of_finrankSupport_subset I hh]
  simpa [I, ComplexShape.χ, c, h] using total

end ChainComplex
