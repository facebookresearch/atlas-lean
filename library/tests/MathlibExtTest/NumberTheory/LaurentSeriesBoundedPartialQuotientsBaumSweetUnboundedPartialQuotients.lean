/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LaurentSeriesBoundedPartialQuotientsBaumSweetUnboundedPartialQuotients
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.ComputeDegree

/-!
# Tests for Baum–Sweet unbounded partial quotients

We specialize the theorem to $f^5 + x^{-1} f + 1 = 0$ and to
$f^9 + (x^2+x+1)^{-1} f + 1 = 0$ over $\mathbb F_2$, and derive that a root of the first
equation takes infinitely many distinct partial quotients: a finite range would bound their
degrees.
-/

public section

namespace MathlibExtTest.NumberTheory
namespace LaurentSeriesBoundedPartialQuotientsBaumSweetUnboundedPartialQuotients

open MetaMathlibExt

private theorem bounded_of_finite_range {K : Type*} [Field K] (α : LaurentSeries K)
    (hfinite : (Set.range (laurentPartialQuotient α)).Finite) :
    LaurentHasBoundedPartialQuotients α := by
  obtain ⟨b, hb⟩ := (hfinite.image (fun f : LaurentSeries K => f.order)).bddBelow
  refine ⟨-b, ?_⟩
  intro n m hm
  have hbn : b ≤ (laurentPartialQuotient α n).order := hb ⟨_, ⟨n, rfl⟩, rfl⟩
  exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)

theorem quintic_unbounded (f : LaurentSeries (ZMod 2))
    (hf : f ^ 5 + (polyToLaurentInv Polynomial.X)⁻¹ * f + 1 = 0) :
    ¬ LaurentHasBoundedPartialQuotients f :=
  baumSweet_unboundedPartialQuotients 2 (by decide) Polynomial.X
    (by simp) f (by simpa using hf)

theorem nonic_unbounded (f : LaurentSeries (ZMod 2))
    (hf : f ^ 9 + (polyToLaurentInv (Polynomial.X ^ 2 + Polynomial.X + 1))⁻¹ * f + 1 = 0) :
    ¬ LaurentHasBoundedPartialQuotients f := by
  have hdeg : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree = 2 := by
    compute_degree!
  exact baumSweet_unboundedPartialQuotients 3 (by decide) (Polynomial.X ^ 2 + Polynomial.X + 1)
    (by omega) f (by simpa using hf)

theorem quintic_infinite_range (f : LaurentSeries (ZMod 2))
    (hf : f ^ 5 + (polyToLaurentInv Polynomial.X)⁻¹ * f + 1 = 0) :
    (Set.range (laurentPartialQuotient f)).Infinite :=
  fun hfinite => quintic_unbounded f hf (bounded_of_finite_range f hfinite)

end LaurentSeriesBoundedPartialQuotientsBaumSweetUnboundedPartialQuotients
end MathlibExtTest.NumberTheory
