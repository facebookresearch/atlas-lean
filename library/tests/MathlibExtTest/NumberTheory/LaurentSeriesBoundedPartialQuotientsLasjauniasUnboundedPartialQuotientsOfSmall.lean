/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LaurentSeriesBoundedPartialQuotientsLasjauniasUnboundedPartialQuotientsOfSmall
import Mathlib.Data.Set.Finite.Lattice

/-!
# Infinitely many partial quotients for small hyperquadratic roots

We derive that an irrational root of $x\alpha^3+(x^4+1)\alpha+x=0$ over $\mathbb F_2$
with order at least $3$, or of $x\alpha^4+(x^9+1)\alpha+x^2=0$ over $\mathbb F_3$ with
order at least $6$, takes infinitely many distinct partial quotients. A finite range
would bound their orders below, contradicting the small-root theorem.

Source: Tuangrat Chaichana, Natthaphong Chitmung, and Vichian Laohakosol, *Certain Algebraic
Formal Laurent Series with Bounded Partial Quotients*, INTEGERS 26 (2026), Article A57,
Theorem 6 (`integers-2026-A57-thm-6`).
-/

public section

namespace MathlibExtTest.NumberTheory
namespace LaurentSeriesBoundedPartialQuotientsLasjauniasUnboundedPartialQuotientsOfSmall

open MetaMathlibExt

private theorem bounded_of_finite_range {K : Type*} [Field K] (α : LaurentSeries K)
    (hfinite : (Set.range (laurentPartialQuotient α)).Finite) :
    LaurentHasBoundedPartialQuotients α := by
  obtain ⟨b, hb⟩ := (hfinite.image (fun f : LaurentSeries K => f.order)).bddBelow
  refine ⟨-b, ?_⟩
  intro n m hm
  have hbn : b ≤ (laurentPartialQuotient α n).order := hb ⟨_, ⟨n, rfl⟩, rfl⟩
  exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)

theorem binary_root_infinite_range (α : LaurentSeries (ZMod 2))
    (hα : LaurentIsIrrational α)
    (hroot : laurentInvVar (ZMod 2) * α ^ 3 +
      polyToLaurentInv (Polynomial.X ^ 4 + 1) * α + laurentInvVar (ZMod 2) = 0)
    (horder : 3 ≤ α.order) :
    (Set.range (laurentPartialQuotient α)).Infinite := by
  have hu := lasjaunias_unboundedPartialQuotients_of_small 1 (by decide)
    (Polynomial.X ^ 4 + 1) (by simp) α hα (by simpa [ZMod.card] using hroot)
    (by simp only [ZMod.card]; omega)
  exact fun hfinite => hu (bounded_of_finite_range α hfinite)

theorem ternary_root_infinite_range (α : LaurentSeries (ZMod 3))
    (hα : LaurentIsIrrational α)
    (hroot : laurentInvVar (ZMod 3) * α ^ 4 +
      polyToLaurentInv (Polynomial.X ^ 9 + 1) * α + laurentInvVar (ZMod 3) ^ 2 = 0)
    (horder : 6 ≤ α.order) :
    (Set.range (laurentPartialQuotient α)).Infinite := by
  have hu := lasjaunias_unboundedPartialQuotients_of_small 2 (by decide)
    (Polynomial.X ^ 9 + 1) (by simp) α hα (by simpa [ZMod.card] using hroot)
    (by simp only [ZMod.card]; omega)
  exact fun hfinite => hu (bounded_of_finite_range α hfinite)

end LaurentSeriesBoundedPartialQuotientsLasjauniasUnboundedPartialQuotientsOfSmall
end MathlibExtTest.NumberTheory
