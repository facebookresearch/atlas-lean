/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Detect common index divisors from distinct residue maps

## References

* W. Stein, [*Algebraic Number Theory, a Computational Approach*](https://wstein.org/books/ant/ant.pdf), November 14, 2012, §4.3.1, Definition 4.3.1 and Example 4.3.2, p. 55.
-/

namespace Algebra

/-- **Dedekind's residue-map obstruction.** Suppose there are at least $p+1$ distinct ring
maps from $R$ to $\mathbb F_p$. Then $p$ divides the additive index of $\mathbb Z[a]$ in
$R$ for every $a$. For an infinite-index subgroup the index is zero by convention.

Source: W. Stein, [*Algebraic Number Theory, a Computational Approach*](https://wstein.org/books/ant/ant.pdf), November 14, 2012, §4.3.1, Definition 4.3.1 and Example 4.3.2, p. 55. The general index assertion is derived here from the argument for the
three degree-one primes over $2$. -/
public theorem prime_dvd_adjoin_index_of_residue_maps {R : Type*} [CommRing R] {p : ℕ}
    [Fact p.Prime] (f : Fin (p + 1) → R →+* ZMod p) (hf : Function.Injective f) (a : R) :
    p ∣ (adjoin ℤ ({a} : Set R)).toSubring.toAddSubgroup.index := by
  let S := adjoin ℤ ({a} : Set R)
  let H := S.toSubring.toAddSubgroup
  change p ∣ H.index
  by_contra hp
  have h₀ : (H.index : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff ..).not.mpr hp
  obtain ⟨i, j, hne, hval⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i ↦ f i a) (by simp)
  have he : Set.EqOn (f i).toIntAlgHom (f j).toIntAlgHom S :=
    AlgHom.eqOn_adjoin_iff.mpr (by intro x hx; obtain rfl : x = a := hx; exact hval)
  apply hne; apply hf; ext x
  have h := he (H.nsmul_index_mem x)
  change f i (H.index • x) = f j (H.index • x) at h
  rw [map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul] at h
  exact mul_left_cancel₀ h₀ h

end Algebra
