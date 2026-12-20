/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GaussPrimitiveRoots

/-!
# Multiplicative order of a residue

`mulOrdMod r a` agrees with the order of the residue of `a` in the multiplicative
monoid `ZMod r`, including for nonunits, where both orders are zero.
-/

public section

namespace MathlibExt.NumberTheory.GaussPrimitiveRoots

/-- **Order of a residue.** Let $a$ and $r$ be nonnegative integers and let $\bar a$ be the
class of $a$ in $R=\mathbb{Z}/r\mathbb{Z}$, with $R=\mathbb{Z}$ for $r=0$. Define
$\operatorname{ord}_r(a)$ as the order of $\bar a$ in the unit group $R^\times$ if
$\gcd(a,r)=1$, and as $0$ otherwise. Then $\operatorname{ord}_r(a)$ is the multiplicative
monoid order of $\bar a$ in $R$: the least positive integer $k$ with $\bar a^k=1$, or $0$
if there is no such integer. -/
theorem mulOrdMod_eq_orderOf_natCast {r a : ℕ} :
    mulOrdMod r a = orderOf (a : ZMod r) := by
  by_cases h : a.Coprime r
  · rw [mulOrdMod, dite_eq_left h, ← orderOf_units, ZMod.coe_unitOfCoprime]
  · rw [mulOrdMod, dite_eq_right h]
    symm
    exact orderOf_eq_zero_iff.mpr fun hfin => h ((ZMod.isUnit_iff_coprime a r).mp hfin.isUnit)

end MathlibExt.NumberTheory.GaussPrimitiveRoots
