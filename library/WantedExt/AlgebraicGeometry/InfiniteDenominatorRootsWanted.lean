/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.InfiniteDenominatorRoots

/-!
# Finite-root restriction and the global finite-root tower

`finiteRootRestriction` restricts `m`-th roots to `n`-th roots by the exponent `m/n` when `n ∣ m`.
Given a fine saturated monoid sheaf and finite root models at every positive exponent,
`finiteRootTower` constructs the coherent global tower of those models.

## References

* [M. Talpo and A. Vistoli, *Infinite root stacks and quasi-coherent sheaves on logarithmic
  schemes* (§3, Proposition 3.2 and p. 13)][TalpoVistoliInfiniteRoots] (not read; unverified).
-/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves
open MathlibExt.AlgebraicGeometry.DenominatorRootStacks
open MathlibExt.AlgebraicGeometry.FiniteRootTowers
open MathlibExt.AlgebraicGeometry.InfiniteDenominatorRoots
open MathlibExt.AlgebraicGeometry.EtaleMonoidInverseImage

universe u

/-- Restrict actual m-th roots to n-th roots by the literal exponent m/n. -/
def_wanted finiteRootRestriction
    [∀ (T Z : Scheme.{u}) (f : T ⟶ Z), HasInverseImage f]
    (I : NativeDFImages.{u}) (X : Scheme.{u})
    (A : DeligneFaltingsSheaves.MonoidSheaf X) (D : Structure A)
    (T : Over X) (n m : Exponent) (h : n.val ∣ m.val) : RootRestriction I D T n m h

/-- Construct the actual coherent stack transition maps from normalized finite root models. -/
def_wanted finiteRootTower
    [∀ (T Z : Scheme.{u}) (f : T ⟶ Z), HasInverseImage f]
    (I : NativeDFImages.{u}) (X : Scheme.{u})
    (A : DeligneFaltingsSheaves.MonoidSheaf X) (D : Structure A)
    (hA : FiniteRootTowers.IsFineSaturated A)
    (R : FiniteModels I D) : GlobalTower I D R
