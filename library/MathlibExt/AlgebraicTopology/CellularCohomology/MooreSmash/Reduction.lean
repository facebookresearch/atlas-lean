/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.CellularCohomology.MooreSmash.Integral
import Mathlib.Tactic

/-!
# Integral reduction identifies the Bockstein-closed cochains
-/

public noncomputable section
open CategoryTheory HomologicalComplex
namespace CellularCohomology.MooreSmash
variable (p n k j : ℕ) (hp : 0 < p)

abbrev reduction := homologyMap (map p n (k + 1) (Int.castAddHom (ZMod p))) (j + 1)

private lemma pack_map {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) (z : Co A k j) :
    f ∘ pack n k j z = pack n k j (f ∘ z) := by
  funext t; rcases t with a | b
  · change f ((-1 : ℤ) ^ n • diff n k j z a) = (-1 : ℤ) ^ n • diff n k j (f ∘ z) a
    rw [diff_natural, map_zsmul]; rfl
  · rfl

lemma reduction_read (x : (complex p n (k + 1) ℤ).homology (j + 1)) :
    (modCoord p n (k + 1) (j + 1)).hom (reduction p n k j x) =
      pack n k j (integralCoord p n k j hp x) := by
  obtain ⟨z, rfl⟩ := integralClass_onto p n k j hp x; rw [integral_read]
  unfold reduction; rw [integralClass_cycle, moduleCat_homologyMap_homologyπ, mod_class,
    moduleCat_iCycles_cyclesMap_apply, iCycles_moduleCatCyclesMk]
  exact pack_map n k j (Int.castAddHom (ZMod p)) z

/-- **Integral reduction identifies the positive-excess group with the Bockstein kernel.**
For $p>0$ and a positive smash power, the reduction from integral cohomology to cohomology
modulo $p$ in each positive excess degree is injective, with image exactly the kernel of
the Bockstein to the next degree. The residue coordinate of an integral class is the part
of its reduction indexed by words beginning with an upper cell.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.E, Exercise 3, printed p. 310. The marked reduction statement is derived here. -/
theorem reduction_kernel : Function.Injective (reduction p n k j) ∧
    Function.Exact (reduction p n k j) (beta p n (k + 1) (j + 1) hp) := by
  constructor
  · intro x y h; apply (integralCoord p n k j hp).injective
    have e := congrArg (modCoord p n (k + 1) (j + 1)).hom h
    rw [reduction_read p n k j hp, reduction_read p n k j hp] at e
    exact funext fun t => congrFun e (.inr t)
  · intro x; let v := (modCoord p n (k + 1) (j + 1)).hom x
    constructor
    · intro h
      have hv : diff n (k + 1) (j + 1) v = 0 := (beta_read ..).symm.trans
        ((congrArg (modCoord p n (k + 1) (j + 2)).hom h).trans (map_zero _))
      refine ⟨(integralCoord p n k j hp).symm (v ∘ Sum.inr), ?_⟩
      apply (modCoord p n (k + 1) (j + 1)).toLinearEquiv.injective
      exact (reduction_read ..).trans (by
        rw [AddEquiv.apply_symm_apply]; exact ((closed_iff n k j v).mp hv).symm)
    · rintro ⟨y, rfl⟩; apply (modCoord p n (k + 1) (j + 2)).toLinearEquiv.injective
      apply (beta_read ..).trans; rw [reduction_read p n k j hp, closed_pack]
      exact (map_zero _).symm

end CellularCohomology.MooreSmash
