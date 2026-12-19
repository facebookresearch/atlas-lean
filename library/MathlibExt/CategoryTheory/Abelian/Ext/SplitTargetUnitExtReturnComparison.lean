/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SplitTargetUnitExtReturn

/-!
# Actual source-unit and target-return defects compare native Ext returns

An arbitrary natural transformation between two exact return functors gives a
native Ext comparison. The difference of their two actual returns is the sum
of a target-map defect and a source-unit defect. Actual unit and target squares
make these defects zero, with no invertibility or fullness premise on the
comparison. This compares the original maps rather than assuming their Ext
readouts agree.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace CategoryTheory.Abelian.Ext

universe uC vC uD vD wC wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  (F : C ⥤ D) (G H : D ⥤ C) [F.Additive] [G.Additive] [H.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  (η : 𝟭 C ⟶ F ⋙ G) (θ : 𝟭 C ⟶ F ⋙ H) (ζ : G ⟶ H)

/-- **An actual return-functor comparison gives two explicit native Ext defects.**
Let $C,D$ be abelian with independent category and Ext worlds, let $F,G,H$
be exact additive with actual units $\eta:\mathrm{id}_C\to GF$,
$\theta:\mathrm{id}_C\to HF$, and let $\zeta:G\to H$ be any natural map.
For original $X,Y$, $n\in\mathbb N$, actual $r:GFY\to Y$, $s:HFY\to Y$
and coefficient class $a$, the difference of its two returns is
$[\eta_X];G_*a;[r-\zeta_{FY};s]$ plus
$[\eta_X;\zeta_{FX}-\theta_X];H_*a;[s]$.
Native Ext naturality of the actual $\zeta$ and additivity prove this formula.
Neither defect is assumed zero; $\zeta$ need not be invertible.

Source: derived here. -/
lemma splitTargetUnitReturn_comparison_defects {X Y : C}
    (r : G.obj (F.obj Y) ⟶ Y) (s : H.obj (F.obj Y) ⟶ Y)
    (n : ℕ) (a : Ext.{wD} (F.obj X) (F.obj Y) n) :
    splitTargetUnitReturn F G η r X n a - splitTargetUnitReturn F H θ s X n a =
      ((mk₀ (η.app X)).comp (a.mapExactFunctor G) (zero_add n)).comp
        (mk₀ (r - ζ.app (F.obj Y) ≫ s)) (add_zero n) +
      ((mk₀ (η.app X ≫ ζ.app (F.obj X) - θ.app X)).comp
        (a.mapExactFunctor H) (zero_add n)).comp (mk₀ s) (add_zero n) := by
  let u := (mk₀ (η.app X)).comp (a.mapExactFunctor G) (zero_add n)
  let v := (mk₀ (η.app X ≫ ζ.app (F.obj X))).comp
    (a.mapExactFunctor H) (zero_add n)
  let t := (mk₀ (θ.app X)).comp (a.mapExactFunctor H) (zero_add n)
  have hζ : u.comp (mk₀ (ζ.app (F.obj Y) ≫ s)) (add_zero n) =
      v.comp (mk₀ s) (add_zero n) := by
    change ((mk₀ (η.app X)).comp (a.mapExactFunctor G) (zero_add n)).comp
      (mk₀ (ζ.app (F.obj Y) ≫ s)) (add_zero n) = _
    rw [← mk₀_comp_mk₀, ← comp_assoc_of_second_deg_zero,
      comp_assoc_of_third_deg_zero,
      mapExactFunctor_comp_mk₀_natTransApp a ζ, mk₀_comp_mk₀_assoc]
  have ht : u.comp (mk₀ (r - ζ.app (F.obj Y) ≫ s)) (add_zero n) =
      u.comp (mk₀ r) (add_zero n) -
        u.comp (mk₀ (ζ.app (F.obj Y) ≫ s)) (add_zero n) := by
    simp only [sub_eq_add_neg, mk₀_add, mk₀_neg, comp_add, comp_neg]
  have hu : ((mk₀ (η.app X ≫ ζ.app (F.obj X) - θ.app X)).comp
      (a.mapExactFunctor H) (zero_add n)).comp (mk₀ s) (add_zero n) =
    v.comp (mk₀ s) (add_zero n) - t.comp (mk₀ s) (add_zero n) := by
    change _ =
      ((mk₀ (η.app X ≫ ζ.app (F.obj X))).comp
        (a.mapExactFunctor H) (zero_add n)).comp (mk₀ s) (add_zero n) -
      ((mk₀ (θ.app X)).comp (a.mapExactFunctor H) (zero_add n)).comp
        (mk₀ s) (add_zero n)
    simp only [sub_eq_add_neg, mk₀_add, mk₀_neg, add_comp, neg_comp]
  change u.comp (mk₀ r) (add_zero n) - t.comp (mk₀ s) (add_zero n) = _
  rw [ht, hu, hζ]
  exact (sub_add_sub_cancel _ _ _).symm

/-- **Actual source-unit and target squares make the two native Ext returns agree.**
Let $C,D,F,G,H,\eta,\theta,\zeta$ have the original exact additive hypotheses.
Fix original $X,Y$, actual $r:GFY\to Y$, $s:HFY\to Y$ and original equations
$\eta_X;\zeta_{FX}=\theta_X$, $\zeta_{FY};s=r$.
For every $n\in\mathbb N$ and actual coefficient class
$a\in\operatorname{Ext}^n_D(FX,FY)$, its two explicit returns agree.
The two actual morphism defects vanish in the native comparison formula.
No desired Ext square, fullness or invertibility of $\zeta$ is a premise.

Source: derived here. -/
lemma splitTargetUnitReturn_comparison {X Y : C}
    (r : G.obj (F.obj Y) ⟶ Y) (s : H.obj (F.obj Y) ⟶ Y)
    (hX : η.app X ≫ ζ.app (F.obj X) = θ.app X)
    (hY : ζ.app (F.obj Y) ≫ s = r)
    (n : ℕ) (a : Ext.{wD} (F.obj X) (F.obj Y) n) :
    splitTargetUnitReturn F G η r X n a = splitTargetUnitReturn F H θ s X n a := by
  apply sub_eq_zero.mp
  rw [splitTargetUnitReturn_comparison_defects F G H η θ ζ r s n a]
  simp only [hX, hY, sub_self, mk₀_zero, comp_zero, zero_comp, zero_add]

end CategoryTheory.Abelian.Ext
