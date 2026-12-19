/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.SplitRowCommutingLiftObstruction

/-!
# Independence of the commuting-lift obstruction from the splitting

Fix a preadditive category, a short complex S and row endomorphisms f,g.
For two actual splittings s,t, let h=difference s t:S₃→S₁. Write
A=f₁g₁-g₁f₁ and Q=f₃g₃-g₃f₃. Changing the splitting changes the ordered
defect difference by h⋆A-Q⋆h. In particular, when Q=0 the change in a
last-point representative is (y⋆h)⋆A, which lies in the native quotient's
denominator. The obstruction class is then identical for s and t.

The proof uses the already-public sourceDefect change-of-splitting law.
It constructs neither an expected comparison isomorphism nor a new
splitting factory, and it keeps the original last-point and quotient maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex.Splitting

universe uC vC

variable {C : Type uC} [Category.{vC} C] [Preadditive C] {S : ShortComplex C}

/-- The ordered defect difference changes by the endpoint commutators.
For \(h=\operatorname{difference}(s,t)\), \(D_t=D_s+hA-Qh\).

Source: derived here. -/
theorem ordered_sourceDefect_difference_change_splitting
    (s t : S.Splitting) (f g : S ⟶ S) :
    sourceDefect t t (f ≫ g) - sourceDefect t t (g ≫ f) =
      (sourceDefect s s (f ≫ g) - sourceDefect s s (g ≫ f)) +
        difference s t ≫ (f.τ₁ ≫ g.τ₁ - g.τ₁ ≫ f.τ₁) -
        (f.τ₃ ≫ g.τ₃ - g.τ₃ ≫ f.τ₃) ≫ difference s t := by
  rw [sourceDefect_change_splittings s s (f ≫ g) t t,
    sourceDefect_change_splittings s s (g ≫ f) t t]
  simp only [ShortComplex.comp_τ₁, ShortComplex.comp_τ₃,
    Preadditive.comp_sub, Preadditive.sub_comp]
  abel

/-- If the last endpoints commute, the change in a representative is a first image.
Under \(Q=0\), \(yD_t-yD_s=(y\star h)\star A\).

Source: derived here. -/
theorem commutingLift_representative_change_splitting
    (s t : S.Splitting) (f g : S ⟶ S)
    (hq : f.τ₃ ≫ g.τ₃ = g.τ₃ ≫ f.τ₃) {P : C} (y : P ⟶ S.X₃) :
    y ≫ (sourceDefect t t (f ≫ g) - sourceDefect t t (g ≫ f)) -
      y ≫ (sourceDefect s s (f ≫ g) - sourceDefect s s (g ≫ f)) =
        (y ≫ difference s t) ≫ (f.τ₁ ≫ g.τ₁ - g.τ₁ ≫ f.τ₁) := by
  rw [ordered_sourceDefect_difference_change_splitting s t, hq, sub_self,
    Limits.zero_comp, sub_zero, Preadditive.comp_add]
  rw [add_sub_cancel_left, Category.assoc]

/-- The obstruction class is independent of the actual splitting when last endpoints commute.
Under \(q_fq_g=q_gq_f\), \(\omega^t_P(y)=\omega^s_P(y)\) in the same native quotient.

Source: derived here. -/
theorem commutingLiftObstruction_splitting_independent
    (s t : S.Splitting) (f g : S ⟶ S)
    (hq : f.τ₃ ≫ g.τ₃ = g.τ₃ ≫ f.τ₃) (P : C) (y : P ⟶ S.X₃) :
    commutingLiftObstruction t f g P y = commutingLiftObstruction s f g P y := by
  change ((y ≫ (sourceDefect t t (f ≫ g) - sourceDefect t t (g ≫ f))) :
    (P ⟶ S.X₁) ⧸ (Preadditive.rightComp P
      (f.τ₁ ≫ g.τ₁ - g.τ₁ ≫ f.τ₁)).range) = _
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  refine ⟨y ≫ difference s t, ?_⟩
  exact (commutingLift_representative_change_splitting s t f g hq y).symm

/-- The kernel-valued endpoint targets agree for the two actual splittings.
Under \(Q=0\), \(\ker\omega^t_P=\ker\omega^s_P\) as subgroups of Hom(P,S₃).

Source: derived here. -/
theorem commutingLiftObstruction_kernel_splitting_independent
    (s t : S.Splitting) (f g : S ⟶ S)
    (hq : f.τ₃ ≫ g.τ₃ = g.τ₃ ≫ f.τ₃) (P : C) :
    (commutingLiftObstruction t f g P).ker = (commutingLiftObstruction s f g P).ker := by
  apply AddSubgroup.ext
  intro y
  change commutingLiftObstruction t f g P y = 0 ↔
    commutingLiftObstruction s f g P y = 0
  rw [commutingLiftObstruction_splitting_independent s t f g hq]

end CategoryTheory.ShortComplex.Splitting
