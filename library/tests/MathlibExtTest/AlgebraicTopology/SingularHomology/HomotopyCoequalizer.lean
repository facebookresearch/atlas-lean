/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.ParallelMaps.Equal
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Tactic

open CategoryTheory CategoryTheory.Limits AlgebraicTopology HomotopyCoequalizer
open scoped unitInterval
noncomputable section
namespace ParallelMapTests
universe u
variable {X Y : TopCat.{u}} (f g : X ⟶ Y) (R : AddCommGrpCat.{u}) (n : ℤ)

example (x : X) : tube f.hom g.hom (0, x) = incl f.hom g.hom (f x) ∧
    tube f.hom g.hom (1, x) = incl f.hom g.hom (g x) := ⟨start .., finish ..⟩

example : Topology.IsClosedEmbedding (incl f.hom g.hom) ∧
    Topology.IsOpenEmbedding (inside f.hom g.hom) := ⟨base_closed .., inside_open ..⟩

example (a : A X R n) : mvA f g R n ((overlapIso f g R n).hom (a, -a)) =
    (pieceIso f g R n).hom (diff f g R n a, 0) := by
  rw [matrix_read, Cancellation.sides_apply]; simp [diff, sub_eq_add_neg]

example (b : A Y R n) : push f g R n b = 0 ↔ ∃ a, diff f g R n a = b :=
  (exact_sequence f g R n).1 b

example (z : AZ f g R n) : boundary f g R n z = 0 ↔ ∃ b, push f g R n b = z :=
  (exact_sequence f g R n).2.1 z

example (v : A X R (n - 1)) : diff f g R (n - 1) v = 0 ↔ ∃ z, boundary f g R n z = v :=
  (exact_sequence f g R n).2.2 v

example (z : AZ f g R n) : ((overlapIso f g R (n - 1)).inv (mvD f g R n z)).2 =
    -boundary f g R n z := congrArg Prod.snd (boundary_pair f g R n z)

example (v : equalizer f g R (n - 1)) : ∃ z, onto f g R n z = v := (extension f g R n).2.2 v

example (b : A Y R n) : inject f g R n (QuotientAddGroup.mk b) = push f g R n b := inject_mk ..

example (z : AZ f f R n) : (equalSplit f R n z).2 = boundary f f R n z :=
  congrArg Prod.snd (equalSplit_read f R n z)

example (h : X ⟶ X) (v : A X R (n - 1)) (hv : induced h R (n - 1) v = v) :
    ∃ z, torusBoundary h R n z = v := ((torus_exact h R n).2.2 v).mp (by
  change v - induced h R (n - 1) v = 0; rw [hv, sub_self])

private abbrev pt := TopCat.of PUnit.{1}
private abbrev Z := AddCommGrpCat.of ℤ
private abbrev unitMap := 𝟙 pt

-- With two different endpoint inclusions, the difference really has ordered coordinates
-- (a, -a) in H₀ of the two-point target. Evaluating at a generator distinguishes the sign.
private def endCoords := (sumIso pt Z 0).symm ≪≫ AddCommGrpCat.biprodIsoProd _ _

example (a : A pt Z 0) : endCoords.hom (diff (in₀ pt) (in₁ pt) Z 0 a) = (a, -a) := by
  have e₀ : (H Z 0).map (in₀ pt) ≫ (sumIso pt Z 0).inv = biprod.inl := by
    rw [← sum_left, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have e₁ : (H Z 0).map (in₁ pt) ≫ (sumIso pt Z 0).inv = biprod.inr := by
    rw [← sum_right, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let e := AddCommGrpCat.biprodIsoProd (A pt Z 0) (A pt Z 0)
  apply e.addCommGroupIsoToAddEquiv.symm.injective
  change e.inv (e.hom ((sumIso pt Z 0).inv _)) = e.inv (a, -a)
  rw [show ∀ z, e.inv (e.hom z) = z from e.addCommGroupIsoToAddEquiv.symm_apply_apply]
  change (sumIso pt Z 0).inv (((H Z 0).map (in₀ pt)) a - ((H Z 0).map (in₁ pt)) a) = _
  have l := ConcreteCategory.congr_hom e₀ a
  have r := ConcreteCategory.congr_hom e₁ a
  rw [map_sub]; erw [l, r]
  let B := A pt Z 0
  have w := AddCommGrpCat.biprodIsoProd_inv_comp_desc
    (biprod.inl : B ⟶ B ⊞ B) (biprod.inr : B ⟶ B ⊞ B)
  have ww := ConcreteCategory.congr_hom w (a,-a)
  have di : biprod.desc (biprod.inl : B ⟶ B ⊞ B) (biprod.inr : B ⟶ B ⊞ B) = 𝟙 _ := by
    apply biprod.hom_ext' <;> simp
  rw [di] at ww
  change e.inv (a, -a) = (biprod.inl : B ⟶ B ⊞ B) a + (biprod.inr : B ⟶ B ⊞ B) (-a) at ww
  simpa only [map_neg, sub_eq_add_neg] using ww.symm

-- The explicit connecting map for the identity mapping torus on a point is an isomorphism
-- from degree one to the degree-zero homology of the point. In particular it is not the zero map.
private lemma pointBoundaryBijective : Function.Bijective (torusBoundary unitMap Z 1) := by
  have sub : Subsingleton (A pt Z 1) := AddCommGrpCat.subsingleton_of_isZero
    (isZero_singularHomologyInt_punit _ Z 1 (by decide))
  have ex := torus_exact unitMap Z 1
  constructor
  · intro z w e; apply sub_eq_zero.mp
    have hh : torusBoundary unitMap Z 1 (z - w) = 0 :=
      (map_sub _ _ _).trans (sub_eq_zero.mpr e)
    obtain ⟨b,hb⟩ := (ex.2.1 _).mp hh
    exact hb.symm.trans ((Subsingleton.elim b 0) ▸ map_zero _)
  · intro v; apply (ex.2.2 v).mp
    change v - ((H Z (1 - 1)).map (𝟙 pt)) v = 0
    rw [(H Z (1 - 1)).map_id]; exact sub_self _

example : Btor unitMap Z 1 ≃+ ℤ :=
  (AddEquiv.ofBijective _ pointBoundaryBijective).trans
    (singularHomologyIntPUnitZeroIso AddCommGrpCat Z).addCommGroupIsoToAddEquiv

-- A non-injective, non-surjective self-map is allowed. The quotient identifies two distinct
-- points on its time-zero end. No assumption that this space is a circle bundle occurs.
private abbrev two := TopCat.of (Fin 2)
private abbrev squash : two ⟶ two := TopCat.ofHom (.const _ 0)
example : proj squash (0, 0) = proj squash (0, 1) :=
  (glued squash 0).trans (glued squash 1).symm

example : Function.Exact ((H Z 0).map (fiber squash)) (torusBoundary squash Z 0) :=
  (torus_exact squash Z 0).2.1

end ParallelMapTests
