/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Codex
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.CyclesImage
public import MathlibExt.Algebra.Homology.HomologicalComplex.Splitting

/-!
# Splitting complexes with projective images and homology

The actual cycles--term--image and image--cycles--homology sequences split
when their quotient objects are projective. Their retractions, followed by
a projective section onto the incoming image, give generalized inverses of
the original differentials. No splitting or homotopy comparison is assumed.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι}

/-- Projective outgoing images and homology give an actual splitting of the
original complex, in any complex shape. -/
def Splitting.ofProjectiveImagesAndHomology (K : HomologicalComplex C c)
    (hI : ∀ i : ι, Projective (Abelian.image (K.d i (c.next i))))
    (hH : ∀ i : ι, Projective (K.homology i)) : Splitting K :=
  Splitting.ofEdgewise (fun i j hij => by
    have hi : c.prev j = i := c.prev_eq' hij
    have hj : c.next i = j := c.next_eq' hij
    letI := hI j
    letI := hH j
    letI : Projective (Abelian.image (K.d i j)) := by
      rw [← hj]
      exact hI i
    let sC := cyclesImageSequenceSplitting K j (c.next j) rfl
    letI : Projective (boundariesCyclesHomologySequence K i j).X₃ := by
      change Projective (K.homology j)
      exact hH j
    let sB :=
      (boundariesCyclesHomologySequence_shortExact K i j hi).splittingOfProjective
    let e := Abelian.factorThruImage (K.d i j)
    let σ := Projective.factorThru (𝟙 (Abelian.image (K.d i j))) e
    have hσ : σ ≫ e = 𝟙 (Abelian.image (K.d i j)) := by
      simp only [σ, Projective.factorThru_comp]
    have hrC : K.iCycles j ≫ sC.r = 𝟙 (K.cycles j) := sC.f_r
    have hrB : boundaryCyclesMap K i j ≫ sB.r =
        𝟙 (Abelian.image (K.d i j)) := sB.f_r
    have hd : K.d i j = e ≫ boundaryCyclesMap K i j ≫ K.iCycles j := by
      rw [boundaryCyclesMap_i]
      exact (Abelian.image.fac (K.d i j)).symm
    have hdr : K.d i j ≫ sC.r ≫ sB.r = e := by
      have hcr : K.iCycles j ≫ (sC.r ≫ sB.r) = sB.r := by
        exact (Category.assoc (K.iCycles j) sC.r sB.r).symm.trans
          ((congrArg (fun f : K.cycles j ⟶ K.cycles j => f ≫ sB.r) hrC).trans
            (Category.id_comp sB.r))
      rw [hd]
      simp only [Category.assoc]
      rw [hcr, hrB]
      exact Category.comp_id e
    have hσd : σ ≫ K.d i j = Abelian.image.ι (K.d i j) := by
      calc
        _ = σ ≫ (e ≫ Abelian.image.ι (K.d i j)) :=
          congrArg (fun f => σ ≫ f) (Abelian.image.fac (K.d i j)).symm
        _ = Abelian.image.ι (K.d i j) := by
          rw [← Category.assoc, hσ, Category.id_comp]
    refine ⟨sC.r ≫ sB.r ≫ σ, ?_⟩
    have hfinal : (K.d i j ≫ sC.r ≫ sB.r) ≫ (σ ≫ K.d i j) = K.d i j :=
      (congrArg (fun f : K.X i ⟶ Abelian.image (K.d i j) => f ≫ (σ ≫ K.d i j)) hdr).trans
        ((congrArg (fun f : Abelian.image (K.d i j) ⟶ K.X j => e ≫ f) hσd).trans
          (Abelian.image.fac (K.d i j)))
    have hmove : (sC.r ≫ sB.r ≫ σ) ≫ K.d i j =
        (sC.r ≫ sB.r) ≫ (σ ≫ K.d i j) :=
      (Category.assoc sC.r (sB.r ≫ σ) (K.d i j)).trans
        ((congrArg (fun f => sC.r ≫ f) (Category.assoc sB.r σ (K.d i j))).trans
          (Category.assoc sC.r sB.r (σ ≫ K.d i j)).symm)
    have hgroup : K.d i j ≫ ((sC.r ≫ sB.r ≫ σ) ≫ K.d i j) =
        (K.d i j ≫ sC.r ≫ sB.r) ≫ (σ ≫ K.d i j) :=
      (congrArg (fun f => K.d i j ≫ f) hmove).trans
        (Category.assoc (K.d i j) (sC.r ≫ sB.r) (σ ≫ K.d i j)).symm
    exact hgroup.trans hfinal)

/-- A complex with projective actual outgoing images and homology is split. -/
theorem isSplit_of_projectiveImagesAndHomology (K : HomologicalComplex C c)
    (hI : ∀ i : ι, Projective (Abelian.image (K.d i (c.next i))))
    (hH : ∀ i : ι, Projective (K.homology i)) : IsSplit K :=
  ⟨Splitting.ofProjectiveImagesAndHomology K hI hH⟩

end HomologicalComplex

end
