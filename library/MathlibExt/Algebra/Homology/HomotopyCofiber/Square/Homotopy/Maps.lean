/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.Square.Homotopy.Components
public import MathlibExt.Algebra.Homology.HomotopyCofiber.Square.Homotopy.Pasting
public import MathlibExt.Algebra.Homology.HomotopyCofiber.Square.ArrowComponents
public import Mathlib.Tactic.Abel

/-!
# Actual cofiber maps of arbitrary-shape filled squares

The mixed component of the chain-map equation is exactly the original homotopy
identity at the target degree of each edge. The native differential readers
handle an existing successor, and the original missing-successor reader handles
the endpoint case. Thus the map uses the two actual cofibers in every shape.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

namespace HomologicalComplex.CofiberSquare.HomotopySquare

open CategoryTheory homotopyCofiber

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
  {A B A' B' : HomologicalComplex C c}
  {φ : A ⟶ B} {ψ : A' ⟶ B'}
  [HasHomotopyCofiber φ] [HasHomotopyCofiber ψ]

/-- The original homotopy identity supplies the chain-map equation on every actual edge. -/
lemma mapX_comm (s : HomotopySquare φ ψ) (i j : ι) (hij : c.Rel i j) :
    s.mapX i ≫ (homotopyCofiber ψ).d i j =
      (homotopyCofiber φ).d i j ≫ s.mapX j := by
  apply homotopyCofiber.ext_from_X φ j i hij
  · have hri : inrX ψ i ≫ (homotopyCofiber ψ).d i j =
        B'.d i j ≫ inrX ψ j := (inr ψ).comm i j
    by_cases hjk : c.Rel j (c.next j)
    · have hφ : inlX φ j i hij ≫ (homotopyCofiber φ).d i j =
          -A.d j (c.next j) ≫ inlX φ (c.next j) j hjk + φ.f j ≫ inrX φ j :=
        inlX_d φ i j (c.next j) hij hjk
      have hψ : inlX ψ j i hij ≫ (homotopyCofiber ψ).d i j =
          -A'.d j (c.next j) ≫ inlX ψ (c.next j) j hjk + ψ.f j ≫ inrX ψ j :=
        inlX_d ψ i j (c.next j) hij hjk
      have hh : φ.f j ≫ s.right.f j =
          A.d j (c.next j) ≫ s.homotopy.hom (c.next j) j +
            s.homotopy.hom j i ≫ B'.d i j + s.left.f j ≫ ψ.f j := by
        have hh := s.homotopy.comm j
        rw [dNext_eq _ hjk, prevD_eq _ hij] at hh
        simpa only [HomologicalComplex.comp_f] using hh
      have hmix : s.left.f j ≫ ψ.f j + s.homotopy.hom j i ≫ B'.d i j =
          -(A.d j (c.next j) ≫ s.homotopy.hom (c.next j) j) +
            φ.f j ≫ s.right.f j := by
        rw [hh]
        abel
      have ha := s.left.comm j (c.next j)
      calc
        inlX φ j i hij ≫ (s.mapX i ≫ (homotopyCofiber ψ).d i j) =
            (s.left.f j ≫ inlX ψ j i hij + s.homotopy.hom j i ≫ inrX ψ i) ≫
              (homotopyCofiber ψ).d i j :=
          (Category.assoc _ _ _).symm.trans
            (congrArg (fun f => f ≫ (homotopyCofiber ψ).d i j) (s.inlX_mapX j i hij))
        _ = -(s.left.f j ≫ A'.d j (c.next j) ≫ inlX ψ (c.next j) j hjk) +
            (s.left.f j ≫ ψ.f j + s.homotopy.hom j i ≫ B'.d i j) ≫ inrX ψ j := by
          simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
            hψ, hri, Preadditive.comp_neg, Preadditive.neg_comp, add_assoc]
        _ = -(A.d j (c.next j) ≫ s.left.f (c.next j) ≫ inlX ψ (c.next j) j hjk) +
            (s.left.f j ≫ ψ.f j + s.homotopy.hom j i ≫ B'.d i j) ≫ inrX ψ j := by
          simpa only [Category.assoc] using congrArg
            (fun f => -(f ≫ inlX ψ (c.next j) j hjk) +
              (s.left.f j ≫ ψ.f j + s.homotopy.hom j i ≫ B'.d i j) ≫ inrX ψ j) ha
        _ = -(A.d j (c.next j) ≫ s.left.f (c.next j) ≫ inlX ψ (c.next j) j hjk) +
            (-(A.d j (c.next j) ≫ s.homotopy.hom (c.next j) j) +
              φ.f j ≫ s.right.f j) ≫ inrX ψ j :=
          congrArg (fun f =>
            -(A.d j (c.next j) ≫ s.left.f (c.next j) ≫ inlX ψ (c.next j) j hjk) +
              f ≫ inrX ψ j) hmix
        _ = (inlX φ j i hij ≫ (homotopyCofiber φ).d i j) ≫ s.mapX j := by
          rw [hφ]
          simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
            inlX_mapX, inrX_mapX, Preadditive.neg_comp, Preadditive.comp_neg, add_assoc]
        _ = inlX φ j i hij ≫ ((homotopyCofiber φ).d i j ≫ s.mapX j) :=
          Category.assoc _ _ _
    · have hφ := CofiberSquare.inlX_d_of_not_next φ i j hij hjk
      have hψ := CofiberSquare.inlX_d_of_not_next ψ i j hij hjk
      have hh : φ.f j ≫ s.right.f j =
          s.homotopy.hom j i ≫ B'.d i j + s.left.f j ≫ ψ.f j := by
        have hh := s.homotopy.comm j
        rw [dNext_eq_zero _ j hjk, prevD_eq _ hij] at hh
        simpa only [HomologicalComplex.comp_f, zero_add] using hh
      have hmix : s.left.f j ≫ ψ.f j + s.homotopy.hom j i ≫ B'.d i j =
          φ.f j ≫ s.right.f j := (add_comm _ _).trans hh.symm
      calc
        inlX φ j i hij ≫ (s.mapX i ≫ (homotopyCofiber ψ).d i j) =
            (s.left.f j ≫ inlX ψ j i hij + s.homotopy.hom j i ≫ inrX ψ i) ≫
              (homotopyCofiber ψ).d i j :=
          (Category.assoc _ _ _).symm.trans
            (congrArg (fun f => f ≫ (homotopyCofiber ψ).d i j) (s.inlX_mapX j i hij))
        _ = (s.left.f j ≫ ψ.f j + s.homotopy.hom j i ≫ B'.d i j) ≫ inrX ψ j := by
          simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, hψ, hri]
        _ = (φ.f j ≫ s.right.f j) ≫ inrX ψ j :=
          congrArg (fun f => f ≫ inrX ψ j) hmix
        _ = (inlX φ j i hij ≫ (homotopyCofiber φ).d i j) ≫ s.mapX j := by
          rw [hφ]
          simp only [Category.assoc, inrX_mapX]
        _ = inlX φ j i hij ≫ ((homotopyCofiber φ).d i j ≫ s.mapX j) :=
          Category.assoc _ _ _
  · have hφ : inrX φ i ≫ (homotopyCofiber φ).d i j = B.d i j ≫ inrX φ j :=
      (inr φ).comm i j
    have hψ : inrX ψ i ≫ (homotopyCofiber ψ).d i j = B'.d i j ≫ inrX ψ j :=
      (inr ψ).comm i j
    calc
      inrX φ i ≫ (s.mapX i ≫ (homotopyCofiber ψ).d i j) =
          (s.right.f i ≫ inrX ψ i) ≫ (homotopyCofiber ψ).d i j :=
        (Category.assoc _ _ _).symm.trans
          (congrArg (fun f => f ≫ (homotopyCofiber ψ).d i j) (s.inrX_mapX i))
      _ = s.right.f i ≫ B'.d i j ≫ inrX ψ j := by rw [Category.assoc, hψ]
      _ = B.d i j ≫ s.right.f j ≫ inrX ψ j := by
        simpa only [Category.assoc] using
          congrArg (fun f => f ≫ inrX ψ j) (s.right.comm i j)
      _ = (inrX φ i ≫ (homotopyCofiber φ).d i j) ≫ s.mapX j := by
        rw [hφ]
        simp only [Category.assoc, inrX_mapX]
      _ = inrX φ i ≫ ((homotopyCofiber φ).d i j ≫ s.mapX j) := Category.assoc _ _ _

/-- The original filled square gives a chain map between its actual native cofibers. -/
def map (s : HomotopySquare φ ψ) : homotopyCofiber φ ⟶ homotopyCofiber ψ where
  f := s.mapX
  comm' i j hij := s.mapX_comm i j hij

/-- Every map component is the original filled-square matrix component. -/
@[simp]
lemma map_f (s : HomotopySquare φ ψ) (j : ι) : s.map.f j = s.mapX j := rfl

/-- The actual first inclusion reads the original source map and positive correction. -/
@[reassoc]
lemma inlX_map_f (s : HomotopySquare φ ψ) (i j : ι) (hji : c.Rel j i) :
    inlX φ i j hji ≫ s.map.f j =
      s.left.f i ≫ inlX ψ i j hji + s.homotopy.hom i j ≫ inrX ψ j := s.inlX_mapX i j hji

/-- The actual second inclusion reads the original target map. -/
@[reassoc]
lemma inrX_map_f (s : HomotopySquare φ ψ) (j : ι) :
    inrX φ j ≫ s.map.f j = s.right.f j ≫ inrX ψ j := s.inrX_mapX j

/-- The actual cofiber inclusion square retains the original target chain map strictly. -/
@[reassoc]
lemma inr_map (s : HomotopySquare φ ψ) : inr φ ≫ s.map = s.right ≫ inr ψ := by
  apply HomologicalComplex.hom_ext
  intro j
  exact s.inrX_mapX j

end HomologicalComplex.CofiberSquare.HomotopySquare
