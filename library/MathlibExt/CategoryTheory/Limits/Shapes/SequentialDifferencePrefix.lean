/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOne

/-!
# Finite approximants to a sequential limit

Restrict the signed sequential difference to a finite initial segment of
its coordinates. If the transitions are epic, the finite-coordinate
solution kernel projects epimorphically to the first object of the tower.
The proof lifts the last constrained coordinate and propagates it through
the finite composite of transitions.
-/

public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite

namespace CategoryTheory.Limits

universe u v

variable {C : Type u} [Category.{v} C]

private theorem epi_to_sequential_head (A : ℕᵒᵖ ⥤ C)
    (h : ∀ i : ℕ, Epi (A.map (homOfLE (Nat.le_succ i)).op)) (r : ℕ) :
    Epi (A.map (homOfLE (Nat.zero_le r)).op) := by
  induction r with
  | zero =>
    have hId : (homOfLE (Nat.zero_le 0)).op = 𝟙 (op (0 : ℕ)) := Subsingleton.elim _ _
    have hw : A.map (homOfLE (Nat.zero_le 0)).op = 𝟙 (A.obj (op 0)) :=
      (congrArg (fun f : op (0 : ℕ) ⟶ op 0 => A.map f) hId).trans (A.map_id _)
    exact hw.symm ▸ (inferInstance : Epi (𝟙 (A.obj (op 0))))
  | succ r ih =>
    let t : op (r + 1) ⟶ op r := (homOfLE (Nat.le_succ r)).op
    let f : op r ⟶ op 0 := (homOfLE (Nat.zero_le r)).op
    have eq : (homOfLE (Nat.zero_le (r + 1))).op = t ≫ f := Subsingleton.elim _ _
    have hw : A.map (homOfLE (Nat.zero_le (r + 1))).op = A.map t ≫ A.map f :=
      (congrArg (fun g : op (r + 1) ⟶ op 0 => A.map g) eq).trans (A.map_comp t f)
    exact hw.symm ▸ epi_comp' (h r) ih

variable [Preadditive C] [HasCountableProducts C]

/-- The first `r` coordinates of the standard sequential difference. -/
def sequentialDifferencePrefix (A : ℕᵒᵖ ⥤ C) (r : ℕ) :
    sequentialProduct A ⟶ ∏ᶜ (fun i : Fin r => A.obj (op (i : ℕ))) :=
  Pi.lift fun i : Fin r =>
    sequentialDifference A ≫ Pi.π (fun n : ℕ => A.obj (op n)) (i : ℕ)

/-- The prefix difference uses the actual signed difference in each kept coordinate. -/
@[reassoc]
theorem sequentialDifferencePrefix_π (A : ℕᵒᵖ ⥤ C) (r : ℕ) (i : Fin r) :
    sequentialDifferencePrefix A r ≫ Pi.π (fun j : Fin r => A.obj (op (j : ℕ))) i =
      sequentialDifference A ≫ Pi.π (fun n : ℕ => A.obj (op n)) (i : ℕ) :=
  Pi.lift_comp_π _ i

/-- For an epic tower, every finite-coordinate kernel projects epimorphically
to the first object. -/
theorem epi_sequentialDifferencePrefix_kernel_head [HasKernels C] (A : ℕᵒᵖ ⥤ C)
    (h : ∀ i : ℕ, Epi (A.map (homOfLE (Nat.le_succ i)).op)) (r : ℕ) :
    Epi (kernel.ι (sequentialDifferencePrefix A r) ≫ Pi.π (fun n : ℕ => A.obj (op n)) 0) := by
  let X := A.obj (op r)
  let P := sequentialProduct A
  let Y := ∏ᶜ (fun i : Fin r => A.obj (op (i : ℕ)))
  let p (j : ℕ) : P ⟶ A.obj (op j) := Pi.π (fun n : ℕ => A.obj (op n)) j
  let q (i : Fin r) : Y ⟶ A.obj (op (i : ℕ)) := Pi.π (fun j : Fin r => A.obj (op (j : ℕ))) i
  let d : P ⟶ P := sequentialDifference A
  let g : P ⟶ Y := sequentialDifferencePrefix A r
  let f (j : ℕ) : X ⟶ A.obj (op j) :=
    if h' : j ≤ r then A.map (homOfLE h').op else 0
  let z : X ⟶ P := Pi.lift f
  have hπ (j : ℕ) (hj : j ≤ r) : z ≫ p j = A.map (homOfLE hj).op := by
    have eq : z ≫ p j = f j := Pi.lift_comp_π f j
    exact eq.trans (dite_eq_left hj)
  have hz : z ≫ g = 0 := by
    apply Pi.hom_ext
    intro i
    let j := (i : ℕ)
    have hj : j < r := i.isLt
    have hle : j ≤ r := Nat.le_of_lt hj
    have hnext : j + 1 ≤ r := Nat.succ_le_of_lt hj
    let t : op (j + 1) ⟶ op j := (homOfLE (Nat.le_succ j)).op
    let a : op r ⟶ op (j + 1) := (homOfLE hnext).op
    let b : op r ⟶ op j := (homOfLE hle).op
    have hab : a ≫ t = b := Subsingleton.elim _ _
    have htail : z ≫ (p (j + 1) ≫ A.map t) = z ≫ p j := by
      calc
        z ≫ (p (j + 1) ≫ A.map t) = (z ≫ p (j + 1)) ≫ A.map t :=
          (Category.assoc z (p (j + 1)) (A.map t)).symm
        _ = A.map a ≫ A.map t :=
          congrArg (fun u : X ⟶ A.obj (op (j + 1)) => u ≫ A.map t) (hπ (j + 1) hnext)
        _ = A.map (a ≫ t) := (A.map_comp a t).symm
        _ = A.map b := congrArg (fun u : op r ⟶ op j => A.map u) hab
        _ = z ≫ p j := (hπ j hle).symm
    change (z ≫ g) ≫ q i = (0 : X ⟶ Y) ≫ q i
    calc
      (z ≫ g) ≫ q i = z ≫ (g ≫ q i) := Category.assoc z g (q i)
      _ = z ≫ (d ≫ p j) :=
        congrArg (fun u : P ⟶ A.obj (op j) => z ≫ u) (sequentialDifferencePrefix_π A r i)
      _ = z ≫ (p j - p (j + 1) ≫ A.map t) :=
        congrArg (fun u : P ⟶ A.obj (op j) => z ≫ u) (sequentialDifference_π A j)
      _ = (z ≫ p j) - (z ≫ (p (j + 1) ≫ A.map t)) := Preadditive.comp_sub _ _ _
      _ = 0 := sub_eq_zero.mpr htail.symm
      _ = (0 : X ⟶ Y) ≫ q i := zero_comp.symm
  let ℓ : X ⟶ kernel g := kernel.lift g z hz
  have he : ℓ ≫ kernel.ι g ≫ p 0 = A.map (homOfLE (Nat.zero_le r)).op :=
    (Category.assoc ℓ (kernel.ι g) (p 0)).symm.trans
      ((congrArg (fun u : X ⟶ P => u ≫ p 0) (kernel.lift_ι g z hz)).trans (hπ 0 (Nat.zero_le r)))
  let _ : Epi (A.map (homOfLE (Nat.zero_le r)).op) := epi_to_sequential_head A h r
  exact epi_of_epi_fac he

end CategoryTheory.Limits
