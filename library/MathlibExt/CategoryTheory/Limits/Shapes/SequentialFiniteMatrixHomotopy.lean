/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOne
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Actual finite-matrix morphisms between the original sequential products

Native product projections and zero-supported insertions form elementary
matrix morphisms. Finite families of such coefficients give actual product
homotopy maps, with original differential and coefficient characteristics.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite
open scoped BigOperators

universe u v uI

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]

/-- **Original elementary product-matrix morphism.**
$C$ is preadditive with countable products. Every named
sequence in this statement is a functor $\mathbb N^{\mathrm{op}}\to C$.
For inverse sequences $A,B:\mathbb N^{\mathrm{op}}\to C$, indices $i,j$ and
$h:A_j\to B_i$, the actual map is $E_{i,j}(h)=\pi_j^A;h;\iota_i^B$.
Here $\iota_i$ is the native zero-supported insertion into the original product.

Source: derived here.
-/
def elementaryRoosMatrix {A B : ℕᵒᵖ ⥤ C} (i j : ℕ)
    (h : A.obj (op j) ⟶ B.obj (op i)) : sequentialProduct A ⟶ sequentialProduct B :=
  Pi.π (fun n : ℕ => A.obj (op n)) j ≫ h ≫ Pi.ι (fun n : ℕ => B.obj (op n)) i

/-- **Elementary original product matrices are additive in their actual coefficient.**
Here $C$ is preadditive with countable products, $A,B$ are inverse sequences,
$i,j\in\mathbb N$ and $h,k:A_j\to B_i$. Then
$E_{i,j}(h+k)=E_{i,j}(h)+E_{i,j}(k)$.

Source: derived here.
-/
theorem elementaryRoosMatrix_add {A B : ℕᵒᵖ ⥤ C} (i j : ℕ)
    (h k : A.obj (op j) ⟶ B.obj (op i)) :
    elementaryRoosMatrix i j (h + k) =
      elementaryRoosMatrix i j h + elementaryRoosMatrix i j k := by
  simp only [elementaryRoosMatrix, Preadditive.add_comp, Preadditive.comp_add]

/-- **The zero elementary coefficient gives the zero original product map.**
$C$ is preadditive with countable products. Every named
sequence in this statement is a functor $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,B,i,j$ have the preceding data. Then $E_{i,j}(0)=0$.

Source: derived here.
-/
@[simp]
theorem elementaryRoosMatrix_zero {A B : ℕᵒᵖ ⥤ C} (i j : ℕ) :
    elementaryRoosMatrix (A := A) (B := B) i j 0 = 0 := by
  simp only [elementaryRoosMatrix, zero_comp, comp_zero]

/-- **Natural scalar multiples retain the original elementary matrix.**
$C$ is preadditive with countable products. Every named
sequence in this statement is a functor $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,B,i,j$ have the preceding data, $h:A_j\to B_i$ and $n\in\mathbb N$.
Then $E_{i,j}(nh)=nE_{i,j}(h)$ in the original product Hom group.

Source: derived here.
-/
theorem elementaryRoosMatrix_nsmul {A B : ℕᵒᵖ ⥤ C} (i j : ℕ)
    (h : A.obj (op j) ⟶ B.obj (op i)) (n : ℕ) :
    elementaryRoosMatrix i j (n • h) = n • elementaryRoosMatrix i j h := by
  simp only [elementaryRoosMatrix, Preadditive.nsmul_comp, Preadditive.comp_nsmul]

/-- **The original elementary matrix has its specified row coordinate.**
$C$ is preadditive with countable products. Every named
sequence in this statement is a functor $\mathbb N^{\mathrm{op}}\to C$.
For $C,A,B,i,j,h$ above, $E_{i,j}(h);\pi_i^B=\pi_j^A;h$.

Source: derived here.
-/
@[reassoc]
theorem elementaryRoosMatrix_row {A B : ℕᵒᵖ ⥤ C} (i j : ℕ)
    (h : A.obj (op j) ⟶ B.obj (op i)) :
    elementaryRoosMatrix i j h ≫ Pi.π (fun n : ℕ => B.obj (op n)) i =
      Pi.π (fun n : ℕ => A.obj (op n)) j ≫ h := by
  simp only [elementaryRoosMatrix, Category.assoc, Pi.ι_π_eq_id, Category.comp_id]

/-- **Every other elementary matrix row is zero.**
$C$ is preadditive with countable products. Every named
sequence in this statement is a functor $\mathbb N^{\mathrm{op}}\to C$.
For $C,A,B,i,j,h$ above and $k\ne i$, $E_{i,j}(h);\pi_k^B=0$.

Source: derived here.
-/
@[reassoc]
theorem elementaryRoosMatrix_other {A B : ℕᵒᵖ ⥤ C} (i j k : ℕ)
    (h : A.obj (op j) ⟶ B.obj (op i)) (hik : i ≠ k) :
    elementaryRoosMatrix i j h ≫ Pi.π (fun n : ℕ => B.obj (op n)) k = 0 := by
  simp only [elementaryRoosMatrix, Category.assoc, Pi.ι_π_of_ne hik, comp_zero]

/-- **Disjoint middle indices kill an actual elementary product composite.**
Here $C$ is preadditive with countable products, $A,B,E$ are inverse sequences,
$h:A_j\to B_i$, $g:B_l\to E_k$ and $i\ne l$. Then
$E^{{A,B}}_{i,j}(h);E^{{B,E}}_{k,l}(g)=0$.

Source: derived here.
-/
theorem elementaryRoosMatrix_comp_of_ne {A B E : ℕᵒᵖ ⥤ C} (i j k l : ℕ)
    (h : A.obj (op j) ⟶ B.obj (op i)) (g : B.obj (op l) ⟶ E.obj (op k))
    (hil : i ≠ l) :
    elementaryRoosMatrix i j h ≫ elementaryRoosMatrix k l g = 0 := by
  simp only [elementaryRoosMatrix, Category.assoc, Pi.ι_π_of_ne_assoc hil,
    zero_comp, comp_zero]

/-- **Matching middle indices give the actual ordered elementary composite.**
$C$ is preadditive with countable products. Every named
sequence in this statement is a functor $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,B,E$ have the preceding data, $h:A_j\to B_i$ and $g:B_i\to E_k$.
Then $E^{{A,B}}_{i,j}(h);E^{{B,E}}_{k,i}(g)=E^{{A,E}}_{k,j}(h;g)$.

Source: derived here.
-/
theorem elementaryRoosMatrix_comp {A B E : ℕᵒᵖ ⥤ C} (i j k : ℕ)
    (h : A.obj (op j) ⟶ B.obj (op i)) (g : B.obj (op i) ⟶ E.obj (op k)) :
    elementaryRoosMatrix i j h ≫ elementaryRoosMatrix k i g =
      elementaryRoosMatrix k j (h ≫ g) := by
  simp only [elementaryRoosMatrix, Category.assoc, Pi.ι_π_eq_id_assoc,
    Category.id_comp]

/-- **Source difference of the original elementary product matrix.**
$C$ is preadditive with countable products. Every named
sequence in this statement is a functor $\mathbb N^{\mathrm{op}}\to C$.
For $C,A,B,i,j,h$, put $a_j=A(j+1\to j)$. Then
$D_A;E_{i,j}(h)=\pi_j^A;h;\iota_i^B-\pi_{j+1}^A;a_j;h;\iota_i^B$.

Source: derived here.
-/
theorem elementaryRoosMatrix_left {A B : ℕᵒᵖ ⥤ C} (i j : ℕ)
    (h : A.obj (op j) ⟶ B.obj (op i)) :
    sequentialDifference A ≫ elementaryRoosMatrix i j h =
      Pi.π (fun n : ℕ => A.obj (op n)) j ≫ h ≫ Pi.ι (fun n : ℕ => B.obj (op n)) i -
        Pi.π (fun n : ℕ => A.obj (op n)) (j + 1) ≫
          A.map (homOfLE (Nat.le_succ j)).op ≫ h ≫ Pi.ι (fun n : ℕ => B.obj (op n)) i := by
  simp only [elementaryRoosMatrix, ← Category.assoc]
  rw [sequentialDifference_π, Preadditive.sub_comp, Preadditive.sub_comp]
  simp only [Category.assoc]

/-- **Target difference coordinate of the original elementary matrix.**
$C$ is preadditive with countable products. Every named
sequence in this statement is a functor $\mathbb N^{\mathrm{op}}\to C$.
For $C,A,B,i,j,h$ and $k$, put $b_k=B(k+1\to k)$. The actual coordinate of
$E_{i,j}(h);D_B$ is the row-$k$ coefficient minus the row-$(k+1)$ coefficient followed by $b_k$.

Source: derived here.
-/
theorem elementaryRoosMatrix_right_coordinate {A B : ℕᵒᵖ ⥤ C} (i j k : ℕ)
    (h : A.obj (op j) ⟶ B.obj (op i)) :
    elementaryRoosMatrix i j h ≫ sequentialDifference B ≫
        Pi.π (fun n : ℕ => B.obj (op n)) k =
      elementaryRoosMatrix i j h ≫ Pi.π (fun n : ℕ => B.obj (op n)) k -
        elementaryRoosMatrix i j h ≫ Pi.π (fun n : ℕ => B.obj (op n)) (k + 1) ≫
          B.map (homOfLE (Nat.le_succ k)).op := by
  rw [sequentialDifference_π, Preadditive.comp_sub]

/-- **Actual finite family of original product coefficients.**
$C$ is preadditive with countable products. Every named
sequence in this statement is a functor $\mathbb N^{\mathrm{op}}\to C$.
For a finite type $I$, maps $i,j:I\to\mathbb N$ and
$h_a:A_{j(a)}\to B_{i(a)}$, put $H=\sum_{a\in I}E_{i(a),j(a)}(h_a)$.
Repeated row and column indices remain permitted.

Source: derived here.
-/
def finiteRoosMatrix {I : Type uI} [Fintype I] {A B : ℕᵒᵖ ⥤ C}
    (i j : I → ℕ) (h : ∀ a, A.obj (op (j a)) ⟶ B.obj (op (i a))) :
    sequentialProduct A ⟶ sequentialProduct B :=
  ∑ a, elementaryRoosMatrix (i a) (j a) (h a)

/-- **Original coordinate equation for a finite matrix family.**
$C$ is preadditive with countable products. Every named
sequence in this statement is a functor $\mathbb N^{\mathrm{op}}\to C$.
For $C,A,B,I,i,j,h$ above and $k$, the coordinate $H;\pi_k^B$ is the sum of
the actual elementary row coordinates.

Source: derived here.
-/
theorem finiteRoosMatrix_coordinate {I : Type uI} [Fintype I] {A B : ℕᵒᵖ ⥤ C}
    (i j : I → ℕ) (h : ∀ a, A.obj (op (j a)) ⟶ B.obj (op (i a))) (k : ℕ) :
    finiteRoosMatrix i j h ≫ Pi.π (fun n : ℕ => B.obj (op n)) k =
      ∑ a, elementaryRoosMatrix (i a) (j a) (h a) ≫
        Pi.π (fun n : ℕ => B.obj (op n)) k := by
  rw [finiteRoosMatrix, Preadditive.sum_comp]

/-- **Finite-family source differential is the sum of original elementary differentials.**
$C$ is preadditive with countable products. Every named
sequence in this statement is a functor $\mathbb N^{\mathrm{op}}\to C$.
For $C,A,B,I,i,j,h$ above, $D_A;H=\sum_a D_A;E_{i(a),j(a)}(h_a)$.

Source: derived here.
-/
theorem finiteRoosMatrix_left {I : Type uI} [Fintype I] {A B : ℕᵒᵖ ⥤ C}
    (i j : I → ℕ) (h : ∀ a, A.obj (op (j a)) ⟶ B.obj (op (i a))) :
    sequentialDifference A ≫ finiteRoosMatrix i j h =
      ∑ a, sequentialDifference A ≫ elementaryRoosMatrix (i a) (j a) (h a) := by
  rw [finiteRoosMatrix, Preadditive.comp_sum]

/-- **Finite-family target differential is the sum of original elementary differentials.**
$C$ is preadditive with countable products. Every named
sequence in this statement is a functor $\mathbb N^{\mathrm{op}}\to C$.
For $C,A,B,I,i,j,h$ above, $H;D_B=\sum_a E_{i(a),j(a)}(h_a);D_B$.

Source: derived here.
-/
theorem finiteRoosMatrix_right {I : Type uI} [Fintype I] {A B : ℕᵒᵖ ⥤ C}
    (i j : I → ℕ) (h : ∀ a, A.obj (op (j a)) ⟶ B.obj (op (i a))) :
    finiteRoosMatrix i j h ≫ sequentialDifference B =
      ∑ a, elementaryRoosMatrix (i a) (j a) (h a) ≫ sequentialDifference B := by
  rw [finiteRoosMatrix, Preadditive.sum_comp]

/-- **Native insertion is natural in the original coefficient components.**
$C$ is preadditive with countable products. Every named
sequence in this statement is a functor $\mathbb N^{\mathrm{op}}\to C$.
For $b:B\to B'$ and index $i$, $\iota_i^B;P(b)=b_i;\iota_i^{B'}$.
This is an equation in the original products, without coefficient invertibility.

Source: derived here.
-/
theorem sequentialInsertion_naturality {B B' : ℕᵒᵖ ⥤ C} (b : B ⟶ B') (i : ℕ) :
    Pi.ι (fun n : ℕ => B.obj (op n)) i ≫ sequentialProductMap b =
      b.app (op i) ≫ Pi.ι (fun n : ℕ => B'.obj (op n)) i := by
  apply Pi.hom_ext
  intro k
  by_cases h : i = k
  · subst k
    simp only [Category.assoc, sequentialProductMap_π, Pi.ι_π_eq_id_assoc,
      Pi.ι_π_eq_id, Category.id_comp, Category.comp_id]
  · simp only [Category.assoc, sequentialProductMap_π, Pi.ι_π_of_ne_assoc h,
      Pi.ι_π_of_ne h, zero_comp, comp_zero]

/-- **Actual original source and target coefficients carry each elementary matrix.**
$C$ is preadditive with countable products. Every named
sequence in this statement is a functor $\mathbb N^{\mathrm{op}}\to C$.
For $a:A'\to A$, $b:B\to B'$ and $h:A_j\to B_i$,
$P(a);E_{i,j}(h);P(b)=E_{i,j}(a_j;h;b_i)$.

Source: derived here.
-/
theorem elementaryRoosMatrix_coefficients {A' A B B' : ℕᵒᵖ ⥤ C}
    (a : A' ⟶ A) (b : B ⟶ B') (i j : ℕ) (h : A.obj (op j) ⟶ B.obj (op i)) :
    sequentialProductMap a ≫ elementaryRoosMatrix i j h ≫ sequentialProductMap b =
      elementaryRoosMatrix i j (a.app (op j) ≫ h ≫ b.app (op i)) := by
  suffices he : (sequentialProductMap a ≫ Pi.π (fun n : ℕ => A.obj (op n)) j) ≫
      (h ≫ (Pi.ι (fun n : ℕ => B.obj (op n)) i ≫ sequentialProductMap b)) =
      elementaryRoosMatrix i j (a.app (op j) ≫ h ≫ b.app (op i)) by
    simpa only [elementaryRoosMatrix, Category.assoc] using he
  rw [sequentialProductMap_π, sequentialInsertion_naturality]
  simp only [elementaryRoosMatrix, Category.assoc]

/-- **Actual original coefficients carry the full finite family.**
$C$ is preadditive with countable products. Every named
sequence in this statement is a functor $\mathbb N^{\mathrm{op}}\to C$.
For $a:A'\to A$, $b:B\to B'$ and finite family $h_c$,
$P(a);H(h);P(b)=H(a_{j(c)};h_c;b_{i(c)})$.

Source: derived here.
-/
theorem finiteRoosMatrix_coefficients {I : Type uI} [Fintype I]
    {A' A B B' : ℕᵒᵖ ⥤ C} (a : A' ⟶ A) (b : B ⟶ B')
    (i j : I → ℕ) (h : ∀ c, A.obj (op (j c)) ⟶ B.obj (op (i c))) :
    sequentialProductMap a ≫ finiteRoosMatrix i j h ≫ sequentialProductMap b =
      finiteRoosMatrix i j (fun c => a.app (op (j c)) ≫ h c ≫ b.app (op (i c))) := by
  rw [finiteRoosMatrix, Preadditive.sum_comp, Preadditive.comp_sum, finiteRoosMatrix]
  apply Finset.sum_congr rfl
  intro c hc
  exact elementaryRoosMatrix_coefficients a b (i c) (j c) (h c)

end CategoryTheory.Limits
