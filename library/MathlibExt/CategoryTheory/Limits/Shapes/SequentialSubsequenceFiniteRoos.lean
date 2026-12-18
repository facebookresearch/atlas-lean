/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSubsequenceProductLimit
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
meta import Lean.Elab.Tactic.Omega

/-!
# Finite transported Roos defects of a sparse inverse subsequence

Product restriction is the degree-zero map. The degree-one map sums the
original defects between successive selected indices, transporting them to
the first selected object. This is the actual two-level Roos comparison for
an arbitrary monotone subsequence, including repeated indices.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite
open scoped BigOperators

universe u v

namespace CategoryTheory.Limits.SequentialSubsequence

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]

/-- **Original bonding map between two natural indices.**
For a tower $A:\mathbb N^{\mathrm{op}}\to C$ and $a\le b$,
$t_{a,b}:A_b\to A_a$ is $A((a\le b)^{\mathrm{op}})$.

Source: derived here.
-/
def bonding (A : ℕᵒᵖ ⥤ C) (a b : ℕ) (h : a ≤ b) : A.obj (op b) ⟶ A.obj (op a) :=
  A.map (homOfLE h).op

/-- **Identity original bonding map.**
For the tower $A$ and $a\in\mathbb N$, $t_{a,a}=\mathrm{id}_{A_a}$.

Source: derived here.
-/
@[simp]
theorem bonding_self (A : ℕᵒᵖ ⥤ C) (a : ℕ) : bonding A a a le_rfl = 𝟙 _ :=
  A.map_id (op a)

/-- **Composition of transported original bonding maps.**
For $a\le b\le c$ in the tower $A$, $t_{b,c};t_{a,b}=t_{a,c}$.
The thin index category supplies the same composite order morphism.

Source: derived here.
-/
@[reassoc]
theorem bonding_comp (A : ℕᵒᵖ ⥤ C) (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    bonding A b c hbc ≫ bonding A a b hab = bonding A a c (hab.trans hbc) := by
  exact (A.map_comp (homOfLE hbc).op (homOfLE hab).op).symm

/-- **Transported product coordinate.**
For $a\le b$, $x_{a,b}:P_A\to A_a$ is the original coordinate
$\pi_b$ followed by $t_{a,b}$. This definition uses the original product $P_A$.

Source: derived here.
-/
def transportedCoordinate (A : ℕᵒᵖ ⥤ C) (a b : ℕ) (h : a ≤ b) :
    sequentialProduct A ⟶ A.obj (op a) :=
  Pi.π (fun n : ℕ => A.obj (op n)) b ≫ bonding A a b h

/-- **Transported self-coordinate.**
For $a\in\mathbb N$ in the tower $A$, $x_{a,a}=\pi_a$.

Source: derived here.
-/
@[simp]
theorem transportedCoordinate_self (A : ℕᵒᵖ ⥤ C) (a : ℕ) :
    transportedCoordinate A a a le_rfl = Pi.π (fun n : ℕ => A.obj (op n)) a := by
  simp only [transportedCoordinate, bonding_self, Category.comp_id]

/-- **One transported Roos defect.**
For $a\le b$, the original difference $D_A:P_A\to P_A$ satisfies
$D_A;x_{a,b}=x_{a,b}-x_{a,b+1}$, using the same actual bonding maps.

Source: derived here.
-/
@[reassoc]
theorem difference_transportedCoordinate (A : ℕᵒᵖ ⥤ C) (a b : ℕ) (h : a ≤ b) :
    sequentialDifference A ≫ transportedCoordinate A a b h =
      transportedCoordinate A a b h -
        transportedCoordinate A a (b + 1) (h.trans (Nat.le_succ b)) := by
  rw [transportedCoordinate, ← Category.assoc, sequentialDifference_π,
    Preadditive.sub_comp, Category.assoc]
  change _ - Pi.π (fun n : ℕ => A.obj (op n)) (b + 1) ≫
      bonding A b (b + 1) (Nat.le_succ b) ≫ bonding A a b h = _
  simp only [bonding_comp, transportedCoordinate]

/-- **Finite interval sum of transported coordinates.**
For $a,k\in\mathbb N$, $S_{a,k}:P_A\to A_a$ is
$\sum_{j=0}^{k-1}x_{a,a+j}$. The sum is finite even when the tower is unbounded.

Source: derived here.
-/
def intervalSum (A : ℕᵒᵖ ⥤ C) (a k : ℕ) : sequentialProduct A ⟶ A.obj (op a) :=
  ∑ j ∈ Finset.range k, transportedCoordinate A a (a + j) (Nat.le_add_right a j)

/-- **Empty interval sum.**
For the tower $A$ and $a\in\mathbb N$, $S_{a,0}=0:P_A\to A_a$.

Source: derived here.
-/
@[simp]
theorem intervalSum_zero (A : ℕᵒᵖ ⥤ C) (a : ℕ) : intervalSum A a 0 = 0 := by
  simp only [intervalSum, Finset.sum_range_zero]

/-- **Unit interval sum.**
For the tower $A$ and $a\in\mathbb N$, $S_{a,1}=\pi_a:P_A\to A_a$.

Source: derived here.
-/
@[simp]
theorem intervalSum_one (A : ℕᵒᵖ ⥤ C) (a : ℕ) :
    intervalSum A a 1 = Pi.π (fun n : ℕ => A.obj (op n)) a := by
  simp only [intervalSum, Finset.sum_range_one, Nat.add_zero, transportedCoordinate_self]

/-- **Finite telescoping of the original Roos defects.**
For the tower $A$ and $a,k\in\mathbb N$,
$D_A;S_{a,k}=\pi_a-x_{a,a+k}$. The native finite telescoping identity is
applied in the additive group $\operatorname{Hom}_C(P_A,A_a)$.

Source: derived here.
-/
@[reassoc]
theorem difference_intervalSum (A : ℕᵒᵖ ⥤ C) (a k : ℕ) :
    sequentialDifference A ≫ intervalSum A a k =
      Pi.π (fun n : ℕ => A.obj (op n)) a -
        transportedCoordinate A a (a + k) (Nat.le_add_right a k) := by
  rw [intervalSum, Preadditive.comp_sum]
  have h : (∑ j ∈ Finset.range k,
      sequentialDifference A ≫ transportedCoordinate A a (a + j)
        (Nat.le_add_right a j)) =
      ∑ j ∈ Finset.range k,
        transportedCoordinate A a (a + j) (Nat.le_add_right a j) -
          transportedCoordinate A a (a + (j + 1)) (Nat.le_add_right a (j + 1)) := by
    apply Finset.sum_congr rfl
    intro j hj
    simpa only [Nat.add_assoc] using
      difference_transportedCoordinate A a (a + j) (Nat.le_add_right a j)
  rw [h]
  simpa only [Nat.add_zero, transportedCoordinate_self] using
    Finset.sum_range_sub'
      (fun j => transportedCoordinate A a (a + j) (Nat.le_add_right a j)) k

/-- **Finite-sum level of the sparse Roos comparison.**
For a monotone $r:\mathbb N\to\mathbb N$ and $e=r^{\mathrm{op}}$,
$Q_r:P_A\to P_{eA}$ has $n$-th coordinate
$S_{r(n),r(n+1)-r(n)}$. Repeated indices give a zero coordinate.

Source: derived here.
-/
def defectRestriction (r : ℕ → ℕ) (hr : Monotone r) (A : ℕᵒᵖ ⥤ C) :
    sequentialProduct A ⟶ sequentialProduct (hr.functor.op ⋙ A) :=
  Pi.lift (fun n => intervalSum A (r n) (r (n + 1) - r n))

/-- **Actual finite-sum coordinate of the sparse comparison.**
For monotone $r$, tower $A$ and $n\in\mathbb N$,
$Q_r;\pi_n=S_{r(n),r(n+1)-r(n)}$.

Source: derived here.
-/
@[reassoc (attr := simp)]
theorem defectRestriction_π (r : ℕ → ℕ) (hr : Monotone r)
    (A : ℕᵒᵖ ⥤ C) (n : ℕ) :
    defectRestriction r hr A ≫
      Pi.π (fun n : ℕ => (hr.functor.op ⋙ A).obj (op n)) n =
        intervalSum A (r n) (r (n + 1) - r n) := by
  exact Pi.lift_comp_π _ _

/-- **The genuine two-level sparse Roos square.**
For monotone $r$, $e=r^{\mathrm{op}}$ and tower $A$,
$D_A;Q_r=R_e;D_{eA}$. The endpoint transport is the actual map
$A_{r(n+1)}\to A_{r(n)}$, not a consecutive-map substitute.

Source: derived here.
-/
@[reassoc]
theorem difference_defectRestriction (r : ℕ → ℕ) (hr : Monotone r)
    (A : ℕᵒᵖ ⥤ C) :
    sequentialDifference A ≫ defectRestriction r hr A =
      productRestriction hr.functor.op A ≫ sequentialDifference (hr.functor.op ⋙ A) := by
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, defectRestriction_π, difference_intervalSum,
    Category.assoc, sequentialDifference_π, Preadditive.comp_sub]
  have he : r n + (r (n + 1) - r n) = r (n + 1) := by
    have hle := hr (Nat.le_succ n)
    omega
  simp only [productRestriction_π, Category.assoc, Functor.comp_map]
  simpa only [he, transportedCoordinate, bonding]

/-- **Repeated subsequence index has zero defect coordinate.**
For monotone $r$ with $r(n+1)=r(n)$, the $n$-th coordinate of $Q_r$ is zero.
This handles repeated cutoffs without a strict-monotonicity hypothesis.

Source: derived here.
-/
theorem defectRestriction_repeated (r : ℕ → ℕ) (hr : Monotone r)
    (A : ℕᵒᵖ ⥤ C) (n : ℕ) (h : r (n + 1) = r n) :
    defectRestriction r hr A ≫
      Pi.π (fun n : ℕ => (hr.functor.op ⋙ A).obj (op n)) n = 0 := by
  rw [defectRestriction_π, h, Nat.sub_self, intervalSum_zero]

end CategoryTheory.Limits.SequentialSubsequence
