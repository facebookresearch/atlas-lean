/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSubsequenceRefinementIntervals
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSubsequenceCoefficientNaturality
meta import Lean.Elab.Tactic.Omega

/-!
# The genuine finite Roos homotopy of a subsequence refinement

The interval between r(n) and s(n) supplies an actual transported product map.
Its negative is the homotopy from the s-comparison, transported through the
original refinement morphism, to the r-comparison. Both homotopy equations
are finite identities; no epimorphy or invertibility of the original difference
and no exactness of countable products is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite

universe u v

namespace CategoryTheory.Limits.SequentialSubsequence

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]

/-- **Actual finite refinement-interval map.**
For a tower $A$, monotone $r\le s$ and the original products,
$J_{r,s}:P_A\to P_{r^*A}$ has coordinate
$J_{r,s};\pi_n=S_{r(n),s(n)-r(n)}$.
All summands use the original bonding maps, including zero-length intervals.

Source: derived here.
-/
def refinementIntervalMap (A : ℕᵒᵖ ⥤ C) (r s : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (h : ∀ n, r n ≤ s n) :
    sequentialProduct A ⟶ sequentialProduct (hr.functor.op ⋙ A) :=
  Pi.lift (fun n => intervalSum A (r n) (s n - r n))

/-- **Original finite refinement-interval coordinate.**
For $A,r,s,h$ as above and $n\in\mathbb N$,
$J_{r,s};\pi_n=S_{r(n),s(n)-r(n)}$.

Source: derived here.
-/
@[reassoc (attr := simp)]
theorem refinementIntervalMap_π (A : ℕᵒᵖ ⥤ C) (r s : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (h : ∀ n, r n ≤ s n) (n : ℕ) :
    refinementIntervalMap A r s hr hs h ≫
      Pi.π (fun n : ℕ => (hr.functor.op ⋙ A).obj (op n)) n =
        intervalSum A (r n) (s n - r n) := by
  exact Pi.lift_comp_π _ _

/-- **Product restriction retains the original refinement bonding map.**
For $A,r\le s$ and $n\in\mathbb N$,
$R_s;P(\beta_{s,r});\pi_n=\pi_{s(n)};t_{r(n),s(n)}$.
This is the transported s-restriction on the actual r-product.

Source: derived here.
-/
@[reassoc]
theorem productRestriction_refinement_coordinate (A : ℕᵒᵖ ⥤ C) (r s : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (h : ∀ n, r n ≤ s n) (n : ℕ) :
    productRestriction hs.functor.op A ≫ sequentialProductMap (towerRefinement A r s hr hs h) ≫
        Pi.π (fun n : ℕ => (hr.functor.op ⋙ A).obj (op n)) n =
      Pi.π (fun n : ℕ => A.obj (op n)) (s n) ≫ bonding A (r n) (s n) (h n) := by
  simp only [Category.assoc, sequentialProductMap_π, productRestriction_π_assoc,
    towerRefinement_app]

/-- **Finite-defect restriction retains the original refinement bonding map.**
For $A,r\le s$ and $n\in\mathbb N$,
$Q_s;P(\beta_{s,r});\pi_n=S_{s(n),s(n+1)-s(n)};t_{r(n),s(n)}$.

Source: derived here.
-/
@[reassoc]
theorem defectRestriction_refinement_coordinate (A : ℕᵒᵖ ⥤ C) (r s : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (h : ∀ n, r n ≤ s n) (n : ℕ) :
    defectRestriction s hs A ≫ sequentialProductMap (towerRefinement A r s hr hs h) ≫
        Pi.π (fun n : ℕ => (hr.functor.op ⋙ A).obj (op n)) n =
      intervalSum A (s n) (s (n + 1) - s n) ≫ bonding A (r n) (s n) (h n) := by
  simp only [Category.assoc, sequentialProductMap_π, defectRestriction_π_assoc,
    towerRefinement_app]

/-- **First actual finite refinement equation.**
For $A,r\le s$, the original difference satisfies
$D_A;J_{r,s}=R_r-R_s;P(\beta_{s,r})$.
This is the finite transported telescoping identity at every original r-coordinate.

Source: derived here.
-/
@[reassoc]
theorem difference_refinementIntervalMap (A : ℕᵒᵖ ⥤ C) (r s : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (h : ∀ n, r n ≤ s n) :
    sequentialDifference A ≫ refinementIntervalMap A r s hr hs h =
      productRestriction hr.functor.op A -
        productRestriction hs.functor.op A ≫
          sequentialProductMap (towerRefinement A r s hr hs h) := by
  apply Pi.hom_ext
  intro n
  have he : r n + (s n - r n) = s n := by
    have hn := h n
    omega
  calc
    (sequentialDifference A ≫ refinementIntervalMap A r s hr hs h) ≫
        Pi.π (fun n : ℕ => (hr.functor.op ⋙ A).obj (op n)) n =
      Pi.π (fun n : ℕ => A.obj (op n)) (r n) -
        Pi.π (fun n : ℕ => A.obj (op n)) (s n) ≫ bonding A (r n) (s n) (h n) := by
      rw [Category.assoc, refinementIntervalMap_π]
      simpa only [he, transportedCoordinate] using difference_intervalSum A (r n) (s n - r n)
    _ = (productRestriction hr.functor.op A -
        productRestriction hs.functor.op A ≫ sequentialProductMap (towerRefinement A r s hr hs h)) ≫
          Pi.π (fun n : ℕ => (hr.functor.op ⋙ A).obj (op n)) n := by
      rw [Preadditive.sub_comp, productRestriction_π, productRestriction_refinement_coordinate]

/-- **Second actual finite refinement equation.**
For $A,r\le s$, the same interval map satisfies
$J_{r,s};D_{r^*A}=Q_r-Q_s;P(\beta_{s,r})$.
The four-endpoint finite identity allows overlapping and repeated intervals;
there is no epimorphy premise on $D_A$.

Source: derived here.
-/
@[reassoc]
theorem refinementIntervalMap_difference (A : ℕᵒᵖ ⥤ C) (r s : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (h : ∀ n, r n ≤ s n) :
    refinementIntervalMap A r s hr hs h ≫ sequentialDifference (hr.functor.op ⋙ A) =
      defectRestriction r hr A -
        defectRestriction s hs A ≫ sequentialProductMap (towerRefinement A r s hr hs h) := by
  apply Pi.hom_ext
  intro n
  have hd : sequentialDifference (hr.functor.op ⋙ A) ≫
      Pi.π (fun n : ℕ => (hr.functor.op ⋙ A).obj (op n)) n =
      Pi.π (fun n : ℕ => (hr.functor.op ⋙ A).obj (op n)) n -
        Pi.π (fun n : ℕ => (hr.functor.op ⋙ A).obj (op n)) (n + 1) ≫
          bonding A (r n) (r (n + 1)) (hr (Nat.le_succ n)) := by
    simpa only [Functor.comp_obj, Functor.comp_map, bonding] using
      sequentialDifference_π (hr.functor.op ⋙ A) n
  calc
    (refinementIntervalMap A r s hr hs h ≫ sequentialDifference (hr.functor.op ⋙ A)) ≫
        Pi.π (fun n : ℕ => (hr.functor.op ⋙ A).obj (op n)) n =
      intervalSum A (r n) (s n - r n) -
        intervalSum A (r (n + 1)) (s (n + 1) - r (n + 1)) ≫
          bonding A (r n) (r (n + 1)) (hr (Nat.le_succ n)) := by
      rw [Category.assoc, hd, Preadditive.comp_sub]
      simp only [refinementIntervalMap_π, refinementIntervalMap_π_assoc]
    _ = intervalSum A (r n) (r (n + 1) - r n) -
        intervalSum A (s n) (s (n + 1) - s n) ≫ bonding A (r n) (s n) (h n) :=
      intervalSum_four_endpoint A (r n) (r (n + 1)) (s n) (s (n + 1))
        (hr (Nat.le_succ n)) (h n) (h (n + 1)) (hs (Nat.le_succ n))
    _ = (defectRestriction r hr A -
        defectRestriction s hs A ≫ sequentialProductMap (towerRefinement A r s hr hs h)) ≫
          Pi.π (fun n : ℕ => (hr.functor.op ⋙ A).obj (op n)) n := by
      rw [Preadditive.sub_comp, defectRestriction_π, defectRestriction_refinement_coordinate]

/-- **Signed actual Roos refinement homotopy.**
For $A,r\le s$, put $H_{s,r}=-J_{r,s}:P_A\to P_{r^*A}$.
The sign makes its differential equal the transported s-comparison minus the
r-comparison, in the original order of the maps.

Source: derived here.
-/
def refinementHomotopy (A : ℕᵒᵖ ⥤ C) (r s : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (h : ∀ n, r n ≤ s n) :
    sequentialProduct A ⟶ sequentialProduct (hr.functor.op ⋙ A) :=
  -refinementIntervalMap A r s hr hs h

/-- **Signed original finite refinement coordinate.**
For $A,r\le s$ and $n\in\mathbb N$,
$H_{s,r};\pi_n=-S_{r(n),s(n)-r(n)}$ on the actual r-product.

Source: derived here.
-/
@[reassoc (attr := simp)]
theorem refinementHomotopy_π (A : ℕᵒᵖ ⥤ C) (r s : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (h : ∀ n, r n ≤ s n) (n : ℕ) :
    refinementHomotopy A r s hr hs h ≫
      Pi.π (fun n : ℕ => (hr.functor.op ⋙ A).obj (op n)) n =
        -intervalSum A (r n) (s n - r n) := by
  rw [refinementHomotopy, Preadditive.neg_comp, refinementIntervalMap_π]

/-- **Degree-zero characteristic of the signed actual homotopy.**
For $A,r\le s$, $D_A;H_{s,r}=R_s;P(\beta_{s,r})-R_r$.

Source: derived here.
-/
@[reassoc]
theorem refinementHomotopy_left (A : ℕᵒᵖ ⥤ C) (r s : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (h : ∀ n, r n ≤ s n) :
    sequentialDifference A ≫ refinementHomotopy A r s hr hs h =
      productRestriction hs.functor.op A ≫ sequentialProductMap (towerRefinement A r s hr hs h) -
        productRestriction hr.functor.op A := by
  rw [refinementHomotopy, Preadditive.comp_neg, difference_refinementIntervalMap, neg_sub]

/-- **Degree-one characteristic of the signed actual homotopy.**
For $A,r\le s$, $H_{s,r};D_{r^*A}=Q_s;P(\beta_{s,r})-Q_r$.
Together with the degree-zero characteristic this is the genuine two-level
Roos chain homotopy, not an assumed naturality square.

Source: derived here.
-/
@[reassoc]
theorem refinementHomotopy_right (A : ℕᵒᵖ ⥤ C) (r s : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (h : ∀ n, r n ≤ s n) :
    refinementHomotopy A r s hr hs h ≫ sequentialDifference (hr.functor.op ⋙ A) =
      defectRestriction s hs A ≫ sequentialProductMap (towerRefinement A r s hr hs h) -
        defectRestriction r hr A := by
  rw [refinementHomotopy, Preadditive.neg_comp, refinementIntervalMap_difference, neg_sub]

end CategoryTheory.Limits.SequentialSubsequence
