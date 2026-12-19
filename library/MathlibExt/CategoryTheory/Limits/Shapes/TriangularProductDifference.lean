/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Tactic.Abel
public import Lean.Elab.Tactic.Omega

/-!
# Finite triangular inversion of a product-tail difference

A product indexed by pairs (p,j) with p ≤ j has a first-minus-successor
operator. Its inverse sums the coordinates from p to j. Each coordinate
uses a finite sum, although the family of columns is unbounded. The two
finite telescoping identities give both inverse equations.
-/

@[expose] public noncomputable section

open CategoryTheory
open CategoryTheory.Preadditive
open scoped BigOperators

namespace CategoryTheory.Limits

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The triangular index type consists of pairs (p,j) : ℕ × ℕ with p ≤ j.
Here j is the column and p its tail threshold. Each fixed column j has
only the finitely many indices 0 ≤ p ≤ j.
-/
abbrev triangularProductIndex := {i : ℕ × ℕ // i.1 ≤ i.2}

/-- Let C be preadditive, K : ℕ → C, and P a fan over the family
(p,j) ↦ K_j indexed by p ≤ j, with vertex V and legs π_(p,j).
The coordinate Y_(j,k) : V ⟶ K_j is π_(k,j) when k ≤ j and zero otherwise.
-/
def triangularProductCoordinate (K : ℕ → C)
    (P : Fan (fun i : triangularProductIndex => K i.val.2)) (j k : ℕ) :
    P.pt ⟶ K j :=
  if hk : k ≤ j then P.π.app (Discrete.mk ⟨(k, j), hk⟩) else 0

/-- Let C be preadditive, K : ℕ → C, and P a fan over (p,j) ↦ K_j
for p ≤ j, with vertex V. Extend its legs by zero to coordinates Y_(j,k).
Define S_(j,p) = (∑ k < j+1, Y_(j,k)) − (∑ k < p, Y_(j,k)).
For p ≤ j this is the finite sum of the coordinates from p to j.
-/
def triangularProductPartialSum (K : ℕ → C)
    (P : Fan (fun i : triangularProductIndex => K i.val.2)) (j p : ℕ) :
    P.pt ⟶ K j :=
  (∑ k ∈ Finset.range (j + 1), triangularProductCoordinate K P j k) -
    ∑ k ∈ Finset.range p, triangularProductCoordinate K P j k

/-- Let C be preadditive, K : ℕ → C, and P a limiting fan with vertex V
on the triangular family (p,j) ↦ K_j for p ≤ j. Extend its projections
by zero to Y_(j,k). The map δ : V ⟶ V is the product lift whose
(p,j)-projection is Y_(j,p) − Y_(j,p+1). In particular Y_(j,j+1) = 0.
-/
def triangularProductDifference (K : ℕ → C)
    (P : Fan (fun i : triangularProductIndex => K i.val.2)) (hP : IsLimit P) :
    P.pt ⟶ P.pt :=
  hP.lift (Fan.mk P.pt (fun i : triangularProductIndex =>
    triangularProductCoordinate K P i.val.2 i.val.1 -
      triangularProductCoordinate K P i.val.2 (i.val.1 + 1)))

/-- Let C be preadditive, K : ℕ → C, and P a limiting fan with vertex V
on (p,j) ↦ K_j for p ≤ j. For the coordinates extended by zero, put
S_(j,p) = (∑ k < j+1, Y_(j,k)) − (∑ k < p, Y_(j,k)).
The map R : V ⟶ V is the product lift with (p,j)-projection S_(j,p).
-/
def triangularProductInverse (K : ℕ → C)
    (P : Fan (fun i : triangularProductIndex => K i.val.2)) (hP : IsLimit P) :
    P.pt ⟶ P.pt :=
  hP.lift (Fan.mk P.pt (fun i : triangularProductIndex =>
    triangularProductPartialSum K P i.val.2 i.val.1))

/-- Let C be preadditive, K : ℕ → C, and P a limiting triangular fan
with vertex V, projections π_(p,j) and zero-extended coordinates Y_(j,k).
For every p ≤ j, its difference map satisfies
δ ≫ π_(p,j) = Y_(j,p) − Y_(j,p+1) : V ⟶ K_j.
-/
theorem triangularProductDifference_projection (K : ℕ → C)
    (P : Fan (fun i : triangularProductIndex => K i.val.2)) (hP : IsLimit P)
    (i : triangularProductIndex) :
    triangularProductDifference K P hP ≫ P.π.app (Discrete.mk i) =
      triangularProductCoordinate K P i.val.2 i.val.1 -
        triangularProductCoordinate K P i.val.2 (i.val.1 + 1) := by
  exact hP.fac (Fan.mk P.pt (fun a : triangularProductIndex =>
    triangularProductCoordinate K P a.val.2 a.val.1 -
      triangularProductCoordinate K P a.val.2 (a.val.1 + 1))) (Discrete.mk i)

/-- Let C be preadditive, K : ℕ → C, and P a limiting triangular fan
with vertex V, projections π_(p,j) and finite partial sums S_(j,p).
For every p ≤ j, its inverse map satisfies R ≫ π_(p,j) = S_(j,p).
-/
theorem triangularProductInverse_projection (K : ℕ → C)
    (P : Fan (fun i : triangularProductIndex => K i.val.2)) (hP : IsLimit P)
    (i : triangularProductIndex) :
    triangularProductInverse K P hP ≫ P.π.app (Discrete.mk i) =
      triangularProductPartialSum K P i.val.2 i.val.1 := by
  exact hP.fac (Fan.mk P.pt (fun a : triangularProductIndex =>
    triangularProductPartialSum K P a.val.2 a.val.1)) (Discrete.mk i)

variable {K : ℕ → C}
  {P : Fan (fun i : triangularProductIndex => K i.val.2)} {hP : IsLimit P}

private theorem coordinate_of_le (j k : ℕ) (hk : k ≤ j) :
    triangularProductCoordinate K P j k = P.π.app (Discrete.mk ⟨(k, j), hk⟩) := by
  simp only [triangularProductCoordinate, dite_eq_left hk]

private theorem coordinate_of_not_le (j k : ℕ) (hk : ¬ k ≤ j) :
    triangularProductCoordinate K P j k = 0 := by
  simp only [triangularProductCoordinate, dite_eq_right hk]

private theorem partial_successor (j p : ℕ) :
    triangularProductPartialSum K P j p - triangularProductPartialSum K P j (p + 1) =
      triangularProductCoordinate K P j p := by
  have hs : (∑ k ∈ Finset.range (p + 1), triangularProductCoordinate K P j k) =
      (∑ k ∈ Finset.range p, triangularProductCoordinate K P j k) +
        triangularProductCoordinate K P j p := Finset.sum_range_succ _ _
  dsimp [triangularProductPartialSum]
  rw [hs]
  abel

private theorem partial_diagonal (j : ℕ) :
    triangularProductPartialSum K P j (j + 1) = 0 := by
  simp only [triangularProductPartialSum, sub_self]

private theorem inverse_coordinate (j k : ℕ) (hk : k ≤ j + 1) :
    triangularProductInverse K P hP ≫ triangularProductCoordinate K P j k =
      triangularProductPartialSum K P j k := by
  by_cases hkj : k ≤ j
  · rw [coordinate_of_le j k hkj]
    exact triangularProductInverse_projection K P hP ⟨(k, j), hkj⟩
  · have he : k = j + 1 := by omega
    subst k
    rw [coordinate_of_not_le j (j + 1) (by omega), comp_zero, partial_diagonal]

private theorem difference_coordinate (j k : ℕ) :
    triangularProductDifference K P hP ≫ triangularProductCoordinate K P j k =
      triangularProductCoordinate K P j k - triangularProductCoordinate K P j (k + 1) := by
  by_cases hk : k ≤ j
  · have h := triangularProductDifference_projection K P hP ⟨(k, j), hk⟩
    simpa only [coordinate_of_le j k hk] using h
  · have hn : ¬ k + 1 ≤ j := by omega
    rw [coordinate_of_not_le j k hk, coordinate_of_not_le j (k + 1) hn,
      comp_zero, sub_self]

private theorem difference_finite_sum (j n : ℕ) :
    triangularProductDifference K P hP ≫
        (∑ k ∈ Finset.range n, triangularProductCoordinate K P j k) =
      triangularProductCoordinate K P j 0 - triangularProductCoordinate K P j n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, comp_add, ih, difference_coordinate j n]
    abel

/-- Let C be preadditive, K : ℕ → C, and P a limiting triangular fan
with vertex V. Its difference δ and finite-sum inverse R satisfy
R ≫ δ = 𝟙 V. The coordinate sums run from the threshold p to the column j.
-/
theorem triangularProductInverse_comp_difference (K : ℕ → C)
    (P : Fan (fun i : triangularProductIndex => K i.val.2)) (hP : IsLimit P) :
    triangularProductInverse K P hP ≫ triangularProductDifference K P hP = 𝟙 P.pt := by
  let R := triangularProductInverse K P hP
  let δ := triangularProductDifference K P hP
  apply hP.hom_ext
  intro x
  rcases x with ⟨i⟩
  rcases i with ⟨⟨p, j⟩, hpj⟩
  change (R ≫ δ) ≫ P.π.app (Discrete.mk ⟨(p, j), hpj⟩) =
    𝟙 P.pt ≫ P.π.app (Discrete.mk ⟨(p, j), hpj⟩)
  calc
    (R ≫ δ) ≫ P.π.app (Discrete.mk ⟨(p, j), hpj⟩) =
        R ≫ (δ ≫ P.π.app (Discrete.mk ⟨(p, j), hpj⟩)) := Category.assoc _ _ _
    _ = R ≫ (triangularProductCoordinate K P j p -
        triangularProductCoordinate K P j (p + 1)) := by
      rw [triangularProductDifference_projection]
    _ = R ≫ triangularProductCoordinate K P j p -
        R ≫ triangularProductCoordinate K P j (p + 1) := comp_sub _ _ _
    _ = triangularProductPartialSum K P j p -
        triangularProductPartialSum K P j (p + 1) := by
      rw [inverse_coordinate j p (by omega), inverse_coordinate j (p + 1) (by omega)]
    _ = triangularProductCoordinate K P j p := partial_successor j p
    _ = P.π.app (Discrete.mk ⟨(p, j), hpj⟩) := coordinate_of_le j p hpj
    _ = 𝟙 P.pt ≫ P.π.app (Discrete.mk ⟨(p, j), hpj⟩) := (Category.id_comp _).symm

/-- Let C be preadditive, K : ℕ → C, and P a limiting triangular fan
with vertex V. Its difference δ and finite-sum inverse R also satisfy
δ ≫ R = 𝟙 V, using zero extension beyond each column j.
-/
theorem triangularProductDifference_comp_inverse (K : ℕ → C)
    (P : Fan (fun i : triangularProductIndex => K i.val.2)) (hP : IsLimit P) :
    triangularProductDifference K P hP ≫ triangularProductInverse K P hP = 𝟙 P.pt := by
  let R := triangularProductInverse K P hP
  let δ := triangularProductDifference K P hP
  apply hP.hom_ext
  intro x
  rcases x with ⟨i⟩
  rcases i with ⟨⟨p, j⟩, hpj⟩
  change (δ ≫ R) ≫ P.π.app (Discrete.mk ⟨(p, j), hpj⟩) =
    𝟙 P.pt ≫ P.π.app (Discrete.mk ⟨(p, j), hpj⟩)
  calc
    (δ ≫ R) ≫ P.π.app (Discrete.mk ⟨(p, j), hpj⟩) =
        δ ≫ (R ≫ P.π.app (Discrete.mk ⟨(p, j), hpj⟩)) := Category.assoc _ _ _
    _ = δ ≫ triangularProductPartialSum K P j p := by
      rw [triangularProductInverse_projection]
    _ = δ ≫ (∑ k ∈ Finset.range (j + 1), triangularProductCoordinate K P j k) -
        δ ≫ (∑ k ∈ Finset.range p, triangularProductCoordinate K P j k) := comp_sub _ _ _
    _ = (triangularProductCoordinate K P j 0 - triangularProductCoordinate K P j (j + 1)) -
        (triangularProductCoordinate K P j 0 - triangularProductCoordinate K P j p) := by
      rw [difference_finite_sum j (j + 1), difference_finite_sum j p]
    _ = triangularProductCoordinate K P j p := by
      rw [coordinate_of_not_le j (j + 1) (by omega)]
      abel
    _ = P.π.app (Discrete.mk ⟨(p, j), hpj⟩) := coordinate_of_le j p hpj
    _ = 𝟙 P.pt ≫ P.π.app (Discrete.mk ⟨(p, j), hpj⟩) := (Category.id_comp _).symm

/-- Let C be preadditive, K : ℕ → C, and P a limiting triangular fan
with vertex V. The difference δ and finite-sum inverse R define an
isomorphism V ≅ V with hom δ and inv R, satisfying both inverse identities.
-/
def triangularProductDifferenceIso (K : ℕ → C)
    (P : Fan (fun i : triangularProductIndex => K i.val.2)) (hP : IsLimit P) :
    P.pt ≅ P.pt where
  hom := triangularProductDifference K P hP
  inv := triangularProductInverse K P hP
  hom_inv_id := by exact triangularProductDifference_comp_inverse K P hP
  inv_hom_id := by exact triangularProductInverse_comp_difference K P hP

/-- Let C be preadditive, K : ℕ → C, and P a limiting triangular fan
with vertex V and zero-extended coordinates Y_(j,k). If δ₀ : V ⟶ V
satisfies δ₀ ≫ π_(p,j) = Y_(j,p) − Y_(j,p+1) for every p ≤ j,
then δ₀ is an isomorphism.
-/
theorem triangularProductDifference_isIso_of_projection (K : ℕ → C)
    (P : Fan (fun i : triangularProductIndex => K i.val.2)) (hP : IsLimit P)
    (δ₀ : P.pt ⟶ P.pt)
    (hδ : ∀ i : triangularProductIndex, δ₀ ≫ P.π.app (Discrete.mk i) =
      triangularProductCoordinate K P i.val.2 i.val.1 -
        triangularProductCoordinate K P i.val.2 (i.val.1 + 1)) :
    IsIso δ₀ := by
  have he : δ₀ = triangularProductDifference K P hP := by
    apply hP.hom_ext
    intro x
    rcases x with ⟨i⟩
    exact (hδ i).trans (triangularProductDifference_projection K P hP i).symm
  rw [he]
  change IsIso (triangularProductDifferenceIso K P hP).hom
  infer_instance

/-- Let C be preadditive, c a complex shape on ι, and M : HomologicalComplex C c.
At each degree n, suppose π_(n,(p,j)) : M.X n ⟶ K_n(j), for p ≤ j,
form a limiting fan. Extend these coordinates by zero outside p ≤ j.
If δ : M ⟶ M satisfies the first-minus-successor projection equations
at every degree, then δ is an isomorphism.
-/
theorem triangularProductDifference_complex_isIso {ι : Type*} {c : ComplexShape ι}
    (M : HomologicalComplex C c) (K : ι → ℕ → C)
    (π : ∀ (n : ι) (i : triangularProductIndex), M.X n ⟶ K n i.val.2)
    (hP : ∀ n : ι, IsLimit (Fan.mk (M.X n) (π n))) (δ : M ⟶ M)
    (hδ : ∀ (n : ι) (i : triangularProductIndex), δ.f n ≫ π n i =
      triangularProductCoordinate (K n) (Fan.mk (M.X n) (π n)) i.val.2 i.val.1 -
        triangularProductCoordinate (K n) (Fan.mk (M.X n) (π n))
          i.val.2 (i.val.1 + 1)) :
    IsIso δ := by
  letI (n : ι) : IsIso (δ.f n) := triangularProductDifference_isIso_of_projection
    (K n) (Fan.mk (M.X n) (π n)) (hP n) (δ.f n) (hδ n)
  exact HomologicalComplex.Hom.isIso_of_components δ

end CategoryTheory.Limits
