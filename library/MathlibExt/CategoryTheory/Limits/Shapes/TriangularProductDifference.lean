/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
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

A product over pairs p ≤ j carries the first-minus-tail-shift operator.
Its inverse sums the coordinates from p to j. Each individual coordinate is a
finite sum, even when the total column family is unbounded.

The operator is an actual isomorphism. A separate identification with the actual
CE tail complex and its surviving-cycle comparison is required for convergence.
-/

@[expose] public noncomputable section

open CategoryTheory
open CategoryTheory.Preadditive
open scoped BigOperators

namespace CategoryTheory.Limits

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The actual triangular index set for a product of sequential tails.

The type triangularProductIndex consists of pairs (p,j) of natural numbers
with p ≤ j. Its second coordinate is the original column, and the first is
the tail threshold. Thus a fixed column j occurs only for finitely many p.

Hypotheses: the displayed natural-number indices only.
Source: the explicit subtype of ℕ × ℕ.
-/
abbrev triangularProductIndex := {i : ℕ × ℕ // i.1 ≤ i.2}

/-- A flat column coordinate is zero beyond its triangular support.

Let K : ℕ → C and P : Fan (fun i : triangularProductIndex => K i.val.2)
have vertex V. Define Y_{j,k} : V ⟶ K_j to be the original projection at (k,j)
when k ≤ j, and zero otherwise. This extends the actual product legs by zero.

Hypotheses: an actual fan in a preadditive category; no product exactness.
Source: the original projection and the actual inequality test.
-/
def triangularProductCoordinate (K : ℕ → C)
    (P : Fan (fun i : triangularProductIndex => K i.val.2)) (j k : ℕ) :
    P.pt ⟶ K j :=
  if hk : k ≤ j then P.π.app (Discrete.mk ⟨(k, j), hk⟩) else 0

/-- The inverse coordinate is an actual finite triangular sum.

For C,K,P as above, define S_{j,p} : V ⟶ K_j by
S_{j,p} = (∑ k < j+1, Y_{j,k}) − (∑ k < p, Y_{j,k}).
When p ≤ j this is the finite sum of the original coordinates from p to j.

Hypotheses: the actual fan and additive morphism groups only.
Source: the two displayed finite sums.
-/
def triangularProductPartialSum (K : ℕ → C)
    (P : Fan (fun i : triangularProductIndex => K i.val.2)) (j p : ℕ) :
    P.pt ⟶ K j :=
  (∑ k ∈ Finset.range (j + 1), triangularProductCoordinate K P j k) -
    ∑ k ∈ Finset.range p, triangularProductCoordinate K P j k

/-- The original first-minus-shift operator on the actual triangular product.

In the preceding C,K,P context, let hP : IsLimit P be the native product
universal property. This constructs δ : V ⟶ V with projection at (p,j) equal
to Y_{j,p} − Y_{j,p+1}. The last coordinate of a fixed column has zero shift.

Hypotheses: the actual native product data hP, without an expected inverse.
Source: the product lift of the original difference coordinates.
-/
def triangularProductDifference (K : ℕ → C)
    (P : Fan (fun i : triangularProductIndex => K i.val.2)) (hP : IsLimit P) :
    P.pt ⟶ P.pt :=
  hP.lift (Fan.mk P.pt (fun i : triangularProductIndex =>
    triangularProductCoordinate K P i.val.2 i.val.1 -
      triangularProductCoordinate K P i.val.2 (i.val.1 + 1)))

/-- The actual finite-sum inverse is assembled by the original product lift.

For C,K,P,hP as above, this constructs R : V ⟶ V whose (p,j)-projection
is S_{j,p}. Every coordinate is finite; no infinite summation is introduced.

Hypotheses: the actual product universal property hP.
Source: the product lift of the explicit finite partial sums.
-/
def triangularProductInverse (K : ℕ → C)
    (P : Fan (fun i : triangularProductIndex => K i.val.2)) (hP : IsLimit P) :
    P.pt ⟶ P.pt :=
  hP.lift (Fan.mk P.pt (fun i : triangularProductIndex =>
    triangularProductPartialSum K P i.val.2 i.val.1))

/-- The actual difference projection is the original coordinate minus its successor.

For i=(p,j) in the displayed C,K,P,hP context, the typed identity is
δ ≫ P.π.app (Discrete.mk i) = Y_{j,p} − Y_{j,p+1} : V ⟶ K_j.

Hypotheses: the original native product universal property.
Source: IsLimit.fac for the actual difference fan.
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

/-- The actual inverse projection is the constructed finite triangular sum.

For i=(p,j) in the same C,K,P,hP context, the typed identity is
R ≫ P.π.app (Discrete.mk i) = S_{j,p} : V ⟶ K_j.

Hypotheses: the original native product universal property.
Source: IsLimit.fac for the explicit finite-sum fan.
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
  simp only [triangularProductCoordinate, dif_pos hk]

private theorem coordinate_of_not_le (j k : ℕ) (hk : ¬ k ≤ j) :
    triangularProductCoordinate K P j k = 0 := by
  simp only [triangularProductCoordinate, dif_neg hk]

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

/-- The finite triangular inverse is an actual right inverse of the difference.

For C,K,P,hP as above, the typed identity is R ≫ δ = 𝟙 V.
At (p,j), the successive finite sums differ by exactly Y_{j,p}; the last shift
is zero because p ≤ j. This proves the original product identity coordinatewise.

Hypotheses: only actual native product data, without a model-isomorphism premise.
Source: finite-sum cancellation and IsLimit.hom_ext.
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

/-- The same finite inverse is also an actual left inverse of the difference.

In the stated C,K,P,hP context, the typed identity is δ ≫ R = 𝟙 V.
Applying δ to a finite prefix telescopes to Y_{j,0} − Y_{j,n}; subtracting
the two prefixes defining S_{j,p} leaves Y_{j,p}, since Y_{j,j+1}=0.

Hypotheses: the actual native product data only.
Source: finite telescoping and IsLimit.hom_ext, with no infinite summation.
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

/-- The actual product-tail difference is an isomorphism with the explicit finite inverse.

For C,K,P,hP as above, this constructs an isomorphism V ≅ V whose hom is δ
and whose inverse is R. Both identities are proved through the original product
projections. No vanishing surviving-class error or spectral convergence is asserted.

Hypotheses: the actual native product data only.
Source: the two finite triangular identities proved here.
-/
def triangularProductDifferenceIso (K : ℕ → C)
    (P : Fan (fun i : triangularProductIndex => K i.val.2)) (hP : IsLimit P) :
    P.pt ≅ P.pt where
  hom := triangularProductDifference K P hP
  inv := triangularProductInverse K P hP
  hom_inv_id := by exact triangularProductDifference_comp_inverse K P hP
  inv_hom_id := by exact triangularProductInverse_comp_difference K P hP

/-- The same isomorphism criterion applies to an actual map with these projections.

Let δ₀ : V ⟶ V in the preceding C,K,P,hP context. If its original projection
at (p,j) is Y_{j,p} − Y_{j,p+1}, then IsIso δ₀. The map is identified with
the constructed difference through the actual product universal property.

Hypotheses: actual projection equations, without an expected isomorphism input.
Source: uniqueness in the original product and the constructed finite inverse.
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

/-- An actual complex map with the triangular product projections is an isomorphism.

Let c be any complex shape on ι and M : HomologicalComplex C c. At each degree n,
let K_n : ℕ → C and π_{n,(p,j)} : M.X n ⟶ K_n(j) exhibit the actual native
triangular product. If an actual δ : M ⟶ M has degreewise first-minus-shift
projections, then IsIso δ. No degreewise inverse is required as a hypothesis.

Hypotheses: actual product universal properties hP and projection equations hδ.
Source: the constructed triangular inverse and native isIso_of_components.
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
  exact HomologicalComplex.isIso_of_components δ

end CategoryTheory.Limits
