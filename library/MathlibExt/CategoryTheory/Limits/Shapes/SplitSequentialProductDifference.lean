/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.Tactic.Abel

/-!
# A section of a sequential product difference

For a limiting sequential fan and sections of its bond maps, a finite
recurrence defines the coordinates of a section of the first-minus-shift
operator. The product lift of those coordinates is a right inverse, so
the difference operator is an epimorphism.
-/

@[expose] public noncomputable section

open CategoryTheory
open CategoryTheory.Preadditive

namespace CategoryTheory.Limits

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Let C be preadditive, K : ℕ → C, and p : Fan K with vertex P.
Write π_n = p.proj n and let s_n : K_n ⟶ K_(n+1).
The coordinates x_n : P ⟶ K_n are defined by x_0 = 0 and
x_(n+1) = (x_n − π_n) ≫ s_n.
-/
def splitSequentialProductCoordinate (K : ℕ → C)
    (s : ∀ n : ℕ, K n ⟶ K (n + 1)) (p : Fan K) :
    ∀ n : ℕ, p.pt ⟶ K n
  | 0 => 0
  | n + 1 =>
    (splitSequentialProductCoordinate K s p n - p.proj n) ≫ s n

/-- Let K : ℕ → C in a preadditive category, p : Fan K with vertex P,
and s_n : K_n ⟶ K_(n+1). The recursively defined coordinates satisfy
x_0 = 0 : P ⟶ K_0.
-/
@[simp]
theorem splitSequentialProductCoordinate_zero (K : ℕ → C)
    (s : ∀ n : ℕ, K n ⟶ K (n + 1)) (p : Fan K) :
    splitSequentialProductCoordinate K s p 0 = 0 :=
  rfl

/-- Let K : ℕ → C in a preadditive category, p : Fan K with vertex P,
π_n = p.proj n, and s_n : K_n ⟶ K_(n+1). For every n : ℕ, the recursive
coordinates satisfy x_(n+1) = (x_n − π_n) ≫ s_n : P ⟶ K_(n+1).
-/
@[simp]
theorem splitSequentialProductCoordinate_succ (K : ℕ → C)
    (s : ∀ n : ℕ, K n ⟶ K (n + 1)) (p : Fan K) (n : ℕ) :
    splitSequentialProductCoordinate K s p (n + 1) =
      (splitSequentialProductCoordinate K s p n - p.proj n) ≫ s n :=
  rfl

/-- Let K : ℕ → C in a preadditive category, let p : Fan K have vertex P
and limiting structure hp, and let s_n : K_n ⟶ K_(n+1).
The map R : P ⟶ P is the product lift of the recursively defined coordinates
x_0 = 0 and x_(n+1) = (x_n − p.proj n) ≫ s_n.
-/
def splitSequentialProductSection (K : ℕ → C)
    (s : ∀ n : ℕ, K n ⟶ K (n + 1)) (p : Fan K) (hp : IsLimit p) :
    p.pt ⟶ p.pt :=
  hp.lift (Fan.mk p.pt (splitSequentialProductCoordinate K s p))

/-- Let K : ℕ → C in a preadditive category, let p : Fan K have vertex P
and limiting structure hp, and let s_n : K_n ⟶ K_(n+1).
For the recursively defined coordinates x_n and their product lift R,
R ≫ p.proj n = x_n for every n : ℕ.
-/
@[reassoc]
theorem splitSequentialProductSection_projection (K : ℕ → C)
    (s : ∀ n : ℕ, K n ⟶ K (n + 1)) (p : Fan K) (hp : IsLimit p) (n : ℕ) :
    splitSequentialProductSection K s p hp ≫ p.proj n =
      splitSequentialProductCoordinate K s p n := by
  exact hp.fac (Fan.mk p.pt (splitSequentialProductCoordinate K s p)) (Discrete.mk n)

/-- Let K : ℕ → C in a preadditive category and let p : Fan K be limiting
with vertex P and projections π_n. Let b_n : K_(n+1) ⟶ K_n and
s_n : K_n ⟶ K_(n+1) satisfy s_n ≫ b_n = 𝟙 K_n.
If δ : P ⟶ P satisfies δ ≫ π_n = π_n − π_(n+1) ≫ b_n for every n,
the recursive product lift R satisfies R ≫ δ = 𝟙 P.
-/
theorem splitSequentialProductSection_comp_difference (K : ℕ → C)
    (b : ∀ n : ℕ, K (n + 1) ⟶ K n)
    (s : ∀ n : ℕ, K n ⟶ K (n + 1))
    (hs : ∀ n : ℕ, s n ≫ b n = 𝟙 (K n))
    (p : Fan K) (hp : IsLimit p) (δ : p.pt ⟶ p.pt)
    (hδ : ∀ n : ℕ, δ ≫ p.proj n =
      p.proj n - p.proj (n + 1) ≫ b n) :
    splitSequentialProductSection K s p hp ≫ δ = 𝟙 p.pt := by
  let R := splitSequentialProductSection K s p hp
  let x := splitSequentialProductCoordinate K s p
  let π : ∀ n : ℕ, p.pt ⟶ K n := fun n => p.proj n
  apply hp.hom_ext
  intro j
  rcases j with ⟨n⟩
  change (R ≫ δ) ≫ π n = 𝟙 p.pt ≫ π n
  have hR (m : ℕ) : R ≫ π m = x m :=
    splitSequentialProductSection_projection K s p hp m
  have hx (m : ℕ) : x (m + 1) = (x m - π m) ≫ s m := rfl
  have hd : δ ≫ π n = π n - π (n + 1) ≫ b n := hδ n
  calc
    (R ≫ δ) ≫ π n = R ≫ (δ ≫ π n) := Category.assoc _ _ _
    _ = R ≫ (π n - π (n + 1) ≫ b n) := by rw [hd]
    _ = R ≫ π n - R ≫ (π (n + 1) ≫ b n) := comp_sub _ _ _
    _ = R ≫ π n - (R ≫ π (n + 1)) ≫ b n :=
      congrArg (fun t : p.pt ⟶ K n => R ≫ π n - t)
        (Category.assoc R (π (n + 1)) (b n)).symm
    _ = x n - x (n + 1) ≫ b n := by rw [hR n, hR (n + 1)]
    _ = x n - (x n - π n) := by rw [hx n, Category.assoc, hs n, Category.comp_id]
    _ = π n := by abel
    _ = 𝟙 p.pt ≫ π n := (Category.id_comp (π n)).symm

/-- Let K : ℕ → C in a preadditive category and let p : Fan K be limiting
with vertex P and projections π_n. Suppose s_n ≫ b_n = 𝟙 K_n and
δ ≫ π_n = π_n − π_(n+1) ≫ b_n for the displayed bond maps and δ : P ⟶ P.
Then δ is epic, since its recursive product lift R satisfies R ≫ δ = 𝟙 P.
-/
theorem splitSequentialProductDifference_epi (K : ℕ → C)
    (b : ∀ n : ℕ, K (n + 1) ⟶ K n)
    (s : ∀ n : ℕ, K n ⟶ K (n + 1))
    (hs : ∀ n : ℕ, s n ≫ b n = 𝟙 (K n))
    (p : Fan K) (hp : IsLimit p) (δ : p.pt ⟶ p.pt)
    (hδ : ∀ n : ℕ, δ ≫ p.proj n =
      p.proj n - p.proj (n + 1) ≫ b n) :
    Epi δ := by
  let R := splitSequentialProductSection K s p hp
  have hR : R ≫ δ = 𝟙 p.pt :=
    splitSequentialProductSection_comp_difference K b s hs p hp δ hδ
  exact epi_of_epi_fac hR

end CategoryTheory.Limits
