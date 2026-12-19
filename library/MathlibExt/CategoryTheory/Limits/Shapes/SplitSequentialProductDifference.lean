/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.Tactic.Abel

/-!
# An explicit section of a sequential product-difference map

For an actual product cone with its universal property and actual sections of the
bond maps, a recursive family of morphisms constructs a right inverse of the
first-minus-shift product map. Every coordinate uses only a finite recursion.

The projection equations specify the original map; its section is derived here.
No exactness of infinite products, boundedness or replacement isomorphism is used.
-/

@[expose] public noncomputable section

open CategoryTheory
open CategoryTheory.Preadditive

namespace CategoryTheory.Limits

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Recursive coordinates for an actual sequential product section.

Let K : ℕ → C in a preadditive category, let p : Fan K have vertex P = p.pt,
and write π_n = p.π.app (Discrete.mk n). For actual maps s_n : K_n ⟶ K_{n+1},
this constructs x_n : P ⟶ K_n by x_0 = 0 and x_{n+1} = (x_n − π_n) ≫ s_n.

Hypotheses: the displayed category, actual cone and maps only.
Source: finite recursion on the natural-number coordinate.
-/
def splitSequentialProductCoordinate (K : ℕ → C)
    (s : ∀ n : ℕ, K n ⟶ K (n + 1)) (p : Fan K) :
    ∀ n : ℕ, p.pt ⟶ K n
  | 0 => 0
  | n + 1 =>
    (splitSequentialProductCoordinate K s p n - p.π.app (Discrete.mk n)) ≫ s n

/-- The initial recursive coordinate is the zero morphism.

For C,K,s,p as above, the typed identity is x_0 = 0 : P ⟶ K_0.

Hypotheses: the preceding actual cone and maps.
Source: the initial clause of the recursive construction.
-/
@[simp]
theorem splitSequentialProductCoordinate_zero (K : ℕ → C)
    (s : ∀ n : ℕ, K n ⟶ K (n + 1)) (p : Fan K) :
    splitSequentialProductCoordinate K s p 0 = 0 :=
  rfl

/-- Each successive coordinate is the original finite recurrence.

For C,K,s,p and n : ℕ as above, the typed identity is
x_{n+1} = (x_n − π_n) ≫ s_n : P ⟶ K_{n+1}.

Hypotheses: no infinite-product universal property is needed for these coordinates.
Source: the successor clause of the recursive construction.
-/
@[simp]
theorem splitSequentialProductCoordinate_succ (K : ℕ → C)
    (s : ∀ n : ℕ, K n ⟶ K (n + 1)) (p : Fan K) (n : ℕ) :
    splitSequentialProductCoordinate K s p (n + 1) =
      (splitSequentialProductCoordinate K s p n - p.π.app (Discrete.mk n)) ≫ s n :=
  rfl

/-- The actual product universal property assembles the recursive coordinates.

In the same C,K,s,p context, let hp : IsLimit p be the actual native product
universal property. This constructs R : P ⟶ P as hp.lift of the fan with
coordinates x_n. No right-inverse or model-comparison conclusion is an input.

Hypotheses: the actual IsLimit datum hp for the original cone p.
Source: the native limit lift applied to the recursive coordinate family.
-/
def splitSequentialProductSection (K : ℕ → C)
    (s : ∀ n : ℕ, K n ⟶ K (n + 1)) (p : Fan K) (hp : IsLimit p) :
    p.pt ⟶ p.pt :=
  hp.lift (Fan.mk p.pt (splitSequentialProductCoordinate K s p))

/-- The assembled section has precisely the constructed coordinates.

For C,K,s,p,hp and n : ℕ as above, the typed result is
R ≫ π_n = x_n : P ⟶ K_n. This is the original product projection equation.

Hypotheses: the actual product universal property hp.
Source: IsLimit.fac for the displayed recursive fan.
-/
@[reassoc]
theorem splitSequentialProductSection_projection (K : ℕ → C)
    (s : ∀ n : ℕ, K n ⟶ K (n + 1)) (p : Fan K) (hp : IsLimit p) (n : ℕ) :
    splitSequentialProductSection K s p hp ≫ p.π.app (Discrete.mk n) =
      splitSequentialProductCoordinate K s p n := by
  exact hp.fac (Fan.mk p.pt (splitSequentialProductCoordinate K s p)) (Discrete.mk n)

/-- The recursive section is an actual right inverse of first minus shift.

Let b_n : K_{n+1} ⟶ K_n and s_n : K_n ⟶ K_{n+1} satisfy the actual section
laws s_n ≫ b_n = 𝟙 K_n. Let δ : P ⟶ P be the original product map with
δ ≫ π_n = π_n − π_{n+1} ≫ b_n. The constructed R then satisfies
R ≫ δ = 𝟙 P : P ⟶ P.

Hypotheses: actual product data, bond sections and original projection equations.
Source: the coordinate recurrence, the product universal property and finite cancellation.
-/
theorem splitSequentialProductSection_comp_difference (K : ℕ → C)
    (b : ∀ n : ℕ, K (n + 1) ⟶ K n)
    (s : ∀ n : ℕ, K n ⟶ K (n + 1))
    (hs : ∀ n : ℕ, s n ≫ b n = 𝟙 (K n))
    (p : Fan K) (hp : IsLimit p) (δ : p.pt ⟶ p.pt)
    (hδ : ∀ n : ℕ, δ ≫ p.π.app (Discrete.mk n) =
      p.π.app (Discrete.mk n) - p.π.app (Discrete.mk (n + 1)) ≫ b n) :
    splitSequentialProductSection K s p hp ≫ δ = 𝟙 p.pt := by
  let R := splitSequentialProductSection K s p hp
  let x := splitSequentialProductCoordinate K s p
  let π := fun n : ℕ => p.π.app (Discrete.mk n)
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

/-- The original product-difference map is an epimorphism.

For the same C,K,b,s,hs,p,hp,δ,hδ data, the conclusion is Epi δ. Cancellation
is proved through the actual constructed section R; no surjectivity or epimorphism
of δ is assumed. The result can be applied degreewise to an actual complex tower.

Hypotheses: the actual bond sections and projection equations of the preceding result.
Source: the constructed identity R ≫ δ = 𝟙 P and categorical cancellation.
-/
theorem splitSequentialProductDifference_epi (K : ℕ → C)
    (b : ∀ n : ℕ, K (n + 1) ⟶ K n)
    (s : ∀ n : ℕ, K n ⟶ K (n + 1))
    (hs : ∀ n : ℕ, s n ≫ b n = 𝟙 (K n))
    (p : Fan K) (hp : IsLimit p) (δ : p.pt ⟶ p.pt)
    (hδ : ∀ n : ℕ, δ ≫ p.π.app (Discrete.mk n) =
      p.π.app (Discrete.mk n) - p.π.app (Discrete.mk (n + 1)) ≫ b n) :
    Epi δ := by
  let R := splitSequentialProductSection K s p hp
  have hR : R ≫ δ = 𝟙 p.pt :=
    splitSequentialProductSection_comp_difference K b s hs p hp δ hδ
  refine ⟨?_⟩
  intro Z a b h
  calc
    a = (R ≫ δ) ≫ a := by rw [hR, Category.id_comp]
    _ = R ≫ (δ ≫ a) := Category.assoc _ _ _
    _ = R ≫ (δ ≫ b) := congrArg (fun t => R ≫ t) h
    _ = (R ≫ δ) ≫ b := (Category.assoc _ _ _).symm
    _ = b := by rw [hR, Category.id_comp]

end CategoryTheory.Limits
