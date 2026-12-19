/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.Additive
public import MathlibExt.CategoryTheory.Limits.Shapes.SplitSequentialProductDifference

public section

universe u v w

open CategoryTheory

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {ι : Type w} {c : ComplexShape ι}

/-- The product-difference operator on the actual limiting Fan of a sequential
family of complexes: identity minus the shifted bonding map. -/
noncomputable def sequentialComplexProductDifference
    (K : ℕ → HomologicalComplex C c)
    (b : ∀ n : ℕ, K (n + 1) ⟶ K n) (p : Fan K) (hp : IsLimit p) :
    p.pt ⟶ p.pt :=
  𝟙 p.pt - hp.lift
    (Fan.mk p.pt (fun n => p.π.app (Discrete.mk (n + 1)) ≫ b n))

/-- Projection to degree `n` reads the actual product difference as the `n`th
projection minus the next projection followed by its bonding map. -/
theorem sequentialComplexProductDifference_projection
    (K : ℕ → HomologicalComplex C c)
    (b : ∀ n : ℕ, K (n + 1) ⟶ K n) (p : Fan K) (hp : IsLimit p) (n : ℕ) :
    sequentialComplexProductDifference K b p hp ≫ p.π.app (Discrete.mk n) =
      p.π.app (Discrete.mk n) - p.π.app (Discrete.mk (n + 1)) ≫ b n := by
  unfold sequentialComplexProductDifference
  rw [Preadditive.sub_comp, Category.id_comp,
    hp.fac (Fan.mk p.pt (fun k => p.π.app (Discrete.mk (k + 1)) ≫ b k))
      (Discrete.mk n)]

/-- The recursive product section in one component of a sequential family of
complexes. Its domain and codomain are the component of the actual Fan point. -/
noncomputable def splitSequentialComplexProductTermSection
    (K : ℕ → HomologicalComplex C c)
    (s : ∀ n : ℕ, ∀ i : ι, (K n).X i ⟶ (K (n + 1)).X i)
    (p : Fan K)
    (hp : ∀ i : ι, IsLimit
      (Fan.mk (p.pt.X i) (fun n => (p.π.app (Discrete.mk n)).f i)))
    (i : ι) : p.pt.X i ⟶ p.pt.X i :=
  splitSequentialProductSection (fun n => (K n).X i) (fun n => s n i)
    (Fan.mk (p.pt.X i) (fun n => (p.π.app (Discrete.mk n)).f i)) (hp i)

/-- Degreewise bond sections make the recursive component section a right
inverse of any actual complex operator with the product-difference projections. -/
theorem splitSequentialComplexProductTermSection_comp_difference
    (K : ℕ → HomologicalComplex C c)
    (b : ∀ n : ℕ, K (n + 1) ⟶ K n)
    (s : ∀ n : ℕ, ∀ i : ι, (K n).X i ⟶ (K (n + 1)).X i)
    (hs : ∀ n : ℕ, ∀ i : ι, s n i ≫ (b n).f i = 𝟙 ((K n).X i))
    (p : Fan K)
    (hp : ∀ i : ι, IsLimit
      (Fan.mk (p.pt.X i) (fun n => (p.π.app (Discrete.mk n)).f i)))
    (δ : p.pt ⟶ p.pt)
    (hδ : ∀ n : ℕ, δ ≫ p.π.app (Discrete.mk n) =
      p.π.app (Discrete.mk n) - p.π.app (Discrete.mk (n + 1)) ≫ b n)
    (i : ι) :
    splitSequentialComplexProductTermSection K s p hp i ≫ δ.f i = 𝟙 (p.pt.X i) := by
  exact splitSequentialProductSection_comp_difference
    (fun n => (K n).X i) (fun n => (b n).f i) (fun n => s n i)
    (fun n => hs n i)
    (Fan.mk (p.pt.X i) (fun n => (p.π.app (Discrete.mk n)).f i)) (hp i) (δ.f i)
    (fun n => congrArg (fun u : p.pt ⟶ K n => u.f i) (hδ n))

/-- An actual product-difference morphism of complexes is epic when its bonds
have degreewise sections and the displayed component Fans are product limits. -/
theorem splitSequentialComplexProductDifference_epi
    (K : ℕ → HomologicalComplex C c)
    (b : ∀ n : ℕ, K (n + 1) ⟶ K n)
    (s : ∀ n : ℕ, ∀ i : ι, (K n).X i ⟶ (K (n + 1)).X i)
    (hs : ∀ n : ℕ, ∀ i : ι, s n i ≫ (b n).f i = 𝟙 ((K n).X i))
    (p : Fan K)
    (hp : ∀ i : ι, IsLimit
      (Fan.mk (p.pt.X i) (fun n => (p.π.app (Discrete.mk n)).f i)))
    (δ : p.pt ⟶ p.pt)
    (hδ : ∀ n : ℕ, δ ≫ p.π.app (Discrete.mk n) =
      p.π.app (Discrete.mk n) - p.π.app (Discrete.mk (n + 1)) ≫ b n) :
    Epi δ := by
  constructor
  intro Y u v huv
  apply HomologicalComplex.hom_ext
  intro i
  letI : Epi (δ.f i) := splitSequentialProductDifference_epi
    (fun n => (K n).X i) (fun n => (b n).f i) (fun n => s n i)
    (fun n => hs n i)
    (Fan.mk (p.pt.X i) (fun n => (p.π.app (Discrete.mk n)).f i)) (hp i) (δ.f i)
    (fun n => congrArg (fun a : p.pt ⟶ K n => a.f i) (hδ n))
  exact (cancel_epi (δ.f i)).1
    (congrArg (fun a : p.pt ⟶ Y => a.f i) huv)

/-- The constructed product-difference operator on the actual limit complex
is epic under degreewise split bonds and actual component product limits. -/
theorem sequentialComplexProductDifference_epi
    (K : ℕ → HomologicalComplex C c)
    (b : ∀ n : ℕ, K (n + 1) ⟶ K n)
    (s : ∀ n : ℕ, ∀ i : ι, (K n).X i ⟶ (K (n + 1)).X i)
    (hs : ∀ n : ℕ, ∀ i : ι, s n i ≫ (b n).f i = 𝟙 ((K n).X i))
    (p : Fan K) (hp : IsLimit p)
    (hpX : ∀ i : ι, IsLimit
      (Fan.mk (p.pt.X i) (fun n => (p.π.app (Discrete.mk n)).f i))) :
    Epi (sequentialComplexProductDifference K b p hp) := by
  exact splitSequentialComplexProductDifference_epi K b s hs p hpX
    (sequentialComplexProductDifference K b p hp)
    (fun n => sequentialComplexProductDifference_projection K b p hp n)

end CategoryTheory.Limits
