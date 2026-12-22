/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# The split head and tail sequence of a sequential product

The full and positive-index tail product fans define a tail inclusion,
a tail projection, and a head section. Their coordinate identities give
an identity decomposition of the full product. The tail inclusion and
head projection satisfy the respective kernel and cokernel factorization
properties.
-/

@[expose] public noncomputable section

open CategoryTheory
open CategoryTheory.Preadditive

namespace CategoryTheory.Limits

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Let K : ℕ → C in a preadditive category, p : Fan K be limiting with
vertex P and projections π_n, and q : Fan (fun n => K_(n+1)) have vertex T
and legs τ_n. The tail inclusion ι : T ⟶ P is the product lift satisfying
ι ≫ π_0 = 0 and ι ≫ π_(n+1) = τ_n.
-/
def splitSequentialProductTailInclusion (K : ℕ → C) (p : Fan K) (hp : IsLimit p)
    (q : Fan (fun n : ℕ => K (n + 1))) : q.pt ⟶ p.pt :=
  hp.lift (Fan.mk q.pt (fun
    | 0 => 0
    | n + 1 => q.proj n))

/-- Let K : ℕ → C, let p : Fan K have vertex P and legs π_n, and let
q : Fan (fun n => K_(n+1)) be limiting with vertex T and projections τ_n.
The tail projection ρ : P ⟶ T is the product lift with ρ ≫ τ_n = π_(n+1).
-/
def splitSequentialProductTailProjection (K : ℕ → C) (p : Fan K)
    (q : Fan (fun n : ℕ => K (n + 1))) (hq : IsLimit q) : p.pt ⟶ q.pt :=
  hq.lift (Fan.mk p.pt (fun n => p.proj (n + 1)))

/-- Let K : ℕ → C in a preadditive category and p : Fan K be limiting
with vertex P and projections π_n. The head section σ : K_0 ⟶ P is the
product lift satisfying σ ≫ π_0 = 𝟙 K_0 and σ ≫ π_(n+1) = 0.
-/
def splitSequentialProductHeadSection (K : ℕ → C) (p : Fan K) (hp : IsLimit p) :
    K 0 ⟶ p.pt :=
  hp.lift (Fan.mk (K 0) (fun
    | 0 => 𝟙 (K 0)
    | _ + 1 => 0))

private theorem tailInclusion_succ (K : ℕ → C) (p : Fan K) (hp : IsLimit p)
    (q : Fan (fun n : ℕ => K (n + 1))) (n : ℕ) :
    splitSequentialProductTailInclusion K p hp q ≫ p.proj (n + 1) =
      q.proj n := by
  exact hp.fac (Fan.mk q.pt (fun
    | 0 => 0
    | m + 1 => q.proj m)) (Discrete.mk (n + 1))

omit [Preadditive C] in
private theorem tailProjection_coordinate (K : ℕ → C) (p : Fan K)
    (q : Fan (fun n : ℕ => K (n + 1))) (hq : IsLimit q) (n : ℕ) :
    splitSequentialProductTailProjection K p q hq ≫ q.proj n =
      p.proj (n + 1) := by
  exact hq.fac (Fan.mk p.pt (fun m => p.proj (m + 1))) (Discrete.mk n)

private theorem headSection_succ (K : ℕ → C) (p : Fan K) (hp : IsLimit p) (n : ℕ) :
    splitSequentialProductHeadSection K p hp ≫ p.proj (n + 1) = 0 := by
  exact hp.fac (Fan.mk (K 0) (fun
    | 0 => 𝟙 (K 0)
    | _ + 1 => 0)) (Discrete.mk (n + 1))

/-- Let K : ℕ → C in a preadditive category and p : Fan K be limiting
with vertex P and projections π_n. Its head section σ : K_0 ⟶ P satisfies
σ ≫ π_0 = 𝟙 K_0.
-/
theorem splitSequentialProductHeadSection_comp (K : ℕ → C) (p : Fan K)
    (hp : IsLimit p) :
    splitSequentialProductHeadSection K p hp ≫ p.proj 0 = 𝟙 (K 0) := by
  exact hp.fac (Fan.mk (K 0) (fun
    | 0 => 𝟙 (K 0)
    | _ + 1 => 0)) (Discrete.mk 0)

/-- Let K : ℕ → C in a preadditive category, p : Fan K be limiting
with vertex P and projections π_n, and q : Fan (fun n => K_(n+1)) have
vertex T. The tail inclusion ι : T ⟶ P satisfies ι ≫ π_0 = 0.
-/
theorem splitSequentialProductTailInclusion_zero (K : ℕ → C) (p : Fan K)
    (hp : IsLimit p) (q : Fan (fun n : ℕ => K (n + 1))) :
    splitSequentialProductTailInclusion K p hp q ≫ p.proj 0 = 0 := by
  exact hp.fac (Fan.mk q.pt (fun
    | 0 => 0
    | n + 1 => q.proj n)) (Discrete.mk 0)

/-- Let K : ℕ → C in a preadditive category, and let p : Fan K and
q : Fan (fun n => K_(n+1)) be limiting with vertices P,T.
Their tail inclusion ι : T ⟶ P and projection ρ : P ⟶ T satisfy ι ≫ ρ = 𝟙 T.
-/
theorem splitSequentialProductTailInclusion_retraction (K : ℕ → C)
    (p : Fan K) (hp : IsLimit p)
    (q : Fan (fun n : ℕ => K (n + 1))) (hq : IsLimit q) :
    splitSequentialProductTailInclusion K p hp q ≫
      splitSequentialProductTailProjection K p q hq = 𝟙 q.pt := by
  let ι := splitSequentialProductTailInclusion K p hp q
  let ρ := splitSequentialProductTailProjection K p q hq
  apply hq.hom_ext
  intro j
  rcases j with ⟨n⟩
  change (ι ≫ ρ) ≫ q.proj n = 𝟙 q.pt ≫ q.proj n
  calc
    (ι ≫ ρ) ≫ q.proj n =
        ι ≫ (ρ ≫ q.proj n) := Category.assoc _ _ _
    _ = ι ≫ p.proj (n + 1) := by rw [tailProjection_coordinate]
    _ = q.proj n := tailInclusion_succ K p hp q n
    _ = 𝟙 q.pt ≫ q.proj n := (Category.id_comp _).symm

/-- Let K : ℕ → C in a preadditive category, and let p : Fan K and
q : Fan (fun n => K_(n+1)) be limiting with vertices P,T.
For the head projection π_0, head section σ, tail projection ρ and tail
inclusion ι, the identity decomposition is π_0 ≫ σ + ρ ≫ ι = 𝟙 P.
-/
theorem splitSequentialProductHeadTail_identity (K : ℕ → C)
    (p : Fan K) (hp : IsLimit p)
    (q : Fan (fun n : ℕ => K (n + 1))) (hq : IsLimit q) :
    p.proj 0 ≫ splitSequentialProductHeadSection K p hp +
      splitSequentialProductTailProjection K p q hq ≫
        splitSequentialProductTailInclusion K p hp q = 𝟙 p.pt := by
  let σ := splitSequentialProductHeadSection K p hp
  let ρ := splitSequentialProductTailProjection K p q hq
  let ι := splitSequentialProductTailInclusion K p hp q
  apply Fan.IsLimit.hom_ext hp
  intro n
  change (p.proj 0 ≫ σ + ρ ≫ ι) ≫ p.proj n = 𝟙 p.pt ≫ p.proj n
  rw [add_comp p.pt p.pt (K n) (p.proj 0 ≫ σ) (ρ ≫ ι) (p.proj n)]
  simp only [Category.assoc, Category.id_comp]
  cases n with
  | zero =>
      rw [splitSequentialProductHeadSection_comp,
        splitSequentialProductTailInclusion_zero, Category.comp_id, comp_zero, add_zero]
  | succ n =>
      rw [headSection_succ, tailInclusion_succ, comp_zero, zero_add,
        tailProjection_coordinate]

/-- Let K : ℕ → C in a preadditive category, and let the full and tail
fans p,q be limiting with vertices P,T, head projection π_0 and tail maps ι,ρ.
For every g : X ⟶ P with g ≫ π_0 = 0, there is a unique v : X ⟶ T
such that v ≫ ι = g. The factor is v = g ≫ ρ.
-/
theorem splitSequentialProductTail_kernel_universal (K : ℕ → C)
    (p : Fan K) (hp : IsLimit p)
    (q : Fan (fun n : ℕ => K (n + 1))) (hq : IsLimit q)
    (X : C) (g : X ⟶ p.pt) (hg : g ≫ p.proj 0 = 0) :
    ∃! v : X ⟶ q.pt, v ≫ splitSequentialProductTailInclusion K p hp q = g := by
  let σ := splitSequentialProductHeadSection K p hp
  let ρ := splitSequentialProductTailProjection K p q hq
  let ι := splitSequentialProductTailInclusion K p hp q
  have hi : ι ≫ ρ = 𝟙 q.pt := splitSequentialProductTailInclusion_retraction K p hp q hq
  have hd : p.proj 0 ≫ σ + ρ ≫ ι = 𝟙 p.pt :=
    splitSequentialProductHeadTail_identity K p hp q hq
  refine ⟨g ≫ ρ, ?_, ?_⟩
  · calc
      (g ≫ ρ) ≫ ι = g ≫ (ρ ≫ ι) := Category.assoc _ _ _
      _ = g ≫ (p.proj 0 ≫ σ + ρ ≫ ι) := by
        rw [comp_add, ← Category.assoc g (p.proj 0) σ,
          hg, zero_comp, zero_add]
      _ = g := by rw [hd, Category.comp_id]
  · intro v hv
    calc
      v = (v ≫ ι) ≫ ρ := by rw [Category.assoc, hi, Category.comp_id]
      _ = g ≫ ρ := congrArg (fun t => t ≫ ρ) hv

/-- Let K : ℕ → C in a preadditive category, and let the full and tail
fans p,q be limiting with vertices P,T, head projection π_0, head section σ
and tail inclusion ι. For every g : P ⟶ X with ι ≫ g = 0, there is a unique
v : K_0 ⟶ X with π_0 ≫ v = g. The factor is v = σ ≫ g.
-/
theorem splitSequentialProductHead_cokernel_universal (K : ℕ → C)
    (p : Fan K) (hp : IsLimit p)
    (q : Fan (fun n : ℕ => K (n + 1))) (hq : IsLimit q)
    (X : C) (g : p.pt ⟶ X) (hg : splitSequentialProductTailInclusion K p hp q ≫ g = 0) :
    ∃! v : K 0 ⟶ X, p.proj 0 ≫ v = g := by
  let σ := splitSequentialProductHeadSection K p hp
  let ρ := splitSequentialProductTailProjection K p q hq
  let ι := splitSequentialProductTailInclusion K p hp q
  have hs : σ ≫ p.proj 0 = 𝟙 (K 0) :=
    splitSequentialProductHeadSection_comp K p hp
  have hd : p.proj 0 ≫ σ + ρ ≫ ι = 𝟙 p.pt :=
    splitSequentialProductHeadTail_identity K p hp q hq
  refine ⟨σ ≫ g, ?_, ?_⟩
  · calc
      p.proj 0 ≫ (σ ≫ g) =
          (p.proj 0 ≫ σ) ≫ g := (Category.assoc _ _ _).symm
      _ = (p.proj 0 ≫ σ + ρ ≫ ι) ≫ g := by
        rw [add_comp, Category.assoc ρ ι g, hg, comp_zero, add_zero]
      _ = g := by rw [hd, Category.id_comp]
  · intro v hv
    calc
      v = (σ ≫ p.proj 0) ≫ v := by rw [hs, Category.id_comp]
      _ = σ ≫ (p.proj 0 ≫ v) := Category.assoc _ _ _
      _ = σ ≫ g := congrArg (fun t => σ ≫ t) hv

end CategoryTheory.Limits
