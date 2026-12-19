/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# The split head/tail sequence of an actual sequential product

The actual product universal properties construct the tail inclusion, tail
projection and head section. Their identity decomposition proves both unique
factorization properties of tail → product → head.

These are the degreewise split sequences for adjacent product filtrations.
No exactness of infinite products or desired comparison isomorphism is assumed.
-/

@[expose] public noncomputable section

open CategoryTheory
open CategoryTheory.Preadditive

namespace CategoryTheory.Limits

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The actual inclusion of the positive-index tail into a sequential product.

Let K : ℕ → C, let p : Fan K with vertex P and hp : IsLimit p, and let
q : Fan (fun n => K (n+1)) with vertex T. Write π_n and τ_n for their legs.
The typed map ι : T ⟶ P has coordinate ι ≫ π_0 = 0 and
ι ≫ π_{n+1} = τ_n. It is constructed by the original product universal property.

Hypotheses: the actual cones and hp in a preadditive category.
Source: the native product lift of zero followed by the tail legs.
-/
def splitSequentialProductTailInclusion (K : ℕ → C) (p : Fan K) (hp : IsLimit p)
    (q : Fan (fun n : ℕ => K (n + 1))) : q.pt ⟶ p.pt :=
  hp.lift (Fan.mk q.pt (fun
    | 0 => 0
    | n + 1 => q.π.app (Discrete.mk n)))

/-- The actual projection from the full product onto its positive-index tail.

For C,K,p,q as above and hq : IsLimit q, the typed map ρ : P ⟶ T satisfies
ρ ≫ τ_n = π_{n+1}. Its construction uses the actual universal property hq.

Hypotheses: the actual tail product data hq; no splitting result is an input.
Source: the native product lift of the positive-index legs of p.
-/
def splitSequentialProductTailProjection (K : ℕ → C) (p : Fan K)
    (q : Fan (fun n : ℕ => K (n + 1))) (hq : IsLimit q) : p.pt ⟶ q.pt :=
  hq.lift (Fan.mk p.pt (fun n => p.π.app (Discrete.mk (n + 1))))

/-- The actual head section has identity at zero and zero at positive indices.

For C,K,p,hp as above, the typed map σ : K_0 ⟶ P is constructed with
σ ≫ π_0 = 𝟙 K_0 and σ ≫ π_{n+1} = 0.

Hypotheses: the actual product universal property hp and preadditivity only.
Source: the native product lift of the identity and zero coordinates.
-/
def splitSequentialProductHeadSection (K : ℕ → C) (p : Fan K) (hp : IsLimit p) :
    K 0 ⟶ p.pt :=
  hp.lift (Fan.mk (K 0) (fun
    | 0 => 𝟙 (K 0)
    | _ + 1 => 0))

private theorem tailInclusion_succ (K : ℕ → C) (p : Fan K) (hp : IsLimit p)
    (q : Fan (fun n : ℕ => K (n + 1))) (n : ℕ) :
    splitSequentialProductTailInclusion K p hp q ≫ p.π.app (Discrete.mk (n + 1)) =
      q.π.app (Discrete.mk n) := by
  exact hp.fac (Fan.mk q.pt (fun
    | 0 => 0
    | m + 1 => q.π.app (Discrete.mk m))) (Discrete.mk (n + 1))

private theorem tailProjection_coordinate (K : ℕ → C) (p : Fan K)
    (q : Fan (fun n : ℕ => K (n + 1))) (hq : IsLimit q) (n : ℕ) :
    splitSequentialProductTailProjection K p q hq ≫ q.π.app (Discrete.mk n) =
      p.π.app (Discrete.mk (n + 1)) := by
  exact hq.fac (Fan.mk p.pt (fun m => p.π.app (Discrete.mk (m + 1)))) (Discrete.mk n)

private theorem headSection_succ (K : ℕ → C) (p : Fan K) (hp : IsLimit p) (n : ℕ) :
    splitSequentialProductHeadSection K p hp ≫ p.π.app (Discrete.mk (n + 1)) = 0 := by
  exact hp.fac (Fan.mk (K 0) (fun
    | 0 => 𝟙 (K 0)
    | _ + 1 => 0)) (Discrete.mk (n + 1))

/-- The original head projection is split by the constructed head section.

In the stated C,K,p,hp context, the actual typed identity is σ ≫ π_0 = 𝟙 K_0.

Hypotheses: only the original product universal property hp.
Source: its zero-index projection equation.
-/
theorem splitSequentialProductHeadSection_comp (K : ℕ → C) (p : Fan K)
    (hp : IsLimit p) :
    splitSequentialProductHeadSection K p hp ≫ p.π.app (Discrete.mk 0) = 𝟙 (K 0) := by
  exact hp.fac (Fan.mk (K 0) (fun
    | 0 => 𝟙 (K 0)
    | _ + 1 => 0)) (Discrete.mk 0)

/-- The tail inclusion is killed by the original head projection.

For C,K,p,hp,q as above, the typed equation is ι ≫ π_0 = 0 : T ⟶ K_0.
This is the actual zero-composition condition of the head/tail sequence.

Hypotheses: the actual product cone and hp.
Source: the zero-index coordinate of the constructed tail inclusion.
-/
theorem splitSequentialProductTailInclusion_zero (K : ℕ → C) (p : Fan K)
    (hp : IsLimit p) (q : Fan (fun n : ℕ => K (n + 1))) :
    splitSequentialProductTailInclusion K p hp q ≫ p.π.app (Discrete.mk 0) = 0 := by
  exact hp.fac (Fan.mk q.pt (fun
    | 0 => 0
    | n + 1 => q.π.app (Discrete.mk n))) (Discrete.mk 0)

/-- The actual tail projection retracts the actual tail inclusion.

For the preceding C,K,p,hp,q,hq, the typed identity is ι ≫ ρ = 𝟙 T.
It is earned by the original tail-product projection equations.

Hypotheses: both actual product universal properties hp and hq.
Source: the explicit inclusion/projection coordinates and IsLimit.hom_ext.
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
  change (ι ≫ ρ) ≫ q.π.app (Discrete.mk n) = 𝟙 q.pt ≫ q.π.app (Discrete.mk n)
  calc
    (ι ≫ ρ) ≫ q.π.app (Discrete.mk n) =
        ι ≫ (ρ ≫ q.π.app (Discrete.mk n)) := Category.assoc _ _ _
    _ = ι ≫ p.π.app (Discrete.mk (n + 1)) := by rw [tailProjection_coordinate]
    _ = q.π.app (Discrete.mk n) := tailInclusion_succ K p hp q n
    _ = 𝟙 q.pt ≫ q.π.app (Discrete.mk n) := (Category.id_comp _).symm

/-- The actual head and tail maps decompose the identity of the product.

For C,K,p,hp,q,hq as above, the typed result is π_0 ≫ σ + ρ ≫ ι = 𝟙 P.
Every coordinate is checked in the original full product, so the decomposition
is derived from its universal property.

Hypotheses: the actual native product data only.
Source: the head/tail projection equations and IsLimit.hom_ext.
-/
theorem splitSequentialProductHeadTail_identity (K : ℕ → C)
    (p : Fan K) (hp : IsLimit p)
    (q : Fan (fun n : ℕ => K (n + 1))) (hq : IsLimit q) :
    p.π.app (Discrete.mk 0) ≫ splitSequentialProductHeadSection K p hp +
      splitSequentialProductTailProjection K p q hq ≫
        splitSequentialProductTailInclusion K p hp q = 𝟙 p.pt := by
  let σ := splitSequentialProductHeadSection K p hp
  let ρ := splitSequentialProductTailProjection K p q hq
  let ι := splitSequentialProductTailInclusion K p hp q
  apply hp.hom_ext
  intro j
  rcases j with ⟨n⟩
  cases n with
  | zero =>
    change (p.π.app (Discrete.mk 0) ≫ σ + ρ ≫ ι) ≫ p.π.app (Discrete.mk 0) =
      𝟙 p.pt ≫ p.π.app (Discrete.mk 0)
    calc
      (p.π.app (Discrete.mk 0) ≫ σ + ρ ≫ ι) ≫ p.π.app (Discrete.mk 0) =
          (p.π.app (Discrete.mk 0) ≫ σ) ≫ p.π.app (Discrete.mk 0) +
            (ρ ≫ ι) ≫ p.π.app (Discrete.mk 0) := add_comp _ _ _ _ _ _
      _ = p.π.app (Discrete.mk 0) ≫ (σ ≫ p.π.app (Discrete.mk 0)) +
          ρ ≫ (ι ≫ p.π.app (Discrete.mk 0)) :=
        congrArg₂ (fun a b => a + b) (Category.assoc _ _ _) (Category.assoc _ _ _)
      _ = p.π.app (Discrete.mk 0) ≫ 𝟙 (K 0) + ρ ≫ 0 := by
        rw [splitSequentialProductHeadSection_comp, splitSequentialProductTailInclusion_zero]
      _ = p.π.app (Discrete.mk 0) := by rw [Category.comp_id, comp_zero, add_zero]
      _ = 𝟙 p.pt ≫ p.π.app (Discrete.mk 0) := (Category.id_comp _).symm
  | succ n =>
    change (p.π.app (Discrete.mk 0) ≫ σ + ρ ≫ ι) ≫ p.π.app (Discrete.mk (n + 1)) =
      𝟙 p.pt ≫ p.π.app (Discrete.mk (n + 1))
    calc
      (p.π.app (Discrete.mk 0) ≫ σ + ρ ≫ ι) ≫ p.π.app (Discrete.mk (n + 1)) =
          (p.π.app (Discrete.mk 0) ≫ σ) ≫ p.π.app (Discrete.mk (n + 1)) +
            (ρ ≫ ι) ≫ p.π.app (Discrete.mk (n + 1)) := add_comp _ _ _ _ _ _
      _ = p.π.app (Discrete.mk 0) ≫ (σ ≫ p.π.app (Discrete.mk (n + 1))) +
          ρ ≫ (ι ≫ p.π.app (Discrete.mk (n + 1))) :=
        congrArg₂ (fun a b => a + b) (Category.assoc _ _ _) (Category.assoc _ _ _)
      _ = p.π.app (Discrete.mk 0) ≫ 0 + ρ ≫ q.π.app (Discrete.mk n) := by
        rw [headSection_succ, tailInclusion_succ]
      _ = p.π.app (Discrete.mk (n + 1)) := by
        rw [comp_zero, zero_add, tailProjection_coordinate]
      _ = 𝟙 p.pt ≫ p.π.app (Discrete.mk (n + 1)) := (Category.id_comp _).symm

/-- The actual tail satisfies the unique kernel factorization property.

For C,K,p,hp,q,hq as above, every g : X ⟶ P with g ≫ π_0 = 0 factors uniquely
as v ≫ ι = g, with v : X ⟶ T. The actual factor is g ≫ ρ; no kernel object
or model-isomorphism result is assumed.

Hypotheses: the original product data and the displayed zero-composition equation.
Source: the earned identity π_0 ≫ σ + ρ ≫ ι = 𝟙 P and ι ≫ ρ = 𝟙 T.
-/
theorem splitSequentialProductTail_kernel_universal (K : ℕ → C)
    (p : Fan K) (hp : IsLimit p)
    (q : Fan (fun n : ℕ => K (n + 1))) (hq : IsLimit q)
    (X : C) (g : X ⟶ p.pt) (hg : g ≫ p.π.app (Discrete.mk 0) = 0) :
    ∃! v : X ⟶ q.pt, v ≫ splitSequentialProductTailInclusion K p hp q = g := by
  let σ := splitSequentialProductHeadSection K p hp
  let ρ := splitSequentialProductTailProjection K p q hq
  let ι := splitSequentialProductTailInclusion K p hp q
  have hi : ι ≫ ρ = 𝟙 q.pt := splitSequentialProductTailInclusion_retraction K p hp q hq
  have hd : p.π.app (Discrete.mk 0) ≫ σ + ρ ≫ ι = 𝟙 p.pt :=
    splitSequentialProductHeadTail_identity K p hp q hq
  refine ⟨g ≫ ρ, ?_, ?_⟩
  · calc
      (g ≫ ρ) ≫ ι = g ≫ (ρ ≫ ι) := Category.assoc _ _ _
      _ = g ≫ (p.π.app (Discrete.mk 0) ≫ σ + ρ ≫ ι) := by
        rw [comp_add, ← Category.assoc g (p.π.app (Discrete.mk 0)) σ,
          hg, zero_comp, zero_add]
      _ = g := by rw [hd, Category.comp_id]
  · intro v hv
    calc
      v = (v ≫ ι) ≫ ρ := by rw [Category.assoc, hi, Category.comp_id]
      _ = g ≫ ρ := congrArg (fun t => t ≫ ρ) hv

/-- The actual head satisfies the unique cokernel factorization property.

For the same C,K,p,hp,q,hq, every g : P ⟶ X with ι ≫ g = 0 factors uniquely
as π_0 ≫ v = g, with v : K_0 ⟶ X. The actual factor is σ ≫ g, so the
cokernel property is derived through the constructed head section.

Hypotheses: the original product data and the displayed zero-composition equation.
Source: the earned head/tail identity and σ ≫ π_0 = 𝟙 K_0.
-/
theorem splitSequentialProductHead_cokernel_universal (K : ℕ → C)
    (p : Fan K) (hp : IsLimit p)
    (q : Fan (fun n : ℕ => K (n + 1))) (hq : IsLimit q)
    (X : C) (g : p.pt ⟶ X) (hg : splitSequentialProductTailInclusion K p hp q ≫ g = 0) :
    ∃! v : K 0 ⟶ X, p.π.app (Discrete.mk 0) ≫ v = g := by
  let σ := splitSequentialProductHeadSection K p hp
  let ρ := splitSequentialProductTailProjection K p q hq
  let ι := splitSequentialProductTailInclusion K p hp q
  have hs : σ ≫ p.π.app (Discrete.mk 0) = 𝟙 (K 0) :=
    splitSequentialProductHeadSection_comp K p hp
  have hd : p.π.app (Discrete.mk 0) ≫ σ + ρ ≫ ι = 𝟙 p.pt :=
    splitSequentialProductHeadTail_identity K p hp q hq
  refine ⟨σ ≫ g, ?_, ?_⟩
  · calc
      p.π.app (Discrete.mk 0) ≫ (σ ≫ g) =
          (p.π.app (Discrete.mk 0) ≫ σ) ≫ g := (Category.assoc _ _ _).symm
      _ = (p.π.app (Discrete.mk 0) ≫ σ + ρ ≫ ι) ≫ g := by
        rw [add_comp, Category.assoc ρ ι g, hg, comp_zero, add_zero]
      _ = g := by rw [hd, Category.id_comp]
  · intro v hv
    calc
      v = (σ ≫ p.π.app (Discrete.mk 0)) ≫ v := by rw [hs, Category.id_comp]
      _ = σ ≫ (p.π.app (Discrete.mk 0) ≫ v) := Category.assoc _ _ _
      _ = σ ≫ g := congrArg (fun t => σ ≫ t) hv

end CategoryTheory.Limits
