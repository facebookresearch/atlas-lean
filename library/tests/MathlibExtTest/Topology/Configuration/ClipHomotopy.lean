/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Configuration.ClipHomotopy

noncomputable section

open Set
open scoped unitInterval
open unitInterval OrderedSimplex

-- A family of embedded intervals, parametrized by the five-ball `E⁵` of Definition 12.11 or
-- by any other space, makes every simplex coordinate ready (Lemma 12.13), so the clipping
-- homotopy of Definition 12.16 lands in the configuration space at positive times.
example {P X : Type*} [TopologicalSpace P] [TopologicalSpace X] {n : ℕ} {l r : Fin n → I}
    (hlr : ∀ i, l i ≤ r i) (hsep : ∀ i j, i < j → r i < l j) (α : C(P × I, X))
    (hα : ∀ x, Function.Injective fun t ↦ α (x, t)) (ω : C(P, OrderedSimplex n)) :
    C({s : I // 0 < s} × P, ConfigurationSpace (Fin n) X) :=
  readyEvaluation l r hlr hsep α ω fun x ↦ isReady_of_injective (hα x) (ω x)

-- The clipping homotopy starts at the evaluation of the family on the simplex coordinate.
example {P X : Type*} [TopologicalSpace P] [TopologicalSpace X] {n : ℕ} {l r : Fin n → I}
    (hlr : ∀ i, l i ≤ r i) (hsep : ∀ i j, i < j → r i < l j) (α : C(P × I, X))
    (ω : C(P, OrderedSimplex n)) (x : P) (i : Fin n) :
    clipHomotopy l r hlr hsep α ω (0, x) i = α (x, (ω x).1 i) :=
  clipHomotopy_zero l r hlr hsep α ω x i

-- For `clipThree`, the third coordinate at time `1` is the image of `a₃`.
example {P X : Type*} [TopologicalSpace P] [TopologicalSpace X] {j₀ j₁ k₀ k₁ a₃ : I}
    (hj : j₀ ≤ j₁) (hjk : j₁ < k₀) (hk : k₀ ≤ k₁) (hka : k₁ < a₃) (α : C(P × I, X))
    (ω : C(P, OrderedSimplex 3)) (x : P) :
    clipHomotopy ![j₀, k₀, a₃] ![j₁, k₁, a₃] (clipThree_left_le_right hj hk)
      (clipThree_separated hjk hk hka) α ω (1, x) 2 = α (x, a₃) :=
  clipHomotopy_one_two hj hjk hk hka α ω x

-- Case 2 of Proposition 12.15 for an embedded interval: the conditions hold vacuously.
example {M : Type*} {j₀ j₁ k₀ k₁ k₂ g₀ a₃ : I} (hj : j₀ ≤ j₁) (hjk : j₁ < k₀) (hk : k₀ ≤ k₁)
    (hk₂ : k₁ ≤ k₂) (hkg : k₂ < g₀) (hga : g₀ ≤ a₃) {γ : I → M} (hγ : Function.Injective γ)
    {p : OrderedSimplex 3} (hp : p ∈ boundary 3) :
    IsReady ![j₀, k₀, a₃] ![j₁, k₁, a₃] (clipThree_left_le_right hj hk)
      (clipThree_separated hjk hk (hk₂.trans_lt (hkg.trans_le hga))) γ p :=
  isReady_clipThree_of_mem_boundary_of_green hj hjk hk (hk₂.trans_lt (hkg.trans_le hga)) hk₂ hkg
    hga γ hp
    (fun _ _ hxy he ↦ absurd (hγ he) hxy.ne) (fun _ _ hxy _ he ↦ absurd (hγ he) hxy.ne)
