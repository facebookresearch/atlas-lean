/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Configuration.CollarReadiness

noncomputable section

open Set
open scoped unitInterval
open unitInterval OrderedSimplex

-- For an embedded interval the three conditions on self-intersections hold vacuously, so every
-- boundary point is ready, as also follows from Lemma 12.13.
example {M : Type*} {j₀ j₁ k₀ k₁ k₂ g₀ a₃ : I} (hj : j₀ ≤ j₁) (hjk : j₁ < k₀) (hk : k₀ ≤ k₁)
    (hk₂ : k₁ ≤ k₂) (hkg : k₂ < g₀) (hga : g₀ ≤ a₃) {γ : I → M} (hγ : Function.Injective γ)
    {p : OrderedSimplex 3} (hp : p ∈ boundary 3) {s : I} (hs : 0 < s) :
    Function.Injective (γ ∘ (OrderedSimplex.lineMap p
      (clipThree hj hjk hk (hk₂.trans_lt (hkg.trans_le hga)) p) s).1) :=
  injective_comp_lineMap_clipThree_of_mem_boundary hj hjk hk _ hk₂ hkg hga γ hp hs
    (fun _ _ hxy he ↦ absurd (hγ he) hxy.ne)
    (fun _ hx _ hy he ↦ absurd (hγ he) (hx.2.trans (hjk.trans hy.1)).ne)
    (fun _ _ hxy _ he ↦ absurd (hγ he) hxy.ne)

-- The clipping sends the third coordinate to `a₃`.
example {j₀ j₁ k₀ k₁ a₃ : I} (hj : j₀ ≤ j₁) (hjk : j₁ < k₀) (hk : k₀ ≤ k₁) (hka : k₁ < a₃)
    (p : OrderedSimplex 3) : (clipThree hj hjk hk hka p).1 2 = a₃ :=
  clipThree_apply_two hj hjk hk hka p
