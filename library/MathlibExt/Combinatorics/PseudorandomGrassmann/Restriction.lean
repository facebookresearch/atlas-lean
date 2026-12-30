/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PseudorandomGrassmann.Chart
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Linear restrictions in Grassmann coordinates

A shear sends the graph of the zero map to that of a prescribed map. In the sheared
coordinates, fixing values on a subspace and fixing values modulo another subspace
become the two containment conditions of a Grassmann interval.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PseudorandomGrassmannWanted.PseudorandomGrassmann

open Module LinearMap

local notation "𝔽₂" => ZMod 2
local notation "Vec" n:arg => (Fin n → 𝔽₂)

variable {ℓ m k : ℕ}

private abbrev shear (T : Vec ℓ →ₗ[𝔽₂] Vec m) :=
  (LinearEquiv.refl 𝔽₂ (Vec ℓ)).skewProd (LinearEquiv.refl 𝔽₂ (Vec m)) T

private lemma graph_shear (T F : Vec ℓ →ₗ[𝔽₂] Vec m) :
    (F - T).graph.map (shear T).toLinearMap = F.graph := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨⟨u, v⟩, hv, h⟩
    rw [← h]
    change v + T u = F u
    rw [show v = F u - T u from hv, sub_add_cancel]
  · intro hy
    change y = F x at hy
    exact ⟨(x, y - T x), congrArg (· - T x) hy, Prod.ext rfl (sub_add_cancel ..)⟩

-- The same graph vertex in coordinates translated by the prescribed map.
private lemma chartVertex_sub (e : (Vec ℓ × Vec m) ≃ₗ[𝔽₂] Vec k) (T F : Vec ℓ →ₗ[𝔽₂] Vec m) :
    chartVertex (((LinearEquiv.refl 𝔽₂ (Vec ℓ)).skewProd (LinearEquiv.refl 𝔽₂ (Vec m)) T).trans e)
      (F - T) = chartVertex e F := by
  apply Subtype.ext
  change (F - T).graph.map (e.toLinearMap.comp (shear T).toLinearMap) = F.graph.map e.toLinearMap
  rw [Submodule.map_comp, graph_shear]

private lemma graph_between_products {P : Submodule 𝔽₂ (Vec ℓ)} {W : Submodule 𝔽₂ (Vec m)}
    {G : Vec ℓ →ₗ[𝔽₂] Vec m} :
    P.prod ⊥ ≤ G.graph ∧ G.graph ≤ (⊤ : Submodule 𝔽₂ (Vec ℓ)).prod W ↔
      P ≤ ker G ∧ range G ≤ W := by
  constructor
  · rintro ⟨hin, hout⟩
    refine ⟨fun x hx ↦ ?_, fun y ⟨x, hx⟩ ↦ ?_⟩
    · have h : (x, 0) ∈ G.graph := hin (Submodule.mem_prod.mpr ⟨hx, Submodule.zero_mem _⟩)
      exact ((G.mem_graph_iff _).mp h).symm
    · exact hx ▸ (Submodule.mem_prod.mp (hout (show (x, G x) ∈ G.graph from rfl))).2
  · rintro ⟨hin, hout⟩
    constructor
    · rintro ⟨x, y⟩ ⟨hx, hy⟩
      exact (show y = 0 from hy).trans (hin hx : G x = 0).symm
    · rintro ⟨x, y⟩ hy
      exact ⟨Submodule.mem_top, hout ⟨x, (G.mem_graph_iff _ |>.mp hy).symm⟩⟩

/-- **Restriction intervals in graph coordinates.** Fix a linear splitting
$e:\mathbb F_2^\ell\times\mathbb F_2^m\to\mathbb F_2^k$, a map $T$ from the first factor
to the second, and subspaces $P\subseteq\mathbb F_2^\ell$ and $W\subseteq\mathbb F_2^m$.
There are $A\subseteq B$ of dimension $\dim P$ and codimension $m-\dim W$, respectively,
such that the graph vertex of each linear map $F$ lies between $A$ and $B$ exactly when
$F$ agrees with $T$ on $P$ and $F-T$ takes its values in $W$.

Source: [B. Barak, P. K. Kothari and D. Steurer, *Small-Set Expansion in Shortcode Graph and
the 2-to-2 Conjecture* (§3.1, Lemma 3.7)][barak2018shortcode]. -/
theorem exists_subGr_chart_restriction (e : (Vec ℓ × Vec m) ≃ₗ[𝔽₂] Vec k)
    (T : Vec ℓ →ₗ[𝔽₂] Vec m) (P : Submodule 𝔽₂ (Vec ℓ)) (W : Submodule 𝔽₂ (Vec m)) :
    ∃ A B : Submodule 𝔽₂ (Vec k), A ≤ B ∧ finrank 𝔽₂ A = finrank 𝔽₂ P ∧
      k - finrank 𝔽₂ B = m - finrank 𝔽₂ W ∧ ∀ F : Vec ℓ →ₗ[𝔽₂] Vec m,
        chartVertex e F ∈ SubGr k ℓ A B ↔ P ≤ ker (F - T) ∧ range (F - T) ≤ W := by
  classical
  let s := (shear T).trans e
  let X := P.prod (⊥ : Submodule 𝔽₂ (Vec m))
  let Y := (⊤ : Submodule 𝔽₂ (Vec ℓ)).prod W
  refine ⟨X.map s.toLinearMap, Y.map s.toLinearMap,
    Submodule.map_mono (Submodule.prod_mono le_top bot_le), ?_, ?_, ?_⟩
  · rw [s.finrank_map_eq, (P.prodEquiv (⊥ : Submodule 𝔽₂ (Vec m))).finrank_eq, finrank_prod]
    simp
  · have hk : ℓ + m = k := by simpa [finrank_prod] using e.finrank_eq
    rw [s.finrank_map_eq, ((⊤ : Submodule 𝔽₂ (Vec ℓ)).prodEquiv W).finrank_eq, finrank_prod]
    simp [← hk, Nat.add_sub_add_left]
  · intro F
    rw [← chartVertex_sub e T F]
    simp only [SubGr, Finset.mem_filter, Finset.mem_univ, true_and]
    change X.map s.toLinearMap ≤ (F - T).graph.map s.toLinearMap ∧
      (F - T).graph.map s.toLinearMap ≤ Y.map s.toLinearMap ↔ _
    simp only [Submodule.map_le_map_iff_of_injective s.injective]
    exact graph_between_products

end MathlibExt.Combinatorics.PseudorandomGrassmannWanted.PseudorandomGrassmann
