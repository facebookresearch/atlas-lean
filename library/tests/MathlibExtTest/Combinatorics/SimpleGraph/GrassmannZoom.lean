/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.GrassmannZoom
import MathlibExtTest.Combinatorics.SimpleGraph.GrassmannGraph
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Tests for the zoom-in and zoom-out subgraphs of the Grassmann graph

* Two vertices of a zoom-in or a zoom-out are adjacent exactly when they are adjacent in the
  Grassmann graph.
* For `ℓ ≥ 1`, the zoom-in on a subspace of dimension `ℓ - 1` is complete: two distinct
  `ℓ`-dimensional subspaces containing it meet in dimension `ℓ - 1`.
* The zoom-out on (the subspace of) a vertex `L` has no edges, since `L` is its only vertex.
* The empty vertex set satisfies the pseudorandomness predicate with parameters `r` and `ε`
  exactly when `0 ≤ ε`, and, when the Grassmann graph has a vertex, the whole vertex set does
  exactly when `1 ≤ ε`.
* In `𝔽₂²`, the zoom-out on the line spanned by `(1, 0)` has no edges, while the zoom-in on the
  zero subspace joins that line to the line spanned by `(0, 1)`.
-/

open Module
open MathlibExt.Combinatorics.PseudorandomGrassmannWanted.PseudorandomGrassmann
open MathlibExt.TheoryOfComputation.GrassmannZoomWanted
open MathlibExtTest.Combinatorics.SimpleGraph.GrassmannGraph

namespace MathlibExtTest.Combinatorics.SimpleGraph.GrassmannZoom

local notation "𝔽₂" => ZMod 2

/-! ### Adjacency in the zoom-in and the zoom-out -/

private theorem zoomIn_adj_iff {n ℓ : ℕ} (Q : Submodule 𝔽₂ (Fin n → 𝔽₂))
    (hQ : finrank 𝔽₂ Q < ℓ) (x y : {L : GrVertex n ℓ // Q ≤ L.val}) :
    ((zoomInAndZoomOut n ℓ).1.zoomIn Q hQ).Adj x y ↔ (Gr n ℓ).Adj x.1 y.1 := by
  rw [(zoomInAndZoomOut n ℓ).2.1 Q hQ]
  exact SimpleGraph.induce_adj

private theorem zoomOut_adj_iff {n ℓ : ℕ} (W : Submodule 𝔽₂ (Fin n → 𝔽₂))
    (x y : {L : GrVertex n ℓ // L.val ≤ W}) :
    ((zoomInAndZoomOut n ℓ).1.zoomOut W).Adj x y ↔ (Gr n ℓ).Adj x.1 y.1 := by
  rw [(zoomInAndZoomOut n ℓ).2.2.1 W]
  exact SimpleGraph.induce_adj

/-- The zoom-in on a subspace of dimension `ℓ - 1` is complete. -/
private theorem zoomIn_adj_of_finrank_succ {n q : ℕ} (Q : Submodule 𝔽₂ (Fin n → 𝔽₂))
    (hq : finrank 𝔽₂ Q = q) (x y : {L : GrVertex n (q + 1) // Q ≤ L.val}) (hxy : x ≠ y) :
    ((zoomInAndZoomOut n (q + 1)).1.zoomIn Q (by omega)).Adj x y := by
  rw [zoomIn_adj_iff]
  have hne : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
  have hlt : x.1.val ⊓ y.1.val < x.1.val := by
    refine lt_of_le_of_ne inf_le_left fun heq ↦ hne (Subtype.ext ?_)
    exact Submodule.eq_of_le_of_finrank_eq (inf_eq_left.mp heq) (x.1.2.trans y.1.2.symm)
  have hupper := Submodule.finrank_lt_finrank_of_lt hlt
  have hlower := Submodule.finrank_mono (le_inf x.2 y.2)
  rw [x.1.2] at hupper
  exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hne, Or.inl (by omega)⟩

/-- The zoom-out on the subspace of a vertex has that vertex only, hence no edges. -/
private theorem zoomOut_vertex_not_adj {n ℓ : ℕ} (L : GrVertex n ℓ)
    (x y : {M : GrVertex n ℓ // M.val ≤ L.val}) :
    ¬((zoomInAndZoomOut n ℓ).1.zoomOut L.val).Adj x y := by
  rw [zoomOut_adj_iff]
  have hx : x.1 = L := Subtype.ext (Submodule.eq_of_le_of_finrank_eq x.2 (x.1.2.trans L.2.symm))
  have hy : y.1 = L := Subtype.ext (Submodule.eq_of_le_of_finrank_eq y.2 (y.1.2.trans L.2.symm))
  exact fun h ↦ (Gr n ℓ).ne_of_adj h (hx.trans hy.symm)

/-! ### The pseudorandomness predicate -/

private theorem bot_top_codim_le (n r : ℕ) :
    finrank 𝔽₂ (⊥ : Submodule 𝔽₂ (Fin n → 𝔽₂)) +
      (n - finrank 𝔽₂ (⊤ : Submodule 𝔽₂ (Fin n → 𝔽₂))) ≤ r := by
  simp [finrank_top]

example (n ℓ r : ℕ) (ε : ℝ) : (zoomInAndZoomOut n ℓ).1.pseudorandom ∅ r ε ↔ 0 ≤ ε := by
  rw [(zoomInAndZoomOut n ℓ).2.2.2]
  refine ⟨fun h ↦ ?_, fun hε _ _ _ _ ↦ by simpa using hε⟩
  simpa using h ⊥ ⊤ bot_le (bot_top_codim_le n r)

example (n ℓ r : ℕ) (ε : ℝ) (L : GrVertex n ℓ) :
    (zoomInAndZoomOut n ℓ).1.pseudorandom Finset.univ r ε ↔ 1 ≤ ε := by
  rw [(zoomInAndZoomOut n ℓ).2.2.2]
  refine ⟨fun h ↦ ?_, fun hε Q W _ _ ↦ ?_⟩
  · have hL : L ∈ SubGr n ℓ ⊥ ⊤ := by simp [SubGr]
    have hpos : ((SubGr n ℓ ⊥ ⊤).card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr ⟨L, hL⟩).ne'
    simpa [div_self hpos] using h ⊥ ⊤ bot_le (bot_top_codim_le n r)
  · simpa using (div_self_le_one _).trans hε

/-! ### Lines of `𝔽₂²` -/

example (x y : {M : GrVertex 2 1 // M.val ≤ line₀.val}) :
    ¬((zoomInAndZoomOut 2 1).1.zoomOut line₀.val).Adj x y :=
  zoomOut_vertex_not_adj line₀ x y

example : ((zoomInAndZoomOut 2 1).1.zoomIn ⊥ (by simp)).Adj ⟨line₀, bot_le⟩ ⟨line₁, bot_le⟩ :=
  zoomIn_adj_of_finrank_succ ⊥ (finrank_bot _ _) _ _ fun h ↦
    line₀_ne_line₁ (congrArg Subtype.val h)

end MathlibExtTest.Combinatorics.SimpleGraph.GrassmannZoom
