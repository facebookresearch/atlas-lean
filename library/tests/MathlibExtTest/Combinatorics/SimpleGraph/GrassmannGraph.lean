/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.GrassmannGraph
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Tests for the Grassmann graph over `𝔽₂`

* Membership in `SubGr k ℓ A B` is `A ≤ L ≤ B`; the set is empty unless `A ≤ B`, and
  `SubGr k ℓ ⊥ ⊤` is the whole vertex set.
* `Gr k 1` is complete: two distinct lines of `𝔽₂ᵏ` meet in the zero subspace.
* In `𝔽₂²`, the lines `L₀` and `L₁` spanned by `(1, 0)` and `(0, 1)` are distinct vertices of
  `Gr 2 1`, hence adjacent; `L₀` lies in `SubGr 2 1 ⊥ L₀` and `L₁` does not.
-/

open Module
open MathlibExt.Combinatorics.PseudorandomGrassmannWanted.PseudorandomGrassmann

namespace MathlibExtTest.Combinatorics.SimpleGraph.GrassmannGraph

local notation "𝔽₂" => ZMod 2

/-! ### Vertices between two subspaces -/

public theorem mem_subGr_iff {k ℓ : ℕ} {A B : Submodule 𝔽₂ (Fin k → 𝔽₂)} {L : GrVertex k ℓ} :
    L ∈ SubGr k ℓ A B ↔ A ≤ L.val ∧ L.val ≤ B := by
  simp [SubGr]

example (k ℓ : ℕ) (A B : Submodule 𝔽₂ (Fin k → 𝔽₂)) (h : ¬A ≤ B) : SubGr k ℓ A B = ∅ :=
  Finset.eq_empty_of_forall_notMem fun _ hL ↦
    h ((mem_subGr_iff.mp hL).1.trans (mem_subGr_iff.mp hL).2)

example (k ℓ : ℕ) : SubGr k ℓ ⊥ ⊤ = Finset.univ :=
  Finset.eq_univ_of_forall fun _ ↦ mem_subGr_iff.mpr ⟨bot_le, le_top⟩

/-! ### Lines -/

/-- Two distinct vertices of `Gr k 1` are adjacent. -/
public theorem gr_one_adj_iff {k : ℕ} (L L' : GrVertex k 1) : (Gr k 1).Adj L L' ↔ L ≠ L' := by
  refine ⟨(Gr k 1).ne_of_adj, fun hne ↦ ?_⟩
  have hlt : L.val ⊓ L'.val < L.val := by
    refine lt_of_le_of_ne inf_le_left fun heq ↦ hne ?_
    exact Subtype.ext (Submodule.eq_of_le_of_finrank_eq (inf_eq_left.mp heq) (L.2.trans L'.2.symm))
  have hrank := Submodule.finrank_lt_finrank_of_lt hlt
  rw [L.2] at hrank
  exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hne, Or.inl (by omega)⟩

public def lineVec₀ : Fin 2 → 𝔽₂ := ![1, 0]

public def lineVec₁ : Fin 2 → 𝔽₂ := ![0, 1]

/-- The line of `𝔽₂²` spanned by `(1, 0)`. -/
public noncomputable def line₀ : GrVertex 2 1 :=
  ⟨𝔽₂ ∙ lineVec₀, finrank_span_singleton (by decide)⟩

/-- The line of `𝔽₂²` spanned by `(0, 1)`. -/
public noncomputable def line₁ : GrVertex 2 1 :=
  ⟨𝔽₂ ∙ lineVec₁, finrank_span_singleton (by decide)⟩

public theorem not_line₁_le_line₀ : ¬line₁.val ≤ line₀.val := by
  intro h
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (h (Submodule.mem_span_singleton_self lineVec₁))
  have h1 := congrFun ha 1
  simp [lineVec₀, lineVec₁] at h1

public theorem line₀_ne_line₁ : line₀ ≠ line₁ :=
  fun h ↦ not_line₁_le_line₀ (h ▸ le_rfl)

example : (Gr 2 1).Adj line₀ line₁ := (gr_one_adj_iff _ _).mpr line₀_ne_line₁

example : line₀ ∈ SubGr 2 1 ⊥ line₀.val := mem_subGr_iff.mpr ⟨bot_le, le_rfl⟩

example : line₁ ∉ SubGr 2 1 ⊥ line₀.val := fun h ↦ not_line₁_le_line₀ (mem_subGr_iff.mp h).2

end MathlibExtTest.Combinatorics.SimpleGraph.GrassmannGraph
