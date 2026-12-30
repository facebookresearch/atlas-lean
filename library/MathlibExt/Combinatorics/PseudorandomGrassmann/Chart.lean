/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.GrassmannGraph
public import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Linear maps as Grassmann vertices

A splitting of the ambient space gives coordinates in which a vertex transverse to the
second summand is the graph of a linear map from the first summand to the second.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PseudorandomGrassmannWanted.PseudorandomGrassmann

open Module LinearMap

local notation "𝔽₂" => ZMod 2
local notation "Vec" n:arg => (Fin n → 𝔽₂)

private lemma graphMap_injective {ℓ m : ℕ} (T : Vec ℓ →ₗ[𝔽₂] Vec m) :
    Function.Injective ((LinearMap.id (R := 𝔽₂) (M := Vec ℓ)).prod T) :=
  fun _ _ h ↦ congrArg Prod.fst h

/-- **A Grassmann vertex in graph coordinates.** Given a linear isomorphism
$e:\mathbb F_2^\ell\times\mathbb F_2^m\to\mathbb F_2^k$ and a linear map
$T:\mathbb F_2^\ell\to\mathbb F_2^m$, the image under $e$ of the graph of $T$ is an
$\ell$-dimensional subspace of $\mathbb F_2^k$.

Source: [B. Barak, P. K. Kothari and D. Steurer, *Small-Set Expansion in Shortcode Graph and
the 2-to-2 Conjecture* (§3.1, Definition 3.2, inverse coordinates)][barak2018shortcode]. -/
def chartVertex {ℓ m k : ℕ} (e : (Vec ℓ × Vec m) ≃ₗ[𝔽₂] Vec k) (T : Vec ℓ →ₗ[𝔽₂] Vec m) :
    GrVertex k ℓ :=
  ⟨T.graph.map e.toLinearMap, by
    change finrank 𝔽₂ (T.graph.map e.toLinearMap) = ℓ
    rw [e.finrank_map_eq, graph_eq_range_prod, finrank_range_of_inj (graphMap_injective T)]
    exact finrank_fin_fun 𝔽₂⟩

variable {ℓ m k : ℕ} (e : (Vec ℓ × Vec m) ≃ₗ[𝔽₂] Vec k)

/-- **Injectivity of graph coordinates.** For any splitting
$e:\mathbb F_2^\ell\times\mathbb F_2^m\to\mathbb F_2^k$, distinct linear maps from the first
summand to the second give distinct Grassmann vertices.

Source: [B. Barak, P. K. Kothari and D. Steurer, *Small-Set Expansion in Shortcode Graph and
the 2-to-2 Conjecture* (§3.1, Definition 3.2)][barak2018shortcode]. -/
theorem chartVertex_injective : Function.Injective (chartVertex e) := by
  intro T U h
  have hgraph : T.graph = U.graph :=
    Submodule.map_injective_of_injective e.injective (congrArg Subtype.val h)
  apply LinearMap.ext
  intro x
  exact (U.mem_graph_iff (x, T x)).mp (hgraph ▸ (rfl : (x, T x) ∈ T.graph))

private lemma graph_inf (T U : Vec ℓ →ₗ[𝔽₂] Vec m) :
    T.graph ⊓ U.graph = (ker (T - U)).map (LinearMap.id.prod T) := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨hT, hU⟩
    change y = T x at hT
    change y = U x at hU
    exact ⟨x, sub_eq_zero.mpr (hT.symm.trans hU), Prod.ext rfl hT.symm⟩
  · rintro ⟨z, hz, he⟩
    rw [← he]
    exact ⟨rfl, sub_eq_zero.mp (show T z - U z = 0 from hz)⟩

private lemma dim_chart_inf (T U : Vec ℓ →ₗ[𝔽₂] Vec m) :
    finrank 𝔽₂ ((chartVertex e T).val ⊓ (chartVertex e U).val : Submodule 𝔽₂ (Vec k)) =
      finrank 𝔽₂ (ker (T - U)) := by
  change finrank 𝔽₂ (T.graph.map e.toLinearMap ⊓ U.graph.map e.toLinearMap :
    Submodule 𝔽₂ (Vec k)) = _
  rw [← Submodule.map_inf _ e.injective, e.finrank_map_eq, graph_inf]
  exact (Submodule.equivMapOfInjective _ (graphMap_injective T) _).finrank_eq.symm

/-- **Rank-one moves in a Grassmann chart.** For any linear splitting
$e:\mathbb F_2^\ell\times\mathbb F_2^m\to\mathbb F_2^k$ and any two linear maps
$T,U:\mathbb F_2^\ell\to\mathbb F_2^m$, their graph vertices are adjacent in
$\mathrm{Gr}(k,\ell)$ if and only if $T-U$ has rank one.

Source: [B. Barak, P. K. Kothari and D. Steurer, *Small-Set Expansion in Shortcode Graph and
the 2-to-2 Conjecture* (§3.1, Lemma 3.3)][barak2018shortcode]. -/
theorem chartVertex_adj_iff {T U : Vec ℓ →ₗ[𝔽₂] Vec m} :
    (Gr k ℓ).Adj (chartVertex e T) (chartVertex e U) ↔ finrank 𝔽₂ (range (T - U)) = 1 := by
  have hzero : finrank 𝔽₂ (range (T - U)) = 0 ↔ T = U := by
    rw [Submodule.finrank_eq_zero, range_eq_bot, sub_eq_zero]
  have hdim := (T - U).finrank_range_add_finrank_ker
  rw [finrank_fin_fun] at hdim
  rw [Gr, SimpleGraph.fromRel_adj]
  change (_ ≠ _ ∧ (finrank 𝔽₂ ((chartVertex e T).val ⊓ (chartVertex e U).val :
    Submodule 𝔽₂ (Vec k)) = ℓ - 1 ∨ finrank 𝔽₂ ((chartVertex e U).val ⊓ (chartVertex e T).val :
    Submodule 𝔽₂ (Vec k)) = ℓ - 1)) ↔ _
  rw [inf_comm (chartVertex e U).val (chartVertex e T).val, or_self, dim_chart_inf,
    (chartVertex_injective e).ne_iff, ne_eq, ← hzero]
  omega

end MathlibExt.Combinatorics.PseudorandomGrassmannWanted.PseudorandomGrassmann
