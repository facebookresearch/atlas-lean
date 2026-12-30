/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.PushoutI
import MathlibExt.GroupTheory.CentralizerBlocks.CosetTree
import MathlibExt.GroupTheory.TreeActionFixedPoint

/-!
# Finite subgroups of amalgamated products

An amalgamated product of two groups acts on the tree of cosets of its two factors. The stabilizers
of the vertices are the conjugates of the factors. A finite subgroup fixes a vertex or an edge, and
then also the two ends of the edge, because the action does not exchange the two kinds of vertices.
-/

open Monoid MathlibExt.GroupTheory.CentralizerBlocks

/-- **Finite subgroups of an amalgamated product.** Let $A$ and $B$ be groups with injective
homomorphisms from a group $D$. For every finite subgroup $H$ of the amalgamated product $A *_D B$
there is an element $g$ such that $g^{-1} H g$ is contained in the image of $A$ or in the image of
$B$. The two factors are indexed by `Bool`.

See also Jean-Pierre Serre, Trees, Springer Monographs in Mathematics, Springer (2003) (not read;
unverified). This formalization makes no claim of independence or priority. -/
public theorem Monoid.PushoutI.exists_conj_mem_range_of_finite {D : Type*} [Group D]
    {G : Bool → Type*} [∀ i, Group (G i)] {φ : ∀ i, D →* G i} (hφ : ∀ i, Function.Injective (φ i))
    (H : Subgroup (PushoutI φ)) [Finite H] :
    ∃ i, ∃ g : PushoutI φ, ∀ h ∈ H, g⁻¹ * h * g ∈ (PushoutI.of (φ := φ) i).range := by
  have : CerednikDrinfeld.Mumford.GraphAction H (CosetTree.graph φ) :=
    ⟨fun h _ _ => CosetTree.smul_adj (h : PushoutI φ)⟩
  have hfix : ∃ v : CosetTree.Vertex φ, ∀ h : H, h • v = v := by
    rcases (CosetTree.isTree hφ).exists_fixed_vertex_or_edge_of_finite (G := H)
      with h | ⟨v, w, hvw, h⟩
    · exact h
    · refine ⟨v, fun a => ?_⟩
      rcases Sym2.eq_iff.mp (h a) with h | h
      · exact h.1
      · exact absurd (congrArg CosetTree.Vertex.side h.1) hvw.1
  obtain ⟨⟨i, v⟩, hv⟩ := hfix
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective v
  exact ⟨i, g, fun h hh => CosetTree.fixes_point.mp (hv ⟨h, hh⟩)⟩
