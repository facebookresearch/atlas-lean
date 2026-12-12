/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.CliqueFreeEdgeRamseyErdosProblem924

/-!
# Monochromatic triangles and four-vertex cliques (Erdős Problem 924)

There is a `K₄`-free graph in which every two-colouring of its edges has three distinct pairwise
adjacent vertices with equal edge colours. There is a `K₅`-free graph in which every
three-colouring of its edges has an embedded four-vertex clique with one edge colour.

Source: T. F. Bloom, Erdős Problems, Problem #924, https://www.erdosproblems.com/924.
-/

namespace MathlibExtTest.GraphTheory.CliqueFreeEdgeRamseyErdosProblem924

open MathlibExt.GraphTheory.CliqueFreeEdgeRamseyErdosProblem924Wanted

private theorem twoColourTriangles :
    ∃ (N : ℕ) (G : SimpleGraph (Fin N)), G.CliqueFree 4 ∧
      ∀ c : Sym2 (Fin N) → Fin 2, ∃ x y z : Fin N,
        x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧
          c s(x, y) = c s(x, z) ∧ c s(x, y) = c s(y, z) := by
  obtain ⟨N, G, hfree, hmono⟩ := cliqueFreeEdgeRamseyGraph_holds 2 3 le_rfl le_rfl
  refine ⟨N, G, hfree, fun c => ?_⟩
  obtain ⟨s, hs, i, hi⟩ := hmono c
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := SimpleGraph.is3Clique_iff.mp hs
  refine ⟨x, y, z, hxy.ne, hxz.ne, hyz.ne, hxy, hxz, hyz, ?_, ?_⟩
  · exact (hi x (by simp) y (by simp) hxy.ne).trans
      (hi x (by simp) z (by simp) hxz.ne).symm
  · exact (hi x (by simp) y (by simp) hxy.ne).trans
      (hi y (by simp) z (by simp) hyz.ne).symm

private theorem threeColourFourCliques :
    ∃ (N : ℕ) (G : SimpleGraph (Fin N)), G.CliqueFree 5 ∧
      ∀ c : Sym2 (Fin N) → Fin 3, ∃ (f : Fin 4 ↪ Fin N) (i : Fin 3),
        ∀ x y, x ≠ y → G.Adj (f x) (f y) ∧ c s(f x, f y) = i := by
  obtain ⟨N, G, hfree, hmono⟩ := cliqueFreeEdgeRamseyGraph_holds 3 4 (by decide) (by decide)
  refine ⟨N, G, hfree, fun c => ?_⟩
  obtain ⟨s, hs, i, hi⟩ := hmono c
  let e : Fin 4 ≃ s := (Finset.equivFinOfCardEq hs.card_eq).symm
  let f : Fin 4 ↪ Fin N :=
    ⟨fun x => (e x).val, Subtype.val_injective.comp e.injective⟩
  refine ⟨f, i, fun x y hxy => ?_⟩
  exact ⟨hs.isClique (e x).property (e y).property (f.injective.ne hxy),
    hi (f x) (e x).property (f y) (e y).property (f.injective.ne hxy)⟩

end MathlibExtTest.GraphTheory.CliqueFreeEdgeRamseyErdosProblem924
