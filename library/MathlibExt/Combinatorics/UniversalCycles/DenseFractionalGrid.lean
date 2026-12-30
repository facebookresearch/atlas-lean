/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.FractionalGluing
public import MathlibExt.Combinatorics.UniversalCycles.Rooted
public import MathlibExt.Combinatorics.UniversalCycles.Vortex
public import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.UniversalCycles.CommonNeighbors
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Positivity

/-!
# Exact rational fractional decompositions into balanced grids
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Transversal edge of a labeled grid.** The injection labels $b$ letters in each of
$r$ distinct classes. The coordinate vector $u$ selects one letter from each class and
returns their unordered set.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: transversal constructions;
coordinate notation)][glockJoosKuhnOsthus2020]. -/
@[expose] public def gridPoint {r b : ℕ} {V : Type*} [DecidableEq V] (g : Fin r × Fin b ↪ V)
    (u : Fin r → Fin b) := Finset.univ.image fun i ↦ g (i,u i)

/-- **The coordinate point of a labeled grid is unique.** For an injective labeling of $r$
classes of width $b$, distinct coordinate tuples select distinct unordered transversals.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: grid
coordinates)][glockJoosKuhnOsthus2020]. -/
public theorem gridPoint_injective {r b : ℕ} {V : Type*} [DecidableEq V] (g : Fin r × Fin b ↪ V) :
    Function.Injective (gridPoint g) := by
  intro u v eq; funext i
  have hit : g (i,u i) ∈ gridPoint g u := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  obtain ⟨j,_,same⟩ := Finset.mem_image.mp (eq ▸ hit)
  have ij : (j,v j) = (i,u i) := g.injective same
  have ji := congrArg Prod.fst ij; change j = i at ji; subst j
  have val := congrArg Prod.snd ij; exact val.symm

private def extend {r a : ℕ} (j : Fin r → Fin (a + 1)) : Fin r × Fin a ↪ Fin r × Fin (a + 1) :=
  ⟨fun p ↦ (p.1,(j p.1).succAbove p.2), fun p q h ↦ by
    rcases p with ⟨i,l⟩; rcases q with ⟨i',l'⟩
    have same := congrArg Prod.fst h; change i = i' at same; subst i'
    have eq := congrArg Prod.snd h; exact Prod.ext rfl ((j i).succAboveEmb.injective eq)⟩

private theorem omit_image {V : Type*} [DecidableEq V] {r a : ℕ} (g : Fin r × Fin (a + 1) ↪ V)
    (j : Fin r → Fin (a + 1)) : omitSubgrid (gridPoint g) j =
      Finset.univ.image (gridPoint ((extend j).trans g)) := by
  ext e; constructor
  · intro he; obtain ⟨u,eligible,rfl⟩ := Finset.mem_image.mp he
    choose v hv using fun i ↦ Fin.exists_succAbove_eq ((Finset.mem_filter.mp eligible).2 i)
    exact Finset.mem_image.mpr ⟨v,Finset.mem_univ _,Finset.image_congr (fun i _ ↦
      congrArg g (Prod.ext rfl (hv i)))⟩
  · intro he; obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp he
    let u (i) := (j i).succAbove (v i)
    exact Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i ↦
      Fin.succAbove_ne (j i) (v i)⟩,rfl⟩

/-- **Realizing an omission subgrid.** Deleting one specified letter in each class of a
labeled width-$(a+1)$ grid gives the full transversal family of a labeled width-$a$ grid.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: grid coordinates; omission
chart)][glockJoosKuhnOsthus2020]. -/
public theorem omitted_grid_embedding {V : Type*} [DecidableEq V] {r a : ℕ}
    (g : Fin r × Fin (a + 1) ↪ V) (j : Fin r → Fin (a + 1)) :
    ∃ h : Fin r × Fin a ↪ V, Finset.univ.image (gridPoint h) = omitSubgrid (gridPoint g) j :=
  ⟨(extend j).trans g,(omit_image g j).symm⟩

end MathlibExt.Combinatorics.UniversalCycles
