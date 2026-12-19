/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GraphTheory.ColouringTournamentsOWR4791Problem014LocalToGlobalColouringHolds
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Tests for local-to-global colouring of tournaments

The directed three-cycle has one-colourable out-neighbourhoods and is not one-colourable.
The local-to-global theorem supplies a uniform colour bound for this example and for the
transitive tournament on four vertices.

Source: P. Seymour (joint work with E. Berger, K. Choromanski, M. Chudnovsky, J. Fox, M. Loebl, A.
Scott and S. Thomassé), Colouring tournaments, in Combinatorics, Oberwolfach Reports 8 (2011), no.
1, pp. 25-28, statements 7 and 8, pp. 27-28, DOI 10.4171/OWR/2011/01.
A. Harutyunyan, T.-N. Le, S. Thomassé and H. Wu, Coloring tournaments: from local to global,
J. Combin. Theory Ser. B 138 (2019), 166-171, arXiv:1702.01607, Theorem 6.
-/

public section

namespace MathlibExtTest.GraphTheory
namespace ColouringTournamentsOWR4791Problem014LocalToGlobalColouringHolds

open MathlibExt.GraphTheory.ColouringTournamentsOWR4791Problem014Wanted

private def triangle : Digraph (Fin 3) where
  Adj u v := v = u + 1

private theorem triangle_tournament : IsTournament triangle := by
  constructor
  · change ∀ v : Fin 3, ¬ v = v + 1
    decide +kernel
  · change ∀ u v : Fin 3, u ≠ v → (v = u + 1 ↔ ¬ u = v + 1)
    decide +kernel

private theorem triangle_local (v : Fin 3) :
    IsColourableOn triangle {u | triangle.Adj v u} 1 := by
  refine ⟨fun _ => 0, ?_⟩
  intro i n c hm he
  obtain ⟨h₀, _⟩ := hm 0
  obtain ⟨h₁, _⟩ := hm (finRotate (n + 1) 0)
  change c 0 = v + 1 at h₀
  change c (finRotate (n + 1) 0) = v + 1 at h₁
  exact triangle_tournament.1 (v + 1) (by simpa only [h₀, h₁] using he 0)

private theorem triangle_not_one_colourable : ¬ IsColourableOn triangle Set.univ 1 := by
  rintro ⟨col, hc⟩
  apply hc 0 2 id
  · intro i
    exact ⟨Set.mem_univ i, Subsingleton.elim _ _⟩
  · intro i
    change finRotate 3 i = i + 1
    exact finRotate_apply i

example : ∃ c : ℕ, IsColourableOn triangle Set.univ c ∧
    ¬ IsColourableOn triangle Set.univ 1 := by
  obtain ⟨c, hc⟩ := localToGlobalColouring_holds 1
  exact ⟨c, hc (Fin 3) triangle triangle_tournament triangle_local, triangle_not_one_colourable⟩

private def ordered : Digraph (Fin 4) where
  Adj u v := u < v

private theorem ordered_tournament : IsTournament ordered := by
  constructor
  · exact fun v => lt_irrefl v
  · exact fun u v huv => ⟨fun h => not_lt_of_gt h, fun h => lt_of_le_of_ne (le_of_not_gt h) huv⟩

private theorem ordered_transitive (X : Set (Fin 4)) : IsTransitiveSet ordered X := by
  intro n c _ he
  have hs : (∑ i : Fin (n + 1), (c i).val) <
      ∑ i : Fin (n + 1), (c (finRotate (n + 1) i)).val := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro i _
    exact he i
  have hsum := Equiv.sum_comp (finRotate (n + 1)) (fun i => (c i).val)
  omega

private theorem ordered_local (v : Fin 4) :
    IsColourableOn ordered {u | ordered.Adj v u} 1 := by
  exact ⟨fun _ => 0, fun _ => ordered_transitive _⟩

example : ∃ c : ℕ, IsColourableOn ordered Set.univ c := by
  obtain ⟨c, hc⟩ := localToGlobalColouring_holds 1
  exact ⟨c, hc (Fin 4) ordered ordered_tournament ordered_local⟩

example : ∃ c : ℕ, ∀ (V : Type) [Finite V] (G : Digraph V), IsTournament G →
    (∀ v, IsColourableOn G {u | G.Adj v u} 1) →
      ∀ X : Set V, IsColourableOn G X c := by
  obtain ⟨c, hc⟩ := localToGlobalColouring_holds 1
  refine ⟨c, ?_⟩
  intro V _ G ht hloc X
  obtain ⟨col, hcol⟩ := hc V G ht hloc
  refine ⟨fun v => col ⟨v, Set.mem_univ _⟩, ?_⟩
  intro i n f hf he
  apply hcol i n f _ he
  intro j
  obtain ⟨_, hj⟩ := hf j
  exact ⟨Set.mem_univ _, hj⟩

end ColouringTournamentsOWR4791Problem014LocalToGlobalColouringHolds
end MathlibExtTest.GraphTheory
