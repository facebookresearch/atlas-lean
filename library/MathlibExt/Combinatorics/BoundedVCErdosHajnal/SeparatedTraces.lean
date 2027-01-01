/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SetFamily.Shatter
public import MathlibExt.Combinatorics.BoundedVCErdosHajnal.Backedge
import Mathlib.Data.Finset.Sort

/-!
# Traces across a cut in a tournament

When backedge neighborhoods shatter an ordered set of size `2 * m`, one of its two halves
realizes all out-neighborhood traces with witnesses on the opposite side of the cut.
-/

namespace MathlibExt.Combinatorics.TournamentBackedge

open MathlibExt.Combinatorics.TransitiveSubtournamentLogErdosProblem1216Wanted

/-- The family of open neighborhoods of a finite simple graph. -/
@[expose] public noncomputable def neighborhoods {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    Finset (Finset V) := by
  classical
  exact Finset.univ.image fun v => G.neighborFinset v

private theorem trace_of_shatters {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {s : Finset V} (hs : (neighborhoods G).Shatters s) (P : V → Prop) :
    ∃ y, ∀ x ∈ s, G.Adj y x ↔ P x := by
  classical
  obtain ⟨b, hb, e⟩ := hs (Finset.filter_subset P s)
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hb
  refine ⟨y, fun x hx => ?_⟩
  simpa [hx] using Finset.ext_iff.mp e x

/-- If backedge neighborhoods shatter a set of at least `2 * m` vertices, the tournament has
`m` distinct vertices on which every out-neighborhood trace is realized by a vertex outside
the tuple. -/
public theorem externalTraces_of_shatters {n m : ℕ} {T : Fin n → Fin n → Prop}
    (ht : IsTournament T) {s : Finset (Fin n)} (hs : (neighborhoods (graph T)).Shatters s)
    (hm : 2 * m ≤ s.card) : ∃ X : Fin m ↪ Fin n, ∀ P : Fin m → Prop,
      ∃ y, (∀ i, y ≠ X i) ∧ ∀ i, T y (X i) ↔ P i := by
  let e := s.orderEmbOfCardLe hm
  let l (i : Fin m) : Fin (2 * m) := ⟨i.val, by omega⟩
  let r (i : Fin m) : Fin (2 * m) := ⟨m + i.val, by omega⟩
  let L : Fin m ↪ Fin n := ⟨fun i => e (l i), fun _ _ h =>
    Fin.ext (congrArg (Fin.val (n := 2 * m)) (e.injective h))⟩
  let R : Fin m ↪ Fin n := ⟨fun i => e (r i), fun i j h => by
    have hij := Fin.val_eq_of_eq (e.injective h)
    change m + i.val = m + j.val at hij
    exact Fin.ext (Nat.add_left_cancel hij)⟩
  have sep (i j) : L i < R j := e.strictMono (show l i < r j from by
    change i.val < m + j.val
    omega)
  have both (P Q : Fin m → Prop) : ∃ y,
      (∀ i, (graph T).Adj y (L i) ↔ P i) ∧ ∀ j, (graph T).Adj y (R j) ↔ Q j := by
    obtain ⟨y, hy⟩ := trace_of_shatters hs
      (fun x => (∃ i, L i = x ∧ P i) ∨ ∃ j, R j = x ∧ Q j)
    refine ⟨y, fun i => ?_, fun j => ?_⟩
    · simpa [L.injective.eq_iff, fun j => (sep i j).ne'] using
        hy (L i) (s.orderEmbOfCardLe_mem hm (l i))
    · simpa [R.injective.eq_iff, fun i => (sep i j).ne] using
        hy (R j) (s.orderEmbOfCardLe_mem hm (r j))
  classical
  by_cases h : ∀ Q : Fin m → Prop, ∃ y,
      (∀ j, y < R j) ∧ ∀ j, (graph T).Adj y (R j) ↔ Q j
  · refine ⟨R, fun P => ?_⟩
    obtain ⟨y, hy, he⟩ := h (fun j => ¬ P j)
    refine ⟨y, fun j => (hy j).ne, fun j => ?_⟩
    rw [ht.2 _ _ (hy j).ne, ← adj_iff_of_lt (T := T) (hy j), he, not_not]
  · obtain ⟨Q, hQ⟩ := not_forall.mp h
    refine ⟨L, fun P => ?_⟩
    obtain ⟨y, hy, he⟩ := both P Q
    have hn : ¬ ∀ j, y < R j := fun hlt => hQ ⟨y, hlt, he⟩
    obtain ⟨j, hj⟩ := not_forall.mp hn
    have hlt (i) : L i < y := (sep i j).trans_le (le_of_not_gt hj)
    exact ⟨y, fun i => (hlt i).ne', fun i =>
      (adj_iff_of_lt (hlt i)).symm.trans (((graph T).adj_comm _ _).trans (hy i))⟩

end MathlibExt.Combinatorics.TournamentBackedge
