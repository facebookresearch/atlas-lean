/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.Perm
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Automorphism-weighted counting for the graph nonisomorphism protocol -/

public section

namespace SimpleGraph.WeightedCopies

variable {V : Type*}

private theorem finiteIso [Finite V] (G H : SimpleGraph V) : Finite (G ≃g H) :=
  Finite.of_injective (fun e : G ≃g H => e.toEquiv) fun _ _ he => by
    ext x; exact DFunLike.congr_fun he x

private noncomputable def identificationEquiv (G : SimpleGraph V) :
    (Σ H : SimpleGraph V, G ≃g H) ≃ Equiv.Perm V :=
  Equiv.ofBijective (fun z => z.2.toEquiv) <| by
    constructor
    · rintro ⟨H, a⟩ ⟨J, b⟩ eq
      have hg : H = J := by
        ext x y
        obtain ⟨u, rfl⟩ := a.surjective x
        obtain ⟨v, rfl⟩ := a.surjective y
        have hu : a u = b u := DFunLike.congr_fun eq u
        have hv : a v = b v := DFunLike.congr_fun eq v
        have hb : J.Adj (b u) (b v) ↔ G.Adj u v := b.map_rel_iff
        rw [← hu, ← hv] at hb
        exact a.map_rel_iff.trans hb.symm
      subst J
      have e : a = b := by ext x; exact DFunLike.congr_fun eq x
      rw [e]
    · intro p; exact ⟨⟨G.map p, Iso.map p G⟩, rfl⟩

private def transportAut {G H : SimpleGraph V} (e : G ≃g H) : (H ≃g H) ≃ (G ≃g H) where
  toFun a := e.trans a
  invFun b := e.symm.trans b
  left_inv a := by ext x; simp
  right_inv b := by ext x; simp

private noncomputable def copies [Fintype V] (G : SimpleGraph V) : Finset (SimpleGraph V) := by
  classical exact Finset.univ.filter fun H => Nonempty (G ≃g H)

private theorem in_copies [Fintype V] {G H : SimpleGraph V} : H ∈ copies G ↔ Nonempty (G ≃g H) := by
  classical simp [copies]

/-- **Count labelled graph copies with one automorphism distinguished.** On a fixed finite
vertex type let $G$ and $J$ be simple undirected graphs. Take every labelled graph $H$ isomorphic
to at least one of them, only once, and count its graph automorphisms. The sum counts precisely
the pairs $(H,\pi)$ with $\pi$ a permutation preserving adjacency in both directions.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, proof of Theorem 8.9 following equations (4)–(5), p. 152,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text adds an automorphism to each
labelled graph in the union of the two isomorphism classes; the finite sum is defined here. -/
noncomputable def markedCount [Fintype V] (G J : SimpleGraph V) : ℕ := by
  classical exact ∑ H ∈ copies G ∪ copies J, Nat.card (H ≃g H)

private theorem one_orbit [Fintype V] (G : SimpleGraph V) :
    ∑ H ∈ copies G, Nat.card (H ≃g H) = (Fintype.card V).factorial := by
  classical
  let _ (H : SimpleGraph V) : Finite (G ≃g H) := finiteIso G H
  calc
    _ = ∑ H : SimpleGraph V, Nat.card (G ≃g H) := by
      simp only [copies, Finset.sum_filter]
      refine Finset.sum_congr rfl fun H _ => ?_
      split_ifs with h
      · exact Nat.card_congr (transportAut h.some)
      · let _ : IsEmpty (G ≃g H) := not_nonempty_iff.mp h
        simp
    _ = Nat.card (Σ H : SimpleGraph V, G ≃g H) := (Nat.card_sigma ..).symm
    _ = Nat.card (Equiv.Perm V) := Nat.card_congr (identificationEquiv G)
    _ = _ := by simp [Nat.card_eq_fintype_card, Fintype.card_perm]

open Classical in
/-- **Automorphisms restore the factorial gap even for symmetric graphs.** Let $G,J$ be simple
undirected graphs on the same finite set of $n$ labelled vertices. Count each graph isomorphic
to $G$ or $J$ with weight equal to the order of its automorphism group, taking their union
rather than counting common copies twice. The total is $n!$ when $G$ and $J$ are isomorphic
and $2n!$ otherwise. No assumption of trivial automorphism groups or positive $n$ is needed.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, proof of Theorem 8.9, equations (4)–(5) and the adjoining
automorphism-pair modification, p. 152, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The text first displays the counts for rigid graphs and then states them for the weighted pairs.
The finite-type formulation,
including the zero-vertex case, is proved here. -/
theorem markedCount_eq [Fintype V] (G J : SimpleGraph V) :
    markedCount G J = if Nonempty (G ≃g J) then (Fintype.card V).factorial else
      2 * (Fintype.card V).factorial := by
  classical
  unfold markedCount
  split_ifs with h
  · have he : copies G = copies J := by
      ext H; rw [in_copies, in_copies]
      exact ⟨fun ⟨a⟩ => ⟨h.some.symm.trans a⟩, fun ⟨a⟩ => ⟨h.some.trans a⟩⟩
    rw [he, Finset.union_idempotent, one_orbit]
  · have hd : Disjoint (copies G) (copies J) := by
      refine Finset.disjoint_left.mpr fun H hg hj => ?_
      exact h ⟨(in_copies.mp hg).some.trans (in_copies.mp hj).some.symm⟩
    rw [Finset.sum_union hd, one_orbit, one_orbit, two_mul]

end SimpleGraph.WeightedCopies
