/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace InformationTheory
open Finset

/-- **Optimal root recovery from a single generation of the coloring channel.**
Give the root a uniform color. Each of its $n$ children independently draws a uniform
color different from that of the root. For $q\ge2$ colors there are $(q-1)^n$ equally
likely observations given a root. The largest number of correctly decoded root-observation
pairs equals the number of nonsurjective strings of length $n$. Divide by $q(q-1)^n$ to
obtain optimal success probability. A decoder attains it exactly when it selects a missing
color on every string where one exists; surjective strings never occur.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.24, pp. 670–671, describes the channel that excludes the input
color and asks about contraction and tree reconstruction. The exact finite-star decoding
optimum here does not claim the contraction coefficient or a tree threshold.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem exclusion_star_decoding {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
    (n : ℕ) :
    let ok := fun (c : C) (y : (Fin n → C)) => ∀ i, y i ≠ c
    let live := univ.filter fun y : (Fin n → C) => ¬ Function.Surjective y
    let wins := fun g : (Fin n → C) → C =>
      ∑ c, (univ.filter fun y : (Fin n → C) => ok c y ∧ g y = c).card
    (∀ c, (univ.filter fun y : (Fin n → C) => ok c y).card = (Fintype.card C - 1)^n) ∧
      IsGreatest (Set.range wins) live.card ∧
      ∀ g, wins g = live.card ↔ ∀ y ∈ live, ok (g y) y := by
  classical
  intro ok live wins
  constructor
  · intro c
    let e : {y : (Fin n → C) // ok c y} ≃ (Fin n → {x : C // x ≠ c}) :=
      ⟨fun y i => ⟨y.1 i, y.2 i⟩, fun f => ⟨fun i => (f i).1, fun i => (f i).2⟩,
       fun _ => rfl,fun _ => rfl⟩
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun,Fintype.card_fin,
      Fintype.card_subtype_compl]; simp
  · have live_iff y : y ∈ live ↔ ∃ c, ok c y := by simp [live,ok,Function.Surjective]
    let S := fun g : (Fin n → C) → C => univ.filter (fun y => ok (g y) y)
    have cnt (g : (Fin n → C) → C) : wins g = (S g).card := by
      dsimp only [wins,S]; simp_rw [card_filter]; rw [sum_comm]; apply sum_congr rfl
      intro y _; rw [sum_eq_single (g y)]
      · simp
      · intro c _ h; simp [Ne.symm h]
      · simp
    have sub g : S g ⊆ live := by intro y hy; exact (live_iff y).mpr ⟨g y,(mem_filter.mp hy).2⟩
    have eq (g : (Fin n → C) → C) : wins g = live.card ↔ ∀ y ∈ live, ok (g y) y := by
      rw [cnt]; constructor
      · intro h y hy; have e := eq_of_subset_of_card_le (sub g) h.ge
        exact (mem_filter.mp (e.symm ▸ hy : y ∈ S g)).2
      · intro h; exact congrArg card (Subset.antisymm (sub g)
          (fun y hy => mem_filter.mpr ⟨mem_univ _,h y hy⟩))
    let g := fun y : (Fin n → C) => if h : ∃ c, ok c y then h.choose else Classical.arbitrary C
    refine ⟨⟨⟨g,(eq g).mpr ?_⟩,?_⟩,eq⟩
    · intro y hy; have h := (live_iff y).mp hy; simpa [g,h] using h.choose_spec
    · rintro _ ⟨f,rfl⟩; rw [cnt]; exact card_le_card (sub f)

end InformationTheory
