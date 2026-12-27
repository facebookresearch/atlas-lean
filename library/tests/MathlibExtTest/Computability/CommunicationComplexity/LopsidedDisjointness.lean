/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Computability.CommunicationComplexity.LopsidedDisjointness
import MathlibExt.Computability.CommunicationComplexity.Asymmetric
import Mathlib.Data.Fintype.Powerset

/-!
# Tests for lopsided set disjointness

1. The value of lopsided set disjointness is `true` exactly when the two sets are disjoint, that
   is when $S \cap T = \emptyset$, and the blocked problem takes the same value.
2. Alice has $\binom{NB}{N}$ inputs, and Bob has $2^{NB}$.
3. Alice has $B^N$ inputs to the blocked restriction: they correspond to the functions
   $[N] \to [B]$ through their graphs.
4. For every set $U$, Alice's sets inside $U$ and Bob's sets disjoint from $U$ form a 1-rectangle.
5. A concrete instance with $N = 2$ and $B = 2$.
-/

open MathlibExt.Computability.CommunicationComplexity

namespace MathlibExtTest.Computability.CommunicationComplexity.LopsidedDisjointness

variable {N B : ℕ}

-- 1. The value is `true` exactly when `S ∩ T = ∅`.
example (S : {S : Finset (Fin N × Fin B) // S.card = N}) (T : Finset (Fin N × Fin B)) :
    lopsidedDisjointness N B S T = true ↔ S.1 ∩ T = ∅ := by
  simp [lopsidedDisjointness, Finset.disjoint_iff_inter_eq_empty]

-- 1. The blocked problem takes the value of lopsided set disjointness.
example (S : {S : {S : Finset (Fin N × Fin B) // S.card = N} //
      ∀ i : Fin N, (S.1.filter fun p => p.1 = i).card = 1}) (T : Finset (Fin N × Fin B)) :
    blockedLopsidedDisjointness N B S T = true ↔ Disjoint S.1.1 T := by
  simp [blockedLopsidedDisjointness, lopsidedDisjointness]

-- 2. Alice has `(N * B).choose N` inputs.
example : Fintype.card {S : Finset (Fin N × Fin B) // S.card = N} = (N * B).choose N := by
  simp

-- 2. Bob has `2 ^ (N * B)` inputs.
example : Fintype.card (Finset (Fin N × Fin B)) = 2 ^ (N * B) := by
  simp

-- The graph of `f`, the set of the pairs `(i, f i)`.
private def graph (f : Fin N → Fin B) : Finset (Fin N × Fin B) :=
  Finset.univ.image fun i => (i, f i)

private theorem mem_graph {f : Fin N → Fin B} {p : Fin N × Fin B} :
    p ∈ graph f ↔ p.2 = f p.1 := by
  constructor
  · rintro hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
    rfl
  · intro h
    exact Finset.mem_image.mpr ⟨p.1, Finset.mem_univ _, by rw [← h]⟩

private theorem card_graph (f : Fin N → Fin B) : (graph f).card = N := by
  rw [graph, Finset.card_image_of_injective _ fun i j h => congrArg Prod.fst h]
  simp

private theorem filter_graph (f : Fin N → Fin B) (i : Fin N) :
    ((graph f).filter fun p => p.1 = i) = {(i, f i)} := by
  ext p
  simp only [Finset.mem_filter, mem_graph, Finset.mem_singleton]
  constructor
  · rintro ⟨h, rfl⟩
    exact Prod.ext rfl h
  · rintro rfl
    exact ⟨rfl, rfl⟩

-- The blocked inputs of Alice.
private abbrev BlockedInput (N B : ℕ) :=
  {S : {S : Finset (Fin N × Fin B) // S.card = N} //
    ∀ i : Fin N, (S.1.filter fun p => p.1 = i).card = 1}

-- The blocked input whose element in block `i` is `(i, f i)`.
private def ofFun (f : Fin N → Fin B) : BlockedInput N B :=
  ⟨⟨graph f, card_graph f⟩, fun i => by simp [filter_graph]⟩

-- The element of a blocked input in block `i`.
private noncomputable def blockElem (S : BlockedInput N B) (i : Fin N) : Fin N × Fin B :=
  Finset.choose (fun p => p.1 = i) S.1.1 <| by
    simpa only [Finset.mem_filter] using Finset.card_eq_one_iff_existsUnique.mp (S.2 i)

-- 3. Blocked inputs correspond to the functions `Fin N → Fin B` through their graphs.
private noncomputable def blockedEquiv (N B : ℕ) : (Fin N → Fin B) ≃ BlockedInput N B where
  toFun := ofFun
  invFun S i := (blockElem S i).2
  left_inv f := by
    funext i
    obtain ⟨h₁, h₂⟩ : blockElem (ofFun f) i ∈ (ofFun f).1.1 ∧ (blockElem (ofFun f) i).1 = i :=
      Finset.choose_spec _ _ _
    have h₃ : (blockElem (ofFun f) i).2 = f (blockElem (ofFun f) i).1 := mem_graph.mp h₁
    show (blockElem (ofFun f) i).2 = f i
    rw [h₃, h₂]
  right_inv S := by
    apply Subtype.ext
    apply Subtype.ext
    ext p
    change p ∈ graph (fun i => (blockElem S i).2) ↔ p ∈ S.1.1
    rw [mem_graph]
    obtain ⟨h₁, h₂⟩ : blockElem S p.1 ∈ S.1.1 ∧ (blockElem S p.1).1 = p.1 :=
      Finset.choose_spec _ _ _
    constructor
    · intro hp
      convert h₁ using 1
      exact Prod.ext h₂.symm hp
    · intro hp
      have hu : ∃! q, q ∈ S.1.1 ∧ q.1 = p.1 := by
        simpa only [Finset.mem_filter] using Finset.card_eq_one_iff_existsUnique.mp (S.2 p.1)
      exact congrArg Prod.snd (hu.unique ⟨hp, rfl⟩ ⟨h₁, h₂⟩)

-- 3. Alice has `B ^ N` inputs to the blocked restriction.
example : Fintype.card (BlockedInput N B) = B ^ N := by
  rw [← Fintype.card_congr (blockedEquiv N B)]
  simp

-- 4. Alice's sets inside `U` and Bob's sets disjoint from `U` form a 1-rectangle.
example (U : Finset (Fin N × Fin B)) :
    IsOneRectangle (lopsidedDisjointness N B) {S | S.1 ⊆ U} {T | Disjoint U T} := by
  rintro ⟨S, T⟩ ⟨hS, hT⟩
  simpa [lopsidedDisjointness] using Finset.disjoint_of_subset_left hS hT

-- 5. With `N = B = 2`, Alice's set `{(0, 0), (1, 1)}` is disjoint from Bob's `{(0, 1), (1, 0)}`
-- and meets `{(1, 1)}`.
example :
    lopsidedDisjointness 2 2 ⟨{(0, 0), (1, 1)}, by decide⟩ {(0, 1), (1, 0)} = true ∧
      lopsidedDisjointness 2 2 ⟨{(0, 0), (1, 1)}, by decide⟩ {(1, 1)} = false := by
  decide

end MathlibExtTest.Computability.CommunicationComplexity.LopsidedDisjointness
