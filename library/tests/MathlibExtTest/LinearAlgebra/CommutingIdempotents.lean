/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.CommutingIdempotents
public import Mathlib.Basic.Complex.Basic

@[expose] public section

/-- Consumer with the original binders over `ℂ`. -/
private theorem exactSource {V : Type} [AddCommGroup V] [Module ℂ V] {ι : Type} (l : List ι)
    (q : ι → Module.End ℂ V) (hq : ∀ i ∈ l, IsIdempotentElem (q i))
    (hc : ∀ i ∈ l, ∀ j ∈ l, Commute (q i) (q j)) :
    LinearMap.ker (l.map fun i => 1 - q i).prod = ⨆ i ∈ l, LinearMap.range (q i) :=
  LinearMap.ker_list_prod_one_sub_eq_iSup_range_of_isIdempotentElem_of_commute l q hq hc

/-- Two commuting idempotents: `ker ((1 - α) * (1 - β)) = range α ⊔ range β`. -/
example {R V : Type*} [Ring R] [AddCommGroup V] [Module R V] {α β : Module.End R V}
    (hα : IsIdempotentElem α) (hβ : IsIdempotentElem β) (h : Commute α β) :
    LinearMap.ker ((1 - α) * (1 - β)) = LinearMap.range α ⊔ LinearMap.range β := by
  have key := LinearMap.ker_list_prod_one_sub_eq_iSup_range_of_isIdempotentElem_of_commute
    [α, β] id (by simp [hα, hβ]) (by simp [h, h.symm])
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, id_eq,
    List.mem_cons, List.not_mem_nil, or_false, iSup_or] at key
  rwa [iSup_sup_eq, iSup_iSup_eq_left, iSup_iSup_eq_left] at key

/-- Boundary example: for the empty family the kernel is `⊥`. -/
example {R V ι : Type*} [Ring R] [AddCommGroup V] [Module R V] (q : ι → Module.End R V) :
    LinearMap.ker (([] : List ι).map fun i => 1 - q i).prod = ⊥ := by
  rw [LinearMap.ker_list_prod_one_sub_eq_iSup_range_of_isIdempotentElem_of_commute [] q (by simp)
    (by simp)]
  simp

universe u v

/-- Higher-universe consumer of the two-operator step. -/
example {R : Type u} {V : Type (max u v)} [Ring R] [AddCommGroup V] [Module R V]
    {q P : Module.End R V} (hq : IsIdempotentElem q) (hqP : Commute q P) :
    LinearMap.ker ((1 - q) * P) = LinearMap.range q ⊔ LinearMap.ker P :=
  LinearMap.ker_one_sub_mul_eq_range_sup_ker_of_isIdempotentElem_of_commute hq hqP
