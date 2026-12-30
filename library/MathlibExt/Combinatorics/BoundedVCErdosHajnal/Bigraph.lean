/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.BoundedVCErdosHajnal.PureBlockade
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Bipartite patterns and neighborhood shattering

A bipartite pattern constrains only cross pairs; edges within its two sides play no role.
Shattering enough coordinates forces a copy in which both sides have distinct vertices.
-/

namespace MathlibExt.Combinatorics.PureBlocks

open Finset

/-- Two disjoint injections realize a bipartite Boolean pattern if all cross entries agree. -/
@[expose] public def BiCopy {I J V : Type*} (H : I → J → Bool) (R : V → V → Bool) : Prop :=
  ∃ (f : I ↪ V) (g : J ↪ V), (∀ i j, f i ≠ g j) ∧ ∀ i j, R (f i) (g j) = H i j

/-- A pattern excluded in a symmetric relation bounds its neighborhood VC-dimension in terms of
the two side sizes. Extra coordinates provide distinct witnesses outside the first side. -/
public theorem vcDim_of_no_biCopy {I J V : Type*} [Fintype I] [Fintype J] [Fintype V]
    [DecidableEq V] (H : I → J → Bool) (R : V → V → Bool) (sym : ∀ x y, R x y = R y x)
    (hf : ¬ BiCopy H R) :
    (univ.image (row R)).vcDim ≤ Fintype.card I + Fintype.card J * (Fintype.card I + 1) := by
  classical
  apply Finset.sup_le
  intro S hS
  by_contra! hn
  apply hf
  let Z := I ⊕ (J × Fin (Fintype.card I + 1))
  have hz : Fintype.card Z ≤ Fintype.card S := by simpa [Z] using hn.le
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le hz
  let e : Z ↪ V := u.trans (Function.Embedding.subtype (· ∈ S))
  let f : I ↪ V := Function.Embedding.inl.trans e
  have realize (P : Z → Prop) : ∃ y, ∀ z, R y (e z) = true ↔ P z := by
    obtain ⟨A, hA, h⟩ := mem_shatterer.mp hS (filter_subset (fun x => ∃ z, e z = x ∧ P z) S)
    obtain ⟨y, _, rfl⟩ := mem_image.mp hA
    refine ⟨y, fun z => ?_⟩
    have hs : e z ∈ S := (u z).property
    simpa [row, hs, e.injective.eq_iff] using Finset.ext_iff.mp h (e z)
  let K := J × Fin (Fintype.card I + 1)
  let P (t : K) : Z → Prop := Sum.elim (fun i => H i t.1 = true) (· = t)
  choose y hy using fun t => realize (P t)
  have inj : Function.Injective y := by
    intro a b eq
    have ha := (hy a (.inr a)).mpr rfl
    rw [eq] at ha
    exact (hy b (.inr a)).mp ha
  have pick (j : J) : ∃ t : Fin (Fintype.card I + 1), ∀ i, f i ≠ y (j, t) := by
    by_contra! h
    choose v hv using h
    have hi : Function.Injective v := fun a b eq => by
      have e' : y (j, a) = y (j, b) := (hv a).symm.trans (eq ▸ hv b)
      exact congrArg Prod.snd (inj e')
    have hcard := Fintype.card_le_of_injective v hi
    simp at hcard
  choose t ht using pick
  let g : J ↪ V := ⟨fun j => y (j, t j), fun _ _ eq => congrArg Prod.fst (inj eq)⟩
  refine ⟨f, g, fun i j => ht j i, fun i j => ?_⟩
  rw [sym]
  exact Bool.eq_iff_iff.mpr (hy (j, t j) (.inl i))

/-- If a finite symmetric host relation contains a bi-induced copy of the membership table, its
neighborhood VC-dimension is at least the cardinality of the table's element side. -/
public theorem card_le_vcDim_of_membership {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V]
    [DecidableEq V] {R : V → V → Bool} (sym : ∀ x y, R x y = R y x)
    (h : BiCopy (fun (i : I) (s : Finset I) => decide (i ∈ s)) R) :
    Fintype.card I ≤ (univ.image (row R)).vcDim := by
  classical
  obtain ⟨f, g, _, h⟩ := h
  let A := univ.map f
  have sh : (univ.image (row R)).Shatters A := by
    intro U hu
    let s := univ.filter fun i => f i ∈ U
    refine ⟨row R (g s), mem_image_of_mem _ (mem_univ _), ?_⟩
    ext x
    by_cases hx : x ∈ A
    · obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      simp [hx, row, sym (g s) _, h, s]
    · have hn : x ∉ U := fun e => hx (hu e)
      simp [hx, hn]
  simpa [A] using sh.card_le_vcDim

end MathlibExt.Combinatorics.PureBlocks
