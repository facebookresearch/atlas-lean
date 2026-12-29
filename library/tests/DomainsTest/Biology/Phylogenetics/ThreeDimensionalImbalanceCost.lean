/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.ThreeDimensionalImbalanceCost
import all Domains.Biology.Phylogenetics.ThreeDimensionalImbalanceCost

/-! # Tests for the pointer-machine layout of the node statistics of rooted 3D trees

* For the rooted 3D tree on `Fin 2` with the leaf `0` at the first unit vector, the root `1` at
  the origin and the edge weight $2$, the enumeration `0, 1` lists every vertex after all its
  descendants. With no working fields or registers, its input has two records and pointer
  register $0$ points to record $0$. Record $0$ points to record $1$ as its parent and as its next
  record, and holds the weight $2$ and the first coordinate $1$. Record $1$ has null parent and
  next pointers.
* For a rooted 3D tree with a single vertex, every enumeration and every configuration of every
  machine `signature k` hold the outputs.
-/

public section

namespace DomainsTest.Biology.Phylogenetics.ThreeDimensionalImbalanceCost

open Domains.Biology.Phylogenetics.ThreeDimensionalImbalance
open Domains.Biology.Phylogenetics.ThreeDimensionalImbalance.Cost

/-- The rooted 3D tree on `Fin 2` with root `1` at the origin and the leaf `0` at the first unit
vector, joined by an edge of weight $2$. -/
noncomputable def stick : RootedTree3D (Fin 2) where
  root := 1
  parent _ := 1
  parent_root := rfl
  exists_iterate_parent_eq_root _ := ⟨1, rfl⟩
  pos v := if v = 0 then EuclideanSpace.single 0 1 else 0
  weight _ := 2

/-- The enumeration `0, 1` of the vertices of `stick`. -/
def stickOrder : Fin 2 ≃ Fin (Fintype.card (Fin 2)) := finCongr (Fintype.card_fin 2).symm

/-- The enumeration `0, 1` lists every vertex of `stick` after all its descendants. -/
theorem stick_isDescendantsFirst : IsDescendantsFirst stick stickOrder := by
  intro u v huv
  obtain ⟨n, hn⟩ := stick.mem_descendants.1 huv
  rcases n with _ | n
  · simp only [Function.iterate_zero, id] at hn
    rw [hn]
  · have hv : v = 1 := by
      rw [← hn, Function.iterate_succ_apply']
      rfl
    subst hv
    show (stickOrder u : ℕ) ≤ (stickOrder 1 : ℕ)
    simp only [stickOrder, finCongr_apply, Fin.val_cast]
    omega

/-- The input records of `stick` in the order `0, 1`, with no working fields or registers: two
records, pointer register $0$ at record $0$, record $0$ pointing to record $1$ as its parent and
as its next record and holding the weight $2$ and the first coordinate $1$, and record $1$ with
null parent and next pointers. -/
theorem stick_input :
    (input 0 stick stickOrder).size = 2 ∧
      (input 0 stick stickOrder).ptrReg (0 : Fin 1) = some 0 ∧
      (input 0 stick stickOrder).ptrField 0 (Sum.inl .parent : VertexPtr ⊕ Fin 0) = some 1 ∧
      (input 0 stick stickOrder).ptrField 0 (Sum.inl .next : VertexPtr ⊕ Fin 0) = some 1 ∧
      (input 0 stick stickOrder).scalarField 0 (Sum.inl .weight : VertexScalar ⊕ Fin 0) =
        (2 : ℝ) ∧
      (input 0 stick stickOrder).scalarField 0 (Sum.inl (.coord 0) : VertexScalar ⊕ Fin 0) =
        (1 : ℝ) ∧
      (input 0 stick stickOrder).ptrField 1 (Sum.inl .parent : VertexPtr ⊕ Fin 0) = none ∧
      (input 0 stick stickOrder).ptrField 1 (Sum.inl .next : VertexPtr ⊕ Fin 0) = none := by
  refine ⟨by simp [input], by simp [input], ?_, by simp [input], ?_, ?_, ?_, by simp [input]⟩
  · simp [input, stick, stickOrder]
  · simp [input, stick]
  · simp [input, stick, stickOrder]
  · simp [input, stick, stickOrder]

/-- For a rooted 3D tree with a single vertex, every enumeration and every configuration of every
machine `signature k` hold the outputs. -/
theorem outputs_of_subsingleton {V : Type*} [Fintype V] [DecidableEq V] [Subsingleton V]
    (T : RootedTree3D V) (e : V ≃ Fin (Fintype.card V)) {k : ℕ}
    (c : Cslib.Computability.Machines.PointerMachine.Config (signature k)) : Outputs T e c :=
  fun v hv => absurd (Subsingleton.elim v T.root) hv

end DomainsTest.Biology.Phylogenetics.ThreeDimensionalImbalanceCost
