/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SparseTransportCellAuditDistance
import Mathlib.Tactic

open InformationTheory

-- A six-cell cycle suffices even though no unrestricted two-by-two rectangle is available.
private def A : Finset (Fin 3 × Fin 3) := {(0,0),(1,1),(2,2)}
private def B : Finset (Fin 3 × Fin 3) := {(1,0),(2,1),(0,2)}

example : ∃ p q : Fin 3 → Fin 3 → ℤ,(∀ i j,0 ≤ p i j) ∧ (∀ i j,0 ≤ q i j) ∧
    q 0 0 < p 0 0 ∧ (∀ i,(∑ j,p i j)=∑ j,q i j) ∧ (∀ j,(∑ i,p i j)=∑ i,q i j) ∧
    (∀ i j,(i,j)∉A∪B → p i j=q i j) := by
  have h := sparse_transport_cell_audit_distance (0 : Fin 3) (0 : Fin 3) 3
    (↑(A∪B) : Set (Fin 3 × Fin 3))
  have e := h.1.mpr ⟨A,B,by decide,by decide,by decide,fun c h => h,by decide,by
    apply Relation.ReflTransGen.tail (b:=Sum.inr (2 : Fin 3)); swap; · decide
    apply Relation.ReflTransGen.tail (b:=Sum.inl (2 : Fin 3)); swap; · decide
    apply Relation.ReflTransGen.tail (b:=Sum.inr (1 : Fin 3)); swap; · decide
    apply Relation.ReflTransGen.tail (b:=Sum.inl (1 : Fin 3)); swap; · decide
    exact Relation.ReflTransGen.single (by decide)⟩
  obtain ⟨p,q,p0,q0,mark,row,col,fix⟩ := e; exact ⟨p,q,p0.1,q0.1,mark,row,col,fix⟩
