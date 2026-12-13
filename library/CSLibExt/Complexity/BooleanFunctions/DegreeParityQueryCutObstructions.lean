/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Odd residual cuts certify inconsistency of degree-parity requirements -/

@[expose] public section
namespace ParityCut
open Finset

/-- **Toggling an edge toggles both endpoint degree parities.**
The oriented difference is also the sum over the field of two elements, so swapping
the named endpoints has no effect. A loop contributes zero.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, certificates and decision queries, p. 213,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies the Boolean query
model. The incidence column is local. Defined here. -/
noncomputable def incidence {V E : Type*} [DecidableEq V] (l r : E → V) (e : E) : V → ZMod 2 :=
  Pi.single (l e) 1-Pi.single (r e) 1

/-- **Fully inspected cuts of odd residual parity are precisely the negative query obstructions.**
On a finite graph, subtract the degrees of the actual input from its required parities to obtain the
residual. The unqueried edge bits may change arbitrarily, equivalently by arbitrary
binary increments. A cut color is a bit at each vertex. Its residual sum is nonzero
exactly when its selected side has odd residual. A negative certificate using at most $k$
queries exists exactly when such a cut has at most $k$ crossing edges; inspect those edges.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, certificates and decision queries, p. 213,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives decision certificates.
The cut characterization and budget test are local. Proved here. -/
theorem obstruction {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (l r : E → V) (d : V → ZMod 2) :
    let reject := fun P : Finset E => ∀ x : E → ZMod 2,(∑ e ∈ univ \ P,x e • incidence l r e) ≠ d
    let cut := fun c : V → ZMod 2 => univ.filter (fun e => c (l e) ≠ c (r e))
    let odd := fun c : V → ZMod 2 => (∑ v,d v*c v) ≠ 0
    (∀ P,reject P ↔ ∃ c,odd c ∧ cut c ⊆ P) ∧
      ∀ k,(∃ P : Finset E,P.card ≤ k ∧ reject P) ↔ ∃ c,odd c ∧ (cut c).card ≤ k := by
  classical
  intro reject cut odd
  let dot (c : V → ZMod 2) (v : V → ZMod 2) := ∑ i,v i*c i
  have col c e : dot c (incidence l r e)=c (l e)-c (r e) := by
    dsimp [dot,incidence]; simp only [Pi.single_apply,sub_mul,sum_sub_distrib]
    simp [ite_mul]
  have each P : reject P ↔ ∃ c,odd c ∧ cut c ⊆ P := by
    let U := (univ : Finset E) \ P
    let M : (E → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) :=
      ∑ e ∈ U,(LinearMap.proj e).smulRight (incidence l r e)
    have act x : M x=∑ e ∈ U,x e • incidence l r e := by simp [M]
    constructor
    · intro impossible
      have no : d ∉ LinearMap.range M := by
        rintro ⟨x,eq⟩; exact impossible x ((act x).symm.trans eq)
      obtain ⟨φ,bad,kills⟩ := Submodule.exists_dual_map_eq_bot_of_notMem no inferInstance
      let c (j : V) := φ (Pi.single j 1)
      have evalφ (v : V → ZMod 2) : φ v=dot c v := by
        have expand : (∑ j,v j • (Pi.single j 1 : V → ZMod 2))=v := by
          ext i; simp [Finset.sum_apply,Pi.single_apply,mul_ite]
        calc φ v = φ (∑ j,v j • (Pi.single j 1 : V → ZMod 2)) := congrArg _ expand.symm
             _ = _ := by simp [dot,c]
      refine ⟨c,by simpa only [evalφ] using bad,?_⟩; intro e em; by_contra free
      have m : e ∈ U := mem_sdiff.mpr ⟨mem_univ _,free⟩
      have one : M (Pi.single e 1)=incidence l r e := by
        rw [act]; simp [Pi.single_apply,ite_smul,m]
      have zero : φ (incidence l r e) ∈ (LinearMap.range M).map φ :=
        ⟨_,⟨_,one⟩,rfl⟩
      rw [kills,Submodule.mem_bot,evalφ,col] at zero
      exact (mem_filter.mp em).2 (sub_eq_zero.mp zero)
    · rintro ⟨c,bad,closed⟩ x eq; apply bad
      have same e (m : e ∈ U) : c (l e)=c (r e) := by
        by_contra h; exact (mem_sdiff.mp m).2 (closed (mem_filter.mpr ⟨mem_univ _,h⟩))
      change dot c d=0; rw [←eq]; dsimp only [dot]
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      simp_rw [sum_mul]; rw [sum_comm]; apply sum_eq_zero; intro e m
      simp_rw [mul_assoc]; rw [←mul_sum]; change x e*dot c (incidence l r e)=0
      rw [col,same e m,sub_self,mul_zero]
  refine ⟨each,?_⟩; intro k; constructor
  · rintro ⟨P,size,h⟩; obtain ⟨c,bad,sub⟩ := (each _).1 h
    exact ⟨c,bad,(card_le_card sub).trans size⟩
  · rintro ⟨c,bad,size⟩; exact ⟨_,size,(each _).2 ⟨c,bad,Subset.rfl⟩⟩

end ParityCut
