/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Coordinate retrieval with translated addresses

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.6, pp. 272–273. Vadhan formulates replicated private retrieval with
request-independent single-server query laws. The sufficiency direction with linear tables and the
uniform query laws follow the Hadamard-code local corrector of §7.5.1 (proof of Proposition 7.40,
Algorithm 7.41, p. 244), which Problem 7.6 turns into replicated retrieval; the necessity direction,
for linearly dependent offsets and possibly nonlinear tables, was not found in this book.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.PrivateOffsetRetrievalRank
open Finset
variable {I Q : Type*} [Finite I] [AddCommGroup Q] [Module (ZMod 2) Q]

/-- **Translated-query correctness for one binary database.** Both servers use the
same answer table $f$. The address pair for request $i$ is $(q,q+v_i)$. Differencing
the two reported bits must give the desired entry for every possible first address.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.6, pp. 272–273. Vadhan describes replies to nonadaptive queries in replicated
retrieval. This predicate restricts the queries and the answer rule. -/
def works (v : I → Q) (data : I → ZMod 2) (f : Q → ZMod 2) :=
  ∀ i q,f (q+v i)=f q+data i

/-- **Exact rank criterion for retrieval by offset differences.** In a finite
binary query vector space, the ability to encode every finite binary database in a
common answer table, without assuming table linearity, is equivalent to linear
independence of all requested address offsets. Whenever possible, a linear answer table
works for each database. Translating a uniform query preserves each address marginal,
so a server observing only its own address sees no dependence on the requested index.
No lower bound for protocols outside this two-query model is asserted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.6, pp. 272–273. Vadhan asks about retrieval from replicated databases with
individually private queries. The sufficiency direction with linear tables and the uniform query
laws follow the Hadamard-code local corrector of §7.5.1 (proof of Proposition 7.40, Algorithm 7.41,
p. 244), which Problem 7.6 turns into replicated retrieval; the necessity direction, for linearly
dependent offsets and possibly nonlinear tables, was not found in this book.
-/
theorem criterion [Fintype Q] [DecidableEq Q] (v : I → Q) :
    (∀ i (A : Finset Q),#{q | q+v i ∈ A}=A.card) ∧
      ((∀ data : I → ZMod 2,∃ f,works v data f) ↔ LinearIndependent (ZMod 2) v) ∧
      (LinearIndependent (ZMod 2) v → ∀ data : I → ZMod 2,
        ∃ f : Q →ₗ[ZMod 2] ZMod 2,works v data f) := by
  classical
  let _ := Fintype.ofFinite I
  have privacy i (A : Finset Q) : #{q | q+v i ∈ A}=A.card := by
    let e := Equiv.addRight (v i)
    have eq : univ.filter (fun q ↦ q+v i ∈ A)=A.map e.symm.toEmbedding := by
      ext q; simp [e]
    rw [eq,card_map]
  let T := Fintype.linearCombination (ZMod 2) v
  have unit i : T (Pi.single i 1)=v i := by simp [T,Fintype.linearCombination_apply,Pi.single_apply]
  have tables (ind : LinearIndependent (ZMod 2) v) (data : I → ZMod 2) :
      ∃ f : Q →ₗ[ZMod 2] ZMod 2,works v data f := by
    have inj : Function.Injective T :=
      linearIndependent_iff_injective_fintypeLinearCombination.mp ind
    obtain ⟨L,inv⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
    let d := Fintype.linearCombination (ZMod 2) data
    refine ⟨d.comp L,?_⟩; intro i q; rw [map_add]
    suffices L (v i)=Pi.single i 1 by simp [this,d,Fintype.linearCombination_apply,Pi.single_apply]
    rw [← unit]; exact LinearMap.congr_fun inv _
  refine ⟨privacy,⟨?_,fun h data ↦ by obtain ⟨f,ok⟩ := tables h data; exact ⟨f,ok⟩⟩,tables⟩
  intro all; rw [Fintype.linearIndependent_iff]; intro c zero i
  let data : I → ZMod 2 := Pi.single i 1; obtain ⟨f,ok⟩ := all data
  have step j q : f (q+c j • v j)=f q+c j*data j := by
    have val : c j=0 ∨ c j=1 := by
      have z := ZMod.natCast_zmod_val (c j); have h := (c j).val_lt
      have cases : (c j).val=0 ∨ (c j).val=1 := by omega
      rcases cases with e|e <;> simp [e] at z <;> tauto
    rcases val with h|h
    · simp [h]
    · simpa only [h,one_smul,one_mul] using ok j q
  have sum (S : Finset I) q : f (q+∑ j ∈ S,c j • v j)=f q+∑ j ∈ S,c j*data j := by
    induction S using Finset.induction_on generalizing q with
    | empty => simp
    | @insert j S hj ih =>
      rw [sum_insert hj,sum_insert hj,← add_assoc,ih,step,add_assoc]
  have eq := sum univ 0; rw [zero] at eq; simpa [data,Pi.single_apply] using eq

end MathlibExt.InformationTheory.PrivateOffsetRetrievalRank
