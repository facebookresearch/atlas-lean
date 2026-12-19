/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Matrix.Freivalds.Basic
public import MathlibExt.Combinatorics.FiniteField.SmallBias
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Field.ZMod

@[expose] public section

namespace Cslib.Algorithms.Lean.Matrix

open Finset
open scoped BigOperators

open _root_.Matrix
open scoped Matrix

/-- **Short-seed matrix verification.** To check three $n$-by-$n$ binary matrices, take a
field of size $2^s$ with $s=\lceil\log_2(16n)\rceil$ and a binary linear encoding of its
elements. Use two independent uniform field elements $a,b$ to generate seed coordinate $j$
by taking the binary inner product of the encodings of $a^j$ and $b$. A correct product always
passes; for an incorrect product, at most $17/32$ of the field pairs pass. After the seed is
formed, the matrix checks use $3n^2$ additions and $3n^2$ multiplications in the binary field.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §6.6, Exercise 6.25(b), p. 166, using §6.3, Theorem 6.30, p. 153.
The exercise asks for error at most $2/3$. The stronger count and the separate
matrix-phase accounting use the zero-based field-power sampler. -/
theorem small_seed_matrix_product_check {n : ℕ} {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (bits : F ≃ₗ[ZMod 2] (Fin (Nat.clog 2 (16 * n)) → ZMod 2))
    (A B C : _root_.Vector (_root_.Vector (ZMod 2) n) n) :
    let r := fun (u : F × F) (i : Fin n) => dotProduct (bits (u.1^i.val)) (bits u.2)
    let run := fun u => freivaldsTrial A B C (r u)
    (∀ u, (run u).time = (3*n^2,3*n^2)) ∧
      (freivaldsMatrix A * freivaldsMatrix B = freivaldsMatrix C → ∀ u, (run u).ret = true) ∧
      (freivaldsMatrix A * freivaldsMatrix B ≠ freivaldsMatrix C →
        32 * (univ.filter fun u : F × F => (run u).ret = true).card ≤ 17 * Fintype.card F ^ 2) := by
  classical
  intro r run
  refine ⟨fun u => freivaldsTrial_time ..,fun h u => freivaldsTrial_complete _ _ _ h _,?_⟩
  intro wrong
  let D := freivaldsMatrix A * freivaldsMatrix B - freivaldsMatrix C
  obtain ⟨i,j,ne⟩ : ∃ i j, D i j ≠ 0 := by
    by_contra! zero; exact wrong (sub_eq_zero.mp (show D = 0 from funext fun i => funext (zero i)))
  let V := univ.filter fun j => D i j = 1
  have nonempty : V.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,
    (by decide : ∀ b : ZMod 2, b ≠ 0 → b = 1) _ ne⟩⟩
  have bound := FiniteField.odd_dotProduct_power_count_of_sixteen_mul_le bits
    (Nat.le_pow_clog (by decide) (16 * n)) V nonempty
  have sub : (univ.filter (fun u : F × F => Odd (V.filter (fun j => r u j = 1)).card)) ⊆
      univ.filter (fun u : F × F => ¬(run u).ret = true) := by
    intro u hu; apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩; intro yes
    have z := congrFun ((freivaldsTrial_accept_discrepancy_iff A B C _).mp yes) i
    have eq : D.mulVec (r u) i = ∑ j ∈ V, r u j := by
      rw [_root_.Matrix.mulVec_apply_eq_sum,sum_filter]; apply sum_congr rfl; intro j _
      rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (D i j) with e|e <;> simp [e]
    change D.mulVec (r u) i = 0 at z; rw [eq] at z
    have odd := (mem_filter.mp hu).2.natCast_zmod_two
    rw [natCast_card_filter] at odd
    have cast (j) : (if r u j = 1 then (1 : ZMod 2) else 0) = r u j :=
      (by decide : ∀ c : ZMod 2, (if c = 1 then 1 else 0) = c) _
    simp only [cast,z] at odd; contradiction
  have le := card_le_card sub
  have total := card_filter_add_card_filter_not (s := (univ : Finset (F × F)))
    (fun u => (run u).ret = true)
  simp only [card_univ,Fintype.card_prod, ← sq] at total
  change 15 * Fintype.card F ^ 2 ≤ 32 * (univ.filter
    (fun u : F × F => Odd (V.filter (fun j => r u j = 1)).card)).card at bound
  omega

end Cslib.Algorithms.Lean.Matrix
