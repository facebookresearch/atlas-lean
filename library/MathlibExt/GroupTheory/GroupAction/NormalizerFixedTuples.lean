/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

/-!
# Normalizers on fixed tuples

For a multiply transitive action, transitivity of a normalizer on tuples of fixed points is
characterized by conjugacy inside a tuple stabilizer.
-/

open scoped Pointwise
open ConjAct Subgroup

namespace MulAction

variable {G X : Type*} [Group G] [MulAction G X] {k : ℕ}

/-- Suppose `G` acts transitively on ordered tuples of `k` distinct points of `X`, and `H`
lies in the stabilizer `K` of one such tuple `a`. The normalizer of `H` acts transitively on
the ordered tuples of `k` distinct `H`-fixed points if and only if every `G`-conjugate of `H`
contained in `K` is conjugate to `H` by an element of `K`. This includes the empty tuple.

Source: J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163,
Springer, 1996, ISBN 978-0-387-94599-6. -/
public theorem normalizer_transitive_on_fixed_tuples_iff [IsMultiplyPretransitive G X k]
    (a : Fin k ↪ X) {H : Subgroup G} (ha : H ≤ stabilizer G a) :
    (∀ x y : Fin k ↪ X, (∀ i, x i ∈ fixedPoints H X) → (∀ i, y i ∈ fixedPoints H X) →
      ∃ n ∈ normalizer (H : Set G), n • x = y) ↔
    ∀ g : G, toConjAct g • H ≤ stabilizer G a →
      ∃ u ∈ stabilizer G a, toConjAct u • H = toConjAct g • H := by
  have fixed (x : Fin k ↪ X) : (∀ i, x i ∈ fixedPoints H X) ↔ H ≤ stabilizer G x := by
    constructor
    · intro hx h hh
      rw [mem_stabilizer_iff]
      ext i
      exact mem_fixedPoints.mp (hx i) ⟨h, hh⟩
    · intro hx i
      rw [mem_fixedPoints]
      intro h
      exact DFunLike.congr_fun (mem_stabilizer_iff.mp (hx h.property)) i
  have transport (g : G) : toConjAct g • H ≤ stabilizer G a ↔ H ≤ stabilizer G (g⁻¹ • a) := by
    rw [pointwise_smul_subset_iff, ← toConjAct_inv, stabilizer_smul_eq_stabilizer_map_conj]
    rfl
  constructor
  · intro trans g hg
    obtain ⟨n, hn, hna⟩ := trans a (g⁻¹ • a) ((fixed a).mpr ha)
      ((fixed _).mpr ((transport g).mp hg))
    refine ⟨g * n, mem_stabilizer_iff.mpr ?_, ?_⟩
    · rw [mul_smul, hna, smul_inv_smul]
    · rw [toConjAct_mul, mul_smul, conjAct_pointwise_smul_eq_self hn]
  · intro conj x y hx hy
    -- Correct a transporter from the base tuple by a member of its stabilizer.
    have reach (z : Fin k ↪ X) (hz : ∀ i, z i ∈ fixedPoints H X) :
        ∃ n ∈ normalizer (H : Set G), n • a = z := by
      obtain ⟨g, hg⟩ := exists_smul_eq G z a
      have hga : g⁻¹ • a = z := inv_smul_eq_iff.mpr hg.symm
      obtain ⟨u, hu, he⟩ := conj g ((transport g).mpr (hga.symm ▸ (fixed z).mp hz))
      refine ⟨g⁻¹ * u, conjAct_pointwise_smul_iff.mp ?_, ?_⟩
      · rw [toConjAct_mul, toConjAct_inv, mul_smul, he, inv_smul_smul]
      · rw [mul_smul, mem_stabilizer_iff.mp hu, hga]
    obtain ⟨m, hm, hmx⟩ := reach x hx
    obtain ⟨n, hn, hny⟩ := reach y hy
    exact ⟨n * m⁻¹, mul_mem hn (inv_mem hm), by rw [← hmx, mul_smul, inv_smul_smul, hny]⟩

end MulAction
