/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.BoundedVCErdosHajnal.PatternUnion
public import MathlibExt.Combinatorics.BoundedVCErdosHajnal.Bigraph

/-!
# A linear-size restricted subset at every fixed accuracy

A fixed-accuracy pure blockade, followed by finite Ramsey on its index set, gives a restricted
subset whose size is a constant fraction of the ground set. No general regularity lemma is needed.
-/

namespace MathlibExt.Combinatorics.PureBlocks

open Finset

/-- Fix the two sides of an excluded bipartite pattern and a denominator `q ≥ 1`. There is a
constant `M ≥ 1` such that every symmetric pattern-free table on `n` points has a set of size
at least `n/M` on which each row differs from a single common color in at most a `1/q`
fraction of its entries. -/
public theorem fixed_restricted {I J : Type*} [Finite I] [Finite J] (H : I → J → Bool)
    (q : ℕ) (hq : 0 < q) : ∃ M : ℕ, 0 < M ∧ ∀ {V : Type*} [Fintype V] (R : V → V → Bool),
      (∀ x y, R x y = R y x) → ¬ BiCopy H R → ∃ S : Finset V, ∃ c, Restricted R c q S ∧
        Fintype.card V ≤ S.card * M := by
  let instI : Fintype I := Fintype.ofFinite I
  let instJ : Fintype J := Fintype.ofFinite J
  obtain ⟨k, hlarge, hram⟩ := ramsey_table (2 * q) (2 * q)
  let d := Fintype.card I + Fintype.card J * (Fintype.card I + 1)
  let M := k ^ (labelExponent d + 7)
  have hk : 2 ≤ k := by omega
  refine ⟨M, Nat.pow_pos (by omega), ?_⟩
  intro V _ R sym hfree
  classical
  by_cases hn : M ≤ Fintype.card V
  · obtain ⟨B, w, hwidth, _, hw, dis, pur⟩ :=
      blockade_of_vcDim R sym (vcDim_of_no_biCopy H R sym hfree) hk hn
    obtain ⟨P, ps, hP⟩ := exists_palette B pur
    obtain ⟨A, ha, c, hA⟩ := hram P ps
    refine ⟨A.biUnion B, c, restricted_union B dis hw P hP A hA hlarge ha.ge, ?_⟩
    have ne := card_pos.mp (show 0 < A.card by omega)
    obtain ⟨i, hi⟩ := ne
    exact hwidth.trans (Nat.mul_le_mul_right M ((hw i) ▸ card_le_card (subset_biUnion_of_mem B hi)))
  · by_cases hv : Nonempty V
    · obtain ⟨x⟩ := hv
      refine ⟨{x}, R x x, ?_, by simpa using (le_of_not_ge hn)⟩
      intro y hy
      obtain rfl := mem_singleton.mp hy
      simp [Finset.filter_singleton]
    · refine ⟨∅, false, by simp [Restricted], ?_⟩
      simp [Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hv)]

end MathlibExt.Combinatorics.PureBlocks
