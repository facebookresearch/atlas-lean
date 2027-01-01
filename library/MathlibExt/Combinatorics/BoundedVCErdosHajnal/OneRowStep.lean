/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.BoundedVCErdosHajnal.LargePartner

/-!
# The one-row sparsification step

A vertex mixed on many blocks yields a smaller forbidden pattern in the index table. A large
homogeneous subset of that table makes the block union more restricted. If no vertex mixes
many blocks, one block instead has a nearly spanning monochromatically attached partner.
-/

namespace MathlibExt.Combinatorics.PureBlocks

open Finset

/-- Integer-exponent Erdős–Hajnal bound for symmetric Boolean tables omitting `H`: some
homogeneous set has cardinality whose `a`th power is at least the order of the table. -/
@[expose] public def PatternEH {I J : Type*} (H : I → J → Bool) (a : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (R : V → V → Bool), (∀ x y, R x y = R y x) → ¬ BiCopy H R →
    ∃ S : Finset V, ∃ c, Hom R c S ∧ Fintype.card V ≤ S.card ^ a

/-- Suppose deleting the first row of `H` gives a pattern with Erdős–Hajnal exponent `a > 0`
in reciprocal form. Take `z, q > 0` and a blockade length `k ≥ 2` with `z ≤ k`, `2q ≤ k`,
`card J < k`, and `z * (2 * q) ^ a ≤ k`. A symmetric `n`-vertex table omitting `H` and restricted
at denominator `z` either has a subset restricted at denominator `q`, or a monochromatic pair
in the original restricted color. The subset or the first member of the pair has size at least
`n/k^b` for a constant `b ≥ 1`; the second member of the pair omits at most `3n/z` vertices. -/
public theorem one_row_step {J : Type} [Fintype J] {m a : ℕ} (H : Fin (m + 1) → J → Bool)
    (ih : PatternEH (fun i : Fin m => H i.succ) a) (ha : 0 < a) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ {V : Type} [Fintype V] (R : V → V → Bool), (∀ x y, R x y = R y x) →
    ¬ BiCopy H R → ∀ (c : Bool) (z q k : ℕ), Restricted R c z univ → 0 < z → 0 < q →
      2 ≤ k → z ≤ k → 2 * q ≤ k → Fintype.card J < k → z * (2 * q) ^ a ≤ k →
      (∃ S : Finset V, ∃ c', Restricted R c' q S ∧ Fintype.card V ≤ S.card * k ^ b) ∨
      ∃ A B : Finset V, Disjoint A B ∧ (∀ x ∈ A, ∀ y ∈ B, R x y = c) ∧
        Fintype.card V ≤ A.card * k ^ b ∧ z * (Fintype.card V - B.card) ≤ 3 * Fintype.card V := by
  classical
  let d := Fintype.card (Fin (m + 1)) + Fintype.card J * (Fintype.card (Fin (m + 1)) + 1)
  let b := labelExponent d + 7
  refine ⟨b, by dsimp [b]; omega, ?_⟩
  intro V inst R sym hf c z q k hr hz hq hk zk qk jk hpow
  by_cases hn : k ^ b ≤ Fintype.card V
  swap
  · left
    by_cases hv : Nonempty V
    · obtain ⟨v⟩ := hv
      refine ⟨{v}, R v v, ?_, by simpa using (lt_of_not_ge hn).le⟩
      intro x hx
      obtain rfl := mem_singleton.mp hx
      simp [filter_singleton]
    · exact ⟨∅, c, by simp [Restricted],
        by simp [Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hv)]⟩
  obtain ⟨B, w, hwidth, hupper, hw, dis, pur⟩ :=
    blockade_of_vcDim R sym (vcDim_of_no_biCopy H R sym hf) hk hn
  obtain ⟨P, ps, hP⟩ := exists_palette B pur
  have wp : 0 < w := by
    have npos := (Nat.pow_pos (by omega : 0 < k) (n := b)).trans_le hn
    by_contra! e
    simp [Nat.eq_zero_of_le_zero e] at hwidth
    omega
  have bn i : (B i).Nonempty := card_pos.mp ((hw i) ▸ wp)
  let U := univ.biUnion B
  let M (v : V) := univ.filter fun i => Mixed R v (B i)
  by_cases hrich : ∃ v ∉ U, k ≤ z * (M v).card
  · obtain ⟨v, hv, rich⟩ := hrich
    let P' (i j : M v) := P i j
    have free : ¬ BiCopy (fun i : Fin m => H i.succ) P' := fun h => hf (lift_mixed H R sym P'
      (fun i j => ps i j) (fun i : M v => B i) (fun i => bn i)
      (fun i j ne => dis i j (fun e => ne (Subtype.ext e))) v
      (fun i e => hv (mem_biUnion.mpr ⟨i, mem_univ _, e⟩))
      (fun i => (mem_filter.mp i.property).2) jk
      (fun i j ne => hP i j (fun e => ne (Subtype.ext e))) h)
    obtain ⟨I, col, hom, big⟩ := ih P' (fun i j => ps i j) free
    let e := Function.Embedding.subtype (· ∈ M v)
    let A := I.map e
    have hI : 2 * q ≤ I.card := by
      rw [Fintype.card_coe] at big
      have le := Nat.le_of_mul_le_mul_left (hpow.trans rich) hz
      exact (Nat.pow_le_pow_iff_left ha.ne').mp (le.trans big)
    have hA : Hom P col A := by
      rintro _ hx _ hy ne
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
      exact hom i hi j hj (fun eq => ne (congrArg e eq))
    have size : 2 * q ≤ A.card := by simpa [A] using hI
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < A.card by omega)
    exact Or.inl ⟨A.biUnion B, col, restricted_union B dis hw P hP A hA qk size,
      hwidth.trans (Nat.mul_le_mul_right _ ((hw i) ▸ card_le_card (subset_biUnion_of_mem B hi)))⟩
  · have small : z * U.card ≤ Fintype.card V := by
      have dB : ((univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint B := fun i _ j _ => dis i j
      simp only [U, card_biUnion dB, hw, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      rw [pow_two] at hupper
      simpa only [← mul_assoc] using
        (Nat.mul_le_mul_right w (Nat.mul_le_mul_right k zk)).trans hupper
    obtain ⟨i, T, hdis, hcross, ht⟩ := large_partner R sym (by omega : 0 < k) hr B bn small
      (fun v hv => ⟨M v, fun j => by simp [M], le_of_lt (lt_of_not_ge fun e => hrich ⟨v, hv, e⟩)⟩)
    exact Or.inr ⟨B i, T, hdis, hcross, (hw i).symm ▸ hwidth, ht⟩

end MathlibExt.Combinatorics.PureBlocks
