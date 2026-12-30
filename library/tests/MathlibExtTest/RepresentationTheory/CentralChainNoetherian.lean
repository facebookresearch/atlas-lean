/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Finsupp.Supported
import MathlibExt.RepresentationTheory.CentralChainNoetherian

/-!
# Tests for finitely generated representations of groups with a central chain
-/

namespace MathlibExtTest.RepresentationTheory.CentralChainNoetherian

open MathlibExt.GroupTheory MathlibExt.RepresentationTheory

private theorem leftRegular_generated (Q : Type*) [Group Q] :
    ⨆ g : Q, (Submodule.span ℤ {(MonoidAlgebra.single 1 1 : MonoidAlgebra ℤ Q)}).map
      (Representation.leftRegular ℤ Q g) = ⊤ := by
  refine eq_top_iff.mpr fun f _ ↦ ?_
  induction f using MonoidAlgebra.induction_linear with
  | zero => exact zero_mem _
  | add f g hf hg => exact add_mem (hf trivial) (hg trivial)
  | single q r =>
    refine Submodule.mem_iSup_of_mem q ⟨r • MonoidAlgebra.single 1 1,
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), ?_⟩
    rw [map_smul, Representation.ofMulAction_single]
    simp

-- The integral group ring of a finitely generated nilpotent group has the ascending chain condition
-- on subrepresentations.
example (Q : Type*) [Group Q] [Group.FG Q] [Group.IsNilpotent Q] :
    WellFoundedGT (Subrepresentation (Representation.leftRegular ℤ Q)) := by
  obtain ⟨n, hn⟩ := exists_centralChain_bot Q
  exact wellFoundedGT_subrepresentation_of_centralChain hn
    (fun k hk ↦ by rw [Subgroup.mem_bot.mp hk, map_one]) (Submodule.fg_span_singleton _)
    (leftRegular_generated Q)

-- The generation hypothesis cannot be dropped: the trivial group acting on a free abelian group of
-- infinite rank does not have the ascending chain condition on subrepresentations.
example : ¬ WellFoundedGT (Subrepresentation (1 : Representation ℤ Unit (ℕ →₀ ℤ))) := by
  intro h
  let N : ℕ →o Subrepresentation (1 : Representation ℤ Unit (ℕ →₀ ℤ)) :=
    { toFun n := ⟨Finsupp.supported ℤ ℤ (Set.Iio n), fun _ _ hv ↦ hv⟩
      monotone' m n hmn := Finsupp.supported_mono (Set.Iio_subset_Iio hmn) }
  obtain ⟨n, hn⟩ := wellFoundedGT_iff_monotone_chain_condition.mp h N
  have hmem : (Finsupp.single n 1 : ℕ →₀ ℤ) ∈ Finsupp.supported ℤ ℤ (Set.Iio (n + 1)) :=
    Finsupp.single_mem_supported ℤ 1 n.lt_succ_self
  have hmem' : (Finsupp.single n 1 : ℕ →₀ ℤ) ∈ Finsupp.supported ℤ ℤ (Set.Iio n) :=
    (congrArg Subrepresentation.toSubmodule (hn (n + 1) n.le_succ)).ge hmem
  have hn' : n ∈ Set.Iio n := (Finsupp.mem_supported ℤ _).mp hmem' (by simp)
  exact lt_irrefl n hn'

-- For almost all primes the powers of the prime separate the points of the group ring.
example (Q : Type*) [Group Q] [Group.FG Q] [Group.IsNilpotent Q] :
    ∃ g : ℤ, g ≠ 0 ∧ ∀ p : ℤ, Prime p → ¬ p ∣ g → ∀ v : MonoidAlgebra ℤ Q,
      (∀ k : ℕ, ∃ w, v = p ^ k • w) → v = 0 := by
  obtain ⟨n, hn⟩ := exists_centralChain_bot Q
  obtain ⟨g, hg₀, hg⟩ := exists_separating_of_centralChain hn (ρ := Representation.leftRegular ℤ Q)
    (fun k hk ↦ by rw [Subgroup.mem_bot.mp hk, map_one]) (Submodule.fg_span_singleton _)
    (leftRegular_generated Q)
  refine ⟨g, hg₀, fun p hp hpg v hv ↦ ?_⟩
  obtain ⟨t, ht₀, ht⟩ :=
    (hg p hp.ne_zero ((Prime.coprime_iff_not_dvd hp).mpr hpg) hp.not_isUnit).2 v hv
  ext q
  have h : t * v.coeff q = 0 := congrArg (fun f : MonoidAlgebra ℤ Q ↦ f.coeff q) ht
  exact (mul_eq_zero.mp h).resolve_left ht₀

-- In a torsion module a nonzero vector can be divisible by all powers of a prime, so in general the
-- conclusion must allow torsion vectors.
example (k : ℕ) (v : ZMod 6) : ∃ w, v = (5 : ℤ) ^ k • w := by
  refine ⟨5 ^ k * v, ?_⟩
  have h : (5 : ZMod 6) * 5 = 1 := by decide
  rw [zsmul_eq_mul]
  push_cast
  rw [← mul_assoc, ← mul_pow, h, one_pow, one_mul]

end MathlibExtTest.RepresentationTheory.CentralChainNoetherian
