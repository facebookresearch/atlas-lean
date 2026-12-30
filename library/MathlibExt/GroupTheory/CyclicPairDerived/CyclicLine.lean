/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.CyclicPairDerived.PrimeAction
import Mathlib.Tactic

/-!
# A cyclic subgroup preserved by conjugation

Suppose a finite group acts quadratically on an abelian group. On
vectors fixed by the commutators the operators commute. If such a
nonzero vector exists, we can obtain a nonzero vector on which each
operator acts as an integer scalar by successively applying the
differences for the operators that do not yet fix the vector.
-/

open scoped IsMulCommutative commutatorElement

namespace MathlibExt.GroupTheory.CyclicPairDerived

variable {G A : Type*} [Group G] [AddCommGroup A] {ρ : G →* AddMonoid.End A}

private theorem preserve {a : A} (ha : ∀ x ∈ commutatorSet G, ρ x a = a)
    (g x : G) (k : ℤ) (hk : ρ x a = k • a) :
    ρ x (ρ g a - a) = k • (ρ g a - a) := by
  rw [map_sub, ← act_mul, show x * g = g * x * ⁅x⁻¹, g⁻¹⁆ by
    rw [commutatorElement_def]; group, act_mul, ha _ ⟨_, _, rfl⟩, act_mul,
    hk, map_zsmul, smul_sub]

private theorem refine_vector (q : Quadratic ρ)
    (h : ∃ a : A, a ≠ 0 ∧ ∀ x ∈ commutatorSet G, ρ x a = a) (s : Finset G) :
    ∃ a : A, a ≠ 0 ∧ (∀ x ∈ commutatorSet G, ρ x a = a) ∧
      ∀ x ∈ s, ∃ k : ℤ, ρ x a = k • a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨a, ha, hf⟩ := h
    exact ⟨a, ha, hf, by simp⟩
  | @insert g s _ ih =>
    obtain ⟨a, ha, hf, hs⟩ := ih
    by_cases he : ρ g a = a
    · refine ⟨a, ha, hf, ?_⟩
      rw [Finset.forall_mem_insert]
      exact ⟨⟨1, by rw [one_smul, he]⟩, hs⟩
    refine ⟨ρ g a - a, sub_ne_zero.mpr he, ?_, ?_⟩
    · intro x hx
      simpa only [one_smul] using preserve hf g x 1 (by rw [one_smul, hf _ hx])
    · rw [Finset.forall_mem_insert]
      obtain ⟨r, hr⟩ := q g
      refine ⟨⟨r, DFunLike.congr_fun hr a⟩, ?_⟩
      intro x hx
      obtain ⟨k, hk⟩ := hs x hx
      exact ⟨k, preserve hf g x k hk⟩

/-- For a quadratic action of a finite group with a nonzero vector fixed by
all commutators, there is a nonzero vector taken to an integer multiple
of itself by every group element. -/
public theorem Quadratic.common_scalar [Finite G] (q : Quadratic ρ)
    (h : ∃ a : A, a ≠ 0 ∧ ∀ x ∈ commutatorSet G, ρ x a = a) :
    ∃ a : A, a ≠ 0 ∧ ∀ x : G, ∃ k : ℤ, ρ x a = k • a := by
  let := Fintype.ofFinite G
  obtain ⟨a, ha, _, hs⟩ := refine_vector q h Finset.univ
  exact ⟨a, ha, fun x ↦ hs x (Finset.mem_univ _)⟩

/-- A nontrivial normal abelian subgroup killed by a prime in a finite
group satisfying `PairPowers` contains a nontrivial cyclic subgroup
normal in the ambient group. -/
public theorem prime_cyclic [Finite G] (h : PairPowers G)
    (H : Subgroup G) [H.Normal] [IsMulCommutative H] [Nontrivial H]
    {p : ℕ} (hp : p.Prime) (ha : ∀ a : Additive H, (p : ℤ) • a = 0) :
    ∃ K : Subgroup G, K ≤ H ∧ K ≠ ⊥ ∧ K.Normal ∧ IsCyclic K := by
  obtain ⟨a, he, hs⟩ := Quadratic.common_scalar (action_scalar h H) (common_fixed H h hp ha)
  let x : G := a.toMul
  refine ⟨Subgroup.zpowers x, Subgroup.zpowers_le.mpr a.toMul.property,
    Subgroup.zpowers_ne_bot.mpr (fun hx ↦ he (congrArg Additive.ofMul
      (show a.toMul = 1 from Subtype.ext hx))), ?_, inferInstance⟩
  constructor
  intro y hy g
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  obtain ⟨n, hn⟩ := hs g
  have hgn : g * x * g⁻¹ = x ^ n := congrArg (fun b : Additive H ↦ b.toMul.val) hn
  rw [← conj_zpow, hgn]
  exact (Subgroup.zpowers x).zpow_mem ((Subgroup.zpowers x).zpow_mem
    (Subgroup.mem_zpowers x) n) k

end MathlibExt.GroupTheory.CyclicPairDerived
