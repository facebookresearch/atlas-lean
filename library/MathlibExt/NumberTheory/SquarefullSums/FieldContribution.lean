/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SquarefullSums.ClassPairs
public import MathlibExt.NumberTheory.SquarefullSums.ProductFibers
public import MathlibExt.NumberTheory.SquarefullSums.SplitEulerMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A lower bound from one quadratic field

Use the same height for every field. The class number cancels in the
weight estimate, and the bounded diagonal loss can be absorbed by
increasing the threshold for J.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.NumberTheory.SquarefullSums

open Finset Filter NumberField Real

namespace Imaginary

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (E : Imaginary p K)

private theorem absorb {J : ℕ} {W M : ℝ} (hJ : 288 * correction ^ 4 * p ≤ √J)
    (hw : √J * classNumber K ≤ 36 * correction ^ 3 * p * W ^ 2)
    (hm : W ^ 2 ≤ 4 * classNumber K * (M + correction)) :
    √J * (p : ℝ)⁻¹ ≤ 288 * correction ^ 3 * M := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hc := correction_pos
  have hh : 0 < (classNumber K : ℝ) := by exact_mod_cast classNumber_pos K
  have h : √J ≤ 144 * correction ^ 3 * p * (M + correction) := by
    apply le_of_mul_le_mul_right _ hh
    refine hw.trans ((mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq ?_)
    ring
  rw [← div_eq_mul_inv, div_le_iff₀ hp]
  linarith

include E in
/-- For p an odd prime and a model E of the quadratic field of
discriminant −4p, impose any finite family B of rich sets of split
primes. For all sufficiently large J, there is a set of sums of two
squarefull numbers up to 2^(192J) whose prime factors all split,
meeting each requirement in B, with reciprocal sum at least
√J divided by 288 times p times the cube of the correction. -/
theorem contribution (hp : p ≠ 2) (B : Finset (Set ℕ))
    (hb : ∀ S ∈ B, Rich S ∧ ∀ q ∈ S, Split p q) :
    ∀ᶠ J : ℕ in atTop, ∃ s : Finset ℕ,
      √J * (p : ℝ)⁻¹ ≤ 288 * correction ^ 3 * (∑ n ∈ s, (n : ℝ)⁻¹) ∧
      ∀ n ∈ s, n ≤ 2 ^ (192 * J) ∧
        (∃ a b, Nat.IsKFull 2 a ∧ Nat.IsKFull 2 b ∧ n = a + b) ∧
        (∀ q ∈ n.primeFactors, Split p q) ∧
        ∀ S ∈ B, ∃ q ∈ n.primeFactors, q ∈ S := by
  classical
  obtain ⟨A, k, hk, ha, hr⟩ := E.matching_rule hp
  have hsup := retained_supports (p := p) k (A ∪ B) fun S hs =>
    (mem_union.mp hs).elim (ha S) (hb S)
  have ht : Tendsto (fun J : ℕ => (2 : ℕ) ^ (3 * J)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2)).comp
      (tendsto_atTop_mono (fun J => Nat.le_mul_of_pos_left J (by decide : 0 < 3)) tendsto_id)
  have hs := (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (288 * correction ^ 4 * p))
  filter_upwards [E.class_mass, ht.eventually hsup, hs] with J hj hF hl
  let T : ℕ := 2 ^ (3 * J)
  obtain ⟨F, hm, hf⟩ := hF
  let G := (F ×ˢ F).filter fun z => E.firstClass z.1 = E.firstClass z.2 ∧ z.1 ≠ z.2
  have hu (U) (h : U ∈ F) (q) (hq : q ∈ U) : Split p q :=
    (mem_filter.mp ((hf U h).1 hq)).2
  have hz (z) (h : z ∈ G) (q) (hq : q ∈ z.1 ∪ z.2) : Split p q := by
    obtain ⟨h₁, h₂⟩ := mem_product.mp (mem_filter.mp h).1
    exact (mem_union.mp hq).elim (hu _ h₁ q) (hu _ h₂ q)
  refine ⟨G.image pairValue, ?_, ?_⟩
  · have hc := class_pairs E.firstClass (fun U h => mem_powerset.mpr (hf U h).1) hm
    have hw := pairs_le_reciprocals (G := G) fun z h q hq => (hz z h q hq).1
    have h0 := correction_pos
    exact (absorb (K := K) hl hj hc).trans (mul_le_mul_of_nonneg_left hw (by positivity))
  intro n hn
  obtain ⟨z, h, rfl⟩ := mem_image.mp hn
  obtain ⟨h', he, hn⟩ := mem_filter.mp h
  obtain ⟨h₁, h₂⟩ := mem_product.mp h'
  obtain ⟨_, hl₁, hm₁⟩ := hf _ h₁
  obtain ⟨_, hl₂, hm₂⟩ := hf _ h₂
  rw [(pair_factors (fun q hq => (hz z h q hq).1)).2]
  refine ⟨?_, hr _ _ (hu _ h₁) (hu _ h₂) (fun S hs => hm₁ S (mem_union_left _ hs))
    (fun S hs => hm₂ S (mem_union_left _ hs)) hn he, hz z h, ?_⟩
  · refine (Nat.mul_le_mul hl₁ hl₂).trans_eq ?_
    change T ^ 32 * T ^ 32 = _
    unfold T
    rw [← pow_add, ← pow_mul, show 3 * J * (32 + 32) = 192 * J by omega]
  intro S hs
  obtain ⟨q, hq⟩ := card_pos.mp (hk.trans_le (hm₁ S (mem_union_right _ hs)))
  exact ⟨q, mem_union_left _ (mem_filter.mp hq).1, (mem_filter.mp hq).2⟩

end Imaginary

end MathlibExt.NumberTheory.SquarefullSums
