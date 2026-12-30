/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.GroupTheory.LeftOrderableVanishingBoundedCohomologyAMR120Problem0008

/-!
# Tests for the answer to Navas's Question 8

Corollaries of the existence theorem that use each of its conclusions, and examples that separate
the conditions of the statement on the infinite cyclic group.
-/

namespace MathlibExtTest.GroupTheory.LeftOrderableVanishingBoundedCohomologyAMR120Problem0008

open MathlibExt.GroupTheory.LeftOrderableVanishingBoundedCohomologyAMR120Problem0008Wanted
open MathlibExt.GroupTheory.UniqueProductNotLeftOrderableKourovka15Problem49Wanted

/-- Vanishing of the second bounded cohomology: on some finitely generated nontrivial group every
real quasimorphism is within bounded distance of a homomorphism. -/
example : ∃ (G : Type) (_ : Group G), Group.FG G ∧ Nontrivial G ∧
    ∀ (q : G → ℝ) (D : ℝ), (∀ g h, |q h - q (g * h) + q g| ≤ D) →
      ∃ (ψ : G →* Multiplicative ℝ) (C : ℝ), ∀ g, |q g - (ψ g).toAdd| ≤ C := by
  obtain ⟨G, hG, hfg, hnt, -, -, hb⟩ := existsLeftOrderableNonIndicableBoundedAcyclic_holds
  refine ⟨G, hG, hfg, hnt, fun q D hq => ?_⟩
  obtain ⟨f, ⟨C, hC⟩, hf⟩ := hb (fun g h => q h - q (g * h) + q g)
    ⟨⟨D, hq⟩, fun g h k => by simp only [mul_assoc]; ring⟩
  refine ⟨MonoidHom.mk' (fun g => Multiplicative.ofAdd (q g - f g)) fun g h => ?_, C, fun g => ?_⟩
  · have h1 : q h - q (g * h) + q g = f h - f (g * h) + f g := hf g h
    rw [← ofAdd_add]
    congr 1
    linarith
  · simpa using hC g

/-- Left-orderability and nontriviality: some group without nontrivial homomorphisms into `ℤ` has
an element none of whose positive powers is trivial. -/
example : ∃ (G : Type) (_ : Group G), (∀ φ : G →* Multiplicative ℤ, φ = 1) ∧
    ∃ g : G, ∀ n : ℕ, n ≠ 0 → g ^ n ≠ 1 := by
  obtain ⟨G, hG, -, hnt, ⟨r, hr⟩, hφ, -⟩ := existsLeftOrderableNonIndicableBoundedAcyclic_holds
  refine ⟨G, hG, hφ, ?_⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  let instLocalAuto1 := r
  have : MulLeftMono G := ⟨fun c a b hab => hr a b c hab⟩
  refine ⟨g, fun n hn => ?_⟩
  rcases lt_or_gt_of_ne hg with h | h
  · exact (pow_lt_one' h hn).ne
  · exact (one_lt_pow' h hn).ne'

/-- Triviality of the homomorphisms into `ℤ`: the group of the theorem is not infinite cyclic. -/
example : ∃ (G : Type) (_ : Group G), IsLeftOrderable G ∧ BoundedCohomologyTwoVanishes G ∧
    IsEmpty (G ≃* Multiplicative ℤ) := by
  obtain ⟨G, hG, -, -, ho, hφ, hb⟩ := existsLeftOrderableNonIndicableBoundedAcyclic_holds
  refine ⟨G, hG, ho, hb, ⟨fun e => ?_⟩⟩
  have h := DFunLike.congr_fun (hφ e.toMonoidHom) (e.symm (Multiplicative.ofAdd 1))
  simp at h

/-- The infinite cyclic group is left-orderable but has a nontrivial homomorphism into `ℤ`. -/
example : IsLeftOrderable (Multiplicative ℤ) ∧
    ¬ ∀ φ : Multiplicative ℤ →* Multiplicative ℤ, φ = 1 := by
  refine ⟨⟨inferInstance, fun a b c h => mul_le_mul_right h c⟩, fun h => ?_⟩
  have h' := DFunLike.congr_fun (h (MonoidHom.id _)) (Multiplicative.ofAdd 1)
  exact absurd (congrArg Multiplicative.toAdd h') one_ne_zero

/-- A nonzero bounded cocycle on the infinite cyclic group: the coboundary of the indicator function
of the identity. -/
example : IsBoundedTwoCocycle fun g h : Multiplicative ℤ =>
    (if h = 1 then (1 : ℝ) else 0) - (if g * h = 1 then 1 else 0) + if g = 1 then 1 else 0 := by
  refine ⟨⟨2, fun g h => ?_⟩, fun g h k => ?_⟩
  · rw [abs_le]
    dsimp only
    split_ifs <;> norm_num
  · simp only [mul_assoc]
    ring

end MathlibExtTest.GroupTheory.LeftOrderableVanishingBoundedCohomologyAMR120Problem0008
