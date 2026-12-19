/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.VectorSpaceTermDRA

/-!
# Verification Tests for Modular Closure Splits and Vector-Space Determinization

End-to-end instantiation and regression checks for:
* `ModularClosureSplits`: non-distributivity of `VecF2.addSpan` (`addSpan_not_distributive`) and
  generator-budget recurrence values (`test_modGenSuppBound_m1_s1`, `test_modSplitSuppBound_m1_s1`,
  `test_printed_recurrence_eq`).
* `VectorSpaceDeterminization` & `VectorSpaceTermDRA`: concrete 1-register `zeroSumLinearTermDRA`,
  fixed-height elementary orbit bound (`test_vecF2_elementary_bound`), nominal and syntactic
  determinization (`test_vecF2_determinization`), and four-letter model separation
  `LinearTermDRA ⊈ NRA` (`test_fourSumZero_separation`).
-/

@[expose] public section

namespace Cslib.Automata.Register.VectorSpaceDeterminizationTests

open Cslib.Nominal Cslib.Language

/-! ### 1. Non-distributivity of `addSpan` on `(𝔽₂^(ℕ), +, 0)` -/

/-- Explicit witness that `VecF2.addSpan` is non-distributive: `e₀ + e₁ ∈ addSpan {e₀, e₁}`,
whereas `addSpan {e₀} ∪ addSpan {e₁} = {0, e₀, e₁}` does not contain `e₀ + e₁`. -/
theorem addSpan_not_distributive :
    VecF2.stdBasis 0 + VecF2.stdBasis 1 ∈
      VecF2.addSpan ({VecF2.stdBasis 0, VecF2.stdBasis 1} : Finset VecF2) ∧
    VecF2.stdBasis 0 + VecF2.stdBasis 1 ∉
      VecF2.addSpan ({VecF2.stdBasis 0} : Finset VecF2) ∪
        VecF2.addSpan ({VecF2.stdBasis 1} : Finset VecF2) := by
  classical
  have hne01 : VecF2.stdBasis 0 ≠ VecF2.stdBasis 1 := fun h =>
    Nat.zero_ne_one (VecF2.stdBasis_injective h)
  constructor
  · refine Finset.mem_image.mpr ⟨{VecF2.stdBasis 0, VecF2.stdBasis 1},
      Finset.mem_powerset.mpr Finset.Subset.rfl, ?_⟩
    rw [Finset.sum_pair hne01]
  · intro hmem
    have eval_ne : ∀ u : VecF2,
        VecF2.stdBasis 0 + VecF2.stdBasis 1 = u → u 0 = 1 ∧ u 1 = 1 := by
      intro u hu; rw [← hu]
      constructor <;> simp [VecF2.stdBasis]
    rcases Finset.mem_union.mp hmem with h0 | h1
    · obtain ⟨T, hT, hEq⟩ := Finset.mem_image.mp h0
      have hT_cases : T = ∅ ∨ T = {VecF2.stdBasis 0} :=
        Finset.subset_singleton_iff.mp (Finset.mem_powerset.mp hT)
      rcases hT_cases with rfl | rfl
      · have := (eval_ne 0 hEq.symm).1; simp at this
      · have := (eval_ne (VecF2.stdBasis 0) (by simpa using hEq.symm)).2
        simp [VecF2.stdBasis] at this
    · obtain ⟨T, hT, hEq⟩ := Finset.mem_image.mp h1
      have hT_cases : T = ∅ ∨ T = {VecF2.stdBasis 1} :=
        Finset.subset_singleton_iff.mp (Finset.mem_powerset.mp hT)
      rcases hT_cases with rfl | rfl
      · have := (eval_ne 0 hEq.symm).1; simp at this
      · have := (eval_ne (VecF2.stdBasis 1) (by simpa using hEq.symm)).1
        simp [VecF2.stdBasis] at this

/-! ### 2. Concrete `LinearTermDRA` recognizing cumulative `𝔽₂`-sum-zero words -/

/-- A concrete 1-register deterministic `LinearTermRA` over `(Unit × VecF2)` that maintains the
running `𝔽₂`-sum `v₁ + ⋯ + vₖ` in register `0` (`state = false` when running sum is `0` with
register `0` cleared, `state = true` when running sum is nonzero and stored in register `0`),
accepting all words whose total vector sum in `𝔽₂^(ℕ)` equals `0`. -/
def zeroSumLinearTermDRA : LinearTermRA Unit Bool 1 where
  init := {false}
  accept := {false}
  rules :=
    { ⟨false, (), .rel .zero ![none], fun _ => .clear, false⟩,
      ⟨false, (), .neg (.rel .zero ![none]), fun _ => .input, true⟩,
      ⟨true, (), .eq none (some 0), fun _ => .clear, false⟩,
      ⟨true, (), .and (.neg (.eq none (some 0))) (.rel .zero ![none]), fun _ => .keep 0, true⟩,
      ⟨true, (), .and (.neg (.eq none (some 0))) (.neg (.rel .zero ![none])),
        fun _ => .addInput 0, true⟩ }
  rules_finite := by simp

theorem zeroSumLinearTermDRA_isDeterministic : zeroSumLinearTermDRA.IsDeterministic := by
  refine ⟨⟨false, rfl, fun _ h => h⟩, ?_⟩
  rintro t₁ ht₁ t₂ ht₂ hsrc _ ⟨reg, x, hg₁, hg₂⟩
  rcases ht₁ with rfl | rfl | rfl | rfl | rfl <;>
    rcases ht₂ with rfl | rfl | rfl | rfl | rfl
  · exact ⟨rfl, rfl⟩
  · exact absurd hg₁ hg₂
  · cases hsrc
  · cases hsrc
  · cases hsrc
  · exact absurd hg₂ hg₁
  · exact ⟨rfl, rfl⟩
  · cases hsrc
  · cases hsrc
  · cases hsrc
  · cases hsrc
  · cases hsrc
  · exact ⟨rfl, rfl⟩
  · exact absurd hg₁ hg₂.1
  · exact absurd hg₁ hg₂.1
  · cases hsrc
  · cases hsrc
  · exact absurd hg₂ hg₁.1
  · exact ⟨rfl, rfl⟩
  · exact absurd hg₁.2 hg₂.2
  · cases hsrc
  · cases hsrc
  · exact absurd hg₂ hg₁.1
  · exact absurd hg₂.2 hg₁.2
  · exact ⟨rfl, rfl⟩

/-- Complement closure and determinization of `zeroSumLinearTermDRA` and `NRA ∩ co-NRA` over
`(𝔽₂^(ℕ), +, 0)`. -/
theorem test_zeroSumLinearTermDRA_compl :
    IsLinearTermDRARecognizable zeroSumLinearTermDRA.language ∧
    IsLinearTermDRARecognizable zeroSumLinearTermDRA.languageᶜ := by
  have h : IsLinearTermDRARecognizable zeroSumLinearTermDRA.language :=
    isLinearTermDRARecognizable_of_finite (by decide)
      zeroSumLinearTermDRA zeroSumLinearTermDRA_isDeterministic
  exact ⟨h, h.compl⟩

theorem test_vecF2_determinization {L : Language (Bool × VecF2)}
    (hL : IsNRARecognizable vecF2Structure L)
    (hLc : IsNRARecognizable vecF2Structure Lᶜ) :
    (∃ (Q : Type) (_ : MulAction VecF2Aut Q) (D : OrbitFiniteDA VecF2Aut VecF2 Bool Q),
      D.accepts = L) ∧
    IsLinearTermDRARecognizable L ∧ IsLinearTermDRARecognizable Lᶜ :=
  ⟨exists_orbitFiniteDA_of_nra_and_coNra_vecF2 hL hLc,
   exists_linearTermDRA_of_nra_and_coNra_vecF2 hL hLc⟩

/-! ### 3. Regression tests for the generator-budget recurrence and 4-letter model separation -/

/-- At `clBound = (2 ^ ·)`, `m = s = 1`, depth `2s = 2`, the generator bound equals `4` and the
closed support bound equals `16`. -/
theorem test_modGenSuppBound_m1_s1 :
    ModClosureSystem.modGenSuppBound (2 ^ ·) 2 0 1 1 = 4 := rfl

theorem test_modSplitSuppBound_m1_s1 :
    ModClosureSystem.modSplitSuppBound (2 ^ ·) 1 1 = 16 := rfl

/-- Definitional unfolding check for `modGenSuppBound` and `modAddConstBound`. -/
theorem test_printed_recurrence_eq (clBound : ℕ → ℕ) (k c₀ m s : ℕ) :
    ModClosureSystem.modGenSuppBound clBound 0 c₀ m s = 0 ∧
    ModClosureSystem.modGenSuppBound clBound (k + 1) c₀ m s =
      m * (s + ModClosureSystem.modGenSuppBound clBound k (c₀ + s)
        (m * (clBound (c₀ + s) + 1) ^ s) s) :=
  ⟨rfl, rfl⟩

theorem test_vecF2_elementary_bound (q₁ r₁ q₂ r₂ : ℕ) :
    let d := 2 ^ max r₁ r₂
    let a := q₁ + r₁ + 2 ^ r₁ + q₂ + r₂ + 2 ^ r₂ + 1
    let E := 2 * d * (a + d + 2 * d * d * (2 * d * d + 1))
    vecF2NerodeOrbitBound q₁ r₁ q₂ r₂ ≤ 2 ^ (2 ^ (a + d * (2 ^ (2 ^ E) + 1))) :=
  vecF2NerodeOrbitBound_le_elementary q₁ r₁ q₂ r₂

theorem test_fourSumZero_separation :
    ¬ Homogeneous vecF2Structure ∧
    IsLinearTermDRARecognizable fourSumZeroLang ∧
    ¬ IsNRARecognizable vecF2Structure fourSumZeroLang :=
  ⟨not_homogeneous_vecF2Structure,
   isLinearTermDRARecognizable_fourSumZeroLang,
   not_isNRARecognizable_fourSumZeroLang⟩

end Cslib.Automata.Register.VectorSpaceDeterminizationTests
