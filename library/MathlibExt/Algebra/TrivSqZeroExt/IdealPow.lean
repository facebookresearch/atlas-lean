/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Ideal.Maps
import Mathlib.GroupTheory.GroupAction.Ring

/-!
# Powers of extended ideals in trivial square-zero extensions

For an ideal `I` of `R` and its extension `J = I.map (inlHom R M)` to the trivial square-zero
extension `R ⊕ M`, an element `x` lies in `J ^ n` if and only if `fst x ∈ I ^ n` and
`snd x ∈ I ^ n • ⊤`.

## Main results

* `TrivSqZeroExt.mem_map_inlHom_pow_iff`
-/

@[expose] public section

open TrivSqZeroExt

namespace TrivSqZeroExt

/-- An element `x` of the trivial square-zero extension lies in `(I.map (inlHom R M)) ^ n` if and
only if `fst x ∈ I ^ n` and `snd x ∈ (I ^ n) • ⊤`. Here `R` is any commutative semiring and `M`
any `R`-module whose left and right `R`-actions agree; neither needs additive inverses. -/
theorem mem_map_inlHom_pow_iff {R : Type*} [CommSemiring R] {M : Type*} [AddCommMonoid M]
    [Module R M]
    [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
    (I : Ideal R) (n : ℕ) (x : TrivSqZeroExt R M) :
    x ∈ (Ideal.map (inlHom R M) I) ^ n ↔
    fst x ∈ I ^ n ∧ snd x ∈ ((I ^ n) • ⊤ : Submodule R M) := by
  rw [← Ideal.map_pow]
  constructor
  · intro hx
    refine Submodule.span_induction
      (p := fun y _ => fst y ∈ I ^ n ∧ snd y ∈ ((I ^ n) • ⊤ : Submodule R M))
      ?_ ?_ ?_ ?_ hx
    · rintro y ⟨i, hi, rfl⟩
      exact ⟨by simpa [fst_inl] using hi, by simp [snd_inl]⟩
    · exact ⟨Ideal.zero_mem _, Submodule.zero_mem _⟩
    · rintro a b _ _ ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
      exact ⟨Ideal.add_mem _ ha1 hb1, Submodule.add_mem _ ha2 hb2⟩
    · rintro r y _ ⟨hy1, hy2⟩
      refine ⟨?_, ?_⟩
      · change fst (r * y) ∈ I ^ n
        rw [fst_mul]
        exact Ideal.mul_mem_left _ _ hy1
      · change snd (r * y) ∈ ((I ^ n) • ⊤ : Submodule R M)
        rw [snd_mul]
        apply Submodule.add_mem
        · exact Submodule.smul_mem _ _ hy2
        · have hfy : fst y ∈ I ^ n := hy1
          have : MulOpposite.op (fst y) • snd r = fst y • snd r :=
            IsCentralScalar.op_smul_eq_smul _ _
          rw [this]
          exact Submodule.smul_mem_smul hfy Submodule.mem_top
  · intro ⟨hfst, hsnd⟩
    have hdecomp : x = inl (fst x) + inr (snd x) := (inl_fst_add_inr_snd_eq x).symm
    rw [hdecomp]
    apply Ideal.add_mem
    · exact Ideal.mem_map_of_mem _ hfst
    · refine Submodule.smul_induction_on hsnd ?_ ?_
      · intro i hi m _
        have heq : inr (i • m) = (inl i : TrivSqZeroExt R M) * inr m := by
          ext
          · simp [fst_mul, fst_inr, fst_inl]
          · simp [snd_mul, snd_inr, snd_inl, fst_inr, fst_inl]
        rw [heq]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hi)
      · intro a b ha hb
        have : (inr (a + b) : TrivSqZeroExt R M) = inr a + inr b := by
          simp [inr_add]
        rw [this]
        exact Ideal.add_mem _ ha hb

end TrivSqZeroExt
