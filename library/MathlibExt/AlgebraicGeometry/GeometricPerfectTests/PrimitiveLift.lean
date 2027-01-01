/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.CategoryTheory.Abelian.Exact

/-! # Lifting a prescribed primitive across a surjective quasi-isomorphism -/

public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex

universe u v

variable {k : Type u} [Ring k] {A B : CochainComplex (ModuleCat.{v} k) ℤ}

private lemma commAt (q : A ⟶ B) (n m : ℤ) (a : A.X n) :
    B.d n m (q.f n a) = q.f m (A.d n m a) :=
  CategoryTheory.congr_fun (q.comm n m) a

/-- Lift a primitive in the target with its differential prescribed in the source. -/
theorem exists_primitive_over (q : A ⟶ B) (hq : QuasiIso q)
    (hs : ∀ n, Function.Surjective (q.f n)) (n : ℤ)
    (z : A.X (n + 1)) (hz : A.d (n + 1) (n + 2) z = 0) (b : B.X n)
    (hb : q.f (n + 1) z = B.d n (n + 1) b) :
    ∃ a : A.X n, A.d n (n + 1) a = z ∧ q.f n a = b := by
  let S := ShortComplex.mk (kernel.ι q) q (kernel.condition q)
  have hS : S.ShortExact := {
    exact := ShortComplex.exact_kernel q
    mono_f := inferInstanceAs (Mono (kernel.ι q))
    epi_g := epi_of_epi_f q fun i ↦ (ModuleCat.epi_iff_surjective _).2 (hs i) }
  have hSn := (shortExact_iff_degreewise_shortExact S).1 hS
  obtain ⟨a₀, ha₀⟩ := hs n b
  have hzero : q.f (n + 1) (z - A.d n (n + 1) a₀) = 0 := by
    rw [map_sub, ← commAt, ha₀, hb, sub_self]
  obtain ⟨t, ht⟩ := (ShortComplex.moduleCat_exact_iff _).1 (hSn (n + 1)).exact _ hzero
  change (kernel.ι q).f (n + 1) t = z - A.d n (n + 1) a₀ at ht
  have hdt : (kernel q).d (n + 1) (n + 2) t = 0 := by
    apply (ModuleCat.mono_iff_injective ((kernel.ι q).f (n + 2))).1 (hSn (n + 2)).mono_f
    rw [← commAt, ht, map_sub, hz, ← ModuleCat.comp_apply, d_comp_d, map_zero]
    simp
  have hK := (exactAt_iff' (kernel q) n (n + 1) (n + 2) (by simp) (by simp; omega)).1
    (hS.acyclic_X₁ hq (n + 1))
  obtain ⟨s, hs'⟩ := (ShortComplex.moduleCat_exact_iff _).1 hK t hdt
  change (kernel q).d n (n + 1) s = t at hs'
  refine ⟨a₀ + (kernel.ι q).f n s, ?_, ?_⟩
  · rw [map_add, commAt, hs', ht, add_sub_cancel]
  · rw [map_add, ha₀, ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f,
      kernel.condition, HomologicalComplex.zero_f]
    simp

end CochainComplex
