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

/-! # Recognition of a surjective quasi-isomorphism by primitive lifting -/

public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex

universe u v
variable {k : Type u} [Ring k] {A B : CochainComplex (ModuleCat.{v} k) ℤ}

/-- A cochain map is a surjective quasi-isomorphism if every cycle over the differential of
an element has a primitive over that element. -/
theorem surjective_quasiIso_of_primitive_lift (q : A ⟶ B)
    (lift : ∀ (n : ℤ) (z : A.X (n + 1)), A.d (n + 1) (n + 1 + 1) z = 0 → ∀ b : B.X n,
      q.f (n + 1) z = B.d n (n + 1) b → ∃ a : A.X n, A.d n (n + 1) a = z ∧ q.f n a = b) :
    (∀ n, Function.Surjective (q.f n)) ∧ QuasiIso q := by
  have hs (n : ℤ) : Function.Surjective (q.f n) := by
    intro b
    have hdb : B.d (n + 1) (n + 1 + 1) (B.d n (n + 1) b) = 0 := by
      rw [← ModuleCat.comp_apply, d_comp_d]
      rfl
    obtain ⟨z, hz, he⟩ := lift (n + 1) 0 (map_zero _) (B.d n (n + 1) b)
      ((map_zero _).trans hdb.symm)
    obtain ⟨a, _, ha⟩ := lift n z hz b he
    exact ⟨a, ha⟩
  refine ⟨hs, ?_⟩
  let S := ShortComplex.mk (kernel.ι q) q (kernel.condition q)
  have hS : S.ShortExact := {
    exact := ShortComplex.exact_kernel q
    mono_f := inferInstanceAs (Mono (kernel.ι q))
    epi_g := epi_of_epi_f q fun i ↦ (ModuleCat.epi_iff_surjective _).2 (hs i) }
  have hSn := (shortExact_iff_degreewise_shortExact S).1 hS
  have hK (n : ℤ) : IsZero ((kernel q).homology n) := by
    apply (exactAt_iff_isZero_homology _ _).mp
    obtain ⟨m, rfl⟩ : ∃ m : ℤ, n = m + 1 := ⟨n - 1, by omega⟩
    apply (exactAt_iff' _ m (m + 1) (m + 1 + 1) (by simp) (by simp)).2
    apply (ShortComplex.moduleCat_exact_iff _).2
    intro t ht
    change (kernel q).d (m + 1) (m + 1 + 1) t = 0 at ht
    let z := (kernel.ι q).f (m + 1) t
    have hz : A.d (m + 1) (m + 1 + 1) z = 0 := by
      change A.d _ _ ((kernel.ι q).f _ t) = 0
      rw [← ModuleCat.comp_apply, (kernel.ι q).comm, ModuleCat.comp_apply, ht, map_zero]
    have he : q.f (m + 1) z = B.d m (m + 1) 0 := by
      change q.f _ ((kernel.ι q).f _ t) = _
      rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, kernel.condition, map_zero]
      rfl
    obtain ⟨a, ha, ha₀⟩ := lift m z hz 0 he
    obtain ⟨s, hs'⟩ := (ShortComplex.moduleCat_exact_iff _).1 (hSn m).exact a ha₀
    refine ⟨s, ?_⟩
    apply (ModuleCat.mono_iff_injective ((kernel.ι q).f (m + 1))).1 (hSn (m + 1)).mono_f
    change (kernel.ι q).f _ ((kernel q).d _ _ s) = z
    rw [← ModuleCat.comp_apply, ← (kernel.ι q).comm, ModuleCat.comp_apply]
    exact (congrArg (A.d m (m + 1)) hs').trans ha
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hm : Mono (homologyMap q n) := (hS.homology_exact₂ n).mono_g ((hK n).eq_of_src _ _)
  have he : Epi (homologyMap q n) :=
    (hS.homology_exact₃ n (n + 1) rfl).epi_f ((hK (n + 1)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

end CochainComplex
