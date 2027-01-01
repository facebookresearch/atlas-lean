/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.Pullback
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.CategoryTheory.Abelian.Exact

/-! # Base change of a degreewise surjective quasi-isomorphism of cochain complexes -/

public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex

universe u v

variable {k : Type u} [Ring k] {A B Z : CochainComplex (ModuleCat.{v} k) ℤ}

/-- The first projection from a pullback of a degreewise surjective quasi-isomorphism is
again degreewise surjective and a quasi-isomorphism. Its kernel is the same acyclic complex. -/
theorem surjective_quasiIso_pullback (f : Z ⟶ B) (q : A ⟶ B) (hq : QuasiIso q)
    (hs : ∀ n, Function.Surjective (q.f n)) :
    (∀ n, Function.Surjective ((pullback.fst f q).f n)) ∧ QuasiIso (pullback.fst f q) := by
  let S := ShortComplex.mk (kernel.ι q) q (kernel.condition q)
  have hS : S.ShortExact := {
    exact := ShortComplex.exact_kernel q
    mono_f := inferInstanceAs (Mono (kernel.ι q))
    epi_g := epi_of_epi_f q fun i ↦ (ModuleCat.epi_iff_surjective _).2 (hs i) }
  have hp := hS.pull f
  change (∀ n, Function.Surjective (((S.pull f).g).f n)) ∧ QuasiIso (S.pull f).g
  refine ⟨fun n ↦ (ModuleCat.epi_iff_surjective _).1
    (((shortExact_iff_degreewise_shortExact _).1 hp n).epi_g), ?_⟩
  have hz (n : ℤ) : IsZero ((S.pull f).X₁.homology n) :=
    (exactAt_iff_isZero_homology _ _).1 (hS.acyclic_X₁ hq n)
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hm : Mono (homologyMap (S.pull f).g n) :=
    (hp.homology_exact₂ n).mono_g ((hz n).eq_of_src _ _)
  have he : Epi (homologyMap (S.pull f).g n) :=
    (hp.homology_exact₃ n (n + 1) rfl).epi_f ((hz (n + 1)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

end CochainComplex
