/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-!
# Surjectivity onto homology from a subspace of cycles

A map into the cycles of a module short complex induces an epimorphism onto
homology exactly when every cycle differs from one of its values by a boundary.
The criterion concerns the actual class map and can hold even when the map into
cycles itself is not epi.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v

variable {R : Type u} [Ring R]
variable (S : ShortComplex (ModuleCat.{v} R))
variable {A : ModuleCat.{v} R} (a : A ⟶ S.cycles)

/-- A map into cycles induces a map to the original homology object.

It is \(a\pi:A\to H(S)\), where \(\pi:Z(S)\to H(S)\) is the native
homology class map of the short complex. -/
abbrev cycleClassMap : A ⟶ S.homology := a ≫ S.homologyπ

/-- Surjectivity of the class map means every cycle is represented modulo its class kernel.

For every \(z\in Z(S)\), there is \(x\in A\) such that
\(z-a(x)\in\ker\pi\). This permits additional cycles in the target. -/
theorem cycleClassMap_epi_iff :
    Epi (cycleClassMap S a) ↔
      ∀ z : S.cycles, ∃ x : A, S.homologyπ (z - a x) = 0 := by
  rw [ModuleCat.epi_iff_surjective]
  constructor
  · intro h z
    obtain ⟨x, hx⟩ := h (S.homologyπ z)
    refine ⟨x, ?_⟩
    change S.homologyπ.hom (z - a x) = 0
    rw [map_sub]
    change S.homologyπ z - (cycleClassMap S a) x = 0
    rw [hx, sub_self]
  · intro h y
    obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective S.homologyπ).mp
      (inferInstance : Epi S.homologyπ) y
    obtain ⟨x, hx⟩ := h z
    refine ⟨x, ?_⟩
    change S.homologyπ (a x) = y
    change S.homologyπ.hom (z - a x) = 0 at hx
    rw [map_sub, sub_eq_zero] at hx
    exact hx.symm.trans hz

/-- The cycle criterion is stable under a commuting original source map.

If \(b\,a'=a\), then any chosen representative through \(a'\) is also
a representative through \(a\), with the actual same homology class. -/
theorem cycleClassMap_epi_of_source_factor
    {B : ModuleCat.{v} R} (b : A ⟶ B) (a' : B ⟶ S.cycles)
    (h : b ≫ a' = a) [Epi (cycleClassMap S a)] : Epi (cycleClassMap S a') := by
  apply epi_of_epi_fac (f := b)
  simpa only [cycleClassMap, Category.assoc] using congrArg
    (fun f : A ⟶ S.cycles => f ≫ S.homologyπ) h

/-- If no cycle class is killed, epi of the class map forces epi of the cycle map.

When \(\pi\) is mono, the condition \(\pi(z-a(x))=0\) forces
\(z=a(x)\). The additional mono condition states the absence of boundaries. -/
theorem cycleClassMap_epi_iff_cycle_epi [Mono S.homologyπ] :
    Epi (cycleClassMap S a) ↔ Epi a := by
  constructor
  · intro h
    rw [ModuleCat.epi_iff_surjective]
    intro z
    obtain ⟨x, hx⟩ := (cycleClassMap_epi_iff S a).mp h z
    have hinj := (ModuleCat.mono_iff_injective S.homologyπ).mp
      (inferInstance : Mono S.homologyπ)
    refine ⟨x, ?_⟩
    have hz : z - a x = 0 := hinj (hx.trans (map_zero S.homologyπ.hom).symm)
    exact (sub_eq_zero.mp hz).symm
  · intro h
    letI := h
    infer_instance

end CategoryTheory.ShortComplex
