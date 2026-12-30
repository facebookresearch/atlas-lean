/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Quasi-isomorphisms of complexes of abelian groups and of modules, elementwise

A map of complexes of abelian groups, or of modules, is a quasi-isomorphism in a given degree if
and only if every cycle of the source whose image bounds already bounds, and every cycle of the
target is homologous to the image of a cycle.
-/

public section

open CategoryTheory

universe v u

namespace CategoryTheory.ShortComplex

private theorem homologyπ_eq_zero_iff (S : ShortComplex AddCommGrpCat.{v}) (z : S.cycles) :
    S.homologyπ z = 0 ↔ ∃ u : S.X₁, S.f u = S.iCycles z := by
  have h : (ShortComplex.mk S.toCycles S.homologyπ (by simp)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ S.homologyIsCokernel
  have hi : Function.Injective S.iCycles := (AddCommGrpCat.mono_iff_injective _).1 inferInstance
  have hf (u : S.X₁) : S.iCycles (S.toCycles u) = S.f u := by
    rw [← ConcreteCategory.comp_apply, S.toCycles_i]
  constructor
  · intro hz
    obtain ⟨u, hu⟩ := (ShortComplex.ab_exact_iff _).1 h z hz
    exact ⟨u, by rw [← hu]; exact (hf u).symm⟩
  · rintro ⟨u, hu⟩
    rw [← hi ((hf u).trans hu), ← ConcreteCategory.comp_apply, S.toCycles_comp_homologyπ]
    rfl

/-- A map of short complexes of abelian groups is a quasi-isomorphism if and only if it is injective
and surjective on homology, stated for representing elements. -/
theorem ab_quasiIso_iff {S T : ShortComplex AddCommGrpCat.{v}} (f : S ⟶ T) :
    ShortComplex.QuasiIso f ↔
      (∀ v : S.X₂, S.g v = 0 → ∀ w : T.X₁, T.f w = f.τ₂ v → ∃ u : S.X₁, S.f u = v) ∧
      (∀ v : T.X₂, T.g v = 0 → ∃ (u : S.X₂) (w : T.X₁), S.g u = 0 ∧ f.τ₂ u + T.f w = v) := by
  have hπ (z : S.cycles) : ShortComplex.homologyMap f (S.homologyπ z) =
      T.homologyπ (ShortComplex.cyclesMap f z) := by
    rw [← ConcreteCategory.comp_apply, ShortComplex.homologyπ_naturality,
      ConcreteCategory.comp_apply]
  have hi (z : S.cycles) : T.iCycles (ShortComplex.cyclesMap f z) = f.τ₂ (S.iCycles z) := by
    rw [← ConcreteCategory.comp_apply, ShortComplex.cyclesMap_i, ConcreteCategory.comp_apply]
  have hg (U : ShortComplex AddCommGrpCat.{v}) (z : U.cycles) : U.g (U.iCycles z) = 0 := by
    rw [← ConcreteCategory.comp_apply, U.iCycles_g]; rfl
  have hc (U : ShortComplex AddCommGrpCat.{v}) (v : U.X₂) (hv : U.g v = 0) :
      ∃ z : U.cycles, U.iCycles z = v := ⟨_, U.abCyclesIso_inv_apply_iCycles ⟨v, hv⟩⟩
  have hS : Function.Surjective S.homologyπ :=
    (AddCommGrpCat.epi_iff_surjective S.homologyπ).1 inferInstance
  have hT : Function.Surjective T.homologyπ :=
    (AddCommGrpCat.epi_iff_surjective T.homologyπ).1 inferInstance
  rw [ShortComplex.quasiIso_iff, ConcreteCategory.isIso_iff_bijective]
  refine ⟨fun hb => ⟨fun v hv w hw => ?_, fun v hv => ?_⟩, fun ⟨inj, surj⟩ => ⟨?_, fun y => ?_⟩⟩
  · obtain ⟨z, rfl⟩ := hc S v hv
    refine (homologyπ_eq_zero_iff S z).1 (hb.1 ?_)
    rw [hπ, map_zero, homologyπ_eq_zero_iff]
    exact ⟨w, hw.trans (hi z).symm⟩
  · obtain ⟨z, rfl⟩ := hc T v hv
    obtain ⟨c, hc⟩ := hb.2 (T.homologyπ z)
    obtain ⟨y, rfl⟩ := hS c
    rw [hπ] at hc
    obtain ⟨w, hw⟩ := (homologyπ_eq_zero_iff T (z - ShortComplex.cyclesMap f y)).1 (by
      rw [map_sub, hc, sub_self])
    exact ⟨S.iCycles y, w, hg S y, by rw [hw, map_sub, hi]; abel⟩
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨z, rfl⟩ := hS x
    rw [hπ, homologyπ_eq_zero_iff, hi] at hx
    exact (homologyπ_eq_zero_iff _ _).2 (inj _ (hg S z) _ hx.choose_spec)
  · obtain ⟨z, rfl⟩ := hT y
    obtain ⟨u, w, hu, he⟩ := surj _ (hg T z)
    obtain ⟨x, rfl⟩ := hc S u hu
    refine ⟨S.homologyπ x, ?_⟩
    rw [hπ, ← sub_eq_zero, ← map_sub, homologyπ_eq_zero_iff]
    exact ⟨-w, by rw [map_neg, map_sub, hi, ← he]; abel⟩

end CategoryTheory.ShortComplex

namespace HomologicalComplex

variable {ι : Type*} {c : ComplexShape ι}

/-- A map of complexes of abelian groups is a quasi-isomorphism in degree `j` if and only if every
cycle of the source whose image bounds already bounds, and every cycle of the target is homologous
to the image of a cycle. -/
theorem ab_quasiIsoAt_iff {K L : HomologicalComplex AddCommGrpCat.{v} c} (f : K ⟶ L) (i j k : ι)
    (hi : c.prev j = i) (hk : c.next j = k) :
    QuasiIsoAt f j ↔
      (∀ v : K.X j, K.d j k v = 0 → ∀ w : L.X i, L.d i j w = f.f j v → ∃ u : K.X i, K.d i j u = v) ∧
      (∀ v : L.X j, L.d j k v = 0 →
        ∃ (u : K.X j) (w : L.X i), K.d j k u = 0 ∧ f.f j u + L.d i j w = v) := by
  rw [quasiIsoAt_iff' f i j k hi hk]
  exact ShortComplex.ab_quasiIso_iff _

/-- A map of complexes of modules is a quasi-isomorphism in degree `j` if and only if every cycle
of the source whose image bounds already bounds, and every cycle of the target is homologous to the
image of a cycle. -/
theorem moduleCat_quasiIsoAt_iff {R : Type u} [Ring R]
    {K L : HomologicalComplex (ModuleCat.{v} R) c} (f : K ⟶ L) (i j k : ι)
    (hi : c.prev j = i) (hk : c.next j = k) :
    QuasiIsoAt f j ↔
      (∀ v : K.X j, K.d j k v = 0 → ∀ w : L.X i, L.d i j w = f.f j v → ∃ u : K.X i, K.d i j u = v) ∧
      (∀ v : L.X j, L.d j k v = 0 →
        ∃ (u : K.X j) (w : L.X i), K.d j k u = 0 ∧ f.f j u + L.d i j w = v) := by
  rw [quasiIsoAt_iff' f i j k hi hk,
    ← ShortComplex.quasiIso_map_iff_of_preservesLeftHomology
      (forget₂ (ModuleCat.{v} R) AddCommGrpCat)]
  exact ShortComplex.ab_quasiIso_iff _

end HomologicalComplex
