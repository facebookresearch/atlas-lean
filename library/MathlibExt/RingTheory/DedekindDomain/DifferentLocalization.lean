/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.BilinearForm.DualLocalization
public import Mathlib.RingTheory.DedekindDomain.Different

@[expose] public section

/-!
# Different ideal under canonical localization (ATLAS N241)

This module is the bounded canonical-localization version of ATLAS Proposition 12.3
(`NumberTheoryI N241`). Let `A` be a Dedekind domain with fraction field `K`, `L / K` a finite
separable extension, and `B` the integral closure of `A` in `L`. For `S ≤ A⁰` we write
`Aₛ` for the canonical localization `Localization.subalgebra.ofField K S hS` inside `K`, and
`SB` for an arbitrary localization of `B` at `Algebra.algebraMapSubmonoid B S`, compatibly
embedded in `L`.

The main results are that extension of the trace-dual fractional ideal commutes with this
localization (`FractionalIdeal.extendedHom_dual_one_eq_dual_one_ofField`), and consequently
the mapped different ideal equals the localized different ideal
(`Ideal.map_differentIdeal_eq_localization_ofField`).

Transport to an arbitrary base localization `SA` is deferred, not faked.
-/

universe u

variable (A K : Type*) (L : Type u) (B : Type*)
  [CommRing A] [Field K] [CommRing B] [Field L]
  [Algebra A K] [Algebra B L] [Algebra A B] [Algebra K L] [Algebra A L]
  [IsScalarTower A K L] [IsScalarTower A B L]
  [IsFractionRing A K]
  [FiniteDimensional K L] [IsIntegralClosure B A L] [Algebra.IsSeparable K L]
  [IsFractionRing B L]
  [IsDedekindDomain A] [IsDedekindDomain B] [Module.IsTorsionFree A B]

variable (S : Submonoid A) (hS : S ≤ nonZeroDivisors A)

local notation "Aₛ" => Localization.subalgebra.ofField K S hS

/-- The canonical localization of an integrally closed domain is integrally closed. -/
instance instIsIntegrallyClosedSubtypeMemSubalgebraOfField_mathlibExt :
    IsIntegrallyClosed Aₛ := isIntegrallyClosed_of_isLocalization _ S hS

/-- The canonical localization of a Dedekind domain is a Dedekind domain. -/
instance instIsDedekindDomainSubtypeMemSubalgebraOfField_mathlibExt :
    IsDedekindDomain Aₛ := IsLocalization.isDedekindDomain A hS _

variable (SB : Type*) [CommRing SB] [Algebra B SB]
  [IsLocalization (Algebra.algebraMapSubmonoid B S) SB]
  [Algebra (Localization.subalgebra.ofField K S hS) SB] [Algebra SB L] [Algebra A SB]
  [IsScalarTower A (Localization.subalgebra.ofField K S hS) SB]
  [IsScalarTower A B SB] [IsScalarTower B SB L]
  [IsScalarTower A (Localization.subalgebra.ofField K S hS) L]
  [IsScalarTower (Localization.subalgebra.ofField K S hS) SB L]
  [IsScalarTower (Localization.subalgebra.ofField K S hS) K L]
  [IsFractionRing SB L] [IsDedekindDomain SB]
  [Module.IsTorsionFree (Localization.subalgebra.ofField K S hS) SB]
  [Module.IsTorsionFree B SB]
  [IsIntegralClosure SB (Localization.subalgebra.ofField K S hS) L]

omit [IsScalarTower A K L] [FiniteDimensional K L] [IsIntegralClosure B A L]
  [Algebra.IsSeparable K L] [IsFractionRing B L] [IsDedekindDomain A]
  [IsDedekindDomain B] [Module.IsTorsionFree A B] [Algebra A SB]
  [IsScalarTower A (Localization.subalgebra.ofField K S hS) SB]
  [IsScalarTower A B SB]
  [IsScalarTower (Localization.subalgebra.ofField K S hS) K L]
  [IsFractionRing SB L] [IsDedekindDomain SB]
  [Module.IsTorsionFree (Localization.subalgebra.ofField K S hS) SB]
  [Module.IsTorsionFree B SB]
  [IsIntegralClosure SB (Localization.subalgebra.ofField K S hS) L] in
/-- Bridge: the `Aₛ`-span of a `B`-submodule of `L` is the restriction of its `SB`-span. -/
private theorem span_coe_restrictScalars_eq (N : Submodule B L) :
    Submodule.span Aₛ (N : Set L) = (Submodule.span SB (N : Set L)).restrictScalars Aₛ := by
  refine le_antisymm (Submodule.span_le_restrictScalars Aₛ SB _) ?_
  intro y hy
  rw [Submodule.restrictScalars_mem] at hy
  obtain ⟨⟨_, a, ha, rfl⟩, h⟩ := multiple_mem_span_of_mem_localization_span
    (Algebra.algebraMapSubmonoid B S) SB _ y hy
  change algebraMap A B a • y ∈ Submodule.span B (N : Set L) at h
  rw [IsScalarTower.algebraMap_smul, Submodule.span_eq] at h
  apply (IsLocalization.smul_mem_iff (s := (⟨a, ha⟩ : S))).mp
  exact Submodule.subset_span h

omit [IsFractionRing B L] [IsDedekindDomain B] [Module.IsTorsionFree A B]
  [Algebra A SB]
  [IsScalarTower A (Localization.subalgebra.ofField K S hS) SB]
  [IsScalarTower A B SB] [IsFractionRing SB L] [IsDedekindDomain SB]
  [Module.IsTorsionFree (Localization.subalgebra.ofField K S hS) SB]
  [Module.IsTorsionFree B SB]
  [IsIntegralClosure SB (Localization.subalgebra.ofField K S hS) L] in
/-- Submodule version: the `SB`-span of the trace dual of `1` is the trace dual of `1`
over `Aₛ`. -/
private theorem traceDual_span_eq :
    Submodule.traceDual Aₛ K (1 : Submodule SB L) =
      Submodule.span SB ((Submodule.traceDual A K (1 : Submodule B L)) : Set L) := by
  have := IsIntegralClosure.finite A K L B
  have hFG : (1 : Submodule B L).FG := by
    rw [Submodule.one_eq_span]
    exact Submodule.fg_span_singleton _
  have h := LinearMap.BilinForm.dualSubmodule_span_localization
    (Algebra.traceForm K L) S hS ((1 : Submodule B L).restrictScalars A) hFG.restrictScalars
  simp only [Submodule.coe_restrictScalars, ← Submodule.restrictScalars_traceDual,
    span_coe_restrictScalars_eq A K L B S hS SB] at h
  apply Submodule.restrictScalars_injective Aₛ SB L
  simpa only [Submodule.one_eq_span, Submodule.span_span_of_tower] using h

namespace FractionalIdeal

omit [Module.IsTorsionFree A B] [Algebra A SB]
  [IsScalarTower A (Localization.subalgebra.ofField K S hS) SB]
  [IsScalarTower A B SB]
  [Module.IsTorsionFree (Localization.subalgebra.ofField K S hS) SB] in
/-- **The trace dual commutes with localization.** Let $A$ be a Dedekind domain with fraction
field $K$, let $L/K$ be a finite separable extension, and let $B$ be the integral closure of $A$
in $L$, a Dedekind domain with fraction field $L$. Let $S \subseteq A$ be a multiplicative set of
nonzerodivisors, let $A_S \subseteq K$ be the localization of $A$ at $S$ inside $K$, and let
$B_S$ be a localization of $B$ at the image of $S$ that is also an $A_S$-algebra, with a map
$B_S \to L$ such that all composite maps from $A$, $A_S$, $B$, $B_S$ and $K$ into $L$ agree.
Assume that $B_S$ is a Dedekind domain with fraction field $L$, torsion-free over $B$, and the
integral closure of $A_S$ in $L$. Write
$B^\vee = \{x \in L : \operatorname{Tr}_{L/K}(xB) \subseteq A\}$ and
$B_S^\vee = \{x \in L : \operatorname{Tr}_{L/K}(xB_S) \subseteq A_S\}$ for the trace duals. Then
the fractional ideal of $B_S$ generated by $B^\vee$ is $B_S^\vee$.

Source: ATLAS N241, canonical-localization scope; transport to an arbitrary base localization is
deferred. -/
theorem extendedHom_dual_one_eq_dual_one_ofField :
    extendedHom L SB (dual A K (1 : FractionalIdeal (nonZeroDivisors B) L)) =
      dual Aₛ K (1 : FractionalIdeal (nonZeroDivisors SB) L) := by
  have hinjB : Function.Injective (algebraMap B SB) := by
    apply Function.Injective.of_comp (f := (algebraMap SB L))
    change Function.Injective (((algebraMap SB L).comp (algebraMap B SB) : B →+* L))
    rw [← IsScalarTower.algebraMap_eq B SB L]
    exact IsFractionRing.injective B L
  have hf : (nonZeroDivisors B) ≤ Submonoid.comap (algebraMap B SB) (nonZeroDivisors SB) :=
    nonZeroDivisors_le_comap_nonZeroDivisors_of_injective (algebraMap B SB) hinjB
  have hmap : IsLocalization.map (R := B) (M := nonZeroDivisors B) (S := L)
      (P := SB) (T := nonZeroDivisors SB) L (algebraMap B SB) hf = RingHom.id L := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors B)
    ext b
    simp only [RingHom.comp_apply, IsLocalization.map_eq, RingHom.id_apply]
    rw [IsScalarTower.algebraMap_apply B SB L]
  have eimg : (⇑(RingHom.id L) '' ((dual A K (1 : FractionalIdeal (nonZeroDivisors B) L)) :
      Set L)) = ((Submodule.traceDual A K (1 : Submodule B L)) : Set L) := by
    have hsub : ((dual A K (1 : FractionalIdeal (nonZeroDivisors B) L)) : Submodule B L) =
        Submodule.traceDual A K (1 : Submodule B L) :=
      FractionalIdeal.coe_dual_one A K L B
    have s1 : ((dual A K (1 : FractionalIdeal (nonZeroDivisors B) L)) : Set L) =
        ((Submodule.traceDual A K (1 : Submodule B L)) : Set L) :=
      congrArg (fun s : Submodule B L => (s : Set L)) hsub
    rw [s1]
    exact Set.image_id _
  rw [← coeToSubmodule_inj, extendedHom'_apply, coe_extended_eq_span, hmap]
  have hR : ((dual Aₛ K (1 : FractionalIdeal (nonZeroDivisors SB) L)) : Submodule SB L) =
      Submodule.traceDual Aₛ K (1 : Submodule SB L) :=
    FractionalIdeal.coe_dual_one Aₛ K L SB
  rw [eimg, hR]
  exact (traceDual_span_eq A K L B S hS SB).symm

end FractionalIdeal

-- The explicit `[IsFractionRing B L]` (with the section copy omitted) only serves to
-- capture the universe level of `L`, which is not mentioned in the statement itself
-- but is needed in the proof.
omit [IsFractionRing B L] [Algebra A SB]
  [IsScalarTower A (Localization.subalgebra.ofField K S hS) SB]
  [IsScalarTower A B SB] in
/-- **The different commutes with localization.** Let $A$ be a Dedekind domain with fraction
field $K$, let $L/K$ be a finite separable extension, and let $B$ be the integral closure of $A$
in $L$, a Dedekind domain with fraction field $L$ that is torsion-free as an $A$-module. Let
$S \subseteq A$ be a multiplicative set of nonzerodivisors, let $A_S \subseteq K$ be the
localization of $A$ at $S$ inside $K$, and let $B_S$ be a localization of $B$ at the image of
$S$ that is also an $A_S$-algebra, with a map $B_S \to L$ such that all composite maps from
$A$, $A_S$, $B$, $B_S$ and $K$ into $L$ agree. Assume that $B_S$ is a Dedekind domain with
fraction field $L$, torsion-free over $A_S$ and over $B$, and the integral closure of $A_S$ in
$L$. Then the ideal of $B_S$ generated by the image of the different ideal $\mathfrak{D}_{B/A}$
is the different ideal $\mathfrak{D}_{B_S/A_S}$.

Source: ATLAS N241, canonical-localization scope; transport to an arbitrary base localization is
deferred. -/
theorem Ideal.map_differentIdeal_eq_localization_ofField [IsFractionRing B L] :
    Ideal.map (algebraMap B SB) (differentIdeal A B) = differentIdeal Aₛ SB := by
  have hfinB : Module.Finite A B := IsIntegralClosure.finite A K L B
  have hfinSB : Module.Finite Aₛ SB := IsIntegralClosure.finite Aₛ K L SB
  rw [← FractionalIdeal.coeIdeal_inj (R := SB) (K := L),
    ← FractionalIdeal.extendedHom_coeIdeal_eq_map (A := B) (K := L) L SB,
    coeIdeal_differentIdeal A K L B,
    map_inv₀, FractionalIdeal.extendedHom_dual_one_eq_dual_one_ofField A K L B S hS SB,
    ← coeIdeal_differentIdeal Aₛ K L SB]
