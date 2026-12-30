/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Indecomposable projective modules over integral group rings (Kourovka Notebook Problem 8.34)

Kourovka Notebook, Archive of Solved Problems, Problem 8.34 (P. A. Linnell): let `G` be a finite
group. Is it true that indecomposable projective `ℤG`-modules are finitely generated (and hence
locally free)?
-/

module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.RingTheory.Finiteness.Defs
public import MathlibExt.Algebra.Module.IndecomposableModule
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.PrincipalIdealDomain
import MathlibExt.Algebra.IntegralProjective.Pairing
import MathlibExt.Algebra.IntegralProjective.Telescope
import MathlibExt.Algebra.IntegralProjective.Trace

@[expose] public section

namespace MathlibExt.Algebra.IndecomposableProjectiveGroupRingKourovka8Problem34Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 8.34 (P. A.
Linnell). UnsolvedMath record UM-00700486 (`KOU-8.34`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

`ℤG` is `MonoidAlgebra ℤ G` and modules are left modules in `Type`. Indecomposable is
`IsIndecomposable` of the Kourovka 4.55 entry, reused here: nonzero and not the internal direct sum
of two nonzero submodules. The parenthetical "and hence locally free" is a consequence of finite
generation (Swan) and is not stated.
-/

open MathlibExt.GroupTheory.LocalizedGroupRingProjectiveKrullSchmidtKourovka4Problem55Wanted
  (IsIndecomposable)

/-- Deprecated alias of Kourovka 4.55's `IsIndecomposable`, the same definition, which the
statement below now uses. -/
@[deprecated (since := "2026-10-23")]
alias IsIndecomposableModule :=
  GroupTheory.LocalizedGroupRingProjectiveKrullSchmidtKourovka4Problem55Wanted.IsIndecomposable

/-- Kourovka 8.34 (P. A. Linnell): for a finite group `G`, every indecomposable projective
`ℤG`-module is finitely generated. -/
def indecomposableProjectiveIntegralGroupRingFG : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (P : Type) [AddCommGroup P] [Module (MonoidAlgebra ℤ G) P],
    Module.Projective (MonoidAlgebra ℤ G) P → IsIndecomposable (MonoidAlgebra ℤ G) P →
      Module.Finite (MonoidAlgebra ℤ G) P

open IntegralProjective LinearMap

-- Lift the projection through the range of `b`. Its lift, composed with the
-- projection and `b`, is a nonzero projection on `P` that still kills `v`.
private theorem no_projection {R P D : Type*} [Ring R] [AddCommGroup P] [Module R P]
    [AddCommGroup D] [Module R D] [Module.Projective R D] (h : IsIndecomposable R P)
    {v : P} (hv : v ≠ 0) (b : P →ₗ[R] D) (hb : b v = 0) (e : D →ₗ[R] D)
    (he : ∀ y, e (e y) = e y) (hne : ∃ y, e y ≠ 0) (hr : ∀ y, e y ∈ range b) : False := by
  obtain ⟨l, hl⟩ := Module.projective_lifting_property b.rangeRestrict
    (e.codRestrict (range b) hr) b.surjective_rangeRestrict
  have hbl (y) : b (l y) = e y := congrArg Subtype.val (DFunLike.congr_fun hl y)
  let u := l.comp (e.comp b)
  have hu (x) : u x = l (e (b x)) := rfl
  have hp : IsProj (range u) u := by
    refine ⟨mem_range_self u, ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [hu (u x), hu, hbl, he, he]
  rcases h.2 _ _ hp.isCompl with hzero | hzero
  · obtain ⟨y, hy⟩ := hne
    have hz := mem_range_self u (l y)
    rw [hzero, Submodule.mem_bot] at hz
    apply hy
    simpa only [hu, hbl, he, map_zero] using congrArg b hz
  · have hk : v ∈ ker u := by rw [mem_ker, hu, hb, map_zero, map_zero]
    rw [hzero, Submodule.mem_bot] at hk
    exact hv hk

/--
Resolved true: the Kourovka Archive answers 8.34 "Yes, it is", citing Remark 2.13 and Corollary 4.2
of Příhoda, Fair-sized projective modules (2010), whose results on infinitely generated projective
modules apply to integral group rings of finite groups. Source: E. I. Khukhro and V. D. Mazurov
(eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49
(2026), Archive of Solved Problems, Problem 8.34 (P. A. Linnell); resolution: P. Příhoda, Fair-sized
projective modules, Rend. Sem. Mat. Univ. Padova 123 (2010), 141-167, Kourovka Archive, Problem
8.34: Yes, it is; see Remark 2.13 and Corollary 4.2 in Příhoda's paper,
https://doi.org/10.4171/RSMUP/123-7.
-/
public theorem indecomposableProjectiveIntegralGroupRingFG_holds :
    indecomposableProjectiveIntegralGroupRingFG := by
  intro G _ _ P _ _ hp h
  have hnoeth : IsNoetherianRing (MonoidAlgebra ℤ G) :=
    isNoetherianRing_iff.mpr (isNoetherian_of_tower ℤ inferInstance)
  by_contra hn
  obtain ⟨s, hs⟩ := hp.out
  obtain ⟨F, hF⟩ := exists_stable_tail s hs
  obtain ⟨H, hH, hm⟩ := exists_tail_mul_eq s hs F
  rw [hF H hH] at hm
  have := h.1
  obtain ⟨v, hv⟩ := exists_ne (0 : P)
  obtain ⟨b, hb, hit⟩ := exists_pairing s hF v
  obtain ⟨e, he, hne, hr⟩ := exists_projection hm (tail_ne_bot s hs hn F)
    (IsNoetherian.noetherian _) (range b) hit
  exact no_projection (D := ℕ →₀ ℕ →₀ MonoidAlgebra ℤ G) h hv b hb e he hne hr

end MathlibExt.Algebra.IndecomposableProjectiveGroupRingKourovka8Problem34Wanted
