/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Lie.Semisimple.Defs

import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Quotient
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Levi decomposition

This file proves Weyl's complete reducibility theorem and the Levi decomposition for
finite-dimensional Lie algebras over fields of characteristic zero.
-/

@[expose] public section

namespace MathlibExt.Algebra.Lie.LandmarkWanted

open LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem levi_repr_eq_dual
    {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Finite ι] [DecidableEq ι] {B : LinearMap.BilinForm K V}
    (hB : B.Nondegenerate) (b : Module.Basis ι K V) (x : V) (i : ι) :
    b.repr x i = B (B.dualBasis hB b i) x := by
  have := Module.Finite.of_basis b
  rw [LinearMap.BilinForm.dualBasis, Module.Basis.map_apply,
    LinearMap.BilinForm.apply_toDual_symm_apply, Module.Basis.dualBasis_apply]

/-- Let `L` be a Lie algebra over a field `K` of characteristic zero, and let `M` be a
finite-dimensional faithful `L`-module over `K`. If the trace form of `M` is zero, then `L` is
solvable. -/
private theorem levi_isSolvable_of_traceForm_eq_zero
    {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M]
    [LieModule K L M] [Module.Finite K M] [LieModule.IsFaithful K L M]
    (htf : LieModule.traceForm K L M = 0) : LieAlgebra.IsSolvable L := by
  let D := LieAlgebra.derivedSeries K L 1
  have hnil := (LieModule.isNilpotent_iff_forall' (R := K)).mp
    (LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero htf)
  let φ := LieModule.toEnd K D M
  have : LieRing.IsNilpotent φ.range := by
    rw [LieAlgebra.isNilpotent_iff_forall (R := K) (L := φ.range)]
    rintro ⟨_, ⟨x, rfl⟩⟩
    exact LieAlgebra.isNilpotent_ad_of_isNilpotent (hnil x)
  have hφ : Function.Injective φ.rangeRestrict := fun x y hxy ↦ Subtype.ext
    (LieModule.IsFaithful.injective_toEnd (R := K) (L := L) (M := M) (congr_arg Subtype.val hxy))
  have : LieRing.IsNilpotent D := hφ.lieAlgebra_isNilpotent
  obtain ⟨k, hk⟩ := LieAlgebra.IsSolvable.solvable K D
  rw [LieIdeal.derivedSeries_eq_bot_iff] at hk
  refine LieAlgebra.IsSolvable.mk (R := K) (k := k + 1) ?_
  rwa [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_add]

private theorem levi_traceForm_nondegenerate
    {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [LieAlgebra.IsSemisimple K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [Module.Finite K M] [LieModule.IsFaithful K L M] :
    (LieModule.traceForm K L M).Nondegenerate := by
  have : Module.Finite K L := Module.Finite.of_injective (LieModule.toEnd K L M).toLinearMap
    (LieModule.IsFaithful.injective_toEnd (R := K) (L := L) (M := M))
  let I : LieIdeal K L :=
    { LinearMap.ker (LieModule.traceForm K L M) with
      lie_mem := by
        intro x y hy
        change LieModule.traceForm K L M ⁅x, y⁆ = 0
        ext z
        rw [LieModule.traceForm_apply_lie_apply']
        have h := LinearMap.congr_fun (LinearMap.mem_ker.mp hy) (⁅x, z⁆ : L)
        simpa using h }
  have : LieModule.IsFaithful K I M :=
    inferInstanceAs (LieModule.IsFaithful K (LieIdeal.toLieSubalgebra K L I) M)
  have : LieAlgebra.IsSolvable I := levi_isSolvable_of_traceForm_eq_zero (M := M) <|
    LinearMap.ext₂ fun x y ↦ LinearMap.congr_fun (LinearMap.mem_ker.mp x.2) y
  rw [LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot]
  exact congr_arg LieSubmodule.toSubmodule (LieAlgebra.HasTrivialRadical.eq_bot_of_isSolvable I)

private noncomputable def leviCasimir
    {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] [AddCommGroup M] [Module K M] [LieRingModule L M]
    [LieModule K L M]
    (hβ : (LieModule.traceForm K L M).Nondegenerate) : Module.End K M := by
  classical
  let b := Module.Free.chooseBasis K L
  exact ∑ i, LieModule.toEnd K L M (b i) *
    LieModule.toEnd K L M ((LieModule.traceForm K L M).dualBasis hβ b i)

private theorem levi_trace_casimir
    {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] [AddCommGroup M] [Module K M] [LieRingModule L M]
    [LieModule K L M]
    (hβ : (LieModule.traceForm K L M).Nondegenerate) :
    LinearMap.trace K M (leviCasimir hβ) = (Module.finrank K L : K) := by
  classical
  let b := Module.Free.chooseBasis K L
  change LinearMap.trace K M (∑ i, LieModule.toEnd K L M (b i) *
    LieModule.toEnd K L M ((LieModule.traceForm K L M).dualBasis hβ b i)) = _
  rw [map_sum]
  simp_rw [Module.End.mul_eq_comp]
  simp_rw [← LieModule.traceForm_apply_apply]
  simp_rw [LinearMap.BilinForm.apply_dualBasis_right hβ
    (LinearMap.BilinForm.isSymm_iff.mpr (LieModule.traceForm_isSymm K L M)) b]
  simp [Module.finrank_eq_card_basis b]

private theorem levi_lie_dualBasis
    {K L M ι : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [Fintype ι] [DecidableEq ι]
    (hβ : (LieModule.traceForm K L M).Nondegenerate)
    (b : Module.Basis ι K L) (x : L) (i : ι) :
    ⁅x, (LieModule.traceForm K L M).dualBasis hβ b i⁆ =
      -∑ j, b.repr ⁅x, b j⁆ i •
        (LieModule.traceForm K L M).dualBasis hβ b j := by
  let d := (LieModule.traceForm K L M).dualBasis hβ b
  apply d.repr.injective
  ext j
  rw [LinearMap.BilinForm.dualBasis_repr_apply]
  rw [LieModule.traceForm_apply_lie_apply']
  rw [← levi_repr_eq_dual hβ b ⁅x, b j⁆ i]
  simp [d, Finsupp.single_apply]

private theorem levi_casimir_commute
    {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] [AddCommGroup M] [Module K M] [LieRingModule L M]
    [LieModule K L M]
    (hβ : (LieModule.traceForm K L M).Nondegenerate) (x : L) :
    Commute (leviCasimir hβ) (LieModule.toEnd K L M x) := by
  classical
  let b := Module.Free.chooseBasis K L
  let d := (LieModule.traceForm K L M).dualBasis hβ b
  let ρ := LieModule.toEnd K L M
  change Commute (∑ i, ρ (b i) * ρ (d i)) (ρ x)
  rw [commute_iff_eq]
  rw [← sub_eq_zero]
  calc
    (∑ i, ρ (b i) * ρ (d i)) * ρ x - ρ x * (∑ i, ρ (b i) * ρ (d i)) =
        -(∑ i, (ρ ⁅x, b i⁆ * ρ (d i) + ρ (b i) * ρ ⁅x, d i⁆)) := by
          rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
            ← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro i _
          rw [LieHom.map_lie ρ, LieHom.map_lie ρ, Ring.lie_def, Ring.lie_def]
          noncomm_ring
    _ = 0 := by
      have hxb (i) : ρ ⁅x, b i⁆ =
          ∑ j, b.repr ⁅x, b i⁆ j • ρ (b j) := by
        conv_lhs => rw [← b.sum_repr ⁅x, b i⁆]
        rw [map_sum]
        simp_rw [map_smul]
      have hxd (i) : ρ ⁅x, d i⁆ =
          -∑ j, b.repr ⁅x, b j⁆ i • ρ (d j) := by
        rw [levi_lie_dualBasis hβ b x i]
        rw [map_neg, map_sum]
        simp_rw [map_smul]
        rfl
      rw [Finset.sum_add_distrib]
      simp_rw [hxb, hxd]
      simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
        mul_neg, Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      simp

private theorem levi_casimir_range_le
    {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] [AddCommGroup M] [Module K M] [LieRingModule L M]
    [LieModule K L M]
    (hβ : (LieModule.traceForm K L M).Nondegenerate) (W : Submodule K M)
    (hW : ∀ (x : L) (m : M), LieModule.toEnd K L M x m ∈ W) :
    LinearMap.range (leviCasimir hβ) ≤ W := by
  classical
  rintro _ ⟨m, rfl⟩
  let b := Module.Free.chooseBasis K L
  let d := (LieModule.traceForm K L M).dualBasis hβ b
  change (∑ i, LieModule.toEnd K L M (b i) * LieModule.toEnd K L M (d i)) m ∈ W
  rw [LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro i _
  rw [Module.End.mul_apply]
  exact hW (b i) _

/-- Let `M` be a module over a commutative ring with an action of a Lie ring `L`. If `N` and `N'`
are complementary Lie submodules of `M`, then every `x : M` is the sum of an element of `N` and an
element of `N'`. -/
private theorem levi_exists_add_eq
    {K L M : Type*} [CommRing K] [LieRing L] [AddCommGroup M] [Module K M] [LieRingModule L M]
    {N N' : LieSubmodule K L M} (h : IsCompl N N') (x : M) : ∃ y ∈ N, ∃ z ∈ N', y + z = x :=
  (LieSubmodule.mem_sup N N' x).mp (h.sup_eq_top ▸ LieSubmodule.mem_top x)

/-- Let `M` be a module over a commutative ring with an action of a Lie ring `L`. If `N` and `N'`
are complementary Lie submodules of `M`, then an element of both is zero. -/
private theorem levi_eq_zero_of_mem_of_mem
    {K L M : Type*} [CommRing K] [LieRing L] [AddCommGroup M] [Module K M] [LieRingModule L M]
    {N N' : LieSubmodule K L M} (h : IsCompl N N') {x : M} (hx : x ∈ N) (hx' : x ∈ N') : x = 0 := by
  rw [← LieSubmodule.mem_bot (R := K) (L := L), ← h.inf_eq_bot]
  exact ⟨hx, hx'⟩

/-- Let `L` be a semisimple Lie algebra over a field `K`, not assumed finite-dimensional, and let
`M` be a finite-dimensional `L`-module over `K`. Then the kernel of the action has a complementary
ideal `H`, and `H` acts faithfully on `M`, is finite-dimensional and has trivial radical. -/
private theorem levi_exists_faithful_isCompl_ker
    {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L] [LieAlgebra.IsSemisimple K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] [Module.Finite K M] :
    ∃ H : LieIdeal K L, IsCompl (LieModule.ker K L M) H ∧ LieModule.IsFaithful K H M ∧
      Module.Finite K H ∧ LieAlgebra.HasTrivialRadical K H := by
  obtain ⟨H, hIH⟩ := exists_isCompl (LieModule.ker K L M)
  have hinj : Function.Injective (LieModule.toEnd K H M) := by
    refine fun x y hxy ↦ Subtype.ext (sub_eq_zero.mp
      (levi_eq_zero_of_mem_of_mem hIH ?_ (H.sub_mem x.2 y.2)))
    change LieModule.toEnd K L M (x.1 - y.1) = 0
    rw [map_sub, sub_eq_zero]
    exact hxy
  refine ⟨H, hIH, ⟨hinj⟩,
    Module.Finite.of_injective (LieModule.toEnd K H M).toLinearMap hinj, ?_⟩
  refine LieAlgebra.hasTrivialRadical_of_no_solvable_ideals fun J _ ↦ ?_
  -- the image of `J` in `L` is an ideal of `L`
  let f : J →ₗ⁅K⁆ L := H.incl.comp J.incl
  let J' : LieIdeal K L :=
    { f.range.toSubmodule with
      lie_mem := by
        rintro x _ ⟨a, rfl⟩
        obtain ⟨i, hi, h, hh, rfl⟩ := levi_exists_add_eq hIH x
        have hia : ⁅i, ((a : H) : L)⁆ = 0 := levi_eq_zero_of_mem_of_mem hIH
          (lie_mem_left K L _ i _ hi) (H.lie_mem (a : H).2)
        refine ⟨⟨⁅(⟨h, hh⟩ : H), (a : H)⁆, J.lie_mem a.2⟩, ?_⟩
        change ⁅h, ((a : H) : L)⁆ = ⁅i + h, ((a : H) : L)⁆
        rw [add_lie, hia, zero_add] }
  have : LieAlgebra.IsSolvable J' := LieHom.isSolvable_range f
  rw [LieSubmodule.eq_bot_iff]
  intro a ha
  have hmem : (a : L) ∈ J' := ⟨⟨a, ha⟩, rfl⟩
  rw [LieAlgebra.HasTrivialRadical.eq_bot_of_isSolvable J'] at hmem
  exact Subtype.ext hmem

private theorem levi_lie_top_eq_top
    {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [LieAlgebra.IsSemisimple K L] :
    ⁅(⊤ : LieIdeal K L), (⊤ : LieIdeal K L)⁆ = ⊤ := by
  apply top_unique
  calc
    (⊤ : LieIdeal K L) = sSup {I : LieIdeal K L | IsAtom I} :=
      LieAlgebra.IsSemisimple.sSup_atoms_eq_top.symm
    _ ≤ ⁅(⊤ : LieIdeal K L), (⊤ : LieIdeal K L)⁆ := by
      apply sSup_le
      intro I hI
      rw [← lie_eq_self_of_isAtom_of_nonabelian I hI
        (LieAlgebra.IsSemisimple.non_abelian_of_isAtom I hI)]
      exact LieSubmodule.mono_lie le_top le_top

private theorem levi_codim_one_action_mem
    {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (hperf : ⁅(⊤ : LieIdeal K L), (⊤ : LieIdeal K L)⁆ = ⊤) [AddCommGroup M] [Module K M]
    [LieRingModule L M] [LieModule K L M]
    (W : LieSubmodule K L M) (hW : Module.finrank K (M ⧸ W) = 1) :
    ∀ (x : L) (m : M), ⁅x, m⁆ ∈ W := by
  let Q := M ⧸ W
  have hendcomm (f g : Module.End K Q) : Commute f g := by
    obtain ⟨a, ha, -⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hW f
    obtain ⟨b, hb, -⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hW g
    rw [ha, hb]
    ext q
    simp only [Module.End.mul_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_smul]
    rw [mul_comm]
  have hbracket (x y : L) : LieModule.toEnd K L Q ⁅x, y⁆ = 0 := by
    rw [LieHom.map_lie, Ring.lie_def, (hendcomm _ _).eq, sub_self]
  have hle : ⁅(⊤ : LieIdeal K L), (⊤ : LieIdeal K L)⁆ ≤ LieModule.ker K L Q := by
    rw [LieSubmodule.lie_le_iff]
    intro x _ y _
    change LieModule.toEnd K L Q ⁅x, y⁆ = 0
    exact hbracket x y
  have hker : LieModule.ker K L Q = ⊤ := by
    apply top_unique
    rw [← hperf]
    exact hle
  intro x m
  apply (LieSubmodule.Quotient.mk_eq_zero W).mp
  rw [LieModuleHom.map_lie]
  have hx : x ∈ LieModule.ker K L Q := by
    rw [hker]
    exact LieSubmodule.mem_top x
  change LieModule.toEnd K L Q x ((LieSubmodule.Quotient.mk' W) m) = 0
  change LieModule.toEnd K L Q x = 0 at hx
  rw [hx]
  rfl

private theorem levi_exists_isCompl_of_trivial_action
    {K L M : Type*} [Field K] [LieRing L]
    [AddCommGroup M] [Module K M] [LieRingModule L M]
    (htriv : ∀ (x : L) (m : M), ⁅x, m⁆ = 0) (W : LieSubmodule K L M) :
    ∃ U : LieSubmodule K L M, IsCompl W U := by
  obtain ⟨U, hU⟩ := W.toSubmodule.exists_isCompl
  let U' : LieSubmodule K L M :=
    { __ := U
      lie_mem := by
        intro x m _
        rw [htriv]
        exact zero_mem U }
  exact ⟨U', LieSubmodule.isCompl_toSubmodule.mp hU⟩

private def leviZeroFitting
    {K L M : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (c : Module.End K M)
    (hc : ∀ x : L, Commute c (LieModule.toEnd K L M x)) : LieSubmodule K L M where
  __ := c.maxGenEigenspace 0
  lie_mem := by
    intro x m hm
    exact Module.End.mapsTo_maxGenEigenspace_of_comm (hc x) 0 hm

private theorem levi_finrank_quotient_comap
    {K L M : Type*} [CommRing K] [LieRing L]
    [AddCommGroup M] [Module K M] [LieRingModule L M]
    (V W : LieSubmodule K L M) (hVW : V ⊔ W = ⊤) :
    Module.finrank K (V ⧸ W.comap V.incl) = Module.finrank K (M ⧸ W) := by
  let f : V →ₗ[K] M ⧸ W := W.toSubmodule.mkQ.comp V.toSubmodule.subtype
  have hker : (W.comap V.incl).toSubmodule = LinearMap.ker f := by
    ext v
    simp [f]
  have hsurj : Function.Surjective f := by
    intro q
    induction q using Submodule.Quotient.induction_on with
    | _ m =>
      obtain ⟨v, hv, w, hw, rfl⟩ :=
        (LieSubmodule.mem_sup V W m).mp (hVW ▸ LieSubmodule.mem_top m)
      refine ⟨⟨v, hv⟩, (Submodule.Quotient.eq W.toSubmodule).2 ?_⟩
      change v - (v + w) ∈ W
      simpa using hw
  exact ((Submodule.quotEquivOfEq _ _ hker).trans (f.quotKerEquivOfSurjective hsurj)).finrank_eq

/-- Let `V` and `W` be submodules of a module `M` over a commutative ring with
`V ⊔ W = ⊤`, and let `U` be a submodule of `V` that is complementary in `V` to the preimage of `W`.
Then the image of `U` in `M` is complementary to `W`. -/
private theorem levi_isCompl_map_of_isCompl_comap
    {K M : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    {V W : Submodule K M} (hVW : V ⊔ W = ⊤)
    {U : Submodule K V} (hU : IsCompl (W.comap V.subtype) U) :
    IsCompl W (U.map V.subtype) := by
  have hUV : U.map V.subtype ≤ V := Submodule.map_subtype_le V U
  constructor
  · rw [disjoint_iff_inf_le, ← Submodule.map_bot V.subtype, ← hU.inf_eq_bot,
      Submodule.map_inf _ V.injective_subtype, Submodule.map_comap_subtype]
    exact le_inf (le_inf (inf_le_right.trans hUV) inf_le_left) inf_le_right
  · have hV : V = V ⊓ W ⊔ U.map V.subtype := by
      rw [← Submodule.map_comap_subtype, ← Submodule.map_sup, hU.sup_eq_top,
        Submodule.map_subtype_top]
    rw [codisjoint_iff_le_sup, ← hVW]
    exact sup_le (hV.trans_le (sup_le_sup_right inf_le_right _)) le_sup_left

private theorem levi_codim_one_complement
    {K L M : Type*} [Field K] [CharZero K] [LieRing L]
    [LieAlgebra K L] [LieAlgebra.IsSemisimple K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [Module.Finite K M] (W : LieSubmodule K L M)
    (hquot : Module.finrank K (M ⧸ W) = 1) :
    ∃ U : LieSubmodule K L M, IsCompl W U := by
  obtain ⟨H, hcompl, _, _, _⟩ := levi_exists_faithful_isCompl_ker (K := K) (L := L) (M := M)
  by_cases hH0 : Module.finrank K H = 0
  · refine levi_exists_isCompl_of_trivial_action (fun x m ↦ ?_) W
    obtain ⟨i, hi, h, hh, rfl⟩ := levi_exists_add_eq hcompl x
    have hh0 : h = 0 := by
      rw [← LieSubmodule.mem_toSubmodule, Submodule.finrank_eq_zero.mp hH0] at hh
      exact hh
    rw [hh0, add_zero]
    exact (LieModule.mem_ker K L M i).mp hi m
  · have hβ : (LieModule.traceForm K H M).Nondegenerate :=
      levi_traceForm_nondegenerate
    let c := leviCasimir hβ
    have hcL (x : L) : Commute c (LieModule.toEnd K L M x) := by
      obtain ⟨i, hi, h, hh, rfl⟩ := levi_exists_add_eq hcompl x
      have hi0 : LieModule.toEnd K L M i = 0 := hi
      rw [map_add, hi0, zero_add]
      exact levi_casimir_commute hβ (⟨h, hh⟩ : H)
    let V := leviZeroFitting c hcL
    let P := ⨅ k : ℕ, LinearMap.range (c ^ k)
    have hV : V.toSubmodule = ⨆ k : ℕ, LinearMap.ker (c ^ k) := by
      change c.maxGenEigenspace 0 = _
      rw [← Module.End.iSup_genEigenspace_eq]
      simp_rw [Module.End.genEigenspace_zero_nat]
    have hVP : IsCompl V.toSubmodule P := by
      rw [hV]
      exact LinearMap.isCompl_iSup_ker_pow_iInf_range_pow c
    have haction := levi_codim_one_action_mem levi_lie_top_eq_top W hquot
    have hPW : P ≤ W.toSubmodule := by
      refine (iInf_le _ 1).trans ?_
      rw [pow_one]
      exact levi_casimir_range_le hβ W.toSubmodule fun x m ↦ haction x.1 m
    have hPne : P ≠ ⊥ := by
      intro hP
      have hVtop : V.toSubmodule = ⊤ := by
        have hs := hVP.sup_eq_top
        rwa [hP, sup_bot_eq] at hs
      have hpoint : ∀ m : M, ∃ k : ℕ, (c ^ k) m = 0 := by
        intro m
        have hm : m ∈ c.maxGenEigenspace 0 := by
          change m ∈ V.toSubmodule
          rw [hVtop]
          exact Submodule.mem_top
        simpa using (Module.End.mem_maxGenEigenspace c 0 m).mp hm
      have hnil : IsNilpotent c :=
        ((LinearMap.charpoly_nilpotent_tfae c).out 3 1).mp hpoint
      have htrace0 : LinearMap.trace K M c = 0 :=
        (LinearMap.isNilpotent_trace_of_isNilpotent hnil).eq_zero
      rw [levi_trace_casimir hβ] at htrace0
      exact (Nat.cast_ne_zero.mpr hH0) htrace0
    have hVWsub : V.toSubmodule ⊔ W.toSubmodule = ⊤ :=
      top_unique (hVP.sup_eq_top.symm.trans_le (sup_le_sup_left hPW _))
    have hVW : V ⊔ W = ⊤ := LieSubmodule.toSubmodule_injective hVWsub
    have hInfLt : V.toSubmodule ⊓ W.toSubmodule < W.toSubmodule :=
      lt_of_le_of_ne inf_le_right fun heq ↦ hPne <| le_bot_iff.mp <|
        hVP.inf_eq_bot ▸ le_inf (hPW.trans (inf_eq_right.mp heq)) le_rfl
    let W' := W.comap V.incl
    have hlt' : Module.finrank K W' < Module.finrank K W := by
      rw [(LieSubmodule.equivMapOfInjective W' V.injective_incl).toLinearEquiv.finrank_eq,
        LieSubmodule.map_comap_incl]
      exact Submodule.finrank_lt_finrank_of_lt hInfLt
    have hquot' : Module.finrank K (V ⧸ W') = 1 :=
      (levi_finrank_quotient_comap V W hVW).trans hquot
    obtain ⟨U, hU⟩ := levi_codim_one_complement W' hquot'
    rw [← LieSubmodule.isCompl_toSubmodule] at hU
    exact ⟨U.map V.incl, LieSubmodule.isCompl_toSubmodule.mp
      (levi_isCompl_map_of_isCompl_comap hVWsub hU)⟩
termination_by Module.finrank K W
decreasing_by exact hlt'

private def leviHomVanishing
    {K L M : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (W : LieSubmodule K L M) : LieSubmodule K L (M →ₗ[K] W) where
  carrier := {f | ∀ w : W, f w = 0}
  zero_mem' w := rfl
  add_mem' {f g} hf hg w := by rw [LinearMap.add_apply, hf, hg, add_zero]
  smul_mem' a f hf w := by rw [LinearMap.smul_apply, hf, smul_zero]
  lie_mem := by
    intro x f hf w
    rw [LieHom.lie_apply]
    rw [hf, lie_zero]
    have hfw := hf (⟨⁅x, w.1⁆, W.lie_mem w.2⟩ : W)
    simpa using hfw

/-- Let `K` be a commutative ring, `L` a Lie algebra over `K`, `M` an `L`-module over `K`
and `W` a Lie submodule of `M`. If a linear map `f : M →ₗ[K] W` acts on `W` as
multiplication by a scalar `a`, then `⁅x, f⁆` vanishes on `W` for every `x : L`. -/
private theorem levi_lie_mem_HomVanishing_of_scalar
    {K L M : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (W : LieSubmodule K L M) {f : M →ₗ[K] W} {a : K} (hf : ∀ w : W, f w = a • w)
    (x : L) : ⁅x, f⁆ ∈ leviHomVanishing W := by
  intro w
  change ⁅x, f w⁆ - f (↑(⁅x, w⁆) : M) = 0
  rw [hf w, hf (⁅x, w⁆), lie_smul, sub_self]

private def leviHomScalarMaps
    {K L M : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (W : LieSubmodule K L M) : LieSubmodule K L (M →ₗ[K] W) where
  carrier := {f | ∃ a : K, ∀ w : W, f w = a • w}
  zero_mem' := ⟨0, fun w ↦ by simp⟩
  add_mem' {f g} := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, fun w ↦ ?_⟩
    rw [LinearMap.add_apply, ha, hb, add_smul]
  smul_mem' c f := by
    rintro ⟨a, ha⟩
    refine ⟨c * a, fun w ↦ ?_⟩
    rw [LinearMap.smul_apply, ha, mul_smul]
  lie_mem := by
    intro x f hf
    obtain ⟨a, ha⟩ := hf
    exact ⟨0, fun w ↦ by
      simpa only [zero_smul] using levi_lie_mem_HomVanishing_of_scalar W ha x w⟩

/-- Let `L` be a Lie algebra over a field `K`, `M` an `L`-module over `K` and `W` a Lie submodule
of `M`. Then some linear map `M →ₗ[K] W`, viewed as an element of the Lie submodule of maps that
act on `W` as a scalar, is the identity on `W`. -/
private theorem leviHomScalarMaps_exists_apply_eq_self
    {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (W : LieSubmodule K L M) : ∃ p : leviHomScalarMaps W, ∀ w : W, p.1 w = w := by
  obtain ⟨Q, hQ⟩ := W.toSubmodule.exists_isCompl
  have hp (w : W) := Submodule.projectionOnto_apply_left hQ w
  exact ⟨⟨W.toSubmodule.projectionOnto Q hQ, 1, fun w ↦ by rw [hp, one_smul]⟩, hp⟩

private theorem leviHomScalarMaps_quotient_finrank
    {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (W : LieSubmodule K L M) (hW : W ≠ ⊥) :
    Module.finrank K
        (leviHomScalarMaps W ⧸
          (leviHomVanishing W).comap (leviHomScalarMaps W).incl) = 1 := by
  obtain ⟨p, hp⟩ := leviHomScalarMaps_exists_apply_eq_self W
  refine finrank_eq_one (LieSubmodule.Quotient.mk p) (fun h ↦ hW ?_) fun q ↦ ?_
  · rw [LieSubmodule.eq_bot_iff]
    intro w hw
    have hpw : p.1 w = 0 := LieSubmodule.Quotient.mk_eq_zero'.mp h ⟨w, hw⟩
    exact congr_arg Subtype.val ((hp ⟨w, hw⟩).symm.trans hpw)
  · induction q using Submodule.Quotient.induction_on with
    | _ f =>
      obtain ⟨a, ha⟩ := f.2
      refine ⟨a, (Submodule.Quotient.eq _).mpr fun w ↦ ?_⟩
      change a • p.1 w - f.1 w = 0
      rw [hp, ha, sub_self]

private theorem levi_lie_mem_HomVanishing_of_mem_scalarMaps
    {K L M : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (W : LieSubmodule K L M) (f : leviHomScalarMaps W) (x : L) :
    ⁅x, (f.1 : M →ₗ[K] W)⁆ ∈ leviHomVanishing W := by
  obtain ⟨a, ha⟩ := f.2
  exact levi_lie_mem_HomVanishing_of_scalar W ha x

/-- Weyl's complete reducibility theorem for finite-dimensional modules over a
semisimple Lie algebra in characteristic zero. The Lie algebra itself need not be
finite-dimensional: the classical statement, for a finite-dimensional Lie algebra, is the special
case. The kernel of the action has an ideal complement, which acts faithfully on the module and so
is finite-dimensional and semisimple, and the submodules for it are those for the whole algebra. -/
public theorem _root_.LieModule.exists_isCompl_of_isSemisimple
    {K L M : Type*} [Field K] [CharZero K] [LieRing L]
    [LieAlgebra K L] [LieAlgebra.IsSemisimple K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [Module.Finite K M] (W : LieSubmodule K L M) :
    ∃ U : LieSubmodule K L M, IsCompl W U := by
  by_cases hW : W = ⊥
  · subst W
    exact ⟨⊤, isCompl_bot_top⟩
  obtain ⟨T, hT⟩ := levi_codim_one_complement _ (leviHomScalarMaps_quotient_finrank W hW)
  obtain ⟨p, hp⟩ := leviHomScalarMaps_exists_apply_eq_self W
  obtain ⟨z, hz, t, ht, hzt⟩ := levi_exists_add_eq hT p
  have htApply (w : W) : t.1 w = w := by
    have h : z.1 w + t.1 w = p.1 w := congrArg (fun f : leviHomScalarMaps W ↦ f.1 w) hzt
    have hzw : z.1 w = 0 := hz w
    rwa [hzw, zero_add, hp] at h
  have htInvariant (x : L) : ⁅x, (t.1 : M →ₗ[K] W)⁆ = 0 :=
    congrArg Subtype.val (levi_eq_zero_of_mem_of_mem hT
      (levi_lie_mem_HomVanishing_of_mem_scalarMaps W t x) (T.lie_mem ht))
  let U : LieSubmodule K L M :=
    { LinearMap.ker t.1 with
      lie_mem := by
        intro x m hm
        have hm0 : t.1 m = 0 := hm
        have h := congrArg (fun f : M →ₗ[K] W ↦ f m) (htInvariant x)
        rw [LieHom.lie_apply, hm0, lie_zero, zero_sub] at h
        exact neg_eq_zero.mp h }
  exact ⟨U, LieSubmodule.isCompl_toSubmodule.mp (LinearMap.isCompl_of_proj htApply)⟩

private theorem levi_factor_exists_isCompl
    {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L)
    [LieAlgebra.IsSemisimple K (L ⧸ I)]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [Module.Finite K M]
    (hI : ∀ x ∈ I, ∀ m : M, ⁅x, m⁆ = 0) (W : LieSubmodule K L M) :
    ∃ U : LieSubmodule K L M, IsCompl W U := by
  let f := LieModule.toEnd K L M
  -- the action of `L ⧸ I` on `M`
  let g : (L ⧸ I) →ₗ⁅K⁆ Module.End K M :=
    { I.toSubmodule.liftQ (f : L →ₗ[K] Module.End K M) (fun x hx ↦ LinearMap.ext (hI x hx)) with
      map_lie' := by
        rintro ⟨x⟩ ⟨y⟩
        exact f.map_lie x y }
  let _ := LieRingModule.compLieHom M g
  have _ : LieModule K (L ⧸ I) M := LieModule.compLieHom M g
  let W' : LieSubmodule K (L ⧸ I) M :=
    { W.toSubmodule with
      lie_mem := by
        rintro ⟨x⟩ m hm
        exact W.lie_mem (x := x) hm }
  obtain ⟨U, hU⟩ := LieModule.exists_isCompl_of_isSemisimple W'
  refine ⟨{ U.toSubmodule with
    lie_mem := fun {x _} hm ↦ U.lie_mem (x := LieSubmodule.Quotient.mk x) hm }, ?_⟩
  rw [← LieSubmodule.isCompl_toSubmodule] at hU ⊢
  exact hU

private def leviSubalgebraComapMap
    {K L G : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [LieRing G] [LieAlgebra K G] (q : L →ₗ⁅K⁆ G) (T : LieSubalgebra K G) :
    T.comap q →ₗ⁅K⁆ T where
  toFun x := ⟨q x.1, x.2⟩
  map_add' x y := Subtype.ext (q.map_add x.1 y.1)
  map_smul' a x := Subtype.ext (q.map_smul a x.1)
  map_lie' := by
    intro x y
    apply Subtype.ext
    exact q.map_lie x.1 y.1

private theorem leviSubalgebraComapMap_surjective
    {K L G : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [LieRing G] [LieAlgebra K G] (q : L →ₗ⁅K⁆ G)
    (hq : Function.Surjective q) (T : LieSubalgebra K G) :
    Function.Surjective (leviSubalgebraComapMap q T) := by
  intro y
  obtain ⟨x, hx⟩ := hq y
  have hxT : x ∈ T.comap q := by
    change q x ∈ T
    rw [hx]
    exact y.2
  refine ⟨⟨x, hxT⟩, ?_⟩
  apply Subtype.ext
  exact hx

private def leviSubalgebraComapKerToKer
    {K L G : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [LieRing G] [LieAlgebra K G] (q : L →ₗ⁅K⁆ G) (T : LieSubalgebra K G) :
    (leviSubalgebraComapMap q T).ker →ₗ⁅K⁆ q.ker where
  toFun x := ⟨x.1.1, by
    rw [LieHom.mem_ker]
    have hx : leviSubalgebraComapMap q T x.1 = 0 := LieHom.mem_ker.mp x.2
    exact congrArg Subtype.val hx⟩
  map_add' x y := Subtype.ext rfl
  map_smul' a x := Subtype.ext rfl
  map_lie' := by
    intro x y
    apply Subtype.ext
    rfl

private theorem leviSubalgebraComapKerToKer_injective
    {K L G : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [LieRing G] [LieAlgebra K G] (q : L →ₗ⁅K⁆ G) (T : LieSubalgebra K G) :
    Function.Injective (leviSubalgebraComapKerToKer q T) := by
  intro x y h
  have hxy := congrArg (fun z : q.ker ↦ z.1) h
  change x.1.1 = y.1.1 at hxy
  exact Subtype.ext (Subtype.ext hxy)

/-- Let `f : L →ₗ⁅K⁆ L'` be a homomorphism of Lie algebras over a commutative ring `K` with solvable
kernel, and let `T` be a solvable Lie subalgebra of `L'`. Then the preimage of `T` is solvable. -/
private theorem levi_isSolvable_comap
    {K L L' : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [LieRing L'] [LieAlgebra K L'] (f : L →ₗ⁅K⁆ L') [LieAlgebra.IsSolvable f.ker]
    (T : LieSubalgebra K L') (hT : LieAlgebra.IsSolvable T) :
    LieAlgebra.IsSolvable (T.comap f) := by
  let q := leviSubalgebraComapMap f T
  have hker : LieAlgebra.IsSolvable q.ker :=
    (leviSubalgebraComapKerToKer_injective f T).lieAlgebra_isSolvable
  exact LieAlgebra.isSolvable_of_isSolvable_ideal_quotient q.ker hker
    ((LieAlgebra.solvable_iff_equiv_solvable q.quotKerEquivRange).mpr
      (Subtype.val_injective.lieAlgebra_isSolvable (f := q.range.incl)))

private theorem levi_isSolvable_map
    {K L L' : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [LieRing L'] [LieAlgebra K L'] (f : L →ₗ⁅K⁆ L')
    (hf : Function.Surjective f) (I : LieIdeal K L)
    [LieAlgebra.IsSolvable I] : LieAlgebra.IsSolvable (I.map f) := by
  let g : I →ₗ⁅K⁆ I.map f :=
    { (f : L →ₗ[K] L').restrict (fun _ ↦ LieIdeal.mem_map) with
      map_lie' := fun {x y} ↦ Subtype.ext (f.map_lie x.1 y.1) }
  have hg : Function.Surjective g := fun y ↦
    (LieIdeal.mem_map_of_surjective hf y.2).imp fun _ ↦ Subtype.ext
  exact hg.lieAlgebra_isSolvable

private theorem levi_radical_quotient
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] (I : LieIdeal K L)
    (hI : I ≤ LieAlgebra.radical K L) :
    (LieAlgebra.radical K L).map I.mkQ = LieAlgebra.radical K (L ⧸ I) := by
  apply le_antisymm
  · rw [← LieIdeal.solvable_iff_le_radical]
    exact levi_isSolvable_map I.mkQ I.surjective_mkQ (LieAlgebra.radical K L)
  · have : LieAlgebra.IsSolvable I.mkQ.ker := by
      rw [LieIdeal.mkQ_ker]
      exact LieAlgebra.le_solvable_ideal_solvable hI inferInstance
    have hsolv : LieAlgebra.IsSolvable ((LieAlgebra.radical K (L ⧸ I)).comap I.mkQ) :=
      levi_isSolvable_comap I.mkQ
        (LieIdeal.toLieSubalgebra K (L ⧸ I) (LieAlgebra.radical K (L ⧸ I)))
        (LieAlgebra.radicalIsSolvable K (L ⧸ I))
    intro y hy
    obtain ⟨x, rfl⟩ := I.surjective_mkQ y
    exact LieIdeal.mem_map ((LieIdeal.solvable_iff_le_radical (R := K) (L := L) _).mp hsolv hy)

private theorem levi_quotient_radical_isSemisimple
    {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] :
    LieAlgebra.IsSemisimple K (L ⧸ LieAlgebra.radical K L) := by
  have : LieAlgebra.HasTrivialRadical K (L ⧸ LieAlgebra.radical K L) :=
    ⟨by rw [← levi_radical_quotient _ le_rfl, LieIdeal.map_eq_bot_iff, LieIdeal.mkQ_ker]⟩
  exact inferInstance

private theorem levi_split_central_kernel
    {K L G : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [Module.Finite K L]
    [LieRing G] [LieAlgebra K G]
    [LieAlgebra.IsSemisimple K G] (q : L →ₗ⁅K⁆ G)
    (hq : Function.Surjective q)
    (hcentral : ∀ x ∈ q.ker, ∀ y : L, ⁅x, y⁆ = 0) :
    ∃ S : LieSubalgebra K L, LieAlgebra.IsSemisimple K S ∧
      IsCompl (q.ker : Submodule K L) (S : Submodule K L) := by
  have : Module.Finite K G := Module.Finite.of_surjective q.toLinearMap hq
  let eRange : q.range ≃ₗ⁅K⁆ G := LieEquiv.ofBijective q.range.incl
    ⟨Subtype.val_injective, fun y ↦ ⟨⟨y, hq y⟩, rfl⟩⟩
  have : LieAlgebra.IsKilling K (L ⧸ q.ker) :=
    LieAlgebra.isKilling_of_equiv (q.quotKerEquivRange.trans eRange).symm
  obtain ⟨U, hU⟩ :=
    levi_factor_exists_isCompl q.ker hcentral (q.ker : LieSubmodule K L L)
  let S := LieIdeal.toLieSubalgebra K L U
  let qS : S →ₗ⁅K⁆ G := q.comp S.incl
  have hqS : Function.Bijective qS := by
    constructor
    · refine fun x y hxy ↦ Subtype.ext (sub_eq_zero.mp
        (levi_eq_zero_of_mem_of_mem hU ?_ (U.sub_mem x.2 y.2)))
      rw [LieHom.mem_ker, map_sub]
      exact sub_eq_zero.mpr hxy
    · intro y
      obtain ⟨x, rfl⟩ := hq y
      obtain ⟨z, hz, u, hu, rfl⟩ := levi_exists_add_eq hU x
      refine ⟨⟨u, hu⟩, ?_⟩
      rw [map_add, LieHom.mem_ker.mp hz, zero_add]
      rfl
  have : LieAlgebra.IsKilling K S :=
    LieAlgebra.isKilling_of_equiv (LieEquiv.ofBijective qS hqS).symm
  exact ⟨S, inferInstance, LieSubmodule.isCompl_toSubmodule.mpr hU⟩

private theorem levi_abelian_radical_map
    {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] :
    let R := LieAlgebra.radical K L
    let V := leviHomScalarMaps (L := L) R
    let P : LieSubmodule K L V := ⁅R, ⊤⁆
    ∃ f : V, (∀ r : R, f.1 r = r) ∧ (∀ x : L, ⁅x, f⁆ ∈ P) := by
  let R := LieAlgebra.radical K L
  let V := leviHomScalarMaps (L := L) R
  let Z := (leviHomVanishing R).comap V.incl
  let P : LieSubmodule K L V := ⁅R, ⊤⁆
  let Wbar := Z.map (LieSubmodule.Quotient.mk' P)
  have hRaction : ∀ x ∈ R, ∀ m : V ⧸ P, ⁅x, m⁆ = 0 := by
    intro x hx m
    induction m using Submodule.Quotient.induction_on with
    | _ f =>
      change LieSubmodule.Quotient.mk' P ⁅x, f⁆ = 0
      rw [LieSubmodule.Quotient.mk_eq_zero]
      exact LieSubmodule.lie_mem_lie hx (LieSubmodule.mem_top f)
  let _ : LieAlgebra.IsSemisimple K (L ⧸ R) :=
    levi_quotient_radical_isSemisimple
  obtain ⟨C, hC⟩ := levi_factor_exists_isCompl R hRaction Wbar
  obtain ⟨p, hp⟩ := leviHomScalarMaps_exists_apply_eq_self R
  obtain ⟨_, ⟨z, hz, rfl⟩, c, hc, hzc⟩ :=
    levi_exists_add_eq hC (LieSubmodule.Quotient.mk' P p)
  have hfbar : LieSubmodule.Quotient.mk' P (p - z) = c := by
    rw [map_sub, ← hzc]
    exact add_sub_cancel_left _ _
  refine ⟨p - z, fun r ↦ ?_, fun x ↦ ?_⟩
  · have hzr : z.1 r = 0 := hz r
    change p.1 r - z.1 r = r
    rw [hp, hzr, sub_zero]
  · rw [← LieSubmodule.Quotient.mk_eq_zero, LieModuleHom.map_lie, hfbar]
    refine levi_eq_zero_of_mem_of_mem hC ?_ (C.lie_mem hc)
    rw [← hfbar, ← LieModuleHom.map_lie]
    exact LieSubmodule.mem_map_of_mem
      (levi_lie_mem_HomVanishing_of_mem_scalarMaps R (p - z) x)

private def leviTheta
    {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) (f : leviHomScalarMaps (L := L) I) :
    I →ₗ[K] leviHomScalarMaps I where
  toFun x := ⁅(x.1 : L), f⁆
  map_add' x y := by rw [Submodule.coe_add, add_lie]
  map_smul' a x := by
    change ⁅((a • x).1 : L), f⁆ = (RingHom.id K) a • ⁅(x.1 : L), f⁆
    rw [RingHom.id_apply, SetLike.val_smul, smul_lie]

private theorem levi_lie_le_range_theta
    {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) (hI : IsLieAbelian I)
    (f : leviHomScalarMaps (L := L) I) (hf : ∀ r : I, f.1 r = r) :
    (⁅I, (⊤ : LieSubmodule K L (leviHomScalarMaps I))⁆ :
        LieSubmodule K L (leviHomScalarMaps I)).toSubmodule ≤
      LinearMap.range (leviTheta I f) := by
  rw [LieSubmodule.lieIdeal_oper_eq_linear_span]
  rw [Submodule.span_le]
  rintro g ⟨r, v, rfl⟩
  obtain ⟨a, ha⟩ := v.1.2
  refine ⟨a • r, ?_⟩
  apply Subtype.ext
  ext y
  change
    ((⁅((a • r).1 : L), (f.1 : L →ₗ[K] I)⁆ : L →ₗ[K] I) y : L) =
      ((⁅(r.1 : L), (v.1.1 : L →ₗ[K] I)⁆ : L →ₗ[K] I) y : L)
  rw [LieHom.lie_apply, LieHom.lie_apply]
  change
    ⁅(a • r : I).1, (f.1 y).1⁆ - (f.1 ⁅(a • r : I).1, y⁆).1 =
      ⁅r.1, (v.1.1 y).1⁆ - (v.1.1 ⁅r.1, y⁆).1
  have hry : ⁅r.1, y⁆ ∈ I := lie_mem_left K L I r.1 y r.2
  have hary : ⁅(a • r : I).1, y⁆ ∈ I :=
    lie_mem_left K L I (a • r).1 y (a • r).2
  have hrv : ⁅r.1, (v.1.1 y).1⁆ = 0 :=
    congrArg Subtype.val (hI.trivial r (v.1.1 y))
  have harf : ⁅(a • r : I).1, (f.1 y).1⁆ = 0 :=
    congrArg Subtype.val (hI.trivial (a • r) (f.1 y))
  rw [hrv, harf, zero_sub, zero_sub]
  have hv := congrArg Subtype.val (ha (⟨⁅r.1, y⁆, hry⟩ : I))
  have hfv := congrArg Subtype.val (hf (⟨⁅(a • r : I).1, y⁆, hary⟩ : I))
  rw [hv, hfv]
  simp only [SetLike.val_smul, smul_lie]

private def leviStabilizer
    {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) (f : leviHomScalarMaps (L := L) I) :
    LieSubalgebra K L where
  carrier := {x | ⁅x, f⁆ = 0}
  zero_mem' := by
    change ⁅0, f⁆ = 0
    rw [zero_lie]
  add_mem' {x y} hx hy := by
    change ⁅x + y, f⁆ = 0
    rw [add_lie, hx, hy, add_zero]
  smul_mem' a x hx := by
    change ⁅a • x, f⁆ = 0
    rw [smul_lie, hx, smul_zero]
  lie_mem' := by
    intro x y hx hy
    change ⁅⁅x, y⁆, f⁆ = 0
    rw [lie_lie, hx, hy]
    simp

/-- Over a field of characteristic zero, if `T` is a semisimple Lie subalgebra of a Lie subalgebra
`H` of a finite-dimensional Lie algebra `L`, then its image `T.map H.incl` in `L` is semisimple. -/
private theorem levi_isSemisimple_map_incl
    {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] {H : LieSubalgebra K L} (T : LieSubalgebra K H)
    (hT : LieAlgebra.IsSemisimple K T) :
    LieAlgebra.IsSemisimple K (T.map H.incl) := by
  have hHincl : Function.Injective H.incl := Subtype.val_injective
  let eTS : T ≃ₗ⁅K⁆ T.map H.incl := LieSubalgebra.equivMapOfInjective H.incl T hHincl
  let _ : LieAlgebra.IsKilling K T := inferInstance
  let _ : LieAlgebra.IsKilling K (T.map H.incl) := LieAlgebra.isKilling_of_equiv eTS
  infer_instance

private theorem levi_exists_of_abelian_radical
    {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] (hR : IsLieAbelian (LieAlgebra.radical K L)) :
    ∃ S : LieSubalgebra K L, LieAlgebra.IsSemisimple K S ∧
      IsCompl (LieAlgebra.radical K L : Submodule K L) (S : Submodule K L) := by
  let R := LieAlgebra.radical K L
  obtain ⟨f, hf, hfP⟩ := levi_abelian_radical_map (K := K) (L := L)
  let H := leviStabilizer R f
  have hHR : (H : Submodule K L) ⊔ (R : Submodule K L) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨r, hr⟩ := levi_lie_le_range_theta R hR f hf (hfP x)
    refine Submodule.mem_sup.mpr ⟨x - r.1, ?_, r.1, r.2, sub_add_cancel _ _⟩
    change ⁅x - r.1, f⁆ = 0
    rw [sub_lie, ← hr]
    exact sub_self _
  let qH : H →ₗ⁅K⁆ L ⧸ R := R.mkQ.comp H.incl
  have hker : (qH.ker : Submodule K H) =
      (R : Submodule K L).comap (H : Submodule K L).subtype := by
    ext x
    exact R.mkQ_eq_zero
  have hqH : Function.Surjective qH := by
    intro y
    obtain ⟨x, rfl⟩ := R.surjective_mkQ y
    obtain ⟨h, hh, r, hr, rfl⟩ := Submodule.mem_sup.mp (hHR ▸ Submodule.mem_top (x := x))
    refine ⟨⟨h, hh⟩, ?_⟩
    rw [map_add, R.mkQ_eq_zero.mpr hr, add_zero]
    rfl
  have hcentral : ∀ x ∈ qH.ker, ∀ y : H, ⁅x, y⁆ = 0 := by
    intro x hx y
    have hxR : x.1 ∈ R := R.mkQ_eq_zero.mp hx
    have heval : ⁅x.1, f.1 y.1⁆ - f.1 ⁅x.1, y.1⁆ = 0 :=
      congrArg (fun g : leviHomScalarMaps (L := L) R ↦ g.1 y.1) x.2
    have hab : ⁅x.1, f.1 y.1⁆ = 0 := hR.trivial ⟨x.1, hxR⟩ (f.1 y.1)
    have hfix := hf (⟨⁅x.1, y.1⁆, lie_mem_left K L R x.1 y.1 hxR⟩ : R)
    rw [hab, zero_sub, neg_eq_zero, hfix] at heval
    have hzero := congrArg Subtype.val heval
    exact Subtype.ext hzero
  let _ : LieAlgebra.IsSemisimple K (L ⧸ R) :=
    levi_quotient_radical_isSemisimple
  obtain ⟨T, hTsemi, hT⟩ := levi_split_central_kernel qH hqH hcentral
  exact ⟨T.map H.incl, levi_isSemisimple_map_incl T hTsemi,
    levi_isCompl_map_of_isCompl_comap hHR (hker ▸ hT)⟩

private theorem levi_radical_comap_semisimple
    {K L G : Type*} [Field K]
    [LieRing L] [LieAlgebra K L] [Module.Finite K L]
    [LieRing G] [LieAlgebra K G] (q : L →ₗ⁅K⁆ G)
    (hq : Function.Surjective q) (T : LieSubalgebra K G)
    [LieAlgebra.IsSemisimple K T] [LieAlgebra.IsSolvable q.ker] :
    LieAlgebra.radical K (T.comap q) = (leviSubalgebraComapMap q T).ker := by
  have : Module.Finite K G := Module.Finite.of_surjective q.toLinearMap hq
  let qT := leviSubalgebraComapMap q T
  have hqT : Function.Surjective qT := leviSubalgebraComapMap_surjective q hq T
  have _ : LieAlgebra.IsSolvable qT.ker :=
    (leviSubalgebraComapKerToKer_injective q T).lieAlgebra_isSolvable
  apply le_antisymm
  · rw [← LieIdeal.map_eq_bot_iff]
    have hsolv : LieAlgebra.IsSolvable ((LieAlgebra.radical K (T.comap q)).map qT) :=
      levi_isSolvable_map qT hqT (LieAlgebra.radical K (T.comap q))
    have hle : (LieAlgebra.radical K (T.comap q)).map qT ≤
        LieAlgebra.radical K T :=
      (LieIdeal.solvable_iff_le_radical (R := K) (L := T) _).mp hsolv
    simpa using hle
  · exact (LieIdeal.solvable_iff_le_radical (R := K) (L := T.comap q) _).mp inferInstance

private theorem levi_derived_radical_lt
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L]
    (hR : ¬ IsLieAbelian (LieAlgebra.radical K L)) :
    ⁅LieAlgebra.radical K L, LieAlgebra.radical K L⁆ <
      LieAlgebra.radical K L := by
  let R := LieAlgebra.radical K L
  let D : LieIdeal K L := ⁅R, R⁆
  have hRne : R ≠ ⊥ := by
    intro h
    apply hR
    rw [show LieAlgebra.radical K L = ⊥ from h]
    infer_instance
  let _ : Nontrivial R :=
    (LieSubmodule.nontrivial_iff_ne_bot K L L).mpr hRne
  have hder : LieAlgebra.derivedSeries K R 1 < ⊤ :=
    LieAlgebra.derivedSeries_lt_top_of_solvable K R
  have hDle : D ≤ R := LieSubmodule.lie_le_left R R
  refine lt_of_le_of_ne hDle ?_
  intro hEq
  change D = R at hEq
  have htop : LieAlgebra.derivedSeries K R 1 = ⊤ := by
    rw [LieIdeal.derivedSeries_eq_derivedSeriesOfIdeal_comap]
    change D.comap R.incl = ⊤
    rw [hEq]
    exact LieIdeal.comap_incl_self R
  exact hder.ne htop

private theorem levi_quotient_derived_radical_abelian
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] :
    let R := LieAlgebra.radical K L
    let D : LieIdeal K L := ⁅R, R⁆
    IsLieAbelian (LieAlgebra.radical K (L ⧸ D)) := by
  intro R D
  rw [← levi_radical_quotient D (LieSubmodule.lie_le_left R R),
    LieSubmodule.lie_abelian_iff_lie_self_eq_bot, ← LieIdeal.map_bracket_eq _ D.surjective_mkQ,
    LieIdeal.map_eq_bot_iff, LieIdeal.mkQ_ker]

private theorem levi_decomposition_aux
    {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [Module.Finite K L] :
    ∃ S : LieSubalgebra K L, LieAlgebra.IsSemisimple K S ∧
      IsCompl (LieAlgebra.radical K L : Submodule K L) (S : Submodule K L) := by
  let R := LieAlgebra.radical K L
  by_cases hRabelian : IsLieAbelian R
  · exact levi_exists_of_abelian_radical hRabelian
  · let D : LieIdeal K L := ⁅R, R⁆
    let q := D.mkQ
    have hq : Function.Surjective q := D.surjective_mkQ
    have hDle : D ≤ R := LieSubmodule.lie_le_left R R
    obtain ⟨T, hTsemi, hT⟩ :=
      levi_exists_of_abelian_radical (levi_quotient_derived_radical_abelian (K := K) (L := L))
    let L₁ := T.comap q
    have _ : LieAlgebra.IsSolvable q.ker := by
      rw [LieIdeal.mkQ_ker]
      exact LieAlgebra.le_solvable_ideal_solvable hDle inferInstance
    have hRad₁ : LieAlgebra.radical K L₁ = (leviSubalgebraComapMap q T).ker :=
      levi_radical_comap_semisimple q hq T
    have hlt : Module.finrank K (LieAlgebra.radical K L₁) < Module.finrank K R := by
      rw [hRad₁]
      refine (LinearMap.finrank_le_finrank_of_injective
        (leviSubalgebraComapKerToKer_injective q T)).trans_lt ?_
      rw [LieIdeal.mkQ_ker]
      exact Submodule.finrank_lt_finrank_of_lt (levi_derived_radical_lt hRabelian)
    obtain ⟨S₁, hS₁semi, hS₁⟩ := levi_decomposition_aux (K := K) (L := L₁)
    have hRadQ : R.map q = LieAlgebra.radical K (L ⧸ D) :=
      levi_radical_quotient D hDle
    have hL₁R : (L₁ : Submodule K L) ⊔ (R : Submodule K L) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      obtain ⟨a, ha, t, ht, hat⟩ :=
        Submodule.mem_sup.mp (hT.sup_eq_top ▸ Submodule.mem_top (x := q x))
      obtain ⟨r, rfl⟩ := LieIdeal.mem_map_of_surjective hq (hRadQ.symm ▸ ha : a ∈ R.map q)
      refine Submodule.mem_sup.mpr ⟨x - r.1, ?_, r.1, r.2, sub_add_cancel _ _⟩
      change q (x - r.1) ∈ T
      rwa [map_sub, ← hat, add_sub_cancel_left]
    have hker : (LieAlgebra.radical K L₁ : Submodule K L₁) =
        (R : Submodule K L).comap (L₁ : Submodule K L).subtype := by
      rw [hRad₁]
      ext s
      constructor
      · intro hs
        exact hDle (D.mkQ_eq_zero.mp (congrArg Subtype.val (LieHom.mem_ker.mp hs)))
      · intro hs
        refine LieHom.mem_ker.mpr (Subtype.ext (Submodule.disjoint_def.mp hT.disjoint _ ?_ s.2))
        change q s.1 ∈ LieAlgebra.radical K (L ⧸ D)
        rw [← hRadQ]
        exact LieIdeal.mem_map hs
    exact ⟨S₁.map L₁.incl, levi_isSemisimple_map_incl S₁ hS₁semi,
      levi_isCompl_map_of_isCompl_comap hL₁R (hker ▸ hS₁)⟩
termination_by Module.finrank K (LieAlgebra.radical K L)
decreasing_by exact hlt

/--
**Levi decomposition.** Let $L$ be a finite-dimensional Lie algebra over a field $K$ of
characteristic zero, and let $\operatorname{rad}(L)$ be its radical, the largest solvable ideal
of $L$. Then there is a semisimple Lie subalgebra $S$ of $L$ (a Levi factor) such that
$L = \operatorname{rad}(L) \oplus S$ as $K$-vector spaces, that is,
$\operatorname{rad}(L) + S = L$ and $\operatorname{rad}(L) \cap S = 0$.

Proves `Wanted` entry `levi_decomposition`.

Proof: Weyl's complete reducibility theorem is proved with the trace-form Casimir operator. The
Levi factor is then constructed for an abelian radical and the general case follows by induction
through the derived ideal of the radical.

Source: E. E. Levi, Atti Accad. Sci.
Torino 1905 and A. I. Malcev, Izv. Akad. Nauk SSSR 1945; Bourbaki, Lie I; Lean states K-module
direct sum form over char-zero fields.
-/
public theorem levi_decomposition
    {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] :
    ∃ (S : LieSubalgebra K L), LieAlgebra.IsSemisimple K S ∧
      (↑(LieAlgebra.radical K L) + (S : Submodule K L) = (⊤ : Submodule K L)) ∧
      (↑(LieAlgebra.radical K L) ⊓ (S : Submodule K L) = (⊥ : Submodule K L)) := by
  obtain ⟨S, hS, hcompl⟩ := levi_decomposition_aux (K := K) (L := L)
  exact ⟨S, hS, hcompl.sup_eq_top, hcompl.inf_eq_bot⟩

end MathlibExt.Algebra.Lie.LandmarkWanted
