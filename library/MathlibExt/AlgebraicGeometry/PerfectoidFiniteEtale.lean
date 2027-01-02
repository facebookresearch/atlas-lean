/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidLocalModels
import MathlibExt.RingTheory.Etale.FrobeniusPushout
import MathlibExt.AlgebraicGeometry.PerfectoidCompletionPair
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation

/-!
# Finite étale morphisms of affine perfectoids

Every nonzero finite étale algebra over an affine perfectoid of characteristic `p` underlies a
finite étale map of affine perfectoids.
-/

noncomputable section

namespace MathlibExt.AlgebraicGeometry.PerfectoidLocalModels

open AffinePerfectoidVSite CategoryTheory Filter
open MathlibExt.RingTheory.CompleteHuberPairModels
open scoped Topology

variable {p : ℕ} [Fact p.Prime]

namespace FiniteEtaleAlgebra

variable (P : Affine p)

private def t : P.plus :=
  ⟨P.parameter, P.mem_plus_of_isTopologicallyNilpotent P.parameter_nilpotent⟩

private lemma localization : IsLocalization.Away (t P) P.ring := by
  apply IsLocalization.Away.mk (t P) P.parameter.isUnit
  · intro x
    obtain ⟨n, hn⟩ := (P.eventually_pow_mul_mem P.parameter_nilpotent x).exists
    exact ⟨n, ⟨_, hn⟩, mul_comm _ _⟩
  · intro a b h
    exact ⟨0, congrArg _ (show a = b from Subtype.ext h)⟩

private lemma plus_root (x : P.plus) : ∃ y : P.plus, y ^ p = x := by
  obtain ⟨y, hy : y ^ p = x⟩ := P.perfectRing.bijective_frobenius.2 x
  refine ⟨⟨y, Subring.isIntegrallyClosedIn_iff.mp P.plus_integral
    (.of_pow (Fact.out : p.Prime).pos ?_)⟩, Subtype.ext hy⟩
  rw [hy]
  exact isIntegral_algebraMap (x := x)

variable (B : Type) [CommRing B] [Algebra P.ring B]

private lemma etale_frobenius [Algebra.Etale P.ring B] [CharP B p] :
    Function.Bijective (frobenius B p) := by
  have h := RingHom.Etale.isPushout_frobenius p (φ := algebraMap P.ring B)
    (RingHom.etale_algebraMap.mpr inferInstance)
  have hi : IsIso (CommRingCat.ofHom (frobenius P.ring p)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr P.perfectRing.bijective_frobenius
  exact (ConcreteCategory.isIso_iff_bijective _).mp (h.isIso_inr_of_isIso hi)

private lemma integral_multiple [Module.Finite P.ring B] (x : B) :
    ∃ n : ℕ, IsIntegral P.plus (t P ^ n • x) := by
  have := localization P
  obtain ⟨⟨m, n, rfl⟩, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (Submonoid.powers (t P)) x (Algebra.IsIntegral.isIntegral (R := P.ring) x)
  exact ⟨n, hm⟩

section Lattice

variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]

private lemma scale_mono (a : A) {L : Submodule A M} {x : M} {n m : ℕ}
    (hx : a ^ n • x ∈ L) (hn : n ≤ m) : a ^ m • x ∈ L := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm, pow_add, mul_smul]
  exact L.smul_mem _ hx

private lemma absorb (a : A) (L : Submodule A M) (hL : ∀ x, ∃ n : ℕ, a ^ n • x ∈ L)
    {N : Submodule A M} (hN : N.FG) : ∃ n : ℕ, ∀ x ∈ N, a ^ n • x ∈ L := by
  induction N, hN using Submodule.fg_induction with
  | singleton x =>
    obtain ⟨n, hn⟩ := hL x
    refine ⟨n, fun y hy ↦ ?_⟩
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [smul_comm]
    exact L.smul_mem b hn
  | sup N₁ N₂ _ _ ih₁ ih₂ =>
    obtain ⟨n, hn⟩ := ih₁
    obtain ⟨m, hm⟩ := ih₂
    refine ⟨max n m, fun x hx ↦ ?_⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    rw [smul_add]
    exact L.add_mem (scale_mono a (hn y hy) (le_max_left _ _))
      (scale_mono a (hm z hz) (le_max_right _ _))

end Lattice

variable {B}

private def frobeniusImage [CharP B p] (L : Submodule P.plus B) : Submodule P.plus B where
  carrier := {x | ∃ y ∈ L, y ^ p = x}
  zero_mem' := ⟨0, L.zero_mem, zero_pow (Fact.out : p.Prime).ne_zero⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, L.add_mem hx hy, add_pow_char x y p⟩
  smul_mem' := by
    rintro a _ ⟨x, hx, rfl⟩
    obtain ⟨b, rfl⟩ := plus_root P a
    exact ⟨b • x, L.smul_mem _ hx, smul_pow b x p⟩

-- Frobenius improves a bound of order `m` on all powers to one of order `m - 1`
-- whenever `m` exceeds the fixed cost of comparing the lattice with its Frobenius image.
private lemma uniform_exponent [CharP B p] (hf : Function.Bijective (frobenius B p))
    (L : Submodule P.plus B) (hL : L.FG) (h : ∀ x : B, ∃ n : ℕ, t P ^ n • x ∈ L) :
    ∃ c : ℕ, ∀ x : B, IsIntegral P.plus x → t P ^ c • x ∈ L := by
  have hF : ∀ x : B, ∃ n : ℕ, t P ^ n • x ∈ frobeniusImage P L := by
    intro x
    obtain ⟨y, rfl⟩ := hf.2 x
    obtain ⟨n, hn⟩ := h y
    exact ⟨n * p, _, hn, by rw [smul_pow, ← pow_mul, frobenius_def]⟩
  obtain ⟨c, hc⟩ := absorb (t P) _ hF hL
  refine ⟨c + 1, fun x hx ↦ ?_⟩
  obtain ⟨m, hm⟩ := absorb (t P) L h hx.fg_adjoin_singleton
  have hpow (k : ℕ) : t P ^ m • x ^ k ∈ L :=
    hm _ ((Algebra.adjoin P.plus {x}).pow_mem (Algebra.subset_adjoin rfl) k)
  clear hm
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases he : m ≤ c + 1
    · exact scale_mono (t P) (by simpa using hpow 1 : t P ^ m • x ∈ L) he
    refine ih (m - 1) (by omega) (fun k ↦ ?_)
    have hle : c + m ≤ (m - 1) * p := by
      have := Nat.mul_le_mul_left (m - 1) (Fact.out : p.Prime).two_le
      omega
    have hmem := hc _ (hpow (k * p))
    rw [← mul_smul, ← pow_add] at hmem
    obtain ⟨y, hy, hy'⟩ := scale_mono (t P) hmem hle
    have e : y = t P ^ (m - 1) • x ^ k := by
      apply hf.1
      rw [frobenius_def, frobenius_def, smul_pow, ← pow_mul, ← pow_mul, hy']
    exact e ▸ hy

variable [TopologicalSpace B] [IsModuleTopology P.ring B]

private lemma exists_lattice (B : Type) [CommRing B] [Algebra P.ring B] [TopologicalSpace B]
    [IsModuleTopology P.ring B] [Module.Finite P.ring B] :
    ∃ L : Submodule P.plus B, L.FG ∧ (L : Set B) ∈ 𝓝 0 := by
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' P.ring B
  let f : (Fin n → P.plus) →ₗ[P.plus] (Fin n → P.ring) :=
    LinearMap.pi fun i ↦ (Algebra.linearMap P.plus P.ring).comp (LinearMap.proj i)
  let q := (g.restrictScalars P.plus).comp f
  refine ⟨q.range, Submodule.fg_range q, ?_⟩
  let U := Set.pi Set.univ (fun _ : Fin n ↦ (P.plus : Set P.ring))
  have ho : IsOpen U := isOpen_set_pi Set.finite_univ (fun _ _ ↦ P.plus_open)
  have h0 : (0 : Fin n → P.ring) ∈ U := fun _ _ ↦ P.plus.zero_mem
  have hm := (IsModuleTopology.isOpenMap_of_surjective hg).image_mem_nhds (ho.mem_nhds h0)
  rw [map_zero] at hm
  apply mem_of_superset hm
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨fun i ↦ ⟨x i, hx i trivial⟩, rfl⟩

private lemma lattice_absorbs (L : Submodule P.plus B) (hL : (L : Set B) ∈ 𝓝 0) (x : B) :
    ∃ n : ℕ, t P ^ n • x ∈ L := by
  have hc : Continuous (fun a : P.ring ↦ a • x) := continuous_id.smul continuous_const
  have hv : {a : P.ring | a • x ∈ L} ∈ 𝓝 0 :=
    hc.continuousAt.preimage_mem_nhds (by simpa using hL)
  exact P.parameter_nilpotent.exists_pow_mem_of_mem_nhds hv

private lemma lattice_small (L : Submodule P.plus B) (hL : L.FG) :
    ∀ V ∈ 𝓝 (0 : B), ∀ᶠ n : ℕ in atTop, ∀ x ∈ L, t P ^ n • x ∈ V := by
  have := IsModuleTopology.toContinuousAdd P.ring B
  induction L, hL using Submodule.fg_induction with
  | singleton x =>
    intro V hV
    have hc : Continuous (fun a : P.ring ↦ a • x) := continuous_id.smul continuous_const
    have hv : {a : P.ring | a • x ∈ V} ∈ 𝓝 0 :=
      hc.continuousAt.preimage_mem_nhds (by simpa using hV)
    obtain ⟨W, hW, hw⟩ := P.uniform _ hv
    filter_upwards [P.parameter_nilpotent.eventually_mem hW] with n hn y hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [← mul_smul]
    exact hw _ hn _ (P.plus_bound a.property)
  | sup L₁ L₂ _ _ ih₁ ih₂ =>
    intro V hV
    have h : {z : B × B | z.1 + z.2 ∈ V} ∈ 𝓝 ((0 : B), (0 : B)) :=
      continuous_add.continuousAt.preimage_mem_nhds (by simpa using hV)
    rw [nhds_prod_eq] at h
    obtain ⟨U, hU, W, hW, hu⟩ := mem_prod_iff.mp h
    filter_upwards [ih₁ U hU, ih₂ W hW] with n hn hm x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    rw [smul_add]
    exact hu (a := (t P ^ n • y, t P ^ n • z)) ⟨hn y hy, hm z hz⟩

variable [IsTopologicalRing B]

omit [IsModuleTopology P.ring B] in
private lemma scale_nhds (n : ℕ) {U : Set B} (hU : U ∈ 𝓝 (0 : B)) :
    (fun x : B ↦ t P ^ n • x) '' U ∈ 𝓝 (0 : B) := by
  have h := (isOpenMap_smul (α := B) (P.parameter ^ n)).image_mem_nhds hU
  rw [smul_zero] at h
  simpa only [Units.smul_def, Units.val_pow_eq_pow_val, Subring.smul_def, Subring.coe_pow, t]
    using h

omit [IsModuleTopology P.ring B] in
private lemma integral_open [Module.Finite P.ring B] (L : Submodule P.plus B) (hL : L.FG)
    (ho : (L : Set B) ∈ 𝓝 0) : IsOpen (integralClosure P.plus B : Set B) := by
  obtain ⟨n, hn⟩ := absorb (t P) (integralClosure P.plus B).toSubmodule
    (integral_multiple P B) hL
  apply (integralClosure P.plus B).toSubring.toAddSubgroup.isOpen_of_mem_nhds (g := 0)
  apply mem_of_superset (scale_nhds P n ho)
  rintro _ ⟨x, hx, rfl⟩
  exact hn x hx

private lemma integral_bounded [CharP B p] (hf : Function.Bijective (frobenius B p))
    (L : Submodule P.plus B) (hL : L.FG) (ho : (L : Set B) ∈ 𝓝 0)
    (hi : IsOpen (integralClosure P.plus B : Set B)) :
    IsBoundedSet B (integralClosure P.plus B) := by
  obtain ⟨c, hc⟩ := uniform_exponent P hf L hL (lattice_absorbs P L ho)
  intro V hV
  obtain ⟨n, hn⟩ := (lattice_small P L hL V hV).exists
  refine ⟨_, scale_nhds P (n + c) (hi.mem_nhds (integralClosure P.plus B).zero_mem), ?_⟩
  rintro _ ⟨y, hy, rfl⟩ x hx
  rw [smul_mul_assoc, pow_add, mul_smul]
  exact hn _ (hc _ ((integralClosure P.plus B).mul_mem hy hx))

end FiniteEtaleAlgebra

open FiniteEtaleAlgebra in
/-- A nonzero finite étale algebra over the ring of `P` underlies a finite étale map to `P`. -/
public theorem exists_finiteEtale (P : Affine p) (B : Type) [CommRing B] [Nontrivial B]
    [Algebra P.ring B] [Module.Finite P.ring B] [Algebra.Etale P.ring B] :
    ∃ (Q : Affine p) (f : Q ⟶ P) (e : Q.ring ≃+* B), IsFiniteEtale f ∧
      e.toRingHom.comp f.hom = algebraMap P.ring B := by
  have : CharP B p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (by
    simpa only [map_natCast, map_zero] using
      congrArg (algebraMap P.ring B) (CharP.cast_eq_zero P.ring p))
  have : Module.FinitePresentation P.ring B :=
    (Module.FinitePresentation.iff_finitePresentation_of_finite P.ring B).mpr inferInstance
  have : Module.Projective P.ring B := Module.Flat.projective_of_finitePresentation
  let : TopologicalSpace B := moduleTopology P.ring B
  have : IsModuleTopology P.ring B := inferInstance
  have : IsTopologicalRing B := IsModuleTopology.isTopologicalRing P.ring B
  let : UniformSpace B := IsTopologicalAddGroup.rightUniformSpace B
  have : IsUniformAddGroup B := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace B := Module.Finite.completeSpace_of_isModuleTopology P.ring B
  have : T2Space B := by
    obtain ⟨_, _, g, _, hg, _⟩ := Module.Finite.exists_comp_eq_id_of_projective P.ring B
    exact T2Space.of_injective_continuous hg (IsModuleTopology.continuous_of_linearMap g)
  have hf := etale_frobenius P B
  obtain ⟨L, hL, ho⟩ := exists_lattice P B
  have hi := integral_open P L hL ho
  have hb := integral_bounded P hf L hL ho hi
  let u : Bˣ := Units.map (algebraMap P.ring B).toMonoidHom P.parameter
  have hc := continuous_algebraMap P.ring B
  have hu : IsTopologicallyNilpotent (u : B) := P.parameter_nilpotent.map hc
  let Q := CharPPerfectoidPair.ofBounded (integralClosure P.plus B).toSubring u hi
    inferInstance hb hu p hf.2
  let f : Q ⟶ P := ⟨algebraMap P.ring B, hc,
    fun x hx ↦ isIntegral_algebraMap (x := (⟨x, hx⟩ : P.plus))⟩
  refine ⟨Q, f, RingEquiv.refl B, ?_, rfl⟩
  unfold IsFiniteEtale
  change letI := (algebraMap P.ring B).toAlgebra
         Module.Finite P.ring B ∧ Algebra.Etale P.ring B ∧ _
  rw [toAlgebra_algebraMap]
  exact ⟨inferInstance, inferInstance, fun _ ↦ Iff.rfl⟩

end MathlibExt.AlgebraicGeometry.PerfectoidLocalModels
