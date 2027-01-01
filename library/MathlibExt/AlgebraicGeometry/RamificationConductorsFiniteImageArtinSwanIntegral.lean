/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.FiniteRamificationConductors
import MathlibExt.RepresentationTheory.BrauerInduction
import MathlibExt.RingTheory.DiscreteValuationRing.InertiaAdjoinUniformizer
import MathlibExt.RingTheory.RamificationInertia.DifferentRamification
import MathlibExt.RingTheory.RamificationInertia.IGQuotient
import MathlibExt.RingTheory.RamificationInertia.WildInertiaComplement
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RepresentationTheory.Character
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.Topology.Algebra.Module.Cardinality

noncomputable section

/-!
# Integrality of Artin and Swan conductors

Authors: Jean-Pierre Serre.
Source: Corps Locaux, Chapter VI, §2, Artin characters and conductors;
https://doi.org/10.1007/978-1-4757-5673-9.

The local fields, valuation ring, decomposition group, lower groups,
representation and invariant subspaces are actual Mathlib objects.
The conductors are computed from a certified bound N with G_N=1. The
existence of such a bound, i.e. the termination of the lower filtration of a
finite Galois extension of nonarchimedean local fields (Serre, Corps Locaux,
Chapter IV, §1), is proved in
`MathlibExt.AlgebraicGeometry.RamificationConductorsExistsLowerGroupEqBot`;
the completed bound-independence laws then make the conductors intrinsic.
For a finite Galois extension L/K of nonarchimedean local fields, a prime ell
and a finite-dimensional Q_ell-representation of the decomposition group of
the valuation ring of L over K, `finiteImage_artin_swan_integral` proves that
the Artin and Swan conductors of the representation, computed from any bound N
with G_N=1, are natural numbers.
-/

namespace WantedExt.AlgebraicGeometry.RamificationConductors

open ValuativeRel
open MathlibExt.NumberTheory.FiniteRamificationConductors
open IsLocalRing IsDiscreteValuationRing

universe u v w

/-! ## Sums over cosets -/

section Cosets

variable {H : Type*} [Group H] [Fintype H] {A : Type*} [AddCommMonoid A]

open scoped Classical in
private theorem card_filter_mem (M : Subgroup H) :
    (Finset.univ.filter fun t : H => t ∈ M).card = Nat.card M := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

open scoped Classical in
private theorem sum_coset (M : Subgroup H) (g : H) (f : H → A) :
    ∑ h with (QuotientGroup.mk h : H ⧸ M) = QuotientGroup.mk g, f h =
      ∑ t with t ∈ M, f (g * t) := by
  refine Finset.sum_bij' (fun h _ => g⁻¹ * h) (fun t _ => g * t) ?_ ?_ ?_ ?_ ?_
  · intro h hh
    simpa using QuotientGroup.eq.mp (Finset.mem_filter.mp hh).2.symm
  · intro t ht
    have h1 : (g : H ⧸ M) = (g * t : H) := QuotientGroup.eq.mpr (by simpa using ht)
    simpa using h1.symm
  · intro h _; simp
  · intro t _; simp
  · intro h _; simp

open scoped Classical in
/-- A sum over a union of cosets is divisible by `d` if each coset sum is. -/
private theorem dvd_sum_of_cosets (M : Subgroup H) (Z : Finset H) (f : H → ℕ) (d : ℕ)
    (hZ : ∀ h ∈ Z, ∀ t ∈ M, h * t ∈ Z) (hd : ∀ h ∈ Z, d ∣ ∑ t with t ∈ M, f (h * t)) :
    d ∣ ∑ h ∈ Z, f h := by
  rw [← Finset.sum_fiberwise Z (fun h : H => (h : H ⧸ M)) f]
  refine Finset.dvd_sum fun q _ => ?_
  rcases (Z.filter fun h : H => (h : H ⧸ M) = q).eq_empty_or_nonempty with h0 | ⟨g, hg⟩
  · rw [h0, Finset.sum_empty]; exact dvd_zero d
  obtain ⟨hgZ, rfl⟩ := Finset.mem_filter.mp hg
  have h1 : (Z.filter fun h : H => (h : H ⧸ M) = g) =
      Finset.univ.filter fun h : H => (h : H ⧸ M) = g := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro h2
    have h3 : g⁻¹ * h ∈ M := QuotientGroup.eq.mp h2.symm
    simpa using hZ g hgZ _ h3
  rw [h1, sum_coset]
  exact hd g hgZ

open scoped Classical in
/-- Averaging over the cosets of `M`. -/
private theorem card_nsmul_sum (M : Subgroup H) (Z : Finset H) (f : H → A)
    (hZ : ∀ h ∈ Z, ∀ t ∈ M, h * t ∈ Z) :
    Nat.card M • ∑ h ∈ Z, f h = ∑ h ∈ Z, ∑ t with t ∈ M, f (h * t) := by
  rw [Finset.sum_comm]
  have h1 : ∀ t ∈ Finset.univ.filter (fun t : H => t ∈ M),
      ∑ h ∈ Z, f (h * t) = ∑ h ∈ Z, f h := fun t ht => by
    have htM : t ∈ M := by simpa using ht
    refine Finset.sum_bij' (fun h _ => h * t) (fun h _ => h * t⁻¹) ?_ ?_ ?_ ?_ ?_
    · intro h hh; exact hZ h hh t htM
    · intro h hh; exact hZ h hh t⁻¹ (M.inv_mem htM)
    · intro h _; simp
    · intro h _; simp
    · intro h _; rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_const, card_filter_mem]

open scoped Classical in
private theorem sum_mul_left_mem (M : Subgroup H) {u : H} (hu : u ∈ M) (f : H → A) :
    ∑ t with t ∈ M, f (u * t) = ∑ t with t ∈ M, f t := by
  refine Finset.sum_bij' (fun t _ => u * t) (fun t _ => u⁻¹ * t) ?_ ?_ ?_ ?_ ?_
  · intro t ht; simpa [M.mul_mem_cancel_left hu] using ht
  · intro t ht; simpa [M.mul_mem_cancel_left (M.inv_mem hu)] using ht
  · intro t _; simp
  · intro t _; simp
  · intro t _; rfl

open scoped Classical in
private theorem sum_not_mem {M N : Subgroup H} (h : M ≤ N) (f : H → A) :
    ∑ t with t ∉ M, f t = ∑ t with t ∈ N ∧ t ∉ M, f t + ∑ t with t ∉ N, f t := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun t => t ∉ M) (fun t => t ∈ N),
    Finset.filter_filter, Finset.filter_filter]
  congr 1 <;> refine Finset.sum_congr ?_ fun _ _ => rfl <;> ext t <;>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · exact and_comm
  · exact ⟨fun h' => h'.2, fun h' => ⟨fun h'' => h' (h h''), h'⟩⟩

open scoped Classical in
private theorem sum_mem_sub {R : Type*} [AddCommGroup R] {M' M : Subgroup H} (h : M' ≤ M)
    (f : H → R) :
    ∑ t with t ∈ M, f t - ∑ t with t ∈ M', f t = ∑ t with t ∈ M ∧ t ∉ M', f t := by
  rw [sub_eq_iff_eq_add,
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun t => t ∈ M) (fun t => t ∉ M'),
    Finset.filter_filter, Finset.filter_filter]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
  exact ⟨fun h' => h'.2, fun h' => ⟨h h', h'⟩⟩

end Cosets

/-- The numerical step: `T m + c (m - 1)` is divisible by `p ^ m`. -/
private theorem dvd_of_not_dvd {p : ℕ} (hp : p.Prime) (k : ℕ) (c T : ℕ → ℤ)
    (hT : ∀ m < k, T (m + 1) = p * T m + (p - 1) * c m)
    (hc : ∀ m ≤ k, ∀ r < m, ∀ j : ℕ, p ^ r ∣ j → ¬ p ^ (r + 1) ∣ j →
      ¬ (p : ℤ) ^ m ∣ j + c r + T m) :
    ∀ m < k, (p : ℤ) ^ (m + 1) ∣ T (m + 1) + c m := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  -- `c r ≡ c (r - 1)` modulo `p ^ r`, once the claim holds at `r - 1` and `r`
  have hstep : ∀ r, r + 1 < k → (p : ℤ) ^ (r + 1) ∣ T (r + 1) + c r →
      (p : ℤ) ^ (r + 2) ∣ T (r + 2) + c (r + 1) → (p : ℤ) ^ (r + 1) ∣ c (r + 1) - c r := by
    intro r hr h1 h2
    rw [hT (r + 1) hr] at h2
    have h3 : (p : ℤ) * p ^ (r + 1) ∣ p * (T (r + 1) + c (r + 1)) := by
      convert h2 using 1 <;> ring
    have h4 := (mul_dvd_mul_iff_left hp0).mp h3
    have := dvd_sub h4 h1
    convert this using 1
    ring
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm
  by_contra hcon
  -- the first index at which `-T (m + 1)` and `c` differ
  have hex : ∃ r, ¬ (p : ℤ) ^ (r + 1) ∣ T (m + 1) + c r := ⟨m, hcon⟩
  classical
  let r := Nat.find hex
  have hr : ¬ (p : ℤ) ^ (r + 1) ∣ T (m + 1) + c r := Nat.find_spec hex
  have hrm : r ≤ m := Nat.find_min' hex hcon
  have hrdvd : (p : ℤ) ^ r ∣ T (m + 1) + c r := by
    rcases Nat.eq_zero_or_pos r with h0 | hpos
    · rw [h0]; simp
    obtain ⟨q, hq⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
    have h1 : (p : ℤ) ^ (q + 1) ∣ T (m + 1) + c q := by
      by_contra h
      exact Nat.find_min hex (m := q) (by omega) h
    rw [hq] at hrm ⊢
    rcases Nat.lt_or_ge (q + 1) m with hlt | hge
    · have h2 := hstep q (by omega) (ih q (by omega) (by omega)) (ih (q + 1) hlt (by omega))
      have := dvd_add h1 h2
      convert this using 1
      ring
    · have hqm : m = q + 1 := by omega
      subst hqm
      have h2 := ih q (by omega) (by omega)
      rw [hT (q + 1) hm] at h1 ⊢
      have h3 : (p : ℤ) ^ (q + 1) ∣ p * (T (q + 1) + c q) := Dvd.dvd.mul_left h2 _
      have h4 : (p : ℤ) ^ (q + 1) ∣ (p - 1) * (c (q + 1) - c q) := by
        have := dvd_sub h1 h3
        convert this using 1
        ring
      have hcop : IsCoprime ((p : ℤ) ^ (q + 1)) (p - 1) :=
        IsCoprime.pow_left ⟨1, -1, by ring⟩
      have h5 := hcop.dvd_of_dvd_mul_left h4
      have := dvd_add h1 h5
      convert this using 1
      ring
  -- choose `j ≡ -T (m + 1) - c r`
  set P : ℤ := (p : ℤ) ^ (m + 1) with hP
  have hPpos : 0 < P := by positivity
  set j : ℕ := ((-T (m + 1) - c r) % P).toNat with hj
  have hjP : P ∣ (j : ℤ) + c r + T (m + 1) := by
    have h1 : (j : ℤ) = (-T (m + 1) - c r) % P :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hPpos.ne')
    have h2 := Int.dvd_self_sub_emod (x := -T (m + 1) - c r) (m := P)
    rw [← h1] at h2
    have h3 := (dvd_neg.mpr h2)
    convert h3 using 1
    ring
  have hpr : (p : ℤ) ^ (r + 1) ∣ P := pow_dvd_pow _ (by omega)
  refine hc (m + 1) hm r (by omega) j ?_ ?_ hjP
  · have h1 := (pow_dvd_pow (p : ℤ) (Nat.le_succ r)).trans (hpr.trans hjP)
    have h2 := dvd_sub h1 hrdvd
    have h3 : (p : ℤ) ^ r ∣ (j : ℤ) := by
      convert h2 using 1
      ring
    exact_mod_cast h3
  · intro h
    apply hr
    have h1 : (p : ℤ) ^ (r + 1) ∣ (j : ℤ) := by exact_mod_cast h
    have h2 := dvd_sub (hpr.trans hjP) h1
    convert h2 using 1
    ring

/-! ## Invariants of a finite group in a discrete valuation ring -/

section Invariants

variable {B : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  (H : Type*) [Group H] [Finite H] [MulSemiringAction H B]

omit [IsDomain B] [IsDiscreteValuationRing B] [Finite H] in
private theorem isInvariant_fixedPoints : Algebra.IsInvariant (FixedPoints.subring B H) B H :=
  ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩

omit [IsDomain B] [IsDiscreteValuationRing B] in
private theorem isIntegral_fixedPoints : Algebra.IsIntegral (FixedPoints.subring B H) B :=
  have := isInvariant_fixedPoints (B := B) H
  Algebra.IsInvariant.isIntegral _ B H

omit [IsDomain B] [IsDiscreteValuationRing B] in
private theorem isLocalHom_fixedPoints : IsLocalHom (algebraMap (FixedPoints.subring B H) B) :=
  have := isIntegral_fixedPoints (B := B) H
  Algebra.IsIntegral.isLocalHom _ B

/-- The invariants of a finite group in a discrete valuation ring form one. -/
private theorem isDiscreteValuationRing_fixedPoints :
    IsDiscreteValuationRing (FixedPoints.subring B H) := by
  have := isIntegral_fixedPoints (B := B) H
  have := isLocalHom_fixedPoints (B := B) H
  have hlocal : IsLocalRing (FixedPoints.subring B H) :=
    (algebraMap (FixedPoints.subring B H) B).domain_isLocalRing
  -- an ideal is generated by an element of least value
  have hpid : IsPrincipalIdealRing (FixedPoints.subring B H) := by
    refine ⟨fun I => ?_⟩
    by_cases hI : I = ⊥
    · exact ⟨0, by simp [hI]⟩
    obtain ⟨a₀, ha₀, ha₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    obtain ⟨a, ⟨haI, ha0⟩, hmin⟩ := WellFounded.has_min
      (InvImage.wf (fun a : FixedPoints.subring B H => addVal B (a : B)) wellFounded_lt)
      {a | a ∈ I ∧ a ≠ 0} ⟨a₀, ha₀, ha₀0⟩
    refine ⟨a, le_antisymm (fun b hb => ?_) (by simpa [Submodule.span_le] using haI)⟩
    by_cases hb0 : b = 0
    · rw [hb0]; exact Submodule.zero_mem _
    obtain ⟨c, hc⟩ := addVal_le_iff_dvd.mp (not_lt.mp (hmin b ⟨hb, hb0⟩))
    refine Ideal.mem_span_singleton.mpr ⟨⟨c, fun σ => ?_⟩, Subtype.ext hc⟩
    apply mul_left_cancel₀ (fun h => ha0 (Subtype.ext h) : (a : B) ≠ 0)
    have h2 : σ • (b : B) = b := b.2 σ
    rwa [hc, smul_mul', a.2 σ] at h2
  refine { not_a_field' := fun h => IsDiscreteValuationRing.not_isField B ?_ }
  exact (Algebra.IsIntegral.isField_iff_isField Subtype.val_injective).mp
    (IsLocalRing.isField_iff_maximalIdeal_eq.mpr h)

variable [FaithfulSMul H B]

omit [IsDomain B] [IsDiscreteValuationRing B] [Finite H] in
private theorem isGaloisGroup_fixedPoints : IsGaloisGroup H (FixedPoints.subring B H) B where
  faithful := inferInstance
  commutes := inferInstance
  isInvariant := isInvariant_fixedPoints H

/-- A discrete valuation ring is finite over the invariants of a finite group. -/
private theorem finite_fixedPoints : Module.Finite (FixedPoints.subring B H) B := by
  have := isDiscreteValuationRing_fixedPoints (B := B) H
  have := isGaloisGroup_fixedPoints (B := B) H
  have := isIntegral_fixedPoints (B := B) H
  let := FractionRing.liftAlgebra (FixedPoints.subring B H) (FractionRing B)
  let := IsFractionRing.mulSemiringAction H B (FractionRing B)
  have hF : IsGaloisGroup H (FractionRing (FixedPoints.subring B H)) (FractionRing B) :=
    IsGaloisGroup.to_isFractionRing H (FixedPoints.subring B H) B _ _
  have := hF.finiteDimensional
  have := hF.isGalois
  have : IsIntegralClosure B (FixedPoints.subring B H) (FractionRing B) :=
    IsIntegralClosure.of_isIntegrallyClosed _ _ _
  exact IsIntegralClosure.finite (FixedPoints.subring B H)
    (FractionRing (FixedPoints.subring B H)) (FractionRing B) B

variable [Finite (ResidueField B)] (hI : Ideal.inertia H (maximalIdeal B) = ⊤)
include hI

/-- A uniformizer generates over the invariants of a group that is its own inertia group. -/
private theorem adjoin_fixedPoints_eq_top {ϖ : B} (hϖ : Irreducible ϖ) :
    Algebra.adjoin (FixedPoints.subring B H) {ϖ} = ⊤ := by
  have := isInvariant_fixedPoints (B := B) H
  have := isDiscreteValuationRing_fixedPoints (B := B) H
  have := isLocalHom_fixedPoints (B := B) H
  have := finite_fixedPoints (B := B) H
  have : Finite (ResidueField (FixedPoints.subring B H)) :=
    Finite.of_injective _ (algebraMap (ResidueField (FixedPoints.subring B H))
      (ResidueField B)).injective
  have : Algebra.IsSeparable (ResidueField (FixedPoints.subring B H)) (ResidueField B) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact adjoin_uniformizer_eq_top_of_inertia_eq_top (A₀ := FixedPoints.subring B H) H hI hϖ

private theorem ramificationIdx_fixedPoints :
    (maximalIdeal B).ramificationIdx (FixedPoints.subring B H) = Nat.card H := by
  have := isDiscreteValuationRing_fixedPoints (B := B) H
  have := isLocalHom_fixedPoints (B := B) H
  have := finite_fixedPoints (B := B) H
  have := isGaloisGroup_fixedPoints (B := B) H
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible B
  let := FractionRing.liftAlgebra (FixedPoints.subring B H) (FractionRing B)
  rw [ramificationIdx_eq_finrank_of_adjoin_uniformizer
    (K := FractionRing (FixedPoints.subring B H)) (L := FractionRing B) ϖ hϖ
    (adjoin_fixedPoints_eq_top H hI hϖ),
    IsGaloisGroup.card_eq_finrank' H (FixedPoints.subring B H) B,
    IsFractionRing.finrank_eq (FixedPoints.subring B H)
      (FractionRing (FixedPoints.subring B H)) B (FractionRing B)]

/-- The value of an invariant element is a multiple of the order of the group. -/
private theorem card_dvd_addVal {a : B} (ha : ∀ h : H, h • a = a) :
    Nat.card H ∣ (addVal B a).toNat := by
  have := isDiscreteValuationRing_fixedPoints (B := B) H
  have := isLocalHom_fixedPoints (B := B) H
  have h1 := addVal_algebraMap_eq_ramificationIdx_mul (B := B)
    (⟨a, ha⟩ : FixedPoints.subring B H)
  rw [ramificationIdx_fixedPoints H hI] at h1
  change addVal B a = _ at h1
  rw [h1, ENat.toNat_mul, ENat.toNat_natCast]
  exact dvd_mul_right _ _

end Invariants

/-- A subgroup of the inertia group is its own inertia group. -/
private theorem inertia_eq_top {B : Type*} [CommRing B] {G : Type*} [Group G]
    [MulSemiringAction G B] {I : Ideal B} {M : Subgroup G} (hM : M ≤ Ideal.inertia G I) :
    Ideal.inertia M I = ⊤ :=
  eq_top_iff.mpr fun t _ => Ideal.mem_inertia.mpr (Ideal.mem_inertia.mp (hM t.2))

section Uniformizer

variable {B : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Finite (ResidueField B)] {H : Type*} [Group H] [Finite H] [MulSemiringAction H B]
  [FaithfulSMul H B]

/-- For a subgroup `M` of a group `H` that is its own inertia group, a uniformizer `y` of the ring
of `M`-invariants has value `#M`, and the values of `σ y - y` are the coset sums of `i_H`. -/
private theorem exists_uniformizer_fixedPoints (hI : Ideal.inertia H (maximalIdeal B) = ⊤)
    {ϖ : B} (hϖ : Irreducible ϖ) (M : Subgroup H) [Fintype M] :
    ∃ y : B, (∀ t ∈ M, t • y = y) ∧ addVal B y = Nat.card M ∧
      ∀ σ : H, addVal B (σ • y - y) = ∑ t : M, iG ϖ (σ * t) := by
  have hIM : Ideal.inertia M (maximalIdeal B) = ⊤ := inertia_eq_top (hI ▸ le_top)
  have : Module.IsTorsionFree (FixedPoints.subring B M) B := inferInstance
  have hle : FixedPoints.subring B H ≤ FixedPoints.subring B M := fun a ha t => ha t
  let : Algebra (FixedPoints.subring B H) (FixedPoints.subring B M) :=
    (Subring.inclusion hle).toAlgebra
  have htower : IsScalarTower (FixedPoints.subring B H) (FixedPoints.subring B M) B :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := isDiscreteValuationRing_fixedPoints (B := B) H
  have := isDiscreteValuationRing_fixedPoints (B := B) M
  have := isLocalHom_fixedPoints (B := B) H
  have := isLocalHom_fixedPoints (B := B) M
  have := finite_fixedPoints (B := B) H
  have := finite_fixedPoints (B := B) M
  have := isGaloisGroup_fixedPoints (B := B) H
  have := isGaloisGroup_fixedPoints (B := B) M
  have : FaithfulSMul (FixedPoints.subring B H) (FixedPoints.subring B M) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (Subring.inclusion_injective hle)
  have : IsLocalHom (algebraMap (FixedPoints.subring B H) (FixedPoints.subring B M)) := by
    have : IsLocalHom ((algebraMap (FixedPoints.subring B M) B).comp
        (algebraMap (FixedPoints.subring B H) (FixedPoints.subring B M))) := by
      rw [← IsScalarTower.algebraMap_eq]; infer_instance
    exact isLocalHom_of_comp _ (algebraMap (FixedPoints.subring B M) B)
  have : Module.Finite (FixedPoints.subring B H) (FixedPoints.subring B M) :=
    Module.Finite.of_injective
      (IsScalarTower.toAlgHom (FixedPoints.subring B H) (FixedPoints.subring B M) B).toLinearMap
      Subtype.val_injective
  obtain ⟨y, hy⟩ := IsDiscreteValuationRing.exists_irreducible (FixedPoints.subring B M)
  -- the tower is totally ramified, so `y` generates the invariants of `M` over those of `H`
  have hram : (maximalIdeal (FixedPoints.subring B M)).ramificationIdx (FixedPoints.subring B H) =
      Module.finrank (FixedPoints.subring B H) (FixedPoints.subring B M) := by
    have h1 := Ideal.ramificationIdx_tower (R := FixedPoints.subring B H)
      (maximalIdeal (FixedPoints.subring B M)) (maximalIdeal B)
    have h2 := Module.finrank_mul_finrank (FixedPoints.subring B H) (FixedPoints.subring B M) B
    rw [ramificationIdx_fixedPoints H hI, ramificationIdx_fixedPoints M hIM,
      IsGaloisGroup.card_eq_finrank' H (FixedPoints.subring B H) B, ← h2,
      IsGaloisGroup.card_eq_finrank' M (FixedPoints.subring B M) B] at h1
    exact (Nat.eq_of_mul_eq_mul_right Module.finrank_pos h1).symm
  let := FractionRing.liftAlgebra (FixedPoints.subring B H)
    (FractionRing (FixedPoints.subring B M))
  have hgen := (eisenstein_adjoin_of_ramificationIdx_eq_finrank
    (K := FractionRing (FixedPoints.subring B H))
    (L := FractionRing (FixedPoints.subring B M)) y hy (by
      rw [hram, IsFractionRing.finrank_eq (FixedPoints.subring B H)
        (FractionRing (FixedPoints.subring B H)) (FixedPoints.subring B M)
        (FractionRing (FixedPoints.subring B M))])).1
  refine ⟨y, fun t ht => y.2 ⟨t, ht⟩, ?_, fun σ => ?_⟩
  · have h1 := addVal_algebraMap_eq_ramificationIdx_mul (B := B) y
    rwa [ramificationIdx_fixedPoints M hIM, addVal_uniformizer hy, mul_one] at h1
  · refine addVal_smul_sub_eq_sum_iG (A := FixedPoints.subring B H) M
      (adjoin_fixedPoints_eq_top H hI hϖ) (fun t => y.2 t) (fun b hb => ?_) σ
    have h1 : (⟨b, hb⟩ : FixedPoints.subring B M) ∈
        Algebra.adjoin (FixedPoints.subring B H) {y} := hgen ▸ Algebra.mem_top
    have h2 : b ∈ (Algebra.adjoin (FixedPoints.subring B H) {y}).map (IsScalarTower.toAlgHom
        (FixedPoints.subring B H) (FixedPoints.subring B M) B) := ⟨_, h1, rfl⟩
    rwa [AlgHom.map_adjoin, Set.image_singleton] at h2

end Uniformizer

section Values

variable {B : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  {H : Type*} [Group H] [MulSemiringAction H B]

/-- The function `i_H` with values in the natural numbers, and value `0` at `1`. -/
private def iH (ϖ : B) (h : H) : ℕ := (iG ϖ h).toNat

private theorem iH_one (ϖ : B) : iH ϖ (1 : H) = 0 := by rw [iH, iG_one, ENat.toNat_top]

private theorem natCast_toNat_addVal {b : B} (hb : b ≠ 0) :
    ((addVal B b).toNat : ℕ∞) = addVal B b :=
  ENat.natCast_toNat (fun h => hb (addVal_eq_top_iff.mp h))

private theorem toNat_addVal_mul {a b : B} (ha : a ≠ 0) (hb : b ≠ 0) :
    (addVal B (a * b)).toNat = (addVal B a).toNat + (addVal B b).toNat := by
  rw [addVal_mul, ENat.toNat_add (fun h => ha (addVal_eq_top_iff.mp h))
    (fun h => hb (addVal_eq_top_iff.mp h))]

private theorem addVal_prod {ι : Type*} (s : Finset ι) (f : ι → B) :
    addVal B (∏ i ∈ s, f i) = ∑ i ∈ s, addVal B (f i) :=
  map_prod (AddValuation.toValuation (addVal B)) f s

/-- A finite sum whose nonzero terms have distinct values has the value of one of its terms. -/
private theorem exists_addVal_sum_eq {ι : Type*} (s : Finset ι) (f : ι → B)
    (hf : ∑ i ∈ s, f i ≠ 0)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, f i ≠ 0 → addVal B (f i) = addVal B (f j) → i = j) :
    ∃ j ∈ s, f j ≠ 0 ∧ addVal B (∑ i ∈ s, f i) = addVal B (f j) := by
  classical
  have hne : s.Nonempty := Finset.nonempty_of_sum_ne_zero hf
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image s (fun i => addVal B (f i)) hne
  have hj0 : f j ≠ 0 := by
    intro h0
    refine hf (Finset.sum_eq_zero fun i hi => ?_)
    have h1 := hmin i hi
    rw [h0, addVal_zero, top_le_iff] at h1
    exact addVal_eq_top_iff.mp h1
  refine ⟨j, hj, hj0, ?_⟩
  rw [← Finset.add_sum_erase s f hj]
  refine (addVal B).map_add_eq_of_lt_left ((addVal B).map_lt_sum
    (fun h => hj0 (addVal_eq_top_iff.mp h)) fun i hi => ?_)
  obtain ⟨hij, his⟩ := Finset.mem_erase.mp hi
  exact lt_of_le_of_ne (hmin i his) fun h => hij (hinj j hj i his hj0 h).symm

variable [Finite H] [Finite (ResidueField B)] [FaithfulSMul H B]
  (hI : Ideal.inertia H (maximalIdeal B) = ⊤) {ϖ : B} (hϖ : Irreducible ϖ)
include hI hϖ

private theorem injective_smul : Function.Injective fun h : H => h • ϖ :=
  MulSemiringAction.injective_smul_of_adjoin_eq_top (adjoin_fixedPoints_eq_top H hI hϖ)

private theorem smul_sub_ne {h : H} (hh : h ≠ 1) : h • ϖ - ϖ ≠ 0 := fun h0 =>
  hh (injective_smul hI hϖ (by simpa using sub_eq_zero.mp h0))

private theorem iG_eq_natCast {h : H} (hh : h ≠ 1) : iG ϖ h = iH ϖ h :=
  (natCast_toNat_addVal (smul_sub_ne hI hϖ hh)).symm

/-- Every element is a combination of the first `#H` powers of a uniformizer over the invariants. -/
private theorem exists_coeffs (b : B) : ∃ a : Fin (Nat.card H) → B,
    (∀ (k) (h : H), h • a k = a k) ∧ b = ∑ k, a k * ϖ ^ (k : ℕ) := by
  have := isDiscreteValuationRing_fixedPoints (B := B) H
  have := finite_fixedPoints (B := B) H
  have := isGaloisGroup_fixedPoints (B := B) H
  let pb := PowerBasis.ofAdjoinEqTop'
    (Algebra.IsIntegral.isIntegral (R := FixedPoints.subring B H) ϖ)
    (adjoin_fixedPoints_eq_top H hI hϖ)
  have hdim : pb.dim = Nat.card H := by
    rw [IsGaloisGroup.card_eq_finrank' H (FixedPoints.subring B H) B, pb.finrank]
  refine ⟨fun k => (pb.basis.repr b (Fin.cast hdim.symm k) : B),
    fun k h => (pb.basis.repr b (Fin.cast hdim.symm k)).2 h, ?_⟩
  conv_lhs => rw [← pb.basis.sum_repr b]
  refine Fintype.sum_equiv (finCongr hdim) _ _ fun k => ?_
  rw [pb.basis_eq_pow, PowerBasis.ofAdjoinEqTop'_gen]
  rfl

end Values

section Trace

variable {B : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  {H : Type*} [Group H] [Fintype H] [MulSemiringAction H B] [Finite (ResidueField B)]
  [FaithfulSMul H B] (hI : Ideal.inertia H (maximalIdeal B) = ⊤) {ϖ : B} (hϖ : Irreducible ϖ)
include hI hϖ

omit [IsDomain B] [IsDiscreteValuationRing B] [Finite (ResidueField B)] [FaithfulSMul H B] hI hϖ in
open scoped Classical in
/-- The derivative at `ϖ` of its orbit polynomial for `M`. -/
private def orbitDiff (ϖ : B) (M : Subgroup H) : B :=
  ∏ t ∈ (Finset.univ.filter fun t => t ∈ M).erase 1, (ϖ - t • ϖ)

private theorem orbitDiff_ne (M : Subgroup H) : orbitDiff ϖ M ≠ 0 := by
  classical
  refine Finset.prod_ne_zero_iff.mpr fun t ht => ?_
  rw [← neg_sub]
  exact neg_ne_zero.mpr (smul_sub_ne hI hϖ (Finset.ne_of_mem_erase ht))

open scoped Classical in
private theorem addVal_orbitDiff (M : Subgroup H) :
    addVal B (orbitDiff ϖ M) = (∑ t with t ∈ M, iH ϖ t : ℕ) := by
  rw [orbitDiff, addVal_prod, ← Finset.sum_erase _ (iH_one (H := H) ϖ), Nat.cast_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [← iG_eq_natCast hI hϖ (Finset.ne_of_mem_erase ht), iG_def, (addVal B).map_sub_swap]

omit [Finite (ResidueField B)] [FaithfulSMul H B] [IsDomain B] [IsDiscreteValuationRing B] hI hϖ in
open scoped Classical in
private theorem smul_orbitDiff (ϖ : B) (M : Subgroup H) {t : H} (ht : t ∈ M) :
    t • orbitDiff ϖ M =
      ∏ g ∈ (Finset.univ.filter fun g => g ∈ M).erase t, (t • ϖ - g • ϖ) := by
  rw [orbitDiff, Finset.smul_prod']
  refine Finset.prod_bij' (fun g _ => t * g) (fun g _ => t⁻¹ * g) ?_ ?_ ?_ ?_ ?_
  · intro g hg
    simpa [M.mul_mem_cancel_left ht] using hg
  · intro g hg
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
      M.mul_mem_cancel_left (M.inv_mem ht)] at hg ⊢
    exact ⟨fun h' => hg.1 (inv_mul_eq_one.mp h').symm, hg.2⟩
  · intro g _; simp
  · intro g _; simp
  · intro g _; rw [smul_sub, mul_smul]

open scoped Classical in
/-- Lagrange interpolation at the conjugates of `ϖ` under `M`, read in the leading coefficient. -/
private theorem sum_eval_div (M : Subgroup H) {P : Polynomial B} (hP : P.degree < Nat.card M) :
    ∑ t with t ∈ M, algebraMap B (FractionRing B) (P.eval (t • ϖ)) /
      algebraMap B (FractionRing B) (t • orbitDiff ϖ M) =
        algebraMap B (FractionRing B) (P.coeff (Nat.card M - 1)) := by
  have hι : Function.Injective (algebraMap B (FractionRing B)) := IsFractionRing.injective B _
  have h1 := Lagrange.coeff_eq_sum (s := Finset.univ.filter fun t => t ∈ M)
    (v := fun t : H => algebraMap B (FractionRing B) (t • ϖ))
    (hι.comp (injective_smul hI hϖ)).injOn (P := P.map (algebraMap B (FractionRing B)))
    (lt_of_le_of_lt Polynomial.degree_map_le (by rwa [card_filter_mem]))
  rw [card_filter_mem, Polynomial.coeff_map] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [smul_orbitDiff ϖ M (by simpa using ht), map_prod, Polynomial.eval_map,
    Polynomial.eval₂_at_apply]
  simp only [map_sub]

/-- A nonzero element of trace zero has value not congruent to `-1 - ∑ i_H` modulo `#H`. -/
private theorem not_dvd_of_trace_eq_zero {b : B} (hb : b ≠ 0) (htr : ∑ h : H, h • b = 0) :
    ¬ Nat.card H ∣ (addVal B b).toNat + ∑ h : H, iH ϖ h + 1 := by
  classical
  have hι : Function.Injective (algebraMap B (FractionRing B)) := IsFractionRing.injective B _
  have hF0 := orbitDiff_ne (H := H) hI hϖ ⊤
  have hcardpos : 0 < Nat.card H := Nat.card_pos
  obtain ⟨a, ha, haw⟩ := exists_coeffs hI hϖ (b * orbitDiff ϖ (⊤ : Subgroup H))
  -- the last coefficient is the trace of `b`
  have hlast : a ⟨Nat.card H - 1, by omega⟩ = 0 := by
    set P : Polynomial B := ∑ k : Fin (Nat.card H), Polynomial.monomial (k : ℕ) (a k) with hP
    have hPeval : ∀ h : H, P.eval (h • ϖ) = h • (b * orbitDiff ϖ (⊤ : Subgroup H)) := by
      intro h
      rw [haw, hP, Polynomial.eval_finsetSum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.eval_monomial, smul_mul', ha, smul_pow']
    have hdeg : P.degree < Nat.card (⊤ : Subgroup H) := by
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      rw [Finset.sup_lt_iff (by exact WithBot.bot_lt_coe _), Subgroup.card_top]
      intro k _
      refine lt_of_le_of_lt (Polynomial.degree_monomial_le _ _) ?_
      exact_mod_cast k.2
    have h1 : P.coeff (Nat.card H - 1) = a ⟨Nat.card H - 1, by omega⟩ := by
      rw [hP, Polynomial.finsetSum_coeff,
        Finset.sum_eq_single ⟨Nat.card H - 1, by omega⟩ (fun k _ hk => ?_) (by simp)]
      · exact Polynomial.coeff_monomial_same _ _
      · exact Polynomial.coeff_monomial_of_ne _ fun h' => hk (Fin.ext h'.symm)
    have h2 := sum_eval_div hI hϖ ⊤ hdeg
    rw [Subgroup.card_top, h1] at h2
    apply hι
    rw [← h2, ← htr, map_sum]
    refine Finset.sum_congr (by simp) fun h _ => ?_
    rw [hPeval, smul_mul', map_mul, mul_div_cancel_right₀ _ ((map_ne_zero_iff _ hι).mpr
      (by simpa [smul_eq_zero_iff_eq] using hF0))]
  -- the value of the product is that of one of its terms, which is not the last one
  have hterm : ∀ k, a k * ϖ ^ (k : ℕ) ≠ 0 → addVal B (a k * ϖ ^ (k : ℕ)) =
      ((addVal B (a k)).toNat + k : ℕ) := fun k hk => by
    rw [addVal_mul, addVal_pow, addVal_uniformizer hϖ, nsmul_one, Nat.cast_add,
      natCast_toNat_addVal (left_ne_zero_of_mul hk)]
  obtain ⟨k, -, hk0, hk⟩ := exists_addVal_sum_eq Finset.univ (fun k => a k * ϖ ^ (k : ℕ))
    (haw ▸ mul_ne_zero hb hF0) fun i _ j _ hi hij => by
      have hj : a j * ϖ ^ (j : ℕ) ≠ 0 := fun h0 => by
        rw [h0, addVal_zero] at hij
        exact hi (addVal_eq_top_iff.mp hij)
      rw [hterm i hi, hterm j hj] at hij
      have h1 : (addVal B (a i)).toNat + i = (addVal B (a j)).toNat + j := by exact_mod_cast hij
      have h2 := congrArg (· % Nat.card H) h1
      simp only [Nat.add_mod, Nat.mod_eq_zero_of_dvd (card_dvd_addVal H hI (ha _)), zero_add,
        Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at h2
      exact Fin.ext h2
  rw [← haw, hterm k hk0, addVal_mul, addVal_orbitDiff hI hϖ, ← natCast_toNat_addVal hb] at hk
  have hk' : (addVal B b).toNat + ∑ h : H, iH ϖ h = (addVal B (a k)).toNat + k := by
    have : (addVal B b).toNat + ∑ h with h ∈ (⊤ : Subgroup H), iH ϖ h =
        (addVal B (a k)).toNat + k := by exact_mod_cast hk
    simpa using this
  rw [hk', add_assoc, Nat.dvd_add_right (card_dvd_addVal H hI (ha k))]
  intro h1
  have h2 := Nat.le_of_dvd (Nat.succ_pos _) h1
  have h3 : (k : ℕ) = Nat.card H - 1 := by have := k.2; omega
  exact hk0 (by rw [show k = ⟨Nat.card H - 1, by omega⟩ from Fin.ext h3, hlast, zero_mul])

open scoped Classical in
/-- An element `b` whose trace over `M` is a nonzero invariant `a` of `H`, with the value that
interpolation gives. -/
private theorem exists_trace_eq (M : Subgroup H) :
    ∃ a b : B, a ≠ 0 ∧ b ≠ 0 ∧ (∀ h : H, h • a = a) ∧ ∑ t with t ∈ M, t • b = a ∧
      (addVal B b).toNat + ∑ t with t ∈ M, iH ϖ t + 1 = (addVal B a).toNat + Nat.card M := by
  have hι : Function.Injective (algebraMap B (FractionRing B)) := IsFractionRing.injective B _
  have hF0 := orbitDiff_ne hI hϖ M
  have hpos : 0 < Nat.card M := Nat.card_pos
  have hsF : ∀ h : H, h • orbitDiff ϖ M ≠ 0 := fun h => by simpa [smul_eq_zero_iff_eq] using hF0
  set a := ∏ h : H, h • orbitDiff ϖ M with ha
  set c := ∏ h ∈ Finset.univ.erase (1 : H), h • orbitDiff ϖ M with hc
  have hac : orbitDiff ϖ M * c = a := by
    rw [ha, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (1 : H)), one_smul]
  have ha0 : a ≠ 0 := Finset.prod_ne_zero_iff.mpr fun h _ => hsF h
  have hc0 : c ≠ 0 := right_ne_zero_of_mul (hac ▸ ha0)
  have hafix : ∀ h : H, h • a = a := fun h => by
    rw [ha, Finset.smul_prod']
    exact Fintype.prod_equiv (Equiv.mulLeft h) _ _ fun g => by simp [mul_smul]
  have hb0 : ϖ ^ (Nat.card M - 1) * c ≠ 0 := mul_ne_zero (pow_ne_zero _ hϖ.ne_zero) hc0
  refine ⟨a, ϖ ^ (Nat.card M - 1) * c, ha0, hb0, hafix, ?_, ?_⟩
  · have h1 := sum_eval_div hI hϖ M (P := Polynomial.X ^ (Nat.card M - 1)) (by
      rw [Polynomial.degree_X_pow]
      exact_mod_cast Nat.sub_lt hpos one_pos)
    rw [Polynomial.coeff_X_pow_self, map_one] at h1
    apply hι
    rw [← mul_one (algebraMap B (FractionRing B) a), ← h1, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← mul_div_assoc, eq_div_iff ((map_ne_zero_iff _ hι).mpr (hsF t)), ← map_mul, ← map_mul,
      Polynomial.eval_pow, Polynomial.eval_X, ← smul_mul', mul_assoc, mul_comm c, hac, smul_mul',
      hafix, smul_pow', mul_comm]
  · have h1 := congrArg (addVal B) (show orbitDiff ϖ M * (ϖ ^ (Nat.card M - 1) * c) =
      ϖ ^ (Nat.card M - 1) * a by rw [← hac]; ring)
    rw [addVal_mul, addVal_mul (b := a), addVal_orbitDiff hI hϖ, addVal_pow, addVal_uniformizer hϖ,
      nsmul_one, ← natCast_toNat_addVal hb0, ← natCast_toNat_addVal ha0] at h1
    have h2 : ∑ t with t ∈ M, iH ϖ t + (addVal B (ϖ ^ (Nat.card M - 1) * c)).toNat =
        Nat.card M - 1 + (addVal B a).toNat := by exact_mod_cast h1
    omega

end Trace

/-! ## The arithmetic of the coset sums of `i_H` -/

section CosetSums

variable {B : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Finite (ResidueField B)] {H : Type*} [Group H] [Fintype H] [MulSemiringAction H B]
  [FaithfulSMul H B] (hI : Ideal.inertia H (maximalIdeal B) = ⊤) {ϖ : B} (hϖ : Irreducible ϖ)
include hI hϖ

open scoped Classical in
/-- The quotient uniformizer of `exists_uniformizer_fixedPoints`, with values read in the natural
numbers. -/
private theorem exists_uniformizer (M : Subgroup H) :
    ∃ y : B, y ≠ 0 ∧ (∀ t ∈ M, t • y = y) ∧ (addVal B y).toNat = Nat.card M ∧
      ∀ σ ∉ M, σ • y - y ≠ 0 ∧
        (addVal B (σ • y - y)).toNat = ∑ t with t ∈ M, iH ϖ (σ * t) := by
  obtain ⟨y, hy, hval, hσ⟩ := exists_uniformizer_fixedPoints hI hϖ M
  refine ⟨y, fun h => ?_, hy, by rw [hval, ENat.toNat_natCast], fun σ hσM => ?_⟩
  · rw [h, addVal_zero] at hval
    exact ENat.top_ne_natCast _ hval
  have h1 : addVal B (σ • y - y) = (∑ t with t ∈ M, iH ϖ (σ * t) : ℕ) := by
    rw [hσ, Finset.sum_subtype (p := fun t => t ∈ M) (F := inferInstance) _ (by simp),
      Nat.cast_sum]
    refine Finset.sum_congr rfl fun t _ => iG_eq_natCast hI hϖ fun h => hσM ?_
    rw [eq_inv_of_mul_eq_one_left h]
    exact M.inv_mem t.2
  exact ⟨fun h => ENat.top_ne_natCast _ (by rw [← h1, h, addVal_zero]),
    by rw [h1, ENat.toNat_natCast]⟩

open scoped Classical in
private theorem card_dvd_sum_coset (M : Subgroup H) {σ : H} (hσ : σ ∉ M)
    (hσM : ∀ s ∈ M, σ⁻¹ * s * σ ∈ M) : Nat.card M ∣ ∑ t with t ∈ M, iH ϖ (σ * t) := by
  obtain ⟨y, -, hy, -, hval⟩ := exists_uniformizer hI hϖ M
  rw [← (hval σ hσ).2]
  refine card_dvd_addVal M (inertia_eq_top (hI ▸ le_top)) fun s => ?_
  have h1 : (s : H) • σ • y = σ • (σ⁻¹ * s * σ) • y := by
    rw [← mul_smul, ← mul_smul]
    group
  rw [Subgroup.smul_def, smul_sub, hy s s.2, h1, hy _ (hσM s s.2)]

end CosetSums

open scoped Classical in
/-- An element whose trace over `M` vanishes has trace zero over `H`. -/
private theorem trace_eq_zero {B : Type*} [CommRing B] {H : Type*} [Group H] [Fintype H]
    [MulSemiringAction H B] (M : Subgroup H) {a : B} (ha : ∑ t with t ∈ M, t • a = 0) :
    ∑ h : H, h • a = 0 := by
  rw [← Finset.sum_fiberwise Finset.univ (fun h : H => (h : H ⧸ M)) fun h => h • a]
  refine Finset.sum_eq_zero fun q _ => ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  rw [sum_coset]
  simp only [mul_smul]
  rw [← Finset.smul_sum, ha, smul_zero]

section NonCongruence

variable {B : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Finite (ResidueField B)] {H : Type*} [Group H] [Fintype H] [MulSemiringAction H B]
  [FaithfulSMul H B] (hI : Ideal.inertia H (maximalIdeal B) = ⊤) {ϖ : B} (hϖ : Irreducible ϖ)
include hI hϖ

open scoped Classical in
/-- The key non-congruence for a normal subgroup. -/
private theorem not_dvd_of_normal (M : Subgroup H) [M.Normal] {σ : H} {j : ℕ} (hj : σ ^ j ∉ M) :
    ¬ Nat.card H ∣ j * Nat.card M + ∑ t with t ∈ M, iH ϖ (σ ^ j * t) +
      ∑ h with h ∉ M, iH ϖ h := by
  obtain ⟨a, b, ha0, hb0, ha, htr, hval⟩ := exists_trace_eq hI hϖ M
  obtain ⟨y, hy0, hy, hvaly, hvalσ⟩ := exists_uniformizer hI hϖ M
  obtain ⟨hne, hvalσ⟩ := hvalσ _ hj
  have hconj : ∀ g s : H, s ∈ M → g⁻¹ * s * g ∈ M := fun g s hs => by
    simpa using ‹M.Normal›.conj_mem s hs g⁻¹
  have hfixy : ∀ g s : H, s ∈ M → s • g • y = g • y := fun g s hs => by
    have h1 : s • g • y = g • (g⁻¹ * s * g) • y := by
      rw [← mul_smul, ← mul_smul]
      group
    rw [h1, hy _ (hconj g s hs)]
  -- the element `x = y (σ y) ⋯ (σ ^ (j - 1) y)`
  set x : B := ∏ k ∈ Finset.range j, σ ^ k • y with hx
  have hx0 : x ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => by
    simpa [smul_eq_zero_iff_eq] using hy0
  have hvalx : (addVal B x).toNat = j * Nat.card M := by
    rw [hx, addVal_prod]
    simp only [addVal_smul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [ENat.toNat_mul, hvaly, ENat.toNat_natCast]
  have hfixx : ∀ s ∈ M, s • x = x := fun s hs => by
    rw [hx, Finset.smul_prod']
    exact Finset.prod_congr rfl fun k _ => hfixy _ _ hs
  have hxy : σ • x * y = x * σ ^ j • y := by
    have h1 := Finset.prod_range_succ (fun k => σ ^ k • y) j
    rw [Finset.prod_range_succ', pow_zero, one_smul] at h1
    rw [hx, ← h1, Finset.smul_prod']
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← mul_smul, pow_succ']
  have hw : (σ • x - x) * y = x * (σ ^ j • y - y) := by rw [sub_mul, hxy, mul_sub]
  have hw0 : σ • x - x ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hw
    exact mul_ne_zero hx0 hne hw.symm
  have hvalw : (addVal B (σ • x - x)).toNat + Nat.card M =
      j * Nat.card M + ∑ t with t ∈ M, iH ϖ (σ ^ j * t) := by
    have h1 := congrArg (fun z => (addVal B z).toNat) hw
    simp only [toNat_addVal_mul hw0 hy0, toNat_addVal_mul hx0 hne] at h1
    rw [← hvalx, ← hvalσ, ← h1, hvaly]
  -- the trace of `b (σ x - x)` vanishes
  have htr0 : ∑ h : H, h • (b * (σ • x - x)) = 0 := by
    have h1 : ∑ h : H, h • (b * σ • x) = ∑ h : H, h • (σ⁻¹ • b * x) := by
      refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun h => ?_
      simp [mul_smul, smul_mul']
    have h2 : ∑ h : H, h • ((σ⁻¹ • b - b) * x) = 0 := by
      apply trace_eq_zero M
      have h3 : ∑ t with t ∈ M, t • σ⁻¹ • b = a := by
        have h4 : ∑ t with t ∈ M, t • σ⁻¹ • b = σ⁻¹ • ∑ t with t ∈ M, t • b := by
          rw [Finset.smul_sum]
          refine Finset.sum_bij' (fun t _ => σ * t * σ⁻¹) (fun t _ => σ⁻¹ * t * σ) ?_ ?_ ?_ ?_ ?_
          · intro t ht
            simpa using hconj σ⁻¹ t (by simpa using ht)
          · intro t ht
            simpa using hconj σ t (by simpa using ht)
          · intro t _; group
          · intro t _; group
          · intro t _
            rw [← mul_smul, ← mul_smul]
            group
        rw [h4, htr, ha]
      have h5 : ∀ t ∈ Finset.univ.filter (fun t : H => t ∈ M),
          t • ((σ⁻¹ • b - b) * x) = (t • σ⁻¹ • b - t • b) * x := fun t ht => by
        rw [smul_mul', hfixx t (by simpa using ht), smul_sub]
      rw [Finset.sum_congr rfl h5, ← Finset.sum_mul, Finset.sum_sub_distrib, h3, htr, sub_self,
        zero_mul]
    calc ∑ h : H, h • (b * (σ • x - x))
        = ∑ h : H, h • (b * σ • x) - ∑ h : H, h • (b * x) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun h _ => by rw [mul_sub, smul_sub]
      _ = ∑ h : H, h • ((σ⁻¹ • b - b) * x) := by
          rw [h1, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun h _ => by rw [sub_mul, smul_sub]
      _ = 0 := h2
  have key := not_dvd_of_trace_eq_zero hI hϖ (mul_ne_zero hb0 hw0) htr0
  rw [toNat_addVal_mul hb0 hw0, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun h => h ∈ M) (iH ϖ)] at key
  intro hdvd
  apply key
  have h1 := dvd_add (card_dvd_addVal H hI ha) hdvd
  convert h1 using 1
  omega

open scoped Classical in
/-- The discriminant exponent of a subextension is an integer. -/
private theorem card_dvd_sum_compl {p : ℕ} [Fact p.Prime] (hp : IsPGroup p H) (M : Subgroup H) :
    Nat.card M ∣ ∑ h with h ∉ M, iH ϖ h := by
  have hnil : Group.IsNilpotent H := hp.isNilpotent
  have hnc : NormalizerCondition H := Group.normalizerCondition_of_isNilpotent
  induction hn : Nat.card H - Nat.card M using Nat.strong_induction_on generalizing M with
  | _ n ih =>
  rcases eq_or_lt_of_le (le_top : M ≤ ⊤) with h | h
  · rw [h]; simp
  have hlt := hnc M h
  set N := Subgroup.normalizer (M : Set H) with hN
  have hMN : Nat.card M ∣ Nat.card N := Subgroup.card_dvd_of_le hlt.le
  have hcard : Nat.card M < Nat.card N := by
    refine lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos hMN) fun h' => hlt.ne ?_
    exact Subgroup.eq_of_le_of_card_ge hlt.le h'.ge
  have hNH : Nat.card N ≤ Nat.card H := Nat.le_of_dvd Nat.card_pos N.card_subgroup_dvd_card
  have h1 := ih (Nat.card H - Nat.card N) (by omega) N rfl
  have h2 : Nat.card M ∣ ∑ t with t ∈ N ∧ t ∉ M, iH ϖ t := by
    refine dvd_sum_of_cosets M _ _ _ ?_ ?_
    · intro g hg t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      exact ⟨N.mul_mem hg.1 (hlt.le ht), fun h' => hg.2 ((M.mul_mem_cancel_right ht).mp h')⟩
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      refine card_dvd_sum_coset hI hϖ M hg.2 fun s hs => ?_
      have h3 := (Subgroup.mem_normalizer_iff.mp (N.inv_mem hg.1) s).mp hs
      simpa using h3
  rw [sum_not_mem hlt.le]
  exact dvd_add h2 (hMN.trans h1)

omit [Finite (ResidueField B)] [FaithfulSMul H B] hI hϖ [Fintype H] in
/-- A power of `h` moves `y` at least as deep as `h` does. -/
private theorem addVal_smul_sub_le_pow (h : H) (a : ℕ) (y : B) :
    addVal B (h • y - y) ≤ addVal B (h ^ a • y - y) := by
  have h1 : h ^ a • y - y = ∑ i ∈ Finset.range a, h ^ i • (h • y - y) := by
    have := Finset.sum_range_sub (fun i => h ^ i • y) a
    rw [pow_zero, one_smul] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_sub, ← mul_smul, pow_succ]
  rw [h1]
  exact (addVal B).map_le_sum fun i _ => (addVal_smul _ _).ge

open scoped Classical in
private theorem sum_coset_pow (M : Subgroup H) {h : H} {a : ℕ} (ha : a.Coprime (orderOf h))
    (hh : h ∉ M) : ∑ t with t ∈ M, iH ϖ (h ^ a * t) = ∑ t with t ∈ M, iH ϖ (h * t) := by
  obtain ⟨b, hb⟩ := exists_pow_eq_self_of_coprime ha
  have hha : h ^ a ∉ M := fun h' => hh (hb ▸ M.pow_mem h' b)
  obtain ⟨y, -, -, -, hval⟩ := exists_uniformizer hI hϖ M
  rw [← (hval _ hh).2, ← (hval _ hha).2]
  congr 1
  refine le_antisymm ?_ (addVal_smul_sub_le_pow h a y)
  have := addVal_smul_sub_le_pow (h ^ a) b y
  rwa [hb] at this

end NonCongruence

/-! ## The Hasse–Arf congruence

The congruence for linear characters is credited to the Hasse–Arf theorem of H. Hasse and
C. Arf. -/

open scoped Classical in
/-- The arithmetic of the Hasse–Arf congruence: a function `i` on a `p`-group whose coset sums
satisfy the three displayed conditions satisfies it for every linear character. -/
private theorem exists_int_of_linear {p : ℕ} [Fact p.Prime] {H : Type*} [Group H] [Fintype H]
    (hp : IsPGroup p H) (i : H → ℕ)
    (hdvd : ∀ (M : Subgroup H) [M.Normal], ∀ σ ∉ M, Nat.card M ∣ ∑ t with t ∈ M, i (σ * t))
    (hpow : ∀ (M : Subgroup H), ∀ h ∉ M, ∀ a : ℕ, a.Coprime (orderOf h) →
      ∑ t with t ∈ M, i (h ^ a * t) = ∑ t with t ∈ M, i (h * t))
    (hnot : ∀ (M : Subgroup H) [M.Normal] (σ : H) (j : ℕ), σ ^ j ∉ M →
      ¬ Nat.card H ∣ j * Nat.card M + ∑ t with t ∈ M, i (σ ^ j * t) + ∑ h with h ∉ M, i h)
    (ψ : H →* ℂˣ) : ∃ m : ℤ, ∑ h : H, (i h : ℂ) * (1 - (ψ h : ℂ)) = Nat.card H * m := by
  have hpp : p.Prime := Fact.out
  -- a generator `ζ = ψ σ` of the image, of order `p ^ k`
  obtain ⟨⟨ζ, hζmem⟩, hζ⟩ := IsCyclic.exists_generator (α := ψ.range)
  obtain ⟨σ, hσ⟩ := hζmem
  have hgen : ∀ h : H, ∃ l : ℕ, ψ h = ζ ^ l := by
    intro h
    obtain ⟨l, hl⟩ := mem_powers_iff_mem_zpowers.mpr (hζ ⟨ψ h, h, rfl⟩)
    exact ⟨l, by simpa using (congrArg Subtype.val hl).symm⟩
  obtain ⟨k, hk⟩ : ∃ k, orderOf ζ = p ^ k := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp hp σ
    have h1 : orderOf ζ ∣ p ^ k := by rw [← hk, ← hσ]; exact orderOf_map_dvd ψ σ
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hpp).mp h1
    exact ⟨i, hi⟩
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · refine ⟨0, ?_⟩
    have hζ1 : ζ = 1 := orderOf_eq_one_iff.mp (by rw [hk, hk0, pow_zero])
    rw [Int.cast_zero, mul_zero]
    refine Finset.sum_eq_zero fun h _ => ?_
    obtain ⟨l, hl⟩ := hgen h
    rw [hl, hζ1, one_pow, Units.val_one, sub_self, mul_zero]
  -- the filtration of `H` by the kernels of the powers of `ψ`
  obtain ⟨M, hM⟩ : ∃ M : ℕ → Subgroup H, ∀ m, M m = (ψ ^ p ^ (k - m)).ker := ⟨_, fun _ => rfl⟩
  have hnormal : ∀ m, (M m).Normal := fun m => by rw [hM]; infer_instance
  have hmem : ∀ m ≤ k, ∀ (h : H) (l : ℕ), ψ h = ζ ^ l → (h ∈ M m ↔ p ^ m ∣ l) := by
    intro m hm h l hl
    have h1 : h ∈ M m ↔ ζ ^ (l * p ^ (k - m)) = 1 := by
      rw [hM, MonoidHom.mem_ker, MonoidHom.pow_apply, hl, ← pow_mul]
    have h2 : p ^ k = p ^ m * p ^ (k - m) := by rw [← pow_add]; congr 1; omega
    rw [h1, ← orderOf_dvd_iff_pow_eq_one, hk, h2]
    exact Nat.mul_dvd_mul_iff_right (pow_pos hpp.pos _)
  have hcard : ∀ m ≤ k, Nat.card H = p ^ m * Nat.card (M m) := by
    intro m hm
    have h1 : (ψ ^ p ^ (k - m)).range = Subgroup.zpowers (ζ ^ p ^ (k - m)) := by
      ext x
      constructor
      · rintro ⟨h, rfl⟩
        obtain ⟨l, hl⟩ := hgen h
        rw [MonoidHom.pow_apply, hl, ← pow_mul, mul_comm, pow_mul]
        exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) l
      · intro hx
        obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
        refine (ψ ^ p ^ (k - m)).range.zpow_mem (MonoidHom.mem_range.mpr ⟨σ, ?_⟩) i
        rw [MonoidHom.pow_apply, hσ]
    have h2 : orderOf (ζ ^ p ^ (k - m)) = p ^ m := by
      rw [orderOf_pow_of_dvd (pow_ne_zero _ hpp.ne_zero) (by
        rw [hk]; exact pow_dvd_pow _ (Nat.sub_le _ _)), hk]
      exact Nat.div_eq_of_eq_mul_left (pow_pos hpp.pos _) (by rw [← pow_add]; congr 1; omega)
    rw [← Subgroup.card_mul_index (M m), hM, Subgroup.index_ker, h1, Nat.card_zpowers, h2, mul_comm]
  have hanti : ∀ m m', m ≤ m' → m' ≤ k → M m' ≤ M m := by
    intro m m' hmm' hm' h hh
    obtain ⟨l, hl⟩ := hgen h
    rw [hmem m (hmm'.trans hm') h l hl]
    exact (pow_dvd_pow p hmm').trans ((hmem m' hm' h l hl).mp hh)
  have hσmem : ∀ m ≤ k, ∀ j : ℕ, σ ^ j ∈ M m ↔ p ^ m ∣ j := fun m hm j =>
    hmem m hm _ j (by rw [map_pow, hσ])
  have hker : ∀ h, h ∈ M k ↔ ψ h = 1 := fun h => by
    rw [hM, MonoidHom.mem_ker, MonoidHom.pow_apply, Nat.sub_self, pow_zero, pow_one]
  have hzero : ∀ h, h ∈ M 0 := fun h => by
    obtain ⟨l, hl⟩ := hgen h
    exact (hmem 0 (Nat.zero_le _) h l hl).mpr (by simp)
  have h0 : Nat.card (M k) ≠ 0 := Nat.card_pos.ne'
  -- the common value of the averages over cosets of `M k` on `M r \ M (r + 1)`
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ, ∀ r < k, ∀ h ∈ M r, h ∉ M (r + 1) →
      ∑ t with t ∈ M k, i (h * t) = Nat.card (M k) * c r := by
    refine ⟨fun r => (∑ t with t ∈ M k, i (σ ^ p ^ r * t)) / Nat.card (M k),
      fun r hr h hh hh' => ?_⟩
    obtain ⟨l, hl⟩ := hgen h
    obtain ⟨a, rfl⟩ := (hmem r hr.le h l hl).mp hh
    have ha : ¬ p ∣ a := fun h' => hh' ((hmem (r + 1) hr h _ hl).mpr (by
      rw [pow_succ]; exact Nat.mul_dvd_mul_left _ h'))
    have hs : σ ^ p ^ r ∉ M k := fun h' => by
      have := (Nat.pow_dvd_pow_iff_le_right hpp.one_lt).mp ((hσmem k le_rfl _).mp h')
      omega
    have h1 : ((σ ^ p ^ r) ^ a)⁻¹ * h ∈ M k := by
      rw [hker, map_mul, map_inv, map_pow, map_pow, hσ, hl, pow_mul, inv_mul_cancel]
    have h2 : ∑ t with t ∈ M k, i (h * t) = ∑ t with t ∈ M k, i ((σ ^ p ^ r) ^ a * t) := by
      rw [← sum_mul_left_mem (M k) h1 fun t => i ((σ ^ p ^ r) ^ a * t)]
      refine Finset.sum_congr rfl fun t _ => ?_
      congr 1
      group
    have h3 : a.Coprime (orderOf (σ ^ p ^ r)) := by
      obtain ⟨e, he⟩ := IsPGroup.iff_orderOf.mp hp (σ ^ p ^ r)
      rw [he]
      exact ((hpp.coprime_iff_not_dvd.mpr ha).symm).pow_right e
    rw [h2, hpow (M k) _ hs a h3, Nat.mul_div_cancel' (hdvd (M k) _ hs)]
  -- the discriminant exponents
  obtain ⟨T, hT0, hT⟩ : ∃ T : ℕ → ℤ, T 0 = 0 ∧ ∀ m, T (m + 1) = p * T m + (p - 1) * c m :=
    ⟨fun m => Nat.rec (motive := fun _ => ℤ) 0 (fun m t => p * t + (p - 1) * c m) m, rfl,
      fun _ => rfl⟩
  have hsucc : ∀ m < k, Nat.card (M m) = p * Nat.card (M (m + 1)) := by
    intro m hm
    have h1 := hcard m hm.le
    rw [hcard (m + 1) hm, pow_succ, mul_assoc] at h1
    exact (Nat.eq_of_mul_eq_mul_left (pow_pos hpp.pos m) h1).symm
  -- weighted sums outside `M m`, for a weight `W` constant on the cosets of `M k`
  have hstep : ∀ W : H → ℂ, (∀ h, ∀ u ∈ M k, W (h * u) = W h) → ∀ m < k,
      ∑ h with h ∉ M (m + 1), (i h : ℂ) * W h = ∑ h with h ∉ M m, (i h : ℂ) * W h +
        c m * ∑ h with h ∈ M m ∧ h ∉ M (m + 1), W h := by
    intro W hW m hm
    rw [sum_not_mem (hanti m (m + 1) (Nat.le_succ m) hm), add_comm]
    congr 1
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr h0 : (Nat.card (M k) : ℂ) ≠ 0)
    have h1 := card_nsmul_sum (M k) (Finset.univ.filter fun h => h ∈ M m ∧ h ∉ M (m + 1))
      (fun h => (i h : ℂ) * W h) (by
        intro h hh t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
        exact ⟨(M m).mul_mem hh.1 (hanti m k hm.le le_rfl ht), fun h' =>
          hh.2 (((M (m + 1)).mul_mem_cancel_right (hanti (m + 1) k hm le_rfl ht)).mp h')⟩)
    rw [nsmul_eq_mul] at h1
    rw [h1, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h hh => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
    have h2 := congrArg (Nat.cast : ℕ → ℂ) (hc m hm h hh.1 hh.2)
    push_cast at h2
    rw [← h2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [hW h t (by simpa using ht)]
  have hpart : ∀ W : H → ℂ, (∀ h, ∀ u ∈ M k, W (h * u) = W h) → ∀ m ≤ k,
      (∀ r < m, ∑ h with h ∈ M r ∧ h ∉ M (r + 1), W h =
        Nat.card (M r) - Nat.card (M (r + 1))) →
      ∑ h with h ∉ M m, (i h : ℂ) * W h = Nat.card (M m) * (T m : ℂ) := by
    intro W hW m
    induction m with
    | zero => intro _ _; simp [hzero, hT0]
    | succ m ih =>
      intro hm hr
      have h1 : (Nat.card (M m) : ℂ) = p * Nat.card (M (m + 1)) := by exact_mod_cast hsucc m hm
      rw [hstep W hW m hm, ih (by omega) fun r hr' => hr r (by omega), hr m (Nat.lt_succ_self m),
        hT, h1]
      push_cast
      ring
  have hdisc : ∀ m ≤ k, ((∑ h with h ∉ M m, i h : ℕ) : ℤ) = Nat.card (M m) * T m := by
    intro m hm
    have h1 := hpart (fun _ => 1) (fun _ _ _ => rfl) m hm fun r hr => by
      rw [← sum_mem_sub (hanti r (r + 1) (Nat.le_succ r) (by omega))]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, card_filter_mem]
    simp only [mul_one] at h1
    exact_mod_cast h1
  -- the numerical step
  have hnum := dvd_of_not_dvd hpp k (fun r => c r) T (fun m _ => hT m) (by
    intro m hm r hr j hj1 hj2 hdvd'
    have h1 : σ ^ j ∈ M r := (hσmem r (by omega) j).mpr hj1
    have h2 : σ ^ j ∉ M (r + 1) := fun h' => hj2 ((hσmem (r + 1) (by omega) j).mp h')
    have h3 : σ ^ j ∉ M m := fun h' => h2 (hanti (r + 1) m hr hm h')
    apply hnot (M m) σ j h3
    have h4 : ∑ t with t ∈ M m, i (σ ^ j * t) = Nat.card (M m) * c r := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h0)
      have h5 := card_nsmul_sum (M k) (Finset.univ.filter fun h => h ∈ M m)
        (fun t => i (σ ^ j * t)) (by
          intro h hh t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
          exact (M m).mul_mem hh (hanti m k hm le_rfl ht))
      rw [smul_eq_mul] at h5
      rw [h5]
      have h6 : ∀ t ∈ Finset.univ.filter (fun h => h ∈ M m),
          ∑ u with u ∈ M k, i (σ ^ j * (t * u)) = Nat.card (M k) * c r := fun t ht => by
        have htM : t ∈ M m := by simpa using ht
        simp only [← mul_assoc]
        refine hc r (by omega) _ ((M r).mul_mem h1 (hanti r m hr.le hm htM)) fun h' => h2 ?_
        exact ((M (r + 1)).mul_mem_cancel_right (hanti (r + 1) m hr hm htM)).mp h'
      rw [Finset.sum_congr rfl h6, Finset.sum_const, smul_eq_mul, card_filter_mem]
      ring
    rw [h4]
    zify
    rw [← Nat.cast_sum, hdisc m hm, hcard m hm]
    push_cast
    have h7 := mul_dvd_mul_left (Nat.card (M m) : ℤ) hdvd'
    convert h7 using 1 <;> ring)
  -- the weight `1 - ψ`
  have hψ : ∀ m < k, ∑ h with h ∈ M m, (ψ h : ℂ) = 0 := by
    intro m hm
    have hs : σ ^ p ^ m ∈ M m := (hσmem m hm.le _).mpr dvd_rfl
    have h1 := sum_mul_left_mem (M m) hs fun h => (ψ h : ℂ)
    simp only [map_mul, Units.val_mul, ← Finset.mul_sum] at h1
    have h2 : (ψ (σ ^ p ^ m) : ℂ) ≠ 1 := by
      intro h'
      have := (Nat.pow_dvd_pow_iff_le_right hpp.one_lt).mp
        ((hσmem k le_rfl _).mp ((hker _).mpr (Units.ext h')))
      omega
    have h3 : ((ψ (σ ^ p ^ m) : ℂ) - 1) * ∑ h with h ∈ M m, (ψ h : ℂ) = 0 := by
      rw [sub_mul, one_mul, h1, sub_self]
    exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr h2)
  have hψinv : ∀ h, ∀ u ∈ M k, (1 - (ψ (h * u) : ℂ)) = 1 - (ψ h : ℂ) := fun h u hu => by
    rw [map_mul, (hker u).mp hu, mul_one]
  have hone : ∀ m < k, ∑ h with h ∈ M m, (1 - (ψ h : ℂ)) = Nat.card (M m) := fun m hm => by
    rw [Finset.sum_sub_distrib, hψ m hm, sub_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_filter_mem]
  have hlast : ∀ W : H → ℂ, ∑ h with h ∈ M k, W h * (1 - (ψ h : ℂ)) = 0 := fun W =>
    Finset.sum_eq_zero fun h hh => by
      rw [(hker h).mp (by simpa using hh), Units.val_one, sub_self, mul_zero]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hmk := Nat.lt_succ_self m
  have h1 := hpart (fun h => 1 - (ψ h : ℂ)) hψinv m hmk.le fun r hr => by
    rw [← sum_mem_sub (hanti r (r + 1) (Nat.le_succ r) (by omega)), hone r (by omega),
      hone (r + 1) (by omega)]
  have h2 : ∑ h with h ∈ M m ∧ h ∉ M (m + 1), (1 - (ψ h : ℂ)) = Nat.card (M m) := by
    have h3 := hlast fun _ => 1
    simp only [one_mul] at h3
    rw [← sum_mem_sub (hanti m (m + 1) (Nat.le_succ m) le_rfl), hone m hmk, h3, sub_zero]
  obtain ⟨q, hq⟩ := hnum m hmk
  have h3 : T m + c m = p ^ m * q := by
    apply mul_left_cancel₀ (by exact_mod_cast hpp.ne_zero : (p : ℤ) ≠ 0)
    rw [hT] at hq
    rw [← mul_assoc, ← pow_succ', ← hq]
    ring
  have h4 := congrArg (Int.cast : ℤ → ℂ) h3
  push_cast at h4
  refine ⟨q, ?_⟩
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun h => h ∈ M (m + 1)), hlast, zero_add,
    hstep _ hψinv m hmk, h1, h2, hcard m hmk.le]
  push_cast
  linear_combination (Nat.card (M m) : ℂ) * h4

section Representation

variable {B : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Finite (ResidueField B)] {H : Type*} [Group H] [Fintype H] [MulSemiringAction H B]
  [FaithfulSMul H B] (hI : Ideal.inertia H (maximalIdeal B) = ⊤) {ϖ : B} (hϖ : Irreducible ϖ)
  {p : ℕ} [Fact p.Prime] (hp : IsPGroup p H)
include hI hϖ hp

/-- The Hasse–Arf congruence for a linear character of a `p`-group. -/
private theorem card_dvd_linear (ψ : H →* ℂˣ) :
    ∃ m : ℤ, ∑ h : H, (iH ϖ h : ℂ) * (1 - (ψ h : ℂ)) = Nat.card H * m := by
  refine exists_int_of_linear hp (iH ϖ) (fun M _ σ hσ => ?_)
    (fun M h hh a ha => sum_coset_pow hI hϖ M ha hh)
    (fun M _ σ j hj => not_dvd_of_normal hI hϖ M hj) ψ
  exact card_dvd_sum_coset hI hϖ M hσ fun s hs => by
    simpa using ‹M.Normal›.conj_mem s hs σ⁻¹

open scoped Classical in
/-- Integrality for a linear character of a subgroup, extended by zero. -/
private theorem card_dvd_extend (K : Subgroup H) (ψ : K →* ℂˣ) :
    ∃ m : ℤ, ∑ h : H, (iH ϖ h : ℂ) * (1 - (if hh : h ∈ K then (ψ ⟨h, hh⟩ : ℂ) else 0)) =
      Nat.card K * m := by
  obtain ⟨m₁, h₁⟩ := card_dvd_linear (inertia_eq_top (hI ▸ le_top)) hϖ (hp.to_subgroup K) ψ
  obtain ⟨m₂, h₂⟩ := card_dvd_sum_compl hI hϖ hp K
  refine ⟨m₁ + m₂, ?_⟩
  have h3 : ∑ h with h ∈ K, (iH ϖ h : ℂ) * (1 - (if hh : h ∈ K then (ψ ⟨h, hh⟩ : ℂ) else 0)) =
      Nat.card K * m₁ := by
    rw [← h₁]
    refine (Finset.sum_subtype (p := fun h => h ∈ K) (F := inferInstance) _ (by simp) _).trans ?_
    refine Finset.sum_congr (by ext; simp) fun h _ => ?_
    rw [dite_eq_left h.2]
    rfl
  have h4 : ∑ h with h ∉ K, (iH ϖ h : ℂ) * (1 - (if hh : h ∈ K then (ψ ⟨h, hh⟩ : ℂ) else 0)) =
      Nat.card K * m₂ := by
    have h5 := congrArg (Nat.cast : ℕ → ℂ) h₂
    push_cast at h5
    rw [← h5]
    refine Finset.sum_congr rfl fun h hh => ?_
    rw [dite_eq_right (Finset.mem_filter.mp hh).2, sub_zero, mul_one]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun h => h ∈ K), h3, h4]
  push_cast
  ring

/-- Integrality for every complex representation of a `p`-group. -/
private theorem card_dvd_representation {n : ℕ} (ρ : H →* GL (Fin n) ℂ) :
    ∃ m : ℤ, ∑ h : H, (iH ϖ h : ℂ) *
      (n - ((ρ h : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ).trace) = Nat.card H * m := by
  classical
  obtain ⟨k, K, ψ, a, hρ⟩ := BrauerInduction.exists_trace_eq_sum_zsmul_induced_linearCharacter ρ
  choose m hm using fun i => card_dvd_extend hI hϖ hp (K i) (ψ i)
  set φ : Fin k → H → ℂ := fun i h => if hh : h ∈ K i then (ψ i ⟨h, hh⟩ : ℂ) else 0 with hφ
  have hρ' : ∀ g, ((ρ g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ).trace =
      ∑ i, (a i : ℂ) * ((Nat.card (K i) : ℂ)⁻¹ * ∑ x : H, φ i (x⁻¹ * g * x)) := hρ
  have hn : (n : ℂ) = ∑ i, (a i : ℂ) * ((Nat.card (K i) : ℂ)⁻¹ * ∑ _x : H, 1) := by
    have h1 := hρ' 1
    rw [map_one, Units.val_one, Matrix.trace_one, Fintype.card_fin] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [mul_one, inv_mul_cancel, hφ]
    rw [dite_eq_left (K i).one_mem]
    exact congrArg Units.val (map_one (ψ i))
  have hconj : ∀ i, ∀ x : H, ∑ h : H, (iH ϖ h : ℂ) * (1 - φ i (x⁻¹ * h * x)) =
      Nat.card (K i) * m i := by
    intro i x
    rw [← hm i]
    refine Fintype.sum_equiv (MulAut.conj x⁻¹).toEquiv _ _ fun h => ?_
    have h1 : (MulAut.conj x⁻¹).toEquiv h = x⁻¹ * h * x := by simp
    have h2 : iG ϖ (x⁻¹ * h * x) = iG ϖ h := by
      simpa using iG_conj (adjoin_fixedPoints_eq_top H hI hϖ) h x⁻¹
    rw [h1, iH, iH, h2]
  refine ⟨∑ i, a i * m i, ?_⟩
  calc ∑ h : H, (iH ϖ h : ℂ) * (n - ((ρ h : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ).trace)
      = ∑ h : H, ∑ i, (a i : ℂ) * ((Nat.card (K i) : ℂ)⁻¹ *
          ∑ x : H, (iH ϖ h : ℂ) * (1 - φ i (x⁻¹ * h * x))) := by
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [hρ', hn, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.mul_sum]
        ring
    _ = ∑ i, (a i : ℂ) * ((Nat.card (K i) : ℂ)⁻¹ *
          ∑ x : H, ∑ h : H, (iH ϖ h : ℂ) * (1 - φ i (x⁻¹ * h * x))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    _ = Nat.card H * ((∑ i, a i * m i : ℤ) : ℂ) := by
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_congr rfl fun x _ => hconj i x, Finset.sum_const, Finset.card_univ,
          ← Nat.card_eq_fintype_card, nsmul_eq_mul]
        have h0 : (Nat.card (K i) : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
        field_simp

end Representation

/-! ## Divisibility of the weighted codimension sum -/

section Main

open MulAction

/-- A sum over a finite set with a group action, whose weights are divisible by the orders of the
stabilizers, is divisible by the order of the group up to an algebraic integer. -/
private theorem card_dvd_orbit_sum {C X E : Type*} [Group C] [Finite C] [Fintype X] [MulAction C X]
    [Field E] (w : X → ℕ) (u : X → E) (hw : ∀ (c : C) (x : X), w (c • x) = w x)
    (hu : ∀ (c : C) (x : X), u (c • x) = u x) (hdvd : ∀ x, Nat.card (stabilizer C x) ∣ w x)
    (hint : ∀ x, IsIntegral ℤ (u x)) :
    ∃ s : E, IsIntegral ℤ s ∧ ∑ x, (w x : E) * u x = Nat.card C * s := by
  classical
  refine ⟨∑ ω : orbitRel.Quotient C X,
    ((w ω.out / Nat.card (stabilizer C ω.out) : ℕ) : E) * u ω.out,
    IsIntegral.sum _ fun ω _ => (isIntegral_natCast _).mul (hint _), ?_⟩
  rw [← Finset.sum_fiberwise Finset.univ (fun x : X => (Quotient.mk'' x : orbitRel.Quotient C X)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hmem : ∀ x : X, (Quotient.mk'' x : orbitRel.Quotient C X) = ω ↔ x ∈ orbit C ω.out := by
    intro x
    rw [← orbitRel_apply]
    conv_lhs => rw [← Quotient.out_eq' ω]
    exact Quotient.eq''
  have h1 : ∀ x ∈ Finset.univ.filter
      (fun x : X => (Quotient.mk'' x : orbitRel.Quotient C X) = ω),
      (w x : E) * u x = w ω.out * u ω.out := by
    intro x hx
    obtain ⟨c, hc⟩ := (hmem x).mp (Finset.mem_filter.mp hx).2
    have hc' : c • ω.out = x := hc
    rw [← hc', hw, hu]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  have h2 : (Finset.univ.filter
      (fun x : X => (Quotient.mk'' x : orbitRel.Quotient C X) = ω)).card *
        Nat.card (stabilizer C ω.out) = Nat.card C := by
    rw [← (stabilizer C ω.out).card_mul_index, index_stabilizer, mul_comm]
    congr 1
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [hmem]
  obtain ⟨q, hq⟩ := hdvd ω.out
  have h3 : w ω.out / Nat.card (stabilizer C ω.out) = q := by
    rw [hq, Nat.mul_div_cancel_left _ Nat.card_pos]
  rw [h3, ← mul_assoc, ← mul_assoc, ← h2]
  congr 1
  conv_lhs => rw [hq]
  push_cast
  ring

variable {B : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Finite (ResidueField B)] {Γ : Type*} [Group Γ] [MulSemiringAction Γ B]

omit [Finite (ResidueField B)] in
/-- An element of the inertia group that commutes with an element of exact level `i` has tame
character killed by `i`. -/
private theorem residue_pow_eq_one {ϖ : B} (hϖ : Irreducible ϖ) {c h : Γ} (hch : c * h = h * c)
    (hc : c ∈ Ideal.ramificationGroup Γ (maximalIdeal B) 0) {i : ℕ}
    (hh : h ∈ Ideal.ramificationGroup Γ (maximalIdeal B) i)
    (hi : addVal B (h • ϖ - ϖ) = (i + 1 : ℕ)) :
    residue B (uniformizerRatio hϖ c) ^ i = 1 := by
  set u := uniformizerRatio hϖ c with hu
  have hcϖ : ϖ * (u : B) = c • ϖ := mul_uniformizerRatio hϖ c
  have ha0 : h • ϖ - ϖ ≠ 0 := fun h0 => by
    rw [h0, addVal_zero] at hi
    exact ENat.top_ne_natCast _ hi
  obtain ⟨n, w, hw⟩ := eq_unit_mul_pow_irreducible ha0 hϖ
  have hn : n = i + 1 := by
    rw [hw, addVal_def' w hϖ n] at hi
    exact_mod_cast hi
  subst hn
  have hhu : h • (u : B) - u ∈ maximalIdeal B ^ (i + 1) := by
    have := Ideal.mem_ramificationGroup.mp hh (u : B)
    simpa using this
  rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hhu
  obtain ⟨b, hb⟩ := hhu
  have hres : ∀ x : B, residue B (c • x) = residue B x := fun x => by
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    simpa using Ideal.mem_ramificationGroup.mp hc x
  have h1 : c • (h • ϖ - ϖ) = ϖ * (h • (u : B) - u) + (h • ϖ - ϖ) * h • (u : B) := by
    have h2 : c • h • ϖ = h • c • ϖ := by rw [← mul_smul, hch, mul_smul]
    rw [smul_sub, h2, ← hcϖ, smul_mul']
    ring
  have h3 : c • (w : B) * u ^ (i + 1) = ϖ * b + w * h • (u : B) := by
    apply mul_left_cancel₀ (pow_ne_zero (i + 1) hϖ.ne_zero)
    rw [hb, hw, smul_mul', smul_pow', ← hcϖ] at h1
    linear_combination h1
  have h4 := congrArg (residue B) h3
  have h5 : residue B (h • (u : B)) = residue B u := by
    rw [← sub_eq_zero, ← map_sub, hb, residue_eq_zero_iff, hϖ.maximalIdeal_eq]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_of_dvd_left (dvd_pow_self ϖ (Nat.succ_ne_zero i)) b)
  have h6 : residue B ϖ = 0 := by
    rw [residue_eq_zero_iff, hϖ.maximalIdeal_eq]
    exact Ideal.mem_span_singleton_self ϖ
  rw [map_mul, map_add, map_mul, map_mul, map_pow, hres, h5, h6, zero_mul, zero_add] at h4
  have hw0 : residue B w ≠ 0 := (residue_ne_zero_iff_isUnit _).mpr w.isUnit
  have hu0 : residue B u ≠ 0 := (residue_ne_zero_iff_isUnit _).mpr u.isUnit
  have h7 := mul_left_cancel₀ hw0 h4
  rw [pow_succ] at h7
  exact mul_right_cancel₀ hu0 (h7.trans (one_mul _).symm)

omit [IsDomain B] [IsDiscreteValuationRing B] [Finite (ResidueField B)] in
private theorem inertia_ramificationGroup_zero [IsLocalRing B] :
    Ideal.inertia (Ideal.ramificationGroup Γ (maximalIdeal B) 0) (maximalIdeal B) = ⊤ :=
  inertia_eq_top (Ideal.ramificationGroup_zero Γ (maximalIdeal B)).le

variable [FaithfulSMul Γ B]

/-- The lower ramification groups through the function `i_H`. -/
private theorem mem_ramificationGroup_iff [Finite Γ] {ϖ : B} (hϖ : Irreducible ϖ) {h : Γ}
    (h0 : h ∈ Ideal.ramificationGroup Γ (maximalIdeal B) 0) (h1 : h ≠ 1) (i : ℕ) :
    h ∈ Ideal.ramificationGroup Γ (maximalIdeal B) i ↔ i + 1 ≤ iH ϖ h := by
  have hI := inertia_ramificationGroup_zero (B := B) (Γ := Γ)
  have h2 := le_iG_iff_mem_ramificationGroup (adjoin_fixedPoints_eq_top _ hI hϖ) (i : ℤ)
    (⟨h, h0⟩ : Ideal.ramificationGroup Γ (maximalIdeal B) 0)
  rw [Ideal.ramificationGroup_subgroup, Subgroup.mem_subgroupOf,
    iG_eq_natCast hI hϖ fun h' => h1 (congrArg Subtype.val h'),
    show ((i : ℤ) + 1).toNat = i + 1 by omega] at h2
  exact h2.symm.trans Nat.cast_le

open scoped Classical in
/-- The number of indices `0 < i < N` with `h ∈ G_i`. -/
private def level (B : Type*) [CommRing B] [IsLocalRing B] {Γ : Type*} [Group Γ]
    [MulSemiringAction Γ B] (N : ℕ) (h : Γ) : ℕ :=
  ((Finset.range N).filter fun i : ℕ =>
    i ≠ 0 ∧ h ∈ Ideal.ramificationGroup Γ (maximalIdeal B) i).card

omit [IsDomain B] [Finite (ResidueField B)] [FaithfulSMul Γ B] [IsDiscreteValuationRing B] in
private theorem level_eq_zero [IsLocalRing B] {N : ℕ} {h : Γ}
    (hh : h ∉ Ideal.ramificationGroup Γ (maximalIdeal B) 1) : level B N h = 0 := by
  classical
  rw [level, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro i - ⟨hi, hi'⟩
  exact hh (Ideal.ramificationGroup_antitone Γ _ (by omega) hi')

/-- For `h ≠ 1` in the wild inertia group, `i_H(h)` is one more than the level. -/
private theorem iH_eq_level_add_one [Finite Γ] {N : ℕ}
    (hN : Ideal.ramificationGroup Γ (maximalIdeal B) N = ⊥) {ϖ : B} (hϖ : Irreducible ϖ) {h : Γ}
    (h0 : h ∈ Ideal.ramificationGroup Γ (maximalIdeal B) 1) (h1 : h ≠ 1) :
    iH ϖ h = level B N h + 1 := by
  classical
  have hmem := mem_ramificationGroup_iff hϖ
    (Ideal.ramificationGroup_antitone Γ (maximalIdeal B) (zero_le_one (α := ℤ)) h0) h1
  have h2 : 1 + 1 ≤ iH ϖ h := (hmem 1).mp (by simpa using h0)
  have h3 : iH ϖ h ≤ N := by
    by_contra h'
    have h4 := (hmem N).mpr (by omega)
    rw [hN, Subgroup.mem_bot] at h4
    exact h1 h4
  have h4 : (Finset.range N).filter (fun i : ℕ => i ≠ 0 ∧
      h ∈ Ideal.ramificationGroup Γ (maximalIdeal B) i) = Finset.Ico 1 (iH ϖ h) := by
    ext i
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, hmem]
    omega
  rw [level, h4, Nat.card_Ico]
  omega

variable {E : Type*} [Field E] [CharZero E] {V : Type*} [AddCommGroup V] [Module E V]
  [Module.Finite E V] (ρ : Representation E Γ V)

open scoped Classical in
private theorem card_mul_codim [Fintype Γ] (H : Subgroup Γ) :
    ((Nat.card H * (Module.finrank E V -
      Module.finrank E (Representation.invariants (ρ.comp H.subtype))) : ℕ) : E) =
      ∑ h with h ∈ H, ((Module.finrank E V : E) - ρ.character h) := by
  have h0 : (Nat.card H : E) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have : Invertible (Nat.card H : E) := invertibleOfNonzero h0
  have h1 := Representation.card_inv_mul_sum_char_eq_finrank (ρ := ρ.comp H.subtype)
  have h2 : ∑ h with h ∈ H, ρ.character h = Nat.card H *
      Module.finrank E (Representation.invariants (ρ.comp H.subtype)) := by
    rw [← h1, mul_inv_cancel_left₀ h0]
    exact Finset.sum_subtype (p := fun h => h ∈ H) (F := inferInstance) _ (by simp) _
  rw [Finset.sum_sub_distrib, h2, Finset.sum_const, nsmul_eq_mul, card_filter_mem, ← mul_sub,
    Nat.cast_mul, Nat.cast_sub (Submodule.finrank_le _)]

/-- The weighted sum of codimensions over the indices `0 < i < N`. -/
private def weightedSum (B : Type*) [CommRing B] [IsLocalRing B] {Γ : Type*} [Group Γ]
    [MulSemiringAction Γ B] {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    (ρ : Representation E Γ V) (N : ℕ) : ℕ :=
  ∑ i ∈ Finset.range N, if i = 0 then 0 else
    Nat.card (Ideal.ramificationGroup Γ (maximalIdeal B) i) * (Module.finrank E V -
      Module.finrank E (Representation.invariants
        (ρ.comp (Ideal.ramificationGroup Γ (maximalIdeal B) i).subtype)))

omit [IsDomain B] [Finite (ResidueField B)] [FaithfulSMul Γ B] [IsDiscreteValuationRing B] in
private theorem weightedSum_eq [IsLocalRing B] [Fintype Γ] (N : ℕ) :
    (weightedSum B ρ N : E) =
      ∑ h : Γ, (level B N h : E) * ((Module.finrank E V : E) - ρ.character h) := by
  classical
  have h1 : ∀ i ∈ Finset.range N, ((if i = 0 then 0 else
      Nat.card (Ideal.ramificationGroup Γ (maximalIdeal B) i) * (Module.finrank E V -
        Module.finrank E (Representation.invariants
          (ρ.comp (Ideal.ramificationGroup Γ (maximalIdeal B) i).subtype))) : ℕ) : E) =
      ∑ h : Γ, if i ≠ 0 ∧ h ∈ Ideal.ramificationGroup Γ (maximalIdeal B) i then
        ((Module.finrank E V : E) - ρ.character h) else 0 := by
    intro i _
    by_cases hi : i = 0
    · simp [hi]
    · rw [ite_eq_right hi, card_mul_codim, Finset.sum_filter]
      refine Finset.sum_congr rfl fun h _ => ?_
      simp [hi]
  rw [weightedSum, Nat.cast_sum, Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, level]

/-- The wild part: the order of `G_1` divides the weighted sum. -/
private theorem card_wild_dvd [Finite Γ] (ι : E →+* ℂ) {N : ℕ}
    (hN : Ideal.ramificationGroup Γ (maximalIdeal B) N = ⊥) :
    Nat.card (Ideal.ramificationGroup Γ (maximalIdeal B) 1) ∣ weightedSum B ρ N := by
  classical
  have := Fintype.ofFinite Γ
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible B
  obtain ⟨p, hchar⟩ := CharP.exists (ResidueField B)
  have hpp : Fact p.Prime := ⟨CharP.char_is_prime (ResidueField B) p⟩
  have hgen := adjoin_fixedPoints_eq_top _ (inertia_ramificationGroup_zero (Γ := Γ)) hϖ
  obtain ⟨P, hP⟩ : ∃ P, P = Ideal.ramificationGroup Γ (maximalIdeal B) 1 := ⟨_, rfl⟩
  have hPG : IsPGroup p P := by rw [hP]; exact Ideal.isPGroup_ramificationGroup_one hϖ hgen p
  have hI : Ideal.inertia P (maximalIdeal B) = ⊤ := inertia_eq_top (by
    rw [hP, ← Ideal.ramificationGroup_zero]
    exact Ideal.ramificationGroup_antitone Γ _ (zero_le_one (α := ℤ)))
  -- the complex matrix representation of `P`
  let b := Module.finBasis E V
  let f : P →* Matrix (Fin (Module.finrank E V)) (Fin (Module.finrank E V)) ℂ :=
    (ι.mapMatrix : _ →+* _).toMonoidHom.comp
      ((LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp (ρ.comp P.subtype))
  obtain ⟨m, hm⟩ := card_dvd_representation hI hϖ hPG f.toHomUnits
  have htr : ∀ h : P, ((f.toHomUnits h : GL (Fin (Module.finrank E V)) ℂ) :
      Matrix (Fin (Module.finrank E V)) (Fin (Module.finrank E V)) ℂ).trace =
        ι (ρ.character (h : Γ)) := by
    intro h
    change (ι.mapMatrix (LinearMap.toMatrixAlgEquiv b (ρ (h : Γ)))).trace = _
    rw [Representation.character, LinearMap.trace_eq_matrix_trace E b]
    exact (AddMonoidHom.map_trace ι.toAddMonoidHom _).symm
  have hsub : ∀ F : Γ → ℂ, ∑ h with h ∈ P, F h = ∑ h : P, F h := fun F =>
    Finset.sum_subtype (p := fun h => h ∈ P) (F := inferInstance) _ (by simp) _
  have hcod := congrArg ι (card_mul_codim (E := E) ρ P)
  rw [map_natCast, map_sum, hsub fun h => ι ((Module.finrank E V : E) - ρ.character h)] at hcod
  have hT := congrArg ι (weightedSum_eq (B := B) ρ N)
  rw [map_natCast, map_sum] at hT
  have h1 : ∑ h : Γ, ι ((level B N h : E) * ((Module.finrank E V : E) - ρ.character h)) =
      ∑ h : P, ι ((level B N (h : Γ) : E) * ((Module.finrank E V : E) - ρ.character (h : Γ))) := by
    rw [← hsub fun h => ι ((level B N h : E) * ((Module.finrank E V : E) - ρ.character h)),
      Finset.sum_filter_of_ne]
    intro h _ hne
    by_contra hh
    apply hne
    rw [level_eq_zero (by rwa [← hP]), Nat.cast_zero, zero_mul, map_zero]
  have h2 : ∀ h : P, ι ((level B N (h : Γ) : E) *
      ((Module.finrank E V : E) - ρ.character (h : Γ))) =
      (iH ϖ h : ℂ) * (Module.finrank E V - ((f.toHomUnits h : GL (Fin (Module.finrank E V)) ℂ) :
        Matrix (Fin (Module.finrank E V)) (Fin (Module.finrank E V)) ℂ).trace) -
      ι ((Module.finrank E V : E) - ρ.character (h : Γ)) := by
    intro h
    rw [htr, map_mul, map_natCast, map_sub, map_natCast]
    by_cases hh : (h : Γ) = 1
    · rw [hh, Representation.char_one, map_natCast, sub_self, mul_zero, mul_zero, sub_zero]
    · rw [show iH ϖ h = iH ϖ (h : Γ) from rfl,
        iH_eq_level_add_one hN hϖ (by rw [← hP]; exact h.2) hh]
      push_cast
      ring
  rw [h1, Finset.sum_congr rfl fun h _ => h2 h, Finset.sum_sub_distrib, hm, ← hcod] at hT
  have h3 : ((weightedSum B ρ N : ℤ) : ℂ) = ((Nat.card P * (m - (Module.finrank E V -
      Module.finrank E (Representation.invariants (ρ.comp P.subtype)) : ℕ)) : ℤ) : ℂ) := by
    push_cast at hT ⊢
    rw [hT]
    ring
  rw [← hP]
  exact Int.natCast_dvd_natCast.mp ⟨_, by exact_mod_cast h3⟩

/-- The tame part: the order of a cyclic complement of `G_1` in `G_0` divides the weighted sum. -/
private theorem card_tame_dvd [Finite Γ] {N : ℕ}
    (hN : Ideal.ramificationGroup Γ (maximalIdeal B) N = ⊥)
    (C : Subgroup (Ideal.ramificationGroup Γ (maximalIdeal B) 0)) [IsCyclic C]
    (hC : Disjoint ((Ideal.ramificationGroup Γ (maximalIdeal B) 1).subgroupOf
      (Ideal.ramificationGroup Γ (maximalIdeal B) 0)) C) :
    Nat.card C ∣ weightedSum B ρ N := by
  classical
  have := Fintype.ofFinite Γ
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible B
  let φ : C →* Γ := (Ideal.ramificationGroup Γ (maximalIdeal B) 0).subtype.comp C.subtype
  let : MulAction C Γ := MulAction.compHom Γ (MulAut.conj.comp φ)
  have hsmul : ∀ (c : C) (h : Γ), c • h = φ c * h * (φ c)⁻¹ := fun c h => rfl
  have hlevel : ∀ g h : Γ, level B N (g * h * g⁻¹) = level B N h := fun g h => by
    rw [level, level]
    congr 1
    refine Finset.filter_congr fun i _ => and_congr_right fun _ => ?_
    have hn : (Ideal.ramificationGroup Γ (maximalIdeal B) (i : ℤ)).Normal := inferInstance
    exact ⟨fun h' => by simpa [mul_assoc] using hn.conj_mem _ h' g⁻¹, fun h' => hn.conj_mem h h' g⟩
  -- the order of the stabilizer of `h` divides the level of `h`
  have hstab : ∀ h : Γ, Nat.card (stabilizer C h) ∣ if h = 1 then 0 else level B N h := by
    intro h
    by_cases h1 : h = 1
    · rw [ite_eq_left h1]; exact dvd_zero _
    rw [ite_eq_right h1]
    by_cases hhP : h ∈ Ideal.ramificationGroup Γ (maximalIdeal B) 1
    swap
    · rw [level_eq_zero hhP]; exact dvd_zero _
    have hh0 := Ideal.ramificationGroup_antitone Γ (maximalIdeal B) (zero_le_one (α := ℤ)) hhP
    have hiH := iH_eq_level_add_one hN hϖ hhP h1
    have hmem := (mem_ramificationGroup_iff hϖ hh0 h1 (level B N h)).mpr hiH.ge
    have hval : addVal B (h • ϖ - ϖ) = (level B N h + 1 : ℕ) := by
      rw [← hiH]
      exact iG_eq_natCast (inertia_ramificationGroup_zero (Γ := Γ)) hϖ (h := ⟨h, hh0⟩)
        fun h' => h1 (congrArg Subtype.val h')
    rw [← IsCyclic.exponent_eq_card]
    refine Monoid.exponent_dvd_of_forall_pow_eq_one fun c => ?_
    have hc : φ c.1 * h * (φ c.1)⁻¹ = h := c.2
    have h2 := residue_pow_eq_one hϖ (mul_inv_eq_iff_eq_mul.mp hc) c.1.1.2 hmem hval
    have h3 : c.1.1 ^ level B N h ∈ (Ideal.ramificationGroup Γ (maximalIdeal B) 1).subgroupOf
        (Ideal.ramificationGroup Γ (maximalIdeal B) 0) := by
      rw [← Ideal.ker_ramificationGroupZeroResidueHom_of_finite hϖ, MonoidHom.mem_ker, map_pow]
      exact Units.ext h2
    have h4 := Subgroup.disjoint_def.mp hC h3 (C.pow_mem c.1.2 _)
    ext
    exact congrArg Subtype.val h4
  obtain ⟨s, hs, hsum⟩ := card_dvd_orbit_sum (C := C) (X := Γ) (E := E)
    (fun h => if h = 1 then 0 else level B N h)
    (fun h => (Module.finrank E V : E) - ρ.character h)
    (fun c h => by simp only [hsmul, hlevel, conj_eq_one_iff])
    (fun c h => by simp only [hsmul, Representation.char_conj])
    hstab (fun h => (isIntegral_natCast _).sub (ρ.isIntegral_character h))
  have h1 : (weightedSum B ρ N : E) = Nat.card C * s := by
    rw [weightedSum_eq, ← hsum]
    refine Finset.sum_congr rfl fun h _ => ?_
    by_cases hh : h = 1
    · rw [hh, Representation.char_one, sub_self, mul_zero, mul_zero]
    · rw [ite_eq_right hh]
  -- an algebraic integer that is rational is an integer
  have hC0 : (Nat.card C : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have h2 : algebraMap ℚ E ((weightedSum B ρ N : ℚ) / Nat.card C) = s := by
    rw [map_div₀, map_natCast, map_natCast, h1,
      mul_div_cancel_left₀ _ (by exact_mod_cast Nat.card_pos.ne' : (Nat.card C : E) ≠ 0)]
  obtain ⟨q, hq⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (isIntegral_algebraMap_iff.mp (h2 ▸ hs) : IsIntegral ℤ ((weightedSum B ρ N : ℚ) / Nat.card C))
  rw [eq_div_iff hC0] at hq
  have h3 : (weightedSum B ρ N : ℤ) = Nat.card C * q := by
    have : ((weightedSum B ρ N : ℤ) : ℚ) = ((Nat.card C * q : ℤ) : ℚ) := by
      push_cast
      rw [← hq, mul_comm]
      rfl
    exact_mod_cast this
  exact Int.natCast_dvd_natCast.mp ⟨q, h3⟩

/-- The order of the inertia group divides the weighted sum of codimensions. -/
private theorem card_inertia_dvd [Finite Γ] (ι : E →+* ℂ) {N : ℕ}
    (hN : Ideal.ramificationGroup Γ (maximalIdeal B) N = ⊥) :
    Nat.card (Ideal.ramificationGroup Γ (maximalIdeal B) 0) ∣ weightedSum B ρ N := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible B
  obtain ⟨p, hchar⟩ := CharP.exists (ResidueField B)
  have hpp : Fact p.Prime := ⟨CharP.char_is_prime (ResidueField B) p⟩
  have hgen := adjoin_fixedPoints_eq_top _ (inertia_ramificationGroup_zero (Γ := Γ)) hϖ
  obtain ⟨C, hC, hcyc, hcop⟩ := Ideal.exists_isComplement'_ramificationGroup_one (G := Γ) hϖ hgen p
  have hle := Ideal.ramificationGroup_antitone Γ (maximalIdeal B) (zero_le_one (α := ℤ))
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (Ideal.isPGroup_ramificationGroup_one (G := Γ) hϖ hgen p)
  rw [← hC.card_mul_card, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv]
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ (card_wild_dvd ρ ι hN)
    (card_tame_dvd ρ hN C hC.disjoint)
  rw [hk]
  exact hcop.symm.pow_left k

end Main

/-- An embedding of the `ℓ`-adic numbers in the complex numbers. -/
private theorem nonempty_padic_ringHom (ell : ℕ) [Fact ell.Prime] : Nonempty (ℚ_[ell] →+* ℂ) := by
  open Cardinal in
  have h1 : #ℚ_[ell] = 𝔠 := by
    borelize ℚ_[ell]
    have h : ¬ Countable ℚ_[ell] := fun h => absurd
      ((continuum_le_cardinal_of_nontriviallyNormedField ℚ_[ell]).trans (mk_le_aleph0_iff.mpr h))
      aleph0_lt_continuum.not_ge
    rw [mk_congr (PolishSpace.measurableEquivOfNotCountable h
      (not_countable (α := ℝ))).toEquiv, mk_real]
  have h2 : #(AlgebraicClosure ℚ_[ell]) = 𝔠 := by
    refine le_antisymm ?_ (h1 ▸ mk_le_of_injective (algebraMap ℚ_[ell] _).injective)
    refine (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[ell] _).trans ?_
    rw [h1, max_eq_left aleph0_le_continuum]
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := AlgebraicClosure ℚ_[ell]) (L := ℂ)
    (by rw [h2]; exact aleph0_lt_continuum) (Cardinal.eq.mp (by rw [h2, mk_complex]))
  exact ⟨e.toRingHom.comp (algebraMap ℚ_[ell] (AlgebraicClosure ℚ_[ell]))⟩

/-- Integrality of Artin and Swan conductors (Serre, *Corps locaux*, VI §2): let $L/K$ be a finite
Galois extension of nonarchimedean local fields, $ℓ$ a prime, $V$ a finite-dimensional
$ℚ_ℓ$-vector space with a representation $ρ$ of the decomposition group of the valuation ring of
$L$ over $K$, and $N$ a natural number with $G_N = 1$ for the lower ramification groups. Then the
Artin conductor and the Swan conductor of $ρ$, computed from the bound $N$ (the Swan term
omitting $i = 0$), are natural numbers. -/
public theorem finiteImage_artin_swan_integral
    (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (L : Type v) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [Module.Finite K L] [IsGalois K L]
    (ell : ℕ) [Fact ell.Prime]
    (V : Type w) [AddCommGroup V] [Module ℚ_[ell] V] [Module.Finite ℚ_[ell] V]
    (ρ : Representation ℚ_[ell] (DecompositionGroup K L) V)
    (N : ℕ) (finiteRamification : lowerGroup K L N = ⊥) :
    (∃ a : ℕ, artinConductor K L ell V ρ ⟨N, finiteRamification⟩ = a) ∧
      ∃ s : ℕ, swanConductor K L ell V ρ ⟨N, finiteRamification⟩ = s := by
  have hdvr : IsDiscreteValuationRing (integerRing L) :=
    inferInstanceAs (IsDiscreteValuationRing 𝒪[L])
  have hfin : Finite (IsLocalRing.ResidueField (integerRing L)) := inferInstanceAs (Finite 𝓀[L])
  have hfaith : FaithfulSMul (DecompositionGroup K L) (integerRing L) := by
    refine ⟨fun {σ τ} h => Subtype.ext (AlgEquiv.ext fun x => ?_)⟩
    have hring : σ.val.toRingHom = τ.val.toRingHom := by
      apply IsFractionRing.ringHom_ext (A := integerRing L)
      intro a
      exact congrArg Subtype.val (h a)
    exact RingHom.congr_fun hring x
  obtain ⟨ι⟩ := nonempty_padic_ringHom ell
  obtain ⟨s, hs⟩ := card_inertia_dvd (B := integerRing L) ρ ι (N := N) finiteRamification
  have h0 : (Nat.card (lowerGroup K L 0) : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have hswan : swanConductor K L ell V ρ ⟨N, finiteRamification⟩ = s := by
    have h1 : positiveWeightedCodimensionSum K L ell V ρ N =
        (weightedSum (integerRing L) ρ N : ℚ) / Nat.card (lowerGroup K L 0) := by
      rw [positiveWeightedCodimensionSum, weightedSum, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i = 0
      · simp [hi]
      · rw [ite_eq_right hi, ite_eq_right hi, conductorSummand, invariantCodimension, Nat.cast_mul]
        change _ = (Nat.card (lowerGroup K L i) : ℚ) * _ / _
        rw [mul_div_right_comm]
        rfl
    rw [swanConductor, h1, hs, Nat.cast_mul]
    change (Nat.card (lowerGroup K L 0) : ℚ) * s / _ = s
    rw [mul_div_cancel_left₀ _ h0]
  refine ⟨⟨s + invariantCodimension K L ell V ρ (lowerGroup K L 0), ?_⟩, s, hswan⟩
  rw [artinConductor_eq_swanConductor_add, hswan, Nat.cast_add]

end WantedExt.AlgebraicGeometry.RamificationConductors
