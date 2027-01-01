/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.NilpotentMaximal.Internal.ClassFunctions
import Mathlib.LinearAlgebra.Trace
import Mathlib.RepresentationTheory.Character
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic
import MathlibExt.FieldTheory.IsAlgClosed.ExtendAutomorphism
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.FieldTheory.AlgebraicClosure

/-!
# The order relation and integral character values
-/

namespace NilpotentMaximal.Internal

open SimplyReducible (rep deg deg_pos)
open BrauerSuzuki (coord)

/-! ## Restriction to the cyclic subgroup -/

open Finset BurnsidePaqb

namespace DihedralOrder

variable {G : Type} [Group G] [Fintype G] {r s : G} {h : ℕ}

/-- The function `theta h` is symmetric in its two integer arguments. -/
public lemma theta_comm (h : ℕ) (i j : ℤ) : theta h i j = theta h j i := by
  unfold theta; rw [mul_comm j i]

lemma sum_indicator {h : ℕ} (hh : 0 < h) (F : ℤ → ℂ) (hF : ∀ i a : ℤ, F (i + h * a) = F i) (a : ℤ) :
    ∑ i ∈ range h, (if (h : ℤ) ∣ (i : ℤ) - a then F i else 0) = F a := by
  have h0 : 0 ≤ a % h := Int.emod_nonneg _ (by omega)
  have h1 : a % h < h := Int.emod_lt_of_pos _ (by omega)
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
  have hdiv : a = n + h * (a / h) := by rw [← hn]; exact (Int.emod_add_mul_ediv a h).symm
  rw [sum_eq_single n]
  · have : (h : ℤ) ∣ (n : ℤ) - a := ⟨-(a / h), by rw [mul_neg]; linarith⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd this h]
    conv_rhs => rw [hdiv]
    rw [hF]
  · intro b hb hbn
    refine ite_eq_right_iff.mpr fun hd ↦ absurd ?_ hbn
    have hb' := mem_range.mp hb
    have h2 : (h : ℤ) ∣ (b : ℤ) - n := by
      have : (b : ℤ) - n = (b - a) + h * (a / h) := by linarith
      rw [this]
      exact dvd_add hd (dvd_mul_right _ _)
    have := Int.eq_zero_of_abs_lt_dvd h2 (by rw [abs_lt]; constructor <;> omega)
    omega
  · intro hcon
    exact absurd (mem_range.mpr (by omega)) hcon

/- Fourier inversion on the cyclic group. -/
lemma sum_coeff_zeta (H : Setup r s h) (c : Irr G) {i : ℤ} (hi : ¬ (h : ℤ) ∣ i) :
    ∑ j ∈ range h, coord c (Psi r h j) * Complex.exp (2 * Real.pi * Complex.I / h) ^ ((j : ℤ) * i) =
      -Irr.charFun G c (r ^ i) := by
  have hh := H.pos
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  set ζ := Complex.exp (2 * Real.pi * Complex.I / h) with hζ
  have hz : ζ ≠ 0 := Complex.exp_ne_zero _
  have hinv : ∀ i : ℕ, (r ^ i)⁻¹ = r ^ (-(i : ℤ)) := fun i ↦ by rw [zpow_neg, zpow_natCast]
  have h1 : ∀ i' : ℤ, ∑ j ∈ range h, theta h j i' * ζ ^ ((j : ℤ) * i) =
      -(if (h : ℤ) ∣ i' - (-i) then (h : ℂ) else 0)
        - (if (h : ℤ) ∣ i' - i then (h : ℂ) else 0) := by
    intro i'
    have e : ∀ j ∈ range h, theta h j i' * ζ ^ ((j : ℤ) * i) =
        2 * ζ ^ ((j : ℤ) * i) - ζ ^ ((j : ℤ) * (i' - (-i))) - ζ ^ ((j : ℤ) * (-(i' - i))) := by
      intro j _
      have e1 : ζ ^ ((j : ℤ) * (i' - (-i))) = ζ ^ (i' * (j : ℤ)) * ζ ^ ((j : ℤ) * i) := by
        rw [← zpow_add₀ hz]; congr 1; ring
      have e2 : ζ ^ ((j : ℤ) * (-(i' - i))) = ζ ^ (-(i' * (j : ℤ))) * ζ ^ ((j : ℤ) * i) := by
        rw [← zpow_add₀ hz]; congr 1; ring
      unfold theta
      rw [e1, e2, ← hζ]
      ring
    rw [sum_congr rfl e, sum_sub_distrib, sum_sub_distrib, ← mul_sum, hζ, sum_zeta hh, sum_zeta hh,
      sum_zeta hh, ite_eq_right_iff.mpr fun h ↦ absurd h hi]
    simp only [dvd_neg]
    ring
  have h2 : ∑ j ∈ range h, coord c (Psi r h j) * ζ ^ ((j : ℤ) * i) =
      (2 * h : ℂ)⁻¹ * ∑ i' ∈ range h, (∑ j ∈ range h, theta h j i' * ζ ^ ((j : ℤ) * i)) *
        Irr.charFun G c (r ^ (-(i' : ℤ))) := by
    simp only [coeff_eq, hinv]
    simp only [mul_assoc, sum_mul]
    rw [← mul_sum, sum_comm]
    congr 1
    refine sum_congr rfl fun i' _ ↦ sum_congr rfl fun j _ ↦ ?_
    ring
  have hper : ∀ a b : ℤ, Irr.charFun G c (r ^ (-(a + h * b))) = Irr.charFun G c (r ^ (-a)) := by
    intro a b
    congr 1
    exact (H.zpow_eq_iff _ _).mpr ⟨-b, by ring⟩
  have h3 := sum_indicator hh (fun i' ↦ (h : ℂ) * Irr.charFun G c (r ^ (-i')))
    (fun a b ↦ by simp only [hper]) (-i)
  have h4 := sum_indicator hh (fun i' ↦ (h : ℂ) * Irr.charFun G c (r ^ (-i')))
    (fun a b ↦ by simp only [hper]) i
  have h5 : ∑ i' ∈ range h, (∑ j ∈ range h, theta h j i' * ζ ^ ((j : ℤ) * i)) *
      Irr.charFun G c (r ^ (-(i' : ℤ))) = -(2 * h * Irr.charFun G c (r ^ i)) := by
    have e : ∀ i' ∈ range h, (∑ j ∈ range h, theta h j i' * ζ ^ ((j : ℤ) * i)) *
        Irr.charFun G c (r ^ (-(i' : ℤ))) =
        -(if (h : ℤ) ∣ (i' : ℤ) - (-i) then (h : ℂ) * Irr.charFun G c (r ^ (-(i' : ℤ))) else 0) -
          (if (h : ℤ) ∣ (i' : ℤ) - i then (h : ℂ) * Irr.charFun G c (r ^ (-(i' : ℤ))) else 0) := by
      intro i' _
      rw [h1]
      split_ifs <;> ring
    rw [sum_congr rfl e, sum_sub_distrib, sum_neg_distrib, h3, h4, neg_neg, H.charFun_inv]
    ring
  rw [h2, h5]
  field_simp

/- The common character is constant on the nontrivial elements of the cyclic group. -/
lemma charFun_zpow_of_coeff (H : Setup r s h) {Φ : Irr G} {ε : ℤ}
    (hΦ : ∀ j ∈ Icc 1 (h / 2), coord Φ (Psi r h j) = ε) {i : ℤ} (hi : ¬ (h : ℤ) ∣ i) :
    Irr.charFun G Φ (r ^ i) = ε := by
  have hh := H.pos
  have h4 := H.h4
  have h1 := sum_coeff_zeta H Φ hi
  have hall : ∀ j ∈ range h, j ≠ 0 → coord Φ (Psi r h j) = ε := by
    intro j hj hj0
    have hj' := mem_range.mp hj
    by_cases hle : j ≤ h / 2
    · exact hΦ j (mem_Icc.mpr ⟨by omega, hle⟩)
    · have h2 := hΦ (h - j) (mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [← h2, coeff_eq, coeff_eq]
      congr 1
      refine sum_congr rfl fun i _ ↦ ?_
      have : ((h - j : ℕ) : ℤ) = -(j : ℤ) + h := by omega
      have e : theta h (-(j : ℤ) + h) i = theta h j i := by
        rw [theta_comm h (-(j : ℤ) + h) i, theta_add hh, theta_neg, theta_comm]
      rw [this, e]
  have h0 : coord Φ (Psi r h ((0 : ℕ) : ℤ)) = 0 := by
    rw [coeff_eq]
    simp only [Nat.cast_zero, theta_comm h 0, theta_zero, zero_mul, sum_const_zero, mul_zero]
  have h2 : ∑ j ∈ range h, coord Φ (Psi r h j) *
      Complex.exp (2 * Real.pi * Complex.I / h) ^ ((j : ℤ) * i) =
      ε * (∑ j ∈ range h, Complex.exp (2 * Real.pi * Complex.I / h) ^ ((j : ℤ) * i) - 1) := by
    have e1 := add_sum_erase (range h) (fun j : ℕ ↦ coord Φ (Psi r h j) *
      Complex.exp (2 * Real.pi * Complex.I / h) ^ ((j : ℤ) * i)) (mem_range.mpr hh)
    have e2 := add_sum_erase (range h) (fun j : ℕ ↦
      Complex.exp (2 * Real.pi * Complex.I / h) ^ ((j : ℤ) * i)) (mem_range.mpr hh)
    rw [← e1, ← e2, h0, zero_mul, zero_add]
    simp only [Nat.cast_zero, zero_mul, zpow_zero, add_sub_cancel_left]
    rw [mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [hall j (mem_erase.mp hj).2 (mem_erase.mp hj).1]
  rw [h2, sum_zeta hh, ite_eq_right_iff.mpr fun h ↦ absurd h hi] at h1
  linear_combination h1

end DihedralOrder

/-! ## Products of two involutions -/

open Finset BurnsidePaqb

namespace DihedralOrder

variable {G : Type} [Group G] [Fintype G] {r s : G} {h : ℕ}

/- The sum of an irreducible character over products of two elements of a class. -/
lemma deg_mul_sum_class (c : Irr G) (z : G) :
    (deg (rep c) : ℂ) * ∑ x ∈ conjClass z, ∑ y ∈ conjClass z, Irr.charFun G c (x * y) =
      ((conjClass z).card * Irr.charFun G c z) ^ 2 := by
  classical
  have hs := (Irr.repBundle G c).2
  let V := (Irr.repBundle G c).1
  let ρ : Representation ℂ G V := V.ρ
  have hirr : ρ.IsIrreducible := irreducible_of_simple_fdrep G V
  obtain ⟨a, ha⟩ := exists_scalar_of_central ρ (classSum (conjClass z)) fun w ↦
    classSum_central' z w
  have hE : ρ.asAlgebraHom (classSum (conjClass z)) = ∑ x ∈ conjClass z, ρ x := by
    unfold classSum
    rw [map_sum]
    exact sum_congr rfl fun x _ ↦ ρ.asAlgebraHom_of x
  have hE' : ∑ x ∈ conjClass z, ρ x = a • (1 : V →ₗ[ℂ] V) := by
    rw [← hE]
    ext v
    rw [ha]
    simp
  have h1 : LinearMap.trace ℂ V (1 : V →ₗ[ℂ] V) = deg (rep c) := by
    rw [LinearMap.trace_one]
  have hchar : ∀ x, Irr.charFun G c x = LinearMap.trace ℂ V (ρ x) := fun x ↦
    Irr.charFun_eq_repBundle_char G c x
  have h2 : ((conjClass z).card : ℂ) * Irr.charFun G c z = a * deg (rep c) := by
    have e := congrArg (LinearMap.trace ℂ V) hE'
    rw [map_sum, map_smul, h1, smul_eq_mul] at e
    rw [← e, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun x hx ↦ ?_
    rw [← hchar]
    obtain ⟨u, hu⟩ := isConj_iff.mp (mem_conjClass_iff.mp hx)
    rw [← hu, Irr.charFun_classfun]
  have h3 : ∑ x ∈ conjClass z, ∑ y ∈ conjClass z, Irr.charFun G c (x * y) =
      a ^ 2 * deg (rep c) := by
    have e : (∑ x ∈ conjClass z, ρ x) * ∑ y ∈ conjClass z, ρ y = (a ^ 2) • (1 : V →ₗ[ℂ] V) := by
      rw [hE', smul_mul_smul_comm, one_mul, sq]
    have e2 := congrArg (LinearMap.trace ℂ V) e
    rw [map_smul, h1, smul_eq_mul, sum_mul_sum, map_sum] at e2
    rw [← e2]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [map_sum]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [hchar, map_mul]
  rw [h2, h3]
  ring

/-- The element `zz r h` is `r ^ (h / 2)`, the half-turn in the dihedral setup. -/
public abbrev zz (r : G) (h : ℕ) : G := r ^ (h / 2)

omit [Fintype G] in
lemma Setup.zz_eq (r : G) (h : ℕ) : zz r h = r ^ ((h / 2 : ℕ) : ℤ) := (zpow_natCast _ _).symm

omit [Fintype G] in
lemma Setup.half (H : Setup r s h) : ¬ (h : ℤ) ∣ ((h / 2 : ℕ) : ℤ) := by
  have h8 := H.h8
  intro hd
  have h1 : (h : ℤ) ≤ (h / 2 : ℕ) := Int.le_of_dvd (by omega) hd
  omega

omit [Fintype G] in
lemma Setup.half_add (H : Setup r s h) : ((h / 2 : ℕ) : ℤ) + (h / 2 : ℕ) = h := by
  have h4 := H.h4
  omega

omit [Fintype G] in
lemma Setup.zz_mul (H : Setup r s h) : zz r h * zz r h = 1 := by
  rw [Setup.zz_eq, ← zpow_add, H.half_add, zpow_natCast, ← H.order, pow_orderOf_eq_one]

omit [Fintype G] in
lemma Setup.zz_ne (H : Setup r s h) : zz r h ≠ 1 := by
  intro h1
  rw [Setup.zz_eq] at h1
  have := (H.zpow_eq_iff ((h / 2 : ℕ) : ℤ) 0).mp (by rw [h1, zpow_zero])
  rw [sub_zero] at this
  exact H.half this

lemma Setup.mem_class (H : Setup r s h) (t : G) : t ∈ conjClass (zz r h) ↔ t * t = 1 ∧ t ≠ 1 := by
  rw [mem_conjClass_iff]
  constructor
  · intro hc
    obtain ⟨u, hu⟩ := isConj_iff.mp hc.symm
    constructor
    · rw [← hu]
      have : u * zz r h * u⁻¹ * (u * zz r h * u⁻¹) = u * (zz r h * zz r h) * u⁻¹ := by group
      rw [this, H.zz_mul]; group
    · rintro rfl
      apply H.zz_ne
      have : zz r h = u⁻¹ * (u * zz r h * u⁻¹) * u := by group
      rw [this, hu]; group
  · rintro ⟨h1, h2⟩
    exact (H.involution t h1 h2).symm

omit [Fintype G] in
/- An involution of the cyclic group is the central one. -/
lemma Setup.zpow_involution (H : Setup r s h) {i : ℤ} (h1 : r ^ i * r ^ i = 1) (h2 : r ^ i ≠ 1) :
    r ^ i = zz r h := by
  have h8 := H.h8
  have hs := H.half_add
  rw [← zpow_add] at h1
  have e1 := (H.zpow_eq_iff (i + i) 0).mp (by rw [h1, zpow_zero])
  rw [Setup.zz_eq, H.zpow_eq_iff]
  obtain ⟨a, ha⟩ := e1
  rcases Int.even_or_odd a with ⟨b, hb⟩ | ⟨b, hb⟩
  · exfalso
    apply h2
    have := (H.zpow_eq_iff i 0).mpr ⟨b, by rw [hb] at ha; linarith⟩
    rw [this, zpow_zero]
  · refine ⟨b, ?_⟩
    rw [hb] at ha
    linarith

omit [Fintype G] in
/-- In `Setup r s h`, each reflection `s * r ^ a` squares to one and is not the identity. -/
public lemma Setup.reflection (H : Setup r s h) (a : ℤ) :
    (s * r ^ a) * (s * r ^ a) = 1 ∧ s * r ^ a ≠ 1 := by
  have hs' : s⁻¹ = s := inv_eq_of_mul_eq_one_left H.sq
  constructor
  · have e : (s * r ^ a) * (s * r ^ a) = (s * r ^ a * s⁻¹) * r ^ a := by rw [hs']; group
    rw [e, H.conj_zpow, ← zpow_add, neg_add_cancel, zpow_zero]
  · intro h1
    apply H.notMem
    have : s = (r ^ a)⁻¹ := eq_inv_of_mul_eq_one_left h1
    rw [this]
    exact Subgroup.inv_mem _ (Subgroup.zpow_mem_zpowers r a)

open Classical in
/- For `0 < i < h`, exactly `h` pairs of involutions have product `r ^ i`. -/
lemma Setup.card_pairs (H : Setup r s h) {i : ℕ} (hi0 : 0 < i) (hih : i < h) :
    ((conjClass (zz r h)).filter fun x ↦ x * r ^ i ∈ conjClass (zz r h)).card = h := by
  have hh := H.pos
  have hi : ¬ (h : ℤ) ∣ (i : ℤ) := by
    intro hd
    have := Int.le_of_dvd (by omega) hd
    omega
  have himg : (conjClass (zz r h)).filter (fun x ↦ x * r ^ i ∈ conjClass (zz r h)) =
      (range h).image fun a : ℕ ↦ s * r ^ a := by
    ext x
    rw [mem_filter, H.mem_class, H.mem_class, mem_image]
    constructor
    · rintro ⟨⟨hx1, hx2⟩, hy1, hy2⟩
      have hxinv : x⁻¹ = x := inv_eq_of_mul_eq_one_left hx1
      have hconj : x * r ^ (i : ℤ) * x⁻¹ = r ^ (-(i : ℤ)) := by
        rw [zpow_neg, zpow_natCast, hxinv]
        refine eq_inv_of_mul_eq_one_left ?_
        rw [← hy1]; group
      rcases H.norm x i _ hi hconj with hx | hx
      · exfalso
        obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
        have e1 := H.zpow_involution hx1 hx2
        have e2 : r ^ a * r ^ i = r ^ (a + i) := by rw [zpow_add, zpow_natCast]
        rw [e2] at hy1 hy2
        have e3 := H.zpow_involution hy1 hy2
        rw [← e1, H.zpow_eq_iff] at e3
        exact hi (by simpa using e3)
      · obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp hx
        have hs' : s⁻¹ = s := inv_eq_of_mul_eq_one_left H.sq
        have h0 : 0 ≤ a % h := Int.emod_nonneg _ (by omega)
        have h1 : a % h < h := Int.emod_lt_of_pos _ (by omega)
        obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
        refine ⟨n, mem_range.mpr (by omega), ?_⟩
        have : r ^ n = r ^ a := by
          rw [← zpow_natCast, H.zpow_eq_iff, ← hn]
          exact ⟨-(a / h), by rw [Int.emod_def]; ring⟩
        rw [this, ha, ← mul_assoc, H.sq, one_mul]
    · rintro ⟨a, _, rfl⟩
      have e1 := H.reflection a
      have e2 := H.reflection ((a : ℤ) + i)
      rw [zpow_natCast] at e1
      have : s * r ^ a * r ^ i = s * r ^ ((a : ℤ) + i) := by
        rw [zpow_add, zpow_natCast, zpow_natCast, mul_assoc]
      rw [this]
      exact ⟨e1, e2⟩
  rw [himg, card_image_of_injOn, card_range]
  intro a ha b hb hab
  have h1 : r ^ a = r ^ b := mul_left_cancel hab
  exact pow_injOn_Iio_orderOf (by rw [H.order]; exact mem_range.mp ha)
    (by rw [H.order]; exact mem_range.mp hb) h1

/- The sum of `Psi` over products of two involutions. -/
lemma sum_Psi_class (H : Setup r s h) {j : ℤ} (hj : ¬ (h : ℤ) ∣ j) :
    ∑ x ∈ conjClass (zz r h), ∑ y ∈ conjClass (zz r h), Psi r h j (x * y) =
      (Nat.card G : ℂ) * h := by
  classical
  have hh := H.pos
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  set T := conjClass (zz r h) with hT
  have hconj : ∀ u x : G, u * x * u⁻¹ ∈ T ↔ x ∈ T := by
    intro u x
    rw [hT, mem_conjClass_iff, mem_conjClass_iff]
    constructor
    · intro h1; exact (isConj_iff.mpr ⟨u, rfl⟩ : IsConj x (u * x * u⁻¹)).trans h1
    · intro h1; exact (isConj_iff.mpr ⟨u, rfl⟩ : IsConj x (u * x * u⁻¹)).symm.trans h1
  -- the inner sum does not depend on the conjugating element
  have h1 : ∀ u : G, ∑ x ∈ T, ∑ y ∈ T, Theta r h j (u * (x * y) * u⁻¹) =
      ∑ x ∈ T, ∑ y ∈ T, Theta r h j (x * y) := by
    intro u
    refine sum_bij (fun x _ ↦ u * x * u⁻¹) (fun x hx ↦ (hconj u x).mpr hx)
      (fun a _ b _ hab ↦ by simpa using hab)
      (fun b hb ↦ ⟨u⁻¹ * b * u, by simpa using (hconj u⁻¹ b).mpr hb, by group⟩) fun x _ ↦ ?_
    refine sum_bij (fun y _ ↦ u * y * u⁻¹) (fun x hx ↦ (hconj u x).mpr hx)
      (fun a _ b _ hab ↦ by simpa using hab)
      (fun b hb ↦ ⟨u⁻¹ * b * u, by simpa using (hconj u⁻¹ b).mpr hb, by group⟩) fun y _ ↦ ?_
    congr 1; group
  have h2 : ∑ x ∈ T, ∑ y ∈ T, Theta r h j (x * y) = 2 * h * h := by
    have e1 : ∀ x ∈ T, ∑ y ∈ T, Theta r h j (x * y) =
        ∑ i ∈ range h, if x * r ^ i ∈ T then theta h j i else 0 := by
      intro x hx
      have hx1 := ((H.mem_class x).mp hx).1
      unfold Theta
      rw [sum_comm]
      refine sum_congr rfl fun i _ ↦ ?_
      have e2 : ∀ y, (r ^ i = x * y) ↔ y = x * r ^ i := by
        intro y
        constructor
        · intro h; rw [h, ← mul_assoc, hx1, one_mul]
        · rintro rfl; rw [← mul_assoc, hx1, one_mul]
      simp only [e2]
      rw [sum_ite_eq']
    rw [sum_congr rfl e1, sum_comm]
    have e3 : ∀ i ∈ range h, ∑ x ∈ T, (if x * r ^ i ∈ T then theta h j i else 0) =
        h * theta h j i := by
      intro i hi
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      by_cases hi0 : i = 0
      · subst hi0; rw [Nat.cast_zero, theta_zero, mul_zero, mul_zero]
      · rw [H.card_pairs (by omega) (mem_range.mp hi)]
    rw [sum_congr rfl e3, ← mul_sum, sum_theta hh j hj]
    ring
  unfold Psi
  simp only [← mul_sum]
  have h3 : ∑ x ∈ T, ∑ y ∈ T, ∑ u : G, Theta r h j (u * (x * y) * u⁻¹) =
      ∑ u : G, ∑ x ∈ T, ∑ y ∈ T, Theta r h j (u * (x * y) * u⁻¹) := by
    rw [sum_congr rfl fun x _ ↦ sum_comm, sum_comm]
  rw [h3, sum_congr rfl fun u _ ↦ (h1 u).trans h2, sum_const, card_univ, nsmul_eq_mul,
    Nat.card_eq_fintype_card]
  field_simp

end DihedralOrder

/-! ## The order relation -/

open Finset BurnsidePaqb

namespace DihedralOrder

variable {G : Type} [Group G] [Fintype G] {r s : G} {h : ℕ}

omit [Fintype G] in
/-- In `Setup r s h`, the half-turn centralizer consists of rotations and reflections. -/
public lemma Setup.mem_centralizer (H : Setup r s h) (u : G) :
    u ∈ Subgroup.centralizer {zz r h} ↔
      (1 * u ∈ Subgroup.zpowers r ∨ s * u ∈ Subgroup.zpowers r) := by
  rw [Subgroup.mem_centralizer_iff]
  simp only [Set.mem_singleton_iff, forall_eq, one_mul]
  constructor
  · intro h1
    refine H.norm u ((h / 2 : ℕ) : ℤ) ((h / 2 : ℕ) : ℤ) H.half ?_
    rw [← Setup.zz_eq, ← h1, mul_inv_cancel_right]
  · intro h1
    have hc : ∀ a : ℤ, zz r h * r ^ a = r ^ a * zz r h := by
      intro a
      rw [Setup.zz_eq, ← zpow_add, ← zpow_add, add_comm]
    rcases h1 with h1 | h1
    · obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.mp h1
      exact hc a
    · obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp h1
      have hs' : s⁻¹ = s := inv_eq_of_mul_eq_one_left H.sq
      have hu : u = s * r ^ a := by rw [ha, ← mul_assoc, H.sq, one_mul]
      have hsz : zz r h * s = s * zz r h := by
        have e1 := H.conj_zpow ((h / 2 : ℕ) : ℤ)
        rw [zpow_neg, ← Setup.zz_eq, inv_eq_of_mul_eq_one_left H.zz_mul] at e1
        exact (mul_inv_eq_iff_eq_mul.mp e1).symm
      rw [hu, ← mul_assoc, hsz, mul_assoc, hc, mul_assoc]

omit [Fintype G] in
/-- In a finite group with `Setup r s h`, the half-turn centralizer has order `2h`. -/
public lemma Setup.card_centralizer [Finite G] (H : Setup r s h) :
    Nat.card (Subgroup.centralizer {zz r h}) = 2 * h := by
  let _ : Fintype G := Fintype.ofFinite G
  classical
  have h1 := sum_mem_zpowers H 1 1
  have h2 := sum_mem_zpowers H 1 s
  have h3 : ∀ u : G, (if u ∈ Subgroup.centralizer {zz r h} then (1 : ℂ) else 0) =
      (if 1 * u ∈ Subgroup.zpowers r then 1 else 0) +
        (if s * u ∈ Subgroup.zpowers r then 1 else 0) := by
    intro u
    have hno : ¬ (1 * u ∈ Subgroup.zpowers r ∧ s * u ∈ Subgroup.zpowers r) := by
      rintro ⟨h4, h5⟩
      rw [one_mul] at h4
      exact H.notMem ((Subgroup.mul_mem_cancel_right _ h4).mp h5)
    have := H.mem_centralizer u
    by_cases h4 : 1 * u ∈ Subgroup.zpowers r <;> by_cases h5 : s * u ∈ Subgroup.zpowers r <;>
      simp_all
  have h4 : ∑ u : G, (if u ∈ Subgroup.centralizer {zz r h} then (1 : ℂ) else 0) = 2 * h := by
    rw [sum_congr rfl fun u _ ↦ h3 u, sum_add_distrib, h1, h2]
    ring
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at h4
  have h5 : Nat.card (Subgroup.centralizer {zz r h}) =
      (univ.filter fun u ↦ u ∈ Subgroup.centralizer {zz r h}).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [h5]
  exact_mod_cast h4

lemma Setup.card_eq (H : Setup r s h) :
    Nat.card G = 2 * h * (conjClass (zz r h)).card := by
  classical
  have h1 := conjClass_card_mul_centralizer_card (zz r h)
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, H.card_centralizer] at h1
  rw [← h1, mul_comm]

/- The relation between the group order and the degree of the common character. -/
theorem order_relation (H : Setup r s h) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {Φ X : Irr G}
    (hPsi : ∀ g, Psi r h 1 g = 1 + ε * Irr.charFun G Φ g - ε * Irr.charFun G X g)
    (hΦ : Irr.charFun G Φ (zz r h) = ε) :
    ((conjClass (zz r h)).card : ℤ) * ((deg (rep Φ) : ℤ) - ε) ^ 2 =
      2 * h ^ 2 * ((deg (rep Φ) : ℤ) * (deg (rep Φ) + ε)) := by
  have hh := H.pos
  have h8 := H.h8
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  set n := (conjClass (zz r h)).card with hn
  set f := deg (rep Φ) with hf
  have hε2 : (ε : ℂ) * ε = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  have hcard := H.card_eq
  rw [← hn] at hcard
  have hn0 : (n : ℂ) ≠ 0 := by
    have : n ≠ 0 := by
      rintro h0
      rw [h0, mul_zero] at hcard
      exact Nat.card_pos.ne' hcard
    exact_mod_cast this
  -- degrees
  have hdeg : (deg (rep X) : ℂ) = f + ε := by
    have h1 := hPsi 1
    have h2 := Psi_zpow H 1 0
    rw [zpow_zero, theta_zero] at h2
    rw [h2, Irr.charFun_one, Irr.charFun_one] at h1
    rcases hε with h' | h' <;> rw [h'] at h1 ⊢ <;> push_cast at h1 ⊢
    · linear_combination h1
    · linear_combination -h1
  have hf0 : (f : ℂ) ≠ 0 := by exact_mod_cast (deg_pos (rep Φ)).ne'
  have hX0 : (deg (rep X) : ℂ) ≠ 0 := by exact_mod_cast (deg_pos (rep X)).ne'
  -- value of `X` at the involution
  have hXz : Irr.charFun G X (zz r h) = -2 * ε := by
    have h1 := hPsi (zz r h)
    have h2 := Psi_zpow H 1 ((h / 2 : ℕ) : ℤ)
    rw [← Setup.zz_eq] at h2
    have h3 : theta h 1 ((h / 2 : ℕ) : ℤ) = 4 := by
      unfold theta
      have hp := Complex.isPrimitiveRoot_exp h hh.ne'
      have h4 := H.h4
      have e : Complex.exp (2 * Real.pi * Complex.I / h) ^ (h / 2) = -1 := by
        have h5 : (Complex.exp (2 * Real.pi * Complex.I / h) ^ (h / 2)) ^ 2 = 1 := by
          rw [← pow_mul, Nat.div_mul_cancel (by omega), hp.pow_eq_one]
        rcases mul_self_eq_one_iff.mp ((sq _).symm.trans h5) with h6 | h6
        · exfalso
          have := hp.dvd_of_pow_eq_one _ h6
          have := Nat.le_of_dvd (by omega) this
          omega
        · exact h6
      rw [mul_one, zpow_neg, zpow_natCast, e]
      norm_num
    rw [h2, h3, hΦ] at h1
    rcases hε with h' | h' <;> rw [h'] at h1 ⊢ <;> push_cast at h1 ⊢
    · linear_combination h1
    · linear_combination -h1
  -- the double sum
  have hsum := sum_Psi_class H (j := 1) (by
    intro hd
    have := Int.le_of_dvd (by norm_num) hd
    omega)
  have hA := deg_mul_sum_class Φ (zz r h)
  have hB := deg_mul_sum_class X (zz r h)
  rw [← hn, hΦ] at hA
  rw [← hn, hXz] at hB
  simp only [hPsi, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one,
    ← mul_sum] at hsum
  rw [← hn, hcard] at hsum
  push_cast at hsum
  set A := ∑ x ∈ conjClass (zz r h), ∑ y ∈ conjClass (zz r h), Irr.charFun G Φ (x * y) with hAd
  set B := ∑ x ∈ conjClass (zz r h), ∑ y ∈ conjClass (zz r h), Irr.charFun G X (x * y) with hBd
  rw [← hf] at hA
  have hA' : (f : ℂ) * A = n ^ 2 := by rw [hA]; linear_combination (n : ℂ) ^ 2 * hε2
  have hB' : (f + ε : ℂ) * B = 4 * n ^ 2 := by
    rw [← hdeg, hB]; linear_combination 4 * (n : ℂ) ^ 2 * hε2
  have key : (n : ℂ) * ((f : ℂ) - ε) ^ 2 = 2 * h ^ 2 * ((f : ℂ) * (f + ε)) := by
    have h1 : (n : ℂ) * ((n : ℂ) * ((f : ℂ) - ε) ^ 2) =
        n * (2 * h ^ 2 * ((f : ℂ) * (f + ε))) := by
      linear_combination ((f : ℂ) * (f + ε)) * hsum - (ε : ℂ) * (f + ε) * hA' + ε * f * hB'
    exact mul_left_cancel₀ hn0 h1
  exact_mod_cast key

end DihedralOrder

/-! ## Degree and order -/

open Finset BurnsidePaqb

namespace DihedralOrder

/- The arithmetic step: the relation between order and degree determines both. -/
lemma order_arith {k : ℕ} {n f ε : ℤ} (hn : Odd n) (hf : 1 ≤ f) (hε : ε = 1 ∨ ε = -1)
    (heq : n * (f - ε) ^ 2 = 2 * (2 ^ k : ℤ) ^ 2 * (f * (f + ε))) :
    f = 2 * 2 ^ k + ε ∧ n = (2 * 2 ^ k + ε) * (2 ^ k + ε) := by
  have hεodd : Odd ε := by rcases hε with rfl | rfl <;> decide
  have hfodd : Odd f := by
    by_contra hcon
    rw [Int.not_odd_iff_even] at hcon
    have h1 : Odd (f - ε) := hcon.sub_odd hεodd
    have h2 : Odd (n * (f - ε) ^ 2) := hn.mul h1.pow
    rw [heq] at h2
    have h3 : Even (2 * (2 ^ k : ℤ) ^ 2 * (f * (f + ε))) :=
        ⟨(2 ^ k : ℤ) ^ 2 * (f * (f + ε)), by ring⟩
    exact (Int.not_even_iff_odd.mpr h2) h3
  obtain ⟨u, hu⟩ : ∃ u, f = 2 * u + ε := by
    obtain ⟨u, hu⟩ := (hfodd.sub_odd hεodd)
    exact ⟨u, by linarith⟩
  subst hu
  have hpow : (0 : ℤ) < 2 ^ k := by positivity
  have h1 : n * u ^ 2 = (2 ^ k : ℤ) ^ 2 * ((2 * u + ε) * (u + ε)) := by
    have : 4 * (n * u ^ 2) = 4 * ((2 ^ k : ℤ) ^ 2 * ((2 * u + ε) * (u + ε))) := by
      linear_combination heq
    linarith
  have hupos : 0 < u := by
    rcases hε with rfl | rfl
    · rcases lt_trichotomy u 0 with h | h | h
      · omega
      · subst h
        have : (2 ^ k : ℤ) ^ 2 = 0 := by linarith
        have h4 : (2 ^ k : ℤ) = 0 := by simp at this
        omega
      · exact h
    · omega
  have hcop1 : IsCoprime u (2 * u + ε) := by
    rcases hε with rfl | rfl
    · exact ⟨-2, 1, by ring⟩
    · exact ⟨2, -1, by ring⟩
  have hcop2 : IsCoprime u (u + ε) := by
    rcases hε with rfl | rfl
    · exact ⟨-1, 1, by ring⟩
    · exact ⟨1, -1, by ring⟩
  have hcop : IsCoprime (u ^ 2) ((2 * u + ε) * (u + ε)) := (hcop1.mul_right hcop2).pow_left
  have hdvd : u ^ 2 ∣ (2 ^ k : ℤ) ^ 2 := hcop.dvd_of_dvd_mul_right ⟨n, by rw [← h1]; ring⟩
  have hudvd : u ∣ 2 ^ k := (Int.pow_dvd_pow_iff two_ne_zero).mp hdvd
  obtain ⟨t, ht⟩ := hudvd
  have htn : n = t ^ 2 * ((2 * u + ε) * (u + ε)) := by
    have hu2 : u ^ 2 ≠ 0 := by positivity
    apply mul_right_cancel₀ hu2
    rw [h1, ht]; ring
  have htodd : Odd t := by
    by_contra hcon
    rw [Int.not_odd_iff_even] at hcon
    have : Even n := by
      rw [htn, sq, mul_assoc]
      exact hcon.mul_right _
    exact (Int.not_even_iff_odd.mpr hn) this
  have htpos : 0 < t := by
    by_contra hcon
    have : u * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hupos.le (not_lt.mp hcon)
    omega
  have ht1 : t = 1 := by
    have h2 : t ∣ 2 ^ k := ⟨u, by rw [ht]; ring⟩
    have h3 : IsCoprime t (2 ^ k) := by
      refine IsCoprime.pow_right ?_
      obtain ⟨m, hm⟩ := htodd
      exact ⟨1, -m, by rw [hm]; ring⟩
    have h4 : IsUnit t := h3.isUnit_of_dvd' dvd_rfl h2
    rcases Int.isUnit_iff.mp h4 with h | h
    · exact h
    · omega
  rw [ht1, mul_one] at ht
  rw [ht1] at htn
  refine ⟨by rw [ht], ?_⟩
  rw [htn, ht]; ring

variable {G : Type} [Group G] [Fintype G] {r s : G} {h : ℕ}

/- **The order formula for a dihedral Sylow 2-subgroup.** -/
/-- For a finite group with `Setup r s h`, `h = 2 ^ k` and `4h ∤ |G|`, the sign `ε`, common
nontrivial character `Φ` and family `X` of `exists_irr_family` can be chosen with `Φ` equal to `ε`
on nonidentity rotations, of degree `2h + ε`, and with `|G| = 2h (2h + ε) (h + ε)`. -/
public theorem exists_steinberg (H : Setup r s h) {k : ℕ} (hk : h = 2 ^ k)
    (hodd : ¬ 4 * h ∣ Nat.card G) :
    ∃ (ε : ℤ) (Φ : Irr G) (X : ℕ → Irr G), (ε = 1 ∨ ε = -1) ∧ Φ ≠ Irr.triv G ∧
      (∀ j ∈ Icc 1 (h / 2 - 1), ∀ g, Psi r h j g =
        1 + ε * Irr.charFun G Φ g - ε * Irr.charFun G (X j) g) ∧
      (∀ c, c ≠ Irr.triv G → (∀ j ∈ Icc 1 (h / 2 - 1), coord c (Psi r h j) = ε) → c = Φ) ∧
      (∀ j ∈ Icc 1 (h / 2), coord Φ (Psi r h j) = ε) ∧
      (∀ i : ℤ, ¬ (h : ℤ) ∣ i → Irr.charFun G Φ (r ^ i) = ε) ∧
      (deg (rep Φ) : ℤ) = 2 * h + ε ∧ (Nat.card G : ℤ) = 2 * h * ((2 * h + ε) * (h + ε)) := by
  obtain ⟨ε, Φ, X, hε, hΦ, hPsi, hco, huniq⟩ := exists_irr_family H
  have hval : ∀ i : ℤ, ¬ (h : ℤ) ∣ i → Irr.charFun G Φ (r ^ i) = ε := fun i hi ↦
    charFun_zpow_of_coeff H hco hi
  have h8 := H.h8
  have hrel := order_relation H hε (X := X 1) (fun g ↦ by
    have := hPsi 1 (mem_Icc.mpr ⟨le_refl _, by omega⟩) g
    simpa using this) (by rw [Setup.zz_eq]; exact hval _ H.half)
  have hcard := H.card_eq
  set n := (conjClass (zz r h)).card with hn
  have hnodd : Odd (n : ℤ) := by
    rw [Int.odd_natCast, ← Nat.not_even_iff_odd]
    rintro ⟨m, hm⟩
    exact hodd ⟨m, by rw [hcard, hm]; ring⟩
  have hh : (h : ℤ) = 2 ^ k := by rw [hk]; push_cast; rfl
  rw [hh] at hrel
  obtain ⟨h1, h2⟩ := order_arith hnodd (by exact_mod_cast deg_pos (rep Φ)) hε hrel
  refine ⟨ε, Φ, X, hε, hΦ, hPsi, huniq, hco, hval, by rw [hh]; exact h1, ?_⟩
  rw [hcard]
  push_cast
  rw [h2, hh]

end DihedralOrder

/-! ## Rationality and integrality -/

open Finset BurnsidePaqb

namespace DihedralOrder

variable {G : Type} [Group G] [Fintype G] {r s : G} {h : ℕ}

omit [Fintype G] in
/- A field automorphism of `ℂ` permutes the irreducible characters. -/
lemma exists_twist [Finite G] (σ : ℂ ≃+* ℂ) (c : Irr G) :
    ∃ c' : Irr G, ∀ g, Irr.charFun G c' g = σ (Irr.charFun G c g) := by
  let _ : Fintype G := Fintype.ofFinite G
  classical
  let V := (Irr.repBundle G c).1
  let ρ : Representation ℂ G V := V.ρ
  let b := Module.finBasis ℂ V
  let ρ' : Representation ℂ G (Fin (Module.finrank ℂ V) → ℂ) :=
    { toFun := fun g ↦ Matrix.toLin' ((LinearMap.toMatrix b b (ρ g)).map σ)
      map_one' := by
        rw [map_one, LinearMap.toMatrix_one]
        rw [Matrix.map_one _ (map_zero σ) (map_one σ), Matrix.toLin'_one]
        rfl
      map_mul' := fun x y ↦ by
        rw [map_mul, LinearMap.toMatrix_mul, Matrix.map_mul, Matrix.toLin'_mul]
        rfl }
  have hchar : ∀ g, ρ'.character g = σ (Irr.charFun G c g) := by
    intro g
    change LinearMap.trace ℂ _ (Matrix.toLin' ((LinearMap.toMatrix b b (ρ g)).map σ)) = _
    rw [Matrix.trace_toLin'_eq, Irr.charFun_eq_repBundle_char]
    change _ = σ (LinearMap.trace ℂ V (ρ g))
    rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace, Matrix.trace, map_sum]
    rfl
  have hclass : IsClassFun G ρ'.character := fun g u ↦ ρ'.char_conj g u
  have hnat : ∀ c' : Irr G, ∃ m : ℕ,
      (Nat.card G : ℂ)⁻¹ * ∑ g, ρ'.character g * Irr.charFun G c' g⁻¹ = m := by
    intro c'
    let W := (Irr.repBundle G c').1
    let τ : Representation ℂ G W := W.ρ
    have : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (NeZero.ne _)
    refine ⟨Module.finrank ℂ (Representation.IntertwiningMap τ ρ'), ?_⟩
    have := Representation.card_inv_mul_sum_char_mul_char_eq_finrank τ ρ'
    simp only [Irr.charFun_eq_repBundle_char]
    exact this
  choose m hm using hnat
  have hexp : ∀ g, ρ'.character g = ∑ c', (m c' : ℂ) * Irr.charFun G c' g := by
    intro g
    have h1 := congrFun (classfun_expand G hclass) g
    rw [h1]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hm]
  have hnorm : (Nat.card G : ℂ)⁻¹ * ∑ g, ρ'.character g * ρ'.character g⁻¹ = 1 := by
    simp only [hchar, ← map_mul, ← map_sum]
    have h1 := charInner_orth G c c
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at h1
    have h2 := congrArg σ h1
    rw [map_mul, map_one, map_inv₀, map_natCast] at h2
    exact h2
  have hsq : ∑ c', ((m c' : ℤ)) ^ 2 = 1 := by
    have h1 : (Nat.card G : ℂ)⁻¹ * ∑ g, ρ'.character g * ρ'.character g⁻¹ =
        ∑ c', (m c' : ℂ) ^ 2 := by
      have : ∀ g, ρ'.character g * ρ'.character g⁻¹ =
          ∑ c', (m c' : ℂ) * (ρ'.character g * Irr.charFun G c' g⁻¹) := by
        intro g
        conv_lhs => rw [hexp g⁻¹, mul_sum]
        refine sum_congr rfl fun c' _ ↦ ?_
        ring
      rw [sum_congr rfl fun g _ ↦ this g, sum_comm, mul_sum]
      refine sum_congr rfl fun c' _ ↦ ?_
      rw [← mul_sum, sq]
      conv_rhs => rw [← hm c']
      rw [hm c']
      have := hm c'
      linear_combination (m c' : ℂ) * this
    rw [hnorm] at h1
    exact_mod_cast h1.symm
  obtain ⟨c', _, h1, h2⟩ := sum_sq_one univ (fun c' ↦ (m c' : ℤ)) hsq
  have hm1 : m c' = 1 := by
    have : (m c' : ℤ) = 1 := by
      rcases mul_self_eq_one_iff.mp ((sq _).symm.trans h1) with h | h
      · exact h
      · have := Int.natCast_nonneg (m c'); omega
    exact_mod_cast this
  refine ⟨c', fun g ↦ ?_⟩
  rw [← hchar, hexp, Fintype.sum_eq_single c']
  · rw [hm1, Nat.cast_one, one_mul]
  · intro d hd
    have := h2 d (mem_univ _) hd
    have h0 : m d = 0 := by exact_mod_cast this
    rw [h0, Nat.cast_zero, zero_mul]

/- An algebraic integer fixed by all automorphisms of `ℂ` is a rational integer. -/
lemma exists_int_of_fixed {x : ℂ} (hx : IsIntegral ℤ x) (hfix : ∀ σ : ℂ ≃+* ℂ, σ x = x) :
    ∃ m : ℤ, x = m := by
  have hxQ : IsIntegral ℚ x := hx.tower_top
  have hrat : ∃ q : ℚ, x = q := by
    by_contra hcon
    let x' : algebraicClosure ℚ ℂ := ⟨x, (mem_algebraicClosure_iff).mpr hxQ.isAlgebraic⟩
    have hx'Q : IsIntegral ℚ x' := isIntegral_algebraMap_iff.mp
        (show IsIntegral ℚ (algebraMap (algebraicClosure ℚ ℂ) ℂ x') from hxQ)
    have hnot : x' ∉ (⊥ : IntermediateField ℚ (algebraicClosure ℚ ℂ)) := by
      intro hmem
      obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hmem
      apply hcon
      refine ⟨q, ?_⟩
      have := congrArg (algebraMap (algebraicClosure ℚ ℂ) ℂ) hq
      simpa using this.symm
    have hclosed : IsAlgClosed (algebraicClosure ℚ ℂ) :=
      (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
    have hnormal : Normal ℚ (algebraicClosure ℚ ℂ) := inferInstance
    obtain ⟨y', hy', hconj⟩ := (notMem_iff_exists_ne_and_isConjRoot
      (minpoly.irreducible hx'Q).separable (IsAlgClosed.splits _)).mp hnot
    obtain ⟨σ, hσ⟩ := (isConjRoot_iff_exists_algEquiv (K := ℚ) (L := algebraicClosure ℚ ℂ)).mp
      hconj.symm
    obtain ⟨τ, hτ, _⟩ := Complex.exists_ringEquiv_restrict_eq σ.toRingEquiv
    have h1 := hτ x'
    have h2 : τ (x' : ℂ) = x' := hfix τ
    have h3 : (σ x' : algebraicClosure ℚ ℂ) = y' := hσ
    apply hy'
    apply Subtype.ext
    rw [← h2, h1, ← h3]
    rfl
  obtain ⟨q, hq⟩ := hrat
  have : IsIntegral ℤ (algebraMap ℚ ℂ q) := by rw [eq_ratCast, ← hq]; exact hx
  have h2 : IsIntegral ℤ q := isIntegral_algebraMap_iff.mp this
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp h2
  exact ⟨m, by rw [hq, ← hm]; simp⟩

omit [Fintype G] in
lemma isIntegral_charFun [Finite G] (c : Irr G) (g : G) : IsIntegral ℤ (Irr.charFun G c g) := by
  rw [Irr.charFun_eq_repBundle_char]
  exact Representation.isIntegral_character _ g

/-- In a finite group with `Setup r s h` and `ε = ±1`, an irreducible `Φ` of degree `2h + ε` with
value `ε` on nonidentity rotations and coefficient `ε` in `Psi` for `1 ≤ j ≤ h/2` takes integer
values if every nontrivial irreducible with these coefficients for `1 ≤ j < h/2` equals `Φ`. -/
public lemma exists_int_charFun (H : Setup r s h) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {Φ : Irr G}
    (huniq : ∀ c, c ≠ Irr.triv G → (∀ j ∈ Icc 1 (h / 2 - 1), coord c (Psi r h j) = ε) → c = Φ)
    (hco : ∀ j ∈ Icc 1 (h / 2), coord Φ (Psi r h j) = ε)
    (hval : ∀ i : ℤ, ¬ (h : ℤ) ∣ i → Irr.charFun G Φ (r ^ i) = ε)
    (hdeg : (deg (rep Φ) : ℤ) = 2 * h + ε) (g : G) : ∃ m : ℤ, Irr.charFun G Φ g = m := by
  have h8 := H.h8
  refine exists_int_of_fixed (isIntegral_charFun Φ g) fun σ ↦ ?_
  obtain ⟨c', hc'⟩ := exists_twist σ Φ
  have hagree : ∀ i : ℤ, Irr.charFun G c' (r ^ i) = Irr.charFun G Φ (r ^ i) := by
    intro i
    rw [hc']
    by_cases hi : (h : ℤ) ∣ i
    · have : r ^ i = 1 := by
        have := (H.zpow_eq_iff i 0).mpr (by simpa using hi)
        simpa using this
      rw [this, Irr.charFun_one, map_natCast]
    · rw [hval i hi, map_intCast]
  have hcc : c' = Φ := by
    refine huniq c' ?_ fun j hj ↦ ?_
    · rintro rfl
      have h1 := hc' 1
      rw [Irr.charFun_triv, Irr.charFun_one, map_natCast] at h1
      have h2 : (deg (rep Φ) : ℤ) = 1 := by exact_mod_cast h1.symm
      rcases hε with h | h <;> omega
    · rw [← hco j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by have := (mem_Icc.mp hj).2; omega⟩),
        coeff_eq, coeff_eq]
      congr 1
      refine sum_congr rfl fun i _ ↦ ?_
      have : (r ^ i)⁻¹ = r ^ (-(i : ℤ)) := by rw [zpow_neg, zpow_natCast]
      rw [this, hagree]
  rw [← hc', hcc]

end DihedralOrder

/-! ## A cyclic restriction calculation -/

open Finset BurnsidePaqb

namespace DihedralOrder

lemma conj_zeta {d : ℕ} (hd : 0 < d) (a : ℤ) :
    (starRingEnd ℂ) (Complex.exp (2 * Real.pi * Complex.I / d) ^ a) =
      Complex.exp (2 * Real.pi * Complex.I / d) ^ (-a) := by
  set ζ := Complex.exp (2 * Real.pi * Complex.I / d) with hζ
  have h1 : ‖ζ‖ = 1 := (Complex.isPrimitiveRoot_exp d hd.ne').norm'_eq_one hd.ne'
  rw [map_zpow₀, ← Complex.inv_eq_conj h1, inv_zpow, zpow_neg]

/- Fourier coefficients here use the average over a period of positive length `d`. -/
/-- For `d > 0` and `ε = ±1`, an integer-valued function on `0 ≤ i < d` with integral Fourier
coefficients and values in `{0, -ε}` for `i ≠ 0` is constant off zero. -/
public lemma cyc_abstract {d : ℕ} (hd : 0 < d) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (F A : ℕ → ℤ)
    (hA : ∀ l : ℕ, (d : ℂ)⁻¹ * ∑ i ∈ range d,
      Complex.exp (2 * Real.pi * Complex.I / d) ^ ((i : ℤ) * l) * F i = A l)
    (hF : ∀ i ∈ range d, i ≠ 0 → F i = 0 ∨ F i = -ε) :
    (∀ i ∈ range d, i ≠ 0 → F i = 0) ∨ (∀ i ∈ range d, i ≠ 0 → F i = -ε) := by
  classical
  set ζ := Complex.exp (2 * Real.pi * Complex.I / d) with hζ
  have hz : ζ ≠ 0 := Complex.exp_ne_zero _
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have h0m : 0 ∈ range d := mem_range.mpr hd
  -- the sum of the coefficients
  have hsumA : ∑ l ∈ range d, A l = F 0 := by
    have h1 : ((∑ l ∈ range d, A l : ℤ) : ℂ) = F 0 := by
      push_cast
      rw [sum_congr rfl fun l _ ↦ (hA l).symm, ← mul_sum, sum_comm]
      have h2 : ∀ i ∈ range d, ∑ l ∈ range d, ζ ^ ((i : ℤ) * l) * (F i : ℂ) =
          if i = 0 then (d : ℂ) * (F 0 : ℂ) else 0 := by
        intro i hi
        rw [← sum_mul]
        have h3 : ∑ l ∈ range d, ζ ^ ((i : ℤ) * l) = if (d : ℤ) ∣ i then (d : ℂ) else 0 := by
          rw [← sum_zeta hd]
          refine sum_congr rfl fun l _ ↦ ?_
          rw [mul_comm]
        rw [h3]
        by_cases hi0 : i = 0
        · subst hi0; simp
        · have : ¬ (d : ℤ) ∣ i := by
            intro hdv
            have := Int.le_of_dvd (by omega) hdv
            have := mem_range.mp hi
            omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h this, zero_mul,
            ite_eq_right_iff.mpr fun h ↦ absurd h hi0]
      rw [sum_congr rfl h2, sum_ite_eq' (range d) 0, ite_eq_left_iff.mpr fun h ↦ absurd h0m h]
      field_simp
    exact_mod_cast h1
  -- The coefficient at index zero.
  have hA0 : (d : ℤ) * A 0 = ∑ i ∈ range d, F i := by
    have h1 := hA 0
    simp only [Nat.cast_zero, mul_zero, zpow_zero, one_mul] at h1
    have h2 : (d : ℂ) * A 0 = ∑ i ∈ range d, (F i : ℂ) := by rw [← h1]; field_simp
    exact_mod_cast h2
  -- Parseval
  have hA' : ∀ l : ℕ, (d : ℂ)⁻¹ * ∑ i ∈ range d, ζ ^ (-((i : ℤ) * l)) * F i = A l := by
    intro l
    have h1 := congrArg (starRingEnd ℂ) (hA l)
    rw [map_mul, map_inv₀, map_natCast, map_sum, map_intCast] at h1
    rw [← h1]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, conj_zeta hd, map_intCast]
  have hpars : (d : ℤ) * ∑ l ∈ range d, A l ^ 2 = ∑ i ∈ range d, F i ^ 2 := by
    have h1 : (d : ℂ) * ∑ l ∈ range d, (A l : ℂ) ^ 2 = ∑ i ∈ range d, (F i : ℂ) ^ 2 := by
      have h2 : ∀ l ∈ range d, (A l : ℂ) ^ 2 = (d : ℂ)⁻¹ * (d : ℂ)⁻¹ *
          ∑ i ∈ range d, ∑ i' ∈ range d, ζ ^ ((l : ℤ) * ((i : ℤ) - i')) * ((F i : ℂ) * F i') := by
        intro l _
        rw [sq]
        have hprod : (A l : ℂ) * A l = ((d : ℂ)⁻¹ * ∑ i ∈ range d, ζ ^ ((i : ℤ) * l) * F i) *
            ((d : ℂ)⁻¹ * ∑ i ∈ range d, ζ ^ (-((i : ℤ) * l)) * F i) := by rw [hA l, hA' l]
        rw [hprod, mul_mul_mul_comm, sum_mul_sum]
        congr 1
        refine sum_congr rfl fun i _ ↦ sum_congr rfl fun i' _ ↦ ?_
        have : ζ ^ ((l : ℤ) * ((i : ℤ) - i')) = ζ ^ ((i : ℤ) * l) * ζ ^ (-((i' : ℤ) * l)) := by
          rw [← zpow_add₀ hz]; congr 1; ring
        rw [this]; ring
      rw [sum_congr rfl h2, ← mul_sum, sum_comm]
      have h3 : ∀ i ∈ range d, ∑ l ∈ range d, ∑ i' ∈ range d,
          ζ ^ ((l : ℤ) * ((i : ℤ) - i')) * ((F i : ℂ) * F i') = d * (F i : ℂ) ^ 2 := by
        intro i hi
        rw [sum_comm]
        have h4 : ∀ i' ∈ range d, ∑ l ∈ range d, ζ ^ ((l : ℤ) * ((i : ℤ) - i')) *
            ((F i : ℂ) * F i') = if i' = i then d * (F i : ℂ) ^ 2 else 0 := by
          intro i' hi'
          rw [← sum_mul, hζ, sum_zeta hd]
          by_cases hii : i' = i
          · subst hii
            rw [sub_self, ite_eq_left_iff.mpr fun h ↦ absurd (dvd_zero _) h,
              ite_eq_left_iff.mpr fun h ↦ absurd rfl h, sq]
          · have : ¬ (d : ℤ) ∣ (i : ℤ) - i' := by
              intro hdv
              have h5 := mem_range.mp hi
              have h6 := mem_range.mp hi'
              have := Int.eq_zero_of_abs_lt_dvd hdv (by rw [abs_lt]; constructor <;> omega)
              omega
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h this, zero_mul,
              ite_eq_right_iff.mpr fun h ↦ absurd h hii]
        rw [sum_congr rfl h4, sum_ite_eq' (range d) i, ite_eq_left_iff.mpr fun h ↦ absurd hi h]
      rw [sum_congr rfl h3, ← mul_sum]
      field_simp
    exact_mod_cast h1
  -- counting
  set S := ((range d).erase 0).filter fun i ↦ F i = -ε with hS
  have hε2 : ε ^ 2 = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  have hF' : ∀ i ∈ (range d).erase 0, F i = if F i = -ε then -ε else 0 := by
    intro i hi
    rcases hF i (mem_erase.mp hi).2 (mem_erase.mp hi).1 with h | h
    · split_ifs with h' <;> simp_all
    · rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h', h]
  have hsF : ∑ i ∈ range d, F i = F 0 - ε * S.card := by
    rw [← add_sum_erase _ _ h0m, sum_congr rfl hF', ← sum_filter, sum_const, nsmul_eq_mul]
    ring
  have hsF2 : ∑ i ∈ range d, F i ^ 2 = F 0 ^ 2 + S.card := by
    rw [← add_sum_erase _ _ h0m]
    have : ∀ i ∈ (range d).erase 0, F i ^ 2 = if F i = -ε then 1 else 0 := by
      intro i hi
      rcases hF i (mem_erase.mp hi).2 (mem_erase.mp hi).1 with h | h
      · split_ifs with h'
        · rw [h']; linarith
        · rw [h]; norm_num
      · rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h', h]; linarith
    rw [sum_congr rfl this, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [hsF] at hA0
  rw [hsF2] at hpars
  have hb1 : ∑ l ∈ range d, (A l - A 0) = ε * S.card := by
    rw [sum_sub_distrib, hsumA, sum_const, card_range, nsmul_eq_mul, hA0]
    ring
  have hb2 : (d : ℤ) * ∑ l ∈ range d, (A l - A 0) ^ 2 = S.card + (S.card : ℤ) ^ 2 := by
    have h1 : ∑ l ∈ range d, (A l - A 0) ^ 2 =
        ∑ l ∈ range d, A l ^ 2 - 2 * A 0 * ∑ l ∈ range d, A l + d * A 0 ^ 2 := by
      have : ∀ l ∈ range d, (A l - A 0) ^ 2 = A l ^ 2 - 2 * A 0 * A l + A 0 ^ 2 := by
        intro l _; ring
      rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range,
        nsmul_eq_mul]
    rw [h1, hsumA]
    linear_combination hpars + (d * A 0 + F 0 - ε * S.card - 2 * F 0) * hA0 + (S.card : ℤ) ^ 2 * hε2
  have hb3 : (S.card : ℤ) ≤ ∑ l ∈ range d, (A l - A 0) ^ 2 := by
    have h1 : (S.card : ℤ) = ε * ∑ l ∈ range d, (A l - A 0) := by
      rw [hb1]; linear_combination -(S.card : ℤ) * hε2
    rw [h1, mul_sum]
    refine sum_le_sum fun l _ ↦ ?_
    set b := A l - A 0
    rcases hε with h | h <;> rw [h]
    · rcases lt_or_ge b 1 with h5 | h5 <;> nlinarith [sq_nonneg b]
    · rcases lt_or_ge b 0 with h5 | h5 <;> nlinarith [sq_nonneg b]
  have hb4 : (d : ℤ) * S.card ≤ S.card + (S.card : ℤ) ^ 2 := by
    rw [← hb2]
    exact mul_le_mul_of_nonneg_left hb3 (by omega)
  have hSle : S ⊆ (range d).erase 0 := filter_subset _ _
  have hcardE : ((range d).erase 0).card = d - 1 := by rw [card_erase_of_mem h0m, card_range]
  by_cases hS0 : S.card = 0
  · left
    intro i hi hi0
    rcases hF i hi hi0 with h | h
    · exact h
    · exfalso
      have : i ∈ S := mem_filter.mpr ⟨mem_erase.mpr ⟨hi0, hi⟩, h⟩
      rw [card_eq_zero.mp hS0] at this
      exact notMem_empty _ this
  · right
    have h1 : (0 : ℤ) < S.card := by have := Nat.pos_of_ne_zero hS0; exact_mod_cast this
    have h2 : (d : ℤ) ≤ 1 + S.card := by nlinarith
    have h3 : S = (range d).erase 0 := eq_of_subset_of_card_le hSle (by rw [hcardE]; omega)
    intro i hi hi0
    have : i ∈ S := by rw [h3]; exact mem_erase.mpr ⟨hi0, hi⟩
    exact (mem_filter.mp this).2

end DihedralOrder

end NilpotentMaximal.Internal
