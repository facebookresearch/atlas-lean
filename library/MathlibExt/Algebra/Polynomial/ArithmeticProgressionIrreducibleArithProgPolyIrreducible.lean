/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The coefficient, degree, primitivity, and reduction-lifting arguments are adapted from
facebookresearch/atlas-lean, revision 2dad48fadfabacf414c749be4d6471acb16a9770,
MathlibExt/Algebra/Polynomial/ArithmeticProgressionPrimitiveRoot.lean.
Copyright (c) Meta Platforms, Inc. and affiliates; licensed under that repository's LICENSE
(Apache License, Version 2.0). The source file names no individual authors.
-/

module

public import Mathlib.Algebra.Group.Irreducible.Defs
public import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Linarith
import MathlibExt.Algebra.Polynomial.ArithmeticProgressionAuxiliaryRoot
import MathlibExt.Algebra.Polynomial.ArithmeticProgressionRootNorm
import MathlibExt.Algebra.Polynomial.ArithmeticProgressionAuxiliaryFloorUpper


/-!
# Irreducibility of polynomials with coefficients in an arithmetic progression

For coprime natural numbers `a`, `d` with `0 < d`, and `m ≥ 1` with `m ^ 2 * d ^ 2 < 8 * a`,
the arithmetic-progression polynomial is irreducible over the integers.
The auxiliary-root upper bound controls the constant coefficients of hypothetical factors.
Three small cases are checked by reduction to finite fields, and the linear case `m = 1` by
primitivity. The cited theorem (`m ≥ 2`, `a`, `d` coprime and positive) is the special case.

Source: Hiroaki Kakuma, *Irreducibility of Polynomials with Coefficients in a Positive
Arithmetic Progression*, INTEGERS 26 (2026), Article A92, Theorem 2.
-/

open Polynomial

namespace MetaMathlibExt

private theorem progression_coeff (m a d k : ℕ) (hk : k ≤ m) :
    (∑ i ∈ Finset.range (m + 1), C ((a : ℤ) + i * d) * X ^ (m - i)).coeff k =
      (a : ℤ) + (m - k : ℕ) * (d : ℤ) := by
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single (m - k)]
  · rw [ite_eq_left (by omega : k = m - (m - k))]
  · intro i hi hne
    have hi' : i ≤ m := Finset.mem_range_succ_iff.mp hi
    exact ite_eq_right (by omega)
  · intro hnot
    exact (hnot (Finset.mem_range_succ_iff.mpr (Nat.sub_le ..))).elim

private theorem progression_degree (m a d : ℕ) (ha : 0 < a) :
    (∑ i ∈ Finset.range (m + 1), C ((a : ℤ) + i * d) * X ^ (m - i)).natDegree = m := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_sum_le_of_forall_le _ _ fun i _ ↦
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le m i)
  · rw [progression_coeff m a d m le_rfl]
    simpa using (by exact_mod_cast ha.ne' : (a : ℤ) ≠ 0)

private theorem progression_primitive (m a d : ℕ) (hm : 1 ≤ m) (hcop : Nat.Coprime a d) :
    (∑ i ∈ Finset.range (m + 1), C ((a : ℤ) + i * d) * X ^ (m - i)).IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd]
  intro c hc
  have hdiv := (C_dvd_iff_dvd_coeff c _).mp hc
  have hca : c ∣ (a : ℤ) := by
    have h := hdiv m
    rw [progression_coeff m a d m le_rfl] at h
    simpa using h
  have hcad : c ∣ (a : ℤ) + (d : ℤ) := by
    have hm₁ : m - (m - 1) = 1 := by omega
    have h := hdiv (m - 1)
    rw [progression_coeff m a d (m - 1) (Nat.sub_le ..), hm₁] at h
    simpa using h
  exact hcop.isCoprime.isUnit_of_dvd' hca (by simpa using dvd_sub hcad hca)

private theorem irreducible_of_reduction {K : Type*} [CommRing K] [IsDomain K] (ρ : ℤ →+* K)
    (f : ℤ[X])
    (hprim : f.IsPrimitive) (hlead : ρ f.leadingCoeff ≠ 0)
    (hirr : Irreducible (f.map ρ)) : Irreducible f := by
  refine ⟨hirr.not_isUnit ∘ IsUnit.map (mapRingHom ρ), fun g h hgh ↦ ?_⟩
  have hnonzero : ρ g.leadingCoeff * ρ h.leadingCoeff ≠ 0 := by
    simpa only [hgh, leadingCoeff_mul, map_mul] using hlead
  have liftUnit (q : ℤ[X]) (hq : q ∣ f) (hql : ρ q.leadingCoeff ≠ 0)
      (hu : IsUnit (q.map ρ)) : IsUnit q := by
    have hdeg := (natDegree_map_eq_iff (f := ρ)).mpr (Or.inl hql)
    have hq₀ : q.natDegree = 0 := hdeg.symm.trans (natDegree_eq_zero_of_isUnit hu)
    rw [eq_C_of_natDegree_eq_zero hq₀] at hq ⊢
    exact isUnit_C.mpr ((isPrimitive_iff_isUnit_of_C_dvd.mp hprim) _ hq)
  have hfactor : f.map ρ = g.map ρ * h.map ρ := by rw [hgh, Polynomial.map_mul]
  exact (hirr.isUnit_or_isUnit hfactor).imp
    (liftUnit g (hgh ▸ dvd_mul_right _ _) (left_ne_zero_of_mul hnonzero))
    (liftUnit h (hgh ▸ dvd_mul_left _ _) (right_ne_zero_of_mul hnonzero))

private theorem factor_constant_bound (g : ℤ[X]) (lam : ℝ)
    (hroot : ∀ z : ℂ, (g.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ ≤ lam) :
    ((|g.coeff 0| : ℤ) : ℝ) ≤ ((|g.leadingCoeff| : ℤ) : ℝ) * lam ^ g.natDegree := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  let G := g.map (Int.castRingHom ℂ)
  have hs : G.Splits := IsAlgClosed.splits _
  have hG : G ≠ 0 := (Polynomial.map_ne_zero_iff (Int.castRingHom ℂ).injective_int).mpr hg
  have hdeg : G.natDegree = g.natDegree :=
    natDegree_map_eq_of_injective (Int.castRingHom ℂ).injective_int g
  have hp : ‖G.roots.prod‖ ≤ lam ^ G.roots.card := by
    change (normHom : ℂ →*₀ ℝ) G.roots.prod ≤ _
    rw [map_multiset_prod]
    exact Multiset.prod_map_le_pow_card (fun z _ ↦ norm_nonneg z)
      (fun z hz ↦ hroot z ((mem_roots hG).mp hz))
  have hb := mul_le_mul_of_nonneg_left hp (norm_nonneg G.leadingCoeff)
  rw [← hs.natDegree_eq_card_roots, hdeg] at hb
  have hc := hs.coeff_zero_eq_leadingCoeff_mul_prod_roots
  have hn := congrArg (fun z : ℂ ↦ ‖z‖) hc
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at hn
  rw [← hn] at hb
  simpa [G, leadingCoeff_map_of_injective (Int.castRingHom ℂ).injective_int,
    ← Int.cast_abs] using hb

private theorem exceptional_parameters {m a d : ℕ} (hm : 2 ≤ m)
    (hbig : m ^ 2 * d ^ 2 < 8 * a) (hbad : ¬ (m + 1) * d < 2 * a) :
    (m = 2 ∧ a = 1 ∧ d = 1) ∨ (m = 2 ∧ a = 3 ∧ d = 2) ∨
      (m = 3 ∧ a = 2 ∧ d = 1) := by
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · simp at hbad hbig; omega
    · exact h
  have hprod : m ^ 2 * d ^ 2 < (4 * (m + 1)) * d := by nlinarith
  have hsmall : m ^ 2 * d < 4 * (m + 1) := by
    apply Nat.lt_of_mul_lt_mul_right (a := d)
    simpa [pow_two, mul_assoc] using hprod
  have hmm : m ^ 2 < 4 * (m + 1) :=
    (Nat.le_mul_of_pos_right _ hd).trans_lt hsmall
  have hm4 : m ≤ 4 := by nlinarith
  interval_cases m
  · norm_num at hsmall hbig hbad
    have hd2 : d ≤ 2 := by omega
    interval_cases d <;> omega
  · norm_num at hsmall hbig hbad
    have hd1 : d = 1 := by omega
    subst d
    norm_num at hbig hbad
    omega
  · norm_num at hsmall hbig hbad
    have hd1 : d = 1 := by omega
    subst d
    norm_num at hbig hbad
    omega

private theorem factor_arithmetic {m a d p q : ℕ} (hm : p + q ≤ m)
    (hbig : m ^ 2 * d ^ 2 < 8 * a)
    (b c e f : ℤ) (hb0 : 0 ≤ b) (hc : 0 ≤ c)
    (hbe : b * e = a) (hcf : c * f = (a : ℤ) + m * d)
    (hpc : e * c < (a : ℤ) + p * d) (hqf : b * f < (a : ℤ) + q * d) : False := by
  have ha : 0 < a := by
    rcases Nat.eq_zero_or_pos a with rfl | h
    · simp at hbig
    · exact h
  have hb : 0 < b := by
    rcases hb0.lt_or_eq with h | h
    · exact h
    · subst h; simp at hbe; omega
  have hm' : (p : ℤ) + q ≤ (m : ℤ) := by exact_mod_cast hm
  have hpd0 : (0 : ℤ) ≤ (p : ℤ) * d := by positivity
  have hqd0 : (0 : ℤ) ≤ (q : ℤ) * d := by positivity
  have hmd : (0 : ℤ) ≤ ((m : ℤ) - (p + q)) * d := mul_nonneg (by linarith) (by positivity)
  have hcpos : 0 < c * f := by rw [hcf]; positivity
  have hf : 0 ≤ f := by
    rcases hc.lt_or_eq with h | h
    · exact (pos_of_mul_pos_right hcpos h.le).le
    · subst h; simp at hcpos
  have he : 0 < e := pos_of_mul_pos_right (hbe ▸ (by exact_mod_cast ha : (0 : ℤ) < a)) hb.le
  have hcb : b < c := by
    by_contra! h
    have hmul := mul_le_mul_of_nonneg_right h hf
    nlinarith
  have hfe : e < f := by
    by_contra! h
    have hmul := mul_le_mul_of_nonneg_left h hc
    nlinarith
  have hkl : 2 ≤ (c - b) * (f - e) := by nlinarith
  have hpu : e * (c - b) < (p : ℤ) * d := by nlinarith
  have hqv : b * (f - e) < (q : ℤ) * d := by nlinarith
  have hpd : (0 : ℤ) < (p : ℤ) * d := lt_of_le_of_lt (mul_nonneg he.le (by linarith)) hpu
  have hmul : (e * (c - b)) * (b * (f - e)) < ((p : ℤ) * d) * ((q : ℤ) * d) := by
    calc
      _ < ((p : ℤ) * d) * (b * (f - e)) :=
        mul_lt_mul_of_pos_right hpu (mul_pos hb (sub_pos.mpr hfe))
      _ < _ := mul_lt_mul_of_pos_left hqv hpd
  have heq : (e * (c - b)) * (b * (f - e)) = (a : ℤ) * ((c - b) * (f - e)) := by
    rw [← hbe]
    ring
  rw [heq] at hmul
  have hbig' : (m : ℤ) ^ 2 * (d : ℤ) ^ 2 < 8 * (a : ℤ) := by exact_mod_cast hbig
  have hbound : ((p : ℤ) * d) * ((q : ℤ) * d) < 2 * (a : ℤ) := by
    have hle : ((p : ℤ) + q) ^ 2 * (d : ℤ) ^ 2 ≤ (m : ℤ) ^ 2 * (d : ℤ) ^ 2 := by
      have : (0 : ℤ) ≤ (p : ℤ) + q := by positivity
      gcongr
    nlinarith [sq_nonneg (((p : ℤ) - q) * d)]
  have hlower := mul_le_mul_of_nonneg_left hkl (by exact_mod_cast ha.le : (0 : ℤ) ≤ a)
  nlinarith

private theorem general_irreducible {m a d : ℕ} (hm : 2 ≤ m)
    (hd : 0 < d) (hcop : Nat.Coprime a d) (hbig : m ^ 2 * d ^ 2 < 8 * a)
    (hgood : (m + 1) * d < 2 * a) :
    Irreducible (∑ i ∈ Finset.range (m + 1), C ((a : ℤ) + i * d) * X ^ (m - i)) := by
  have ha : 0 < a := by omega
  let f : ℤ[X] := ∑ i ∈ Finset.range (m + 1), C ((a : ℤ) + i * d) * X ^ (m - i)
  change Irreducible f
  have hdeg : f.natDegree = m := progression_degree m a d ha
  have hlead : f.leadingCoeff = a := by
    rw [leadingCoeff, hdeg, progression_coeff m a d m le_rfl]
    simp
  have hf : f ≠ 0 := by
    intro hzero
    have h := congrArg leadingCoeff hzero
    rw [hlead, leadingCoeff_zero] at h
    exact (by exact_mod_cast ha.ne' : (a : ℤ) ≠ 0) h
  have hprim : f.IsPrimitive := progression_primitive m a d (by omega) hcop
  have hda : d ≤ a := by
    have h := Nat.mul_le_mul_right d (show 2 ≤ m + 1 by omega)
    omega
  obtain ⟨lam, ⟨hlam, hG⟩, _⟩ := (arithProgPoly_eq3_existsUnique_pos hm hd hda).1
  have hpow (p : ℕ) (hp : 1 ≤ p) (hpm : p ≤ m - 1) :
      (a : ℝ) * lam ^ p < (a : ℝ) + p * d := by
    have h := arithProgPoly_floor_lam_pow_lt hm hd hgood lam hlam hG p hp hpm
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using (Int.floor_lt.mp h)
  refine ⟨not_isUnit_of_natDegree_pos f (by omega : 0 < f.natDegree), fun g h hgh ↦ ?_⟩
  by_contra! hnu
  have hgh0 : g * h ≠ 0 := hgh ▸ hf
  have hg : g ≠ 0 := left_ne_zero_of_mul hgh0
  have hh : h ≠ 0 := right_ne_zero_of_mul hgh0
  have hunit (q : ℤ[X]) (hq : q ∣ f) (hdq : q.natDegree = 0) : IsUnit q := by
    rw [eq_C_of_natDegree_eq_zero hdq] at hq ⊢
    exact isUnit_C.mpr ((isPrimitive_iff_isUnit_of_C_dvd.mp hprim) _ hq)
  have hp : 0 < g.natDegree := by
    by_contra! hz
    exact hnu.1 (hunit g (hgh ▸ dvd_mul_right _ _) (by omega))
  have hq : 0 < h.natDegree := by
    by_contra! hz
    exact hnu.2 (hunit h (hgh ▸ dvd_mul_left _ _) (by omega))
  have hsum : m = g.natDegree + h.natDegree := by
    rw [← hdeg, hgh, natDegree_mul hg hh]
  have hroot (q : ℤ[X]) (hq : q ∣ f) (z : ℂ)
      (hz : (q.map (Int.castRingHom ℂ)).IsRoot z) : ‖z‖ ≤ lam := by
    apply (arithProgPoly_root_norm_le hd lam hlam hG z ?_).1
    rw [IsRoot, eval_map] at hz
    change aeval z q = 0 at hz
    obtain ⟨r, hr⟩ := hq
    change aeval z f = 0
    rw [hr, map_mul, hz, zero_mul]
  have hbc := factor_constant_bound g lam (hroot g (hgh ▸ dvd_mul_right _ _))
  have hef := factor_constant_bound h lam (hroot h (hgh ▸ dvd_mul_left _ _))
  let b := |g.leadingCoeff|
  let c := |g.coeff 0|
  let e := |h.leadingCoeff|
  let v := |h.coeff 0|
  have hb : 0 < b := abs_pos.mpr (leadingCoeff_ne_zero.mpr hg)
  have he : 0 < e := abs_pos.mpr (leadingCoeff_ne_zero.mpr hh)
  have hbe : b * e = (a : ℤ) := by
    rw [← abs_mul, ← leadingCoeff_mul, ← hgh, hlead, abs_of_nonneg (Int.natCast_nonneg a)]
  have hcv : c * v = (a : ℤ) + m * d := by
    change |g.coeff 0| * |h.coeff 0| = _
    rw [← abs_mul, ← mul_coeff_zero, ← hgh, progression_coeff m a d 0 (by omega)]
    simp only [Nat.sub_zero]
    rw [abs_of_nonneg (by positivity)]
  have hbeR : (b : ℝ) * e = a := by exact_mod_cast hbe
  have hpc : e * c < (a : ℤ) + g.natDegree * d := by
    have h : (e : ℝ) * c < (a : ℝ) + g.natDegree * d := by
      calc
        _ ≤ (e : ℝ) * ((b : ℝ) * lam ^ g.natDegree) :=
          mul_le_mul_of_nonneg_left hbc (by exact_mod_cast he.le)
        _ = (a : ℝ) * lam ^ g.natDegree := by rw [← mul_assoc, mul_comm (e : ℝ), hbeR]
        _ < _ := hpow _ hp (by omega)
    exact_mod_cast h
  have hqv : b * v < (a : ℤ) + h.natDegree * d := by
    have h : (b : ℝ) * v < (a : ℝ) + h.natDegree * d := by
      calc
        _ ≤ (b : ℝ) * ((e : ℝ) * lam ^ h.natDegree) :=
          mul_le_mul_of_nonneg_left hef (by exact_mod_cast hb.le)
        _ = (a : ℝ) * lam ^ h.natDegree := by rw [← mul_assoc, hbeR]
        _ < _ := hpow _ hq (by omega)
    exact_mod_cast h
  exact factor_arithmetic hsum.ge hbig b c e v hb.le (abs_nonneg _)
    hbe hcv hpc hqv

private theorem small_irreducible (m a d p : ℕ) [Fact p.Prime] (hm : 1 ≤ m)
    (hcop : Nat.Coprime a d) (hm3 : m ≤ 3) (haP : (a : ZMod p) ≠ 0)
    (hnot : ∀ z : ZMod p,
      ∑ i ∈ Finset.range (m + 1), ((a : ZMod p) + i * d) * z ^ (m - i) ≠ 0) :
    Irreducible (∑ i ∈ Finset.range (m + 1), C ((a : ℤ) + i * d) * X ^ (m - i)) := by
  have ha : 0 < a := Nat.pos_of_ne_zero fun h ↦ haP (by simp [h])
  let f : ℤ[X] := ∑ i ∈ Finset.range (m + 1), C ((a : ℤ) + i * d) * X ^ (m - i)
  let ρ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have hlead : ρ f.leadingCoeff ≠ 0 := by
    rw [leadingCoeff, progression_degree m a d ha, progression_coeff m a d m le_rfl]
    simpa [ρ] using haP
  refine irreducible_of_reduction (K := ZMod p) ρ f
    (progression_primitive m a d hm hcop) hlead ?_
  have hdeg : (f.map ρ).natDegree = m :=
    ((natDegree_map_eq_iff (f := ρ)).mpr (Or.inl hlead)).trans (progression_degree m a d ha)
  apply irreducible_of_degree_le_three_of_not_isRoot
    (by rw [hdeg]; exact Finset.mem_Icc.mpr ⟨hm, hm3⟩)
  intro z
  simpa [IsRoot, eval_map, f, ρ, eval₂_finsetSum] using hnot z

@[expose] public section

/-- **Irreducibility of polynomials with coefficients in an arithmetic progression.** Let
$m \ge 1$ and let $a \ge 0$, $d > 0$ be coprime integers with $m^2 d^2 < 8a$. Then the polynomial
$a x^m + (a + d) x^{m-1} + \cdots + (a + (m - 1)d) x + (a + md)$ is irreducible in
$\mathbb{Z}[x]$.

The cited result, with $m \ge 2$ and $a$, $d$ coprime positive integers, is the special case.
The condition $a > 0$ already follows from $m^2 d^2 < 8a$, and for $m = 1$ the polynomial
$a x + (a + d)$ is linear and primitive.

Source: Hiroaki Kakuma, *Irreducibility of Polynomials with Coefficients in a Positive
Arithmetic Progression*, INTEGERS 26 (2026), Article A92, Theorem 2
(`integers-2026-A92-thm-2`). -/
public theorem arithProgPoly_irreducible {m a d : ℕ} (hm : 1 ≤ m)
    (hd : 0 < d) (hcop : Nat.Coprime a d) (hbig : m ^ 2 * d ^ 2 < 8 * a) :
    Irreducible (∑ i ∈ Finset.range (m + 1), C ((a : ℤ) + i * d) * X ^ (m - i)) := by
  have ha : 0 < a := by
    rcases Nat.eq_zero_or_pos a with rfl | h
    · simp at hbig
    · exact h
  rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl | hm
  · let ρ : ℤ →+* ℚ := Int.castRingHom ℚ
    have hlead : ρ (∑ i ∈ Finset.range (1 + 1), C ((a : ℤ) + i * d) * X ^ (1 - i)).leadingCoeff
        ≠ 0 := by
      rw [leadingCoeff, progression_degree 1 a d ha, progression_coeff 1 a d 1 le_rfl]
      simpa [ρ] using ha.ne'
    refine irreducible_of_reduction ρ _ (progression_primitive 1 a d le_rfl hcop) hlead ?_
    apply irreducible_of_degree_eq_one
    have hn : (map ρ (∑ i ∈ Finset.range (1 + 1), C ((a : ℤ) + i * d) * X ^ (1 - i))).natDegree
        = 1 := by
      rw [(natDegree_map_eq_iff (f := ρ)).mpr (Or.inl hlead), progression_degree 1 a d ha]
    exact (degree_eq_iff_natDegree_eq_of_pos one_pos).mpr hn
  by_cases hgood : (m + 1) * d < 2 * a
  · exact general_irreducible hm hd hcop hbig hgood
  · rcases exceptional_parameters hm hbig hgood with ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · let : Fact (Nat.Prime 5) := ⟨by decide⟩
      exact small_irreducible 2 1 1 5 (by decide) hcop (by decide)
        (by decide) (by decide)
    · let : Fact (Nat.Prime 2) := ⟨by decide⟩
      exact small_irreducible 2 3 2 2 (by decide) hcop (by decide)
        (by decide) (by decide)
    · let : Fact (Nat.Prime 3) := ⟨by decide⟩
      exact small_irreducible 3 2 1 3 (by decide) hcop (by decide)
        (by decide) (by decide)

end

end MetaMathlibExt
