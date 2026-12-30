/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.NumberTheory.MahlerMeasure
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Tactic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.NumberTheory.RamificationInertia.Unramified
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.GroupTheory.GroupAction.Jordan
public import Mathlib.RingTheory.Polynomial.IsIntegral
public import MathlibExt.NumberTheory.VanDerWaerdenConjecture.Defs
public import MathlibExt.NumberTheory.Height.LehmerConstant

/-!
# Van der Waerden's conjecture: reducible polynomials

For `n ≥ 3`, the number of reducible monic integer polynomials of degree `n` with coefficients
bounded by `H` is `O(H ^ (n - 1))`, so the conjecture reduces to irreducible polynomials.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal

open Function Polynomial Filter
open MathlibExt.NumberTheory.VanDerWaerdenConjectureWanted.vanDerWaerdenConjecture (E)
open MathlibExt.NumberTheory.LehmerConstant (intMahlerMeasure intMahlerMeasure_mul
  one_le_intMahlerMeasure)

noncomputable section

/-- The monic integer polynomials of degree `n` whose other coefficients are at most `H` in
absolute value. -/
def box (n H : ℕ) : Set ℤ[X] :=
  {p | p.Monic ∧ p.degree = n ∧ ∀ i < n, |p.coeff i| ≤ H}

/-- For `H ≥ 1`, every polynomial of `box n H` has Mahler measure at most `(n + 1) H`. -/
theorem box_M {n H : ℕ} (hH : 1 ≤ H) {p : ℤ[X]} (hp : p ∈ box n H) :
    intMahlerMeasure p ≤ (n + 1 : ℝ) * H := by
  obtain ⟨hm, hd, hc⟩ := hp
  have hn := natDegree_eq_of_degree_eq_some hd
  refine (mahlerMeasure_le_sum_norm_coeff _).trans ?_
  rw [sum_over_range' _ (by simp) (n + 1)
    (by have := @natDegree_map_le ℤ ℂ _ _ (Int.castRingHom ℂ) p; omega)]
  calc
    _ ≤ ∑ _i ∈ Finset.range (n + 1), (H : ℝ) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi' := Finset.mem_range.mp hi
      have hiH : |p.coeff i| ≤ (H : ℤ) := by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi') with h | rfl
        · exact hc i h
        · rw [← hn, hm.coeff_natDegree, abs_one]; exact_mod_cast hH
      rw [coeff_map, eq_intCast, Complex.norm_intCast, ← Int.cast_abs]
      exact_mod_cast hiH
    _ = _ := by simp

/-- The monic integer polynomials of degree at most `d` with Mahler measure at most `B`. -/
def monics (d : ℕ) (B : ℝ) : Set ℤ[X] :=
  {p | p.Monic ∧ p.natDegree ≤ d ∧ intMahlerMeasure p ≤ B}

/-- `monics d B` is finite. -/
theorem monics_finite (d : ℕ) (B : ℝ) : (monics d B).Finite := by
  refine (finite_mahlerMeasure_le d ⟨max B 0, le_max_right _ _⟩).subset ?_
  exact fun _ hp ↦ ⟨hp.2.1, hp.2.2.trans (le_max_left _ _)⟩

private theorem monics_coeff {d : ℕ} {B : ℝ} {p : ℤ[X]} (hp : p ∈ monics d B) (i : ℕ) :
    |p.coeff i| ≤ ⌊(2 : ℝ) ^ d * B⌋ := by
  apply Int.le_floor.mpr
  have h := (p.map (Int.castRingHom ℂ)).norm_coeff_le_choose_mul_mahlerMeasure i
  rw [coeff_map, eq_intCast, Complex.norm_intCast, ← Int.cast_abs] at h
  have hc : (↑((p.map (Int.castRingHom ℂ)).natDegree.choose i) : ℝ) ≤ 2 ^ d := by
    exact_mod_cast (Nat.choose_le_choose i (natDegree_map_le.trans hp.2.1)).trans
      (Nat.choose_le_two_pow d i)
  have h' := h.trans (mul_le_mul hc hp.2.2 (mahlerMeasure_nonneg _) (by positivity))
  exact h'

/-- The number `(d + 1) (3 2 ^ d) ^ d`. -/
def boxConstant (d : ℕ) : ℝ := (d + 1 : ℝ) * (3 * 2 ^ d : ℝ) ^ d

private theorem monics_card (d : ℕ) {B : ℝ} (hB : 1 ≤ B) :
    ((monics d B).ncard : ℝ) ≤ boxConstant d * B ^ d := by
  let t := ⌊(2 : ℝ) ^ d * B⌋
  have ht : 0 ≤ t := Int.floor_nonneg.mpr (by positivity)
  let S := Finset.Icc (-t) t
  let code : monics d B → Fin (d + 1) × (Fin d → ↥S) := fun p ↦
    (⟨p.val.natDegree, Nat.lt_succ_of_le p.property.2.1⟩,
      fun i ↦ ⟨p.val.coeff i, Finset.mem_Icc.mpr (abs_le.mp (monics_coeff p.property i))⟩)
  have inj : Injective code := by
    intro p q he
    have hdeg : p.val.natDegree = q.val.natDegree := congrArg (fun z ↦ z.1.val) he
    apply Subtype.ext
    ext i
    rcases lt_trichotomy i p.val.natDegree with h | h | h
    · let j : Fin d := ⟨i, h.trans_le p.property.2.1⟩
      exact congrArg (fun z ↦ (z.2 j).val) he
    · rw [h, p.property.1.coeff_natDegree, hdeg, q.property.1.coeff_natDegree]
    · rw [coeff_eq_zero_of_natDegree_lt h, coeff_eq_zero_of_natDegree_lt (hdeg ▸ h)]
  have hs : (S.card : ℝ) ≤ 3 * 2 ^ d * B := by
    have h1 : (1 : ℝ) ≤ 2 ^ d * B := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by norm_num)) hB
    have hf : (t : ℝ) ≤ 2 ^ d * B := Int.floor_le _
    have he : S.card = (t + 1 - -t).toNat := Int.card_Icc _ _
    rw [he, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    push_cast
    linarith
  have hb : (monics d B).ncard ≤ (d + 1) * S.card ^ d := by
    simpa [Set.ncard, Nat.card_eq_fintype_card, Fintype.card_fun] using
      Nat.card_le_card_of_injective code inj
  calc
    _ ≤ (d + 1 : ℝ) * (S.card : ℝ) ^ d := by exact_mod_cast hb
    _ ≤ (d + 1 : ℝ) * (3 * 2 ^ d * B) ^ d := by gcongr
    _ = _ := by rw [mul_pow, boxConstant, mul_assoc]

/-- For `B ≥ 0`, `monics d B` has at most `boxConstant d B ^ d` elements. -/
theorem monics_card_nonneg (d : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ((monics d B).ncard : ℝ) ≤ boxConstant d * B ^ d := by
  rcases le_or_gt 1 B with h | h
  · exact monics_card d h
  have he : monics d B = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
    exact h.not_ge ((one_le_mahlerMeasure_of_ne_zero hp.1.ne_zero).trans hp.2.2)
  rw [he, Set.ncard_empty, Nat.cast_zero, boxConstant]
  positivity

private def piece (d : ℕ) (T : ℝ) (k : ℕ) : Set ℤ[X] :=
  Set.image2 (· * ·) (monics d (2 * 2 ^ k)) (monics (d + 1) (T / 2 ^ k))

private theorem piece_finite (d : ℕ) (T : ℝ) (k : ℕ) : (piece d T k).Finite :=
  Set.Finite.image2 _ (monics_finite _ _) (monics_finite _ _)

private def pairConstant (d : ℕ) := boxConstant d * 2 ^ d * boxConstant (d + 1)

private theorem piece_card (d : ℕ) {T : ℝ} (hT : 0 ≤ T) (k : ℕ) :
    ((piece d T k).ncard : ℝ) ≤ pairConstant d * T ^ (d + 1) * (1 / 2 : ℝ) ^ k := by
  let A := monics d (2 * 2 ^ k)
  let B := monics (d + 1) (T / 2 ^ k)
  have h : (piece d T k).ncard ≤ A.ncard * B.ncard :=
    Set.ncard_image2_le (monics_finite _ _) (monics_finite _ _)
  calc
    _ ≤ (A.ncard : ℝ) * B.ncard := by exact_mod_cast h
    _ ≤ boxConstant d * (2 * 2 ^ k) ^ d * (boxConstant (d + 1) * (T / 2 ^ k) ^ (d + 1)) := by
      exact mul_le_mul (monics_card_nonneg _ (by positivity)) (monics_card_nonneg _ (by positivity))
        (by positivity) (by unfold boxConstant; positivity)
    _ = _ := by
      rw [pairConstant, mul_pow, div_pow, div_pow, one_pow, pow_succ (2 ^ k : ℝ)]
      field_simp

private theorem union_piece_card (d : ℕ) {T : ℝ} (hT : 0 ≤ T) (K : ℕ) :
    ((⋃ k ∈ Finset.range K, piece d T k).ncard : ℝ) ≤ pairConstant d * T ^ (d + 1) * 2 := by
  calc
    _ ≤ ∑ k ∈ Finset.range K, ((piece d T k).ncard : ℝ) := by
      exact_mod_cast (Finset.range K).set_ncard_biUnion_le (piece d T)
    _ ≤ ∑ k ∈ Finset.range K, pairConstant d * T ^ (d + 1) * (1 / 2 : ℝ) ^ k :=
      Finset.sum_le_sum fun k _ ↦ piece_card d hT k
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by unfold pairConstant boxConstant; positivity)
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      rw [div_le_iff_of_neg (by norm_num : (1 / 2 : ℝ) - 1 < 0)]
      linarith [show 0 ≤ (1 / 2 : ℝ) ^ K by positivity]

private def reducibles (n H : ℕ) := {p ∈ box n H | ¬ Irreducible p}

private theorem reducibles_cover {n H : ℕ} (hn : 3 ≤ n) (hH : 1 ≤ H) {T : ℝ}
    (hT : (n + 1 : ℝ) * H ≤ T) {K : ℕ} (hK : T < 2 ^ K) :
    reducibles n H ⊆ ⋃ k ∈ Finset.range K, piece (n - 2) T k := by
  rintro p ⟨hp, hred⟩
  have hd := natDegree_eq_of_degree_eq_some hp.2.1
  have h1 : p ≠ 1 := by intro h; rw [h, natDegree_one] at hd; omega
  rw [hp.1.irreducible_iff_natDegree', and_iff_right h1] at hred
  push Not at hred
  obtain ⟨f, g, hf, hg, hfg, hgdeg⟩ := hred
  obtain ⟨hgpos, hgd⟩ := Finset.mem_Ioc.mp hgdeg
  have hd' := hd
  rw [← hfg, hf.natDegree_mul hg] at hd'
  have hprod : intMahlerMeasure g * intMahlerMeasure f ≤ T := by
    rw [mul_comm, ← intMahlerMeasure_mul, hfg]
    exact (box_M hH hp).trans hT
  have hfM : 1 ≤ intMahlerMeasure f := one_le_intMahlerMeasure hf.ne_zero
  have hgM : 1 ≤ intMahlerMeasure g := one_le_intMahlerMeasure hg.ne_zero
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near hgM (by norm_num : (1 : ℝ) < 2)
  have hle : (2 : ℝ) ^ k * intMahlerMeasure f ≤ T :=
    (mul_le_mul_of_nonneg_right hk (by linarith)).trans hprod
  have hkK : k < K := by
    by_contra! h
    have ha : (2 : ℝ) ^ K ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) h
    exact hK.not_ge (ha.trans ((le_mul_of_one_le_right (by positivity) hfM).trans hle))
  refine Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hkK, g, ⟨hg, by omega, ?_⟩,
    f, ⟨hf, by omega, ?_⟩, (mul_comm _ _).trans hfg⟩
  · rw [pow_succ'] at hk'; exact hk'.le
  · rw [le_div_iff₀ (by positivity), mul_comm]; exact hle

/-- `box n H` is finite. -/
theorem box_finite (n H : ℕ) : (box n H).Finite := by
  refine (monics_finite n ((n + 1 : ℝ) * (H + 1 : ℕ))).subset fun p hp ↦
    ⟨hp.1, (natDegree_eq_of_degree_eq_some hp.2.1).le, box_M (Nat.le_add_left _ _) ?_⟩
  refine ⟨hp.1, hp.2.1, fun i hi ↦ (hp.2.2 i hi).trans ?_⟩
  exact_mod_cast Nat.le_succ H

private theorem reducibles_isBigO (n : ℕ) (hn : 3 ≤ n) :
    (fun H ↦ ((reducibles n H).ncard : ℝ)) =O[atTop] (fun H ↦ (H ^ (n - 1) : ℝ)) := by
  refine Asymptotics.isBigO_iff.mpr
    ⟨pairConstant (n - 2) * (n + 1 : ℝ) ^ (n - 1) * 2, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with H hH
  let T := (n + 1 : ℝ) * H
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt T (by norm_num : (1 : ℝ) < 2)
  have hsub := reducibles_cover hn hH (le_refl T) hK
  have hfin : (⋃ k ∈ Finset.range K, piece (n - 2) T k).Finite :=
    (Finset.range K).finite_toSet.biUnion fun k _ ↦ piece_finite _ _ _
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  refine le_trans (Nat.cast_le.mpr (Set.ncard_le_ncard hsub hfin)) ?_
  refine (union_piece_card (n - 2) (show 0 ≤ T by unfold T; positivity) K).trans_eq ?_
  rw [show n - 2 + 1 = n - 1 by omega, show T = _ from rfl, mul_pow]
  ring

/-- The polynomials of `box n H` irreducible over `ℚ` whose Galois group has order less than `n!`.
-/
def exceptional (n H : ℕ) : Set ℤ[X] :=
  {p ∈ box n H | Irreducible (p.map (algebraMap ℤ ℚ)) ∧
    Nat.card (p.map (algebraMap ℤ ℚ)).Gal < n.factorial}

private theorem E_le (n H : ℕ) : E n H ≤ (reducibles n H).ncard + (exceptional n H).ncard := by
  have hf : (reducibles n H ∪ exceptional n H).Finite :=
    (box_finite n H).subset (Set.union_subset (fun _ h ↦ h.1) (fun _ h ↦ h.1))
  refine (Set.ncard_le_ncard ?_ hf).trans (Set.ncard_union_le _ _)
  rintro p ⟨hm, hd, hc, hgal⟩
  by_cases hi : Irreducible p
  · exact Or.inr ⟨⟨hm, hd, hc⟩, hm.irreducible_iff_irreducible_map_fraction_map.mp hi, hgal⟩
  · exact Or.inl ⟨⟨hm, hd, hc⟩, hi⟩

/-- For `n ≥ 3`, if `exceptional n H` has `O(H ^ (n - 1))` elements, then `E n H` is `O(H ^ (n -
1))`. -/
theorem of_irreducible_estimate (n : ℕ) (hn : 3 ≤ n)
    (hirr : (fun H ↦ ((exceptional n H).ncard : ℝ)) =O[atTop] (fun H ↦ (H ^ (n - 1) : ℝ))) :
    (fun H ↦ (E n H : ℝ)) =O[atTop] (fun H ↦ (H ^ (n - 1) : ℝ)) := by
  obtain ⟨A, hA⟩ := Asymptotics.isBigO_iff.mp (reducibles_isBigO n hn)
  obtain ⟨B, hB⟩ := Asymptotics.isBigO_iff.mp hirr
  refine Asymptotics.isBigO_iff.mpr ⟨A + B, ?_⟩
  filter_upwards [hA, hB] with H ha hb
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _)] at ha hb ⊢
  rw [add_mul]
  exact (show (E n H : ℝ) ≤ (reducibles n H).ncard + (exceptional n H).ncard by
    exact_mod_cast E_le n H).trans (add_le_add ha hb)

end

end MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal
