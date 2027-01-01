/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic
import MathlibExt.Combinatorics.Additive.GowersNorm
import MathlibExt.Combinatorics.Additive.SzemerediGowersBound.Internal.Descent
import MathlibExt.Combinatorics.Additive.SzemerediGowersBound.Internal.FrequencyGraph

/-!
# Gowers's bound for Szemerédi's theorem

For `0 < δ ≤ 1/2`, a positive integer `k` and `N ≥ 2^(2^((1/δ)^(2^(2^(k+9)))))`, every subset of
`{1, …, N}` of size at least `δN` contains an arithmetic progression of length `k` with nonzero
common difference. The theorem is due to Gowers [G01] and is formalized here.

Source (numbering as indicated):

* [G01] W. T. Gowers, *A new proof of Szemerédi's theorem*, Geom. Funct. Anal. 11 (2001)
  465–588; numbering of the author's preprint `sz898.dvi` (journal numbering not checked).
-/

open scoped BigOperators ComplexConjugate
open Finset MathlibExt.Combinatorics.Additive.GowersNorm

namespace MathlibExt.Combinatorics.Additive.GowersUniformityWanted

open SzemerediGowersBound.Internal

-- The set `A` contains an arithmetic progression of length `k` with positive difference.
private def HasProgression (k : ℕ) (A : Finset ℕ) :=
  ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a + i * d ∈ A

-- A length from which `n` density increments by `1 / D` can be performed.
private def iterationSize (D n : ℕ) := 2 ^ (2 ^ (2 * D * (n + 1)) : ℕ)

-- The indicator on `ZMod p` of the residues with representative in `A`.
private noncomputable def indicator {p : ℕ} (A : Finset ℕ) (x : ZMod p) : ℝ :=
  if x.val ∈ A then 1 else 0

-- The indicator of `A` minus the density of `A` in `{1, …, N}` times that of `{1, …, N}`.
private noncomputable def balanced {p : ℕ} (A : Finset ℕ) (N : ℕ) (x : ZMod p) : ℝ :=
  indicator A x - (A.card : ℝ) / N * indicator (Icc 1 N) x

variable {G : Type*} [AddCommGroup G] [Fintype G]

-- The normalized count of progressions of length `k`, weighted by `f`.
private noncomputable def progressionAverage (k : ℕ) (f : G → ℝ) : ℝ :=
  𝔼 x, 𝔼 r, ∏ i : Fin k, f (x + (i : ℕ) • r)

private lemma compare_counts {k : ℕ} (hk : 2 ≤ k) (hc : (Fintype.card G).Coprime (k - 1).factorial)
    (f g : G → ℝ) (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x| ≤ 1) (hfg : ∀ x, |f x - g x| ≤ 1) :
    progressionAverage k g - progressionAverage k f ≤
      k * gowersNorm (k - 1) (fun x => ((f x - g x : ℝ) : ℂ)) := by
  let F (s : Finset (Fin k)) (i : Fin k) (x : G) : ℝ := if i ∈ s then f x else g x
  let V (s : Finset (Fin k)) := 𝔼 x, 𝔼 r, ∏ i : Fin k, F s i (x + (i : ℕ) • r)
  let U := gowersNorm (k - 1) (fun x => ((f x - g x : ℝ) : ℂ))
  have step (s : Finset (Fin k)) (j : Fin k) (hj : j ∉ s) : V s - V (insert j s) ≤ U := by
    let H (i : Fin k) (x : G) : ℝ := if i = j then f x - g x else F s i x
    have hH (i : Fin k) (x : G) : ‖(H i x : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      unfold H F
      split_ifs <;> first | exact hf x | exact hg x | exact hfg x
    have he (x r : G) :
        (∏ i : Fin k, F (insert j s) i (x + (i : ℕ) • r)) -
          (∏ i : Fin k, F s i (x + (i : ℕ) • r)) = ∏ i : Fin k, H i (x + (i : ℕ) • r) := by
      rw [← mul_prod_erase _ _ (mem_univ j),
        ← mul_prod_erase _ (fun i : Fin k => F s i _) (mem_univ j),
        ← mul_prod_erase _ (fun i : Fin k => H i _) (mem_univ j)]
      have eq1 : (∏ i ∈ univ.erase j, F (insert j s) i (x + (i : ℕ) • r)) =
          ∏ i ∈ univ.erase j, F s i (x + (i : ℕ) • r) := by
        refine prod_congr rfl fun i hi => ?_
        simp [F, (mem_erase.mp hi).1]
      have eq2 : (∏ i ∈ univ.erase j, H i (x + (i : ℕ) • r)) =
          ∏ i ∈ univ.erase j, F s i (x + (i : ℕ) • r) := by
        refine prod_congr rfl fun i hi => ?_
        simp [H, (mem_erase.mp hi).1]
      rw [eq1, eq2, ← sub_mul]
      simp [H, F, hj]
    have he' : V (insert j s) - V s = 𝔼 x, 𝔼 r, ∏ i : Fin k, H i (x + (i : ℕ) • r) := by
      simp only [← he, expect_sub_distrib, V]
    have h := norm_apCount_le_gowersNorm k hk hc (fun i x => (H i x : ℂ)) hH j
    have h' : ‖((V (insert j s) - V s : ℝ) : ℂ)‖ ≤ U := by
      rw [he', Complex.ofReal_expect]
      simp only [Complex.ofReal_expect, Complex.ofReal_prod]
      simpa only [H, ite_true, U] using h
    rw [Complex.norm_real, Real.norm_eq_abs] at h'
    linarith [(abs_le.mp h').1]
  have bound (s : Finset (Fin k)) : V ∅ - V s ≤ s.card * U := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
      linarith [step s j hj]
  simpa [progressionAverage, V, F, U] using bound univ

private lemma forward {p k N : ℕ} [NeZero p] {A : Finset ℕ} (hp : 2 * N < p) (hA : A ⊆ Icc 1 N)
    (x : ZMod p) {q : ℕ} (hq : 0 < q) (hq' : q ≤ N)
    (h : ∀ i : ℕ, i < k → (x + i • (q : ZMod p)).val ∈ A) : HasProgression k A := by
  refine ⟨x.val, q, hq, fun i hi => ?_⟩
  suffices (x + i • (q : ZMod p)).val = x.val + i * q from this ▸ h i hi
  induction i with
  | zero => simp
  | succ i ih =>
    have hi' : i < k := by omega
    have hu := (mem_Icc.mp (hA (h i hi'))).2
    rw [succ_nsmul, ← add_assoc, Nat.succ_mul, ← add_assoc, ← ih hi']
    generalize x + i • (q : ZMod p) = z at *
    have he : z + q = ((z.val + q : ℕ) : ZMod p) := by simp
    rw [he, ZMod.val_natCast_of_lt (by omega)]

private lemma lift_ap {p k N : ℕ} [NeZero p] {A : Finset ℕ} (hp : 2 * N < p) (hk : 2 ≤ k)
    (hA : A ⊆ Icc 1 N) (x r : ZMod p) (hr : r ≠ 0) (h : ∀ i : ℕ, i < k → (x + i • r).val ∈ A) :
    HasProgression k A := by
  have h0 : x.val ∈ A := by simpa using h 0 (by omega)
  have h1 : (x + r).val ∈ A := by simpa using h 1 hk
  have hx := mem_Icc.mp (hA h0)
  have hy := mem_Icc.mp (hA h1)
  have hne : x.val ≠ (x + r).val := fun he => hr (by simpa using ((ZMod.val_injective p) he).symm)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · let q := (x + r).val - x.val
    have he : (q : ZMod p) = r := by
      unfold q
      rw [Nat.cast_sub hlt.le, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_sub_cancel_left]
    apply forward hp hA x (q := q) (by unfold q; omega) (by unfold q; omega)
    rwa [he]
  · let q := x.val - (x + r).val
    have he : (q : ZMod p) = -r := by
      unfold q
      rw [Nat.cast_sub hlt.le, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; abel
    apply forward hp hA (x + (k - 1) • r) (q := q) (by unfold q; omega) (by unfold q; omega)
    intro i hi
    have hs : (k - 1) • r - i • r = (k - 1 - i) • r := by
      rw [sub_eq_iff_eq_add, ← add_smul, Nat.sub_add_cancel (by omega : i ≤ k - 1)]
    rw [he, smul_neg, add_assoc, ← sub_eq_add_neg, hs]
    exact h _ (by omega)

private lemma upper_count {p N k : ℕ} [NeZero p] (hp : 2 * N < p) (hk : 2 ≤ k) {A : Finset ℕ}
    (hA : A ⊆ Icc 1 N) (h : ¬ HasProgression k A) :
    progressionAverage k (indicator (p := p) A) ≤ (p : ℝ)⁻¹ := by
  unfold progressionAverage
  apply expect_le univ_nonempty
  intro x _
  have he (r : ZMod p) (hr : r ≠ 0) : (∏ i : Fin k, indicator A (x + (i : ℕ) • r)) = 0 := by
    have hn : ¬ ∀ i : ℕ, i < k → (x + i • r).val ∈ A := fun hh => h (lift_ap hp hk hA x r hr hh)
    push Not at hn
    obtain ⟨i, hi, hn⟩ := hn
    exact prod_eq_zero (mem_univ (⟨i, hi⟩ : Fin k)) (ite_eq_right hn)
  rw [Fintype.expect_eq_sum_div_card, sum_eq_single 0 (fun r _ h => he r h) (by simp), ZMod.card]
  rw [← one_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  by_cases hx : x.val ∈ A <;> simp [indicator, hx, show k ≠ 0 by omega]

private lemma lower_count {p N k : ℕ} [NeZero p] (hp : 2 * N < p) (hp' : p ≤ 4 * N) (hk : 2 ≤ k)
    (hN : k ≤ N) {α : ℝ} (ha : 0 ≤ α) :
    α ^ k / (64 * (k : ℝ) ^ 2) ≤
      progressionAverage k (fun x : ZMod p => α * indicator (Icc 1 N) x) := by
  let m := N / k
  have hm : 0 < m := Nat.div_pos hN (by omega)
  have hkm : k * m ≤ N := Nat.mul_div_le _ _
  have hmn : m ≤ N := Nat.div_le_self _ _
  have hpk : p ≤ 8 * k * m := by
    have h1 : N < (m + 1) * k := (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mp (by unfold m; omega)
    nlinarith
  let F (x r : ZMod p) := ∏ i : Fin k, α * indicator (Icc 1 N) (x + (i : ℕ) • r)
  have hpos (x r : ZMod p) : 0 ≤ F x r := by
    apply prod_nonneg
    intro i _
    exact mul_nonneg ha (by unfold indicator; split <;> norm_num)
  have hi : Set.InjOn (fun a : ℕ => (a : ZMod p)) (↑(Icc 1 m) : Set ℕ) := by
    intro x hx y hy he
    have hx' := mem_Icc.mp hx
    have hy' := mem_Icc.mp hy
    simpa [ZMod.val_natCast_of_lt (show x < p by omega),
      ZMod.val_natCast_of_lt (show y < p by omega)]
      using congrArg ZMod.val he
  have hsum : (m : ℝ) ^ 2 * α ^ k ≤ ∑ x, ∑ r, F x r := by
    calc
      _ = ∑ _x ∈ Icc 1 m, ∑ _r ∈ Icc 1 m, α ^ k := by simp [Nat.card_Icc, sq, mul_assoc]
      _ ≤ _ := by
        refine sum_le_sum_of_injOn _ hi (subset_univ _) (fun x hx => ?_)
          (fun x _ _ => sum_nonneg fun r _ => hpos x r)
        refine sum_le_sum_of_injOn _ hi (subset_univ _) (fun r hr => ?_) (fun r _ _ => hpos x r)
        rcases mem_Icc.mp hx with ⟨hx1, hx2⟩
        rcases mem_Icc.mp hr with ⟨hr1, hr2⟩
        apply le_of_eq
        calc
          α ^ k = ∏ _ : Fin k, α := by simp
          _ = F x r := by
            apply prod_congr rfl
            intro i _
            have hi' : x + i.val * r ≤ N := by
              have h1 := Nat.mul_le_mul (show i.val + 1 ≤ k from i.isLt) hr2
              have h2 := Nat.mul_le_mul_right m (show i.val + 1 ≤ k from i.isLt)
              nlinarith [Nat.mul_le_mul_left i.val hr2]
            have he : (x : ZMod p) + i.val • (r : ZMod p) = ↑(x + i.val * r) := by
              simp [nsmul_eq_mul]
            rw [he, indicator, ZMod.val_natCast_of_lt (by omega),
              ite_eq_left (mem_Icc.mpr ⟨by omega, hi'⟩), mul_one]
  change _ ≤ 𝔼 x, 𝔼 r, F x r
  simp only [Fintype.expect_eq_sum_div_card, ← sum_div, ZMod.card]
  have hp0 : 0 < p := by omega
  have hk0 : 0 < k := by omega
  have hpk' : (p : ℝ) ≤ 8 * k * m := by exact_mod_cast hpk
  calc
    _ ≤ (m : ℝ) ^ 2 * α ^ k / p / p := by
      have hsq := pow_le_pow_left₀ (by positivity) hpk' 2
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hsq (pow_nonneg ha k)]
    _ ≤ _ := by gcongr

private lemma basic_density {A : Finset ℕ} {N : ℕ} (hA : A ⊆ Icc 1 N) :
    (A.card : ℝ) / N ≤ 1 := by
  have hc : (A.card : ℝ) ≤ N := by exact_mod_cast (show A.card ≤ N by
    simpa [Nat.card_Icc] using card_le_card hA)
  exact div_le_one_of_le₀ hc (by positivity)

private lemma bal_bound {p N : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 N) (x : ZMod p) :
    |balanced A N x| ≤ 1 := by
  have := basic_density hA
  have hpos : 0 ≤ (A.card : ℝ) / N := by positivity
  unfold balanced indicator
  rw [abs_le]
  split_ifs <;> constructor <;> linarith

private theorem nonuniform {p N k t b : ℕ} [Fact p.Prime] (hk : 2 ≤ k) (ht : 2 ≤ t)
    (hb : b = t ^ (16 * k)) (hN : b ≤ N) (hp : 2 * N < p) (hp' : p ≤ 4 * N) {A : Finset ℕ}
    (hA : A ⊆ Icc 1 N) (hd : (t : ℝ)⁻¹ * N ≤ A.card) (h : ¬ HasProgression k A) :
    (b : ℝ)⁻¹ ≤ gowersNorm (k - 1) (fun x : ZMod p => (balanced A N x : ℂ)) := by
  have ht0 : 0 < t := by omega
  have hk0 : 0 < k := by omega
  have hx : k + 1 ≤ t ^ k := (Nat.lt_two_pow_self (n := k)).trans_le (Nat.pow_le_pow_left ht k)
  have hkb : k + 1 ≤ b := hx.trans (hb ▸ Nat.pow_le_pow_right ht0 (show k ≤ 16 * k by omega))
  have hN' : 0 < N := by omega
  have hb0 : 0 < b := by omega
  have hc : (Fintype.card (ZMod p)).Coprime (k - 1).factorial := by
    have hpr := Fact.out (p := p.Prime)
    rw [ZMod.card, hpr.coprime_iff_not_dvd, hpr.dvd_factorial]; omega
  let α := (A.card : ℝ) / N
  have ha : 0 ≤ α := by unfold α; positivity
  have ha' : (t : ℝ)⁻¹ ≤ α := (le_div_iff₀ (by positivity : (0 : ℝ) < N)).mpr hd
  have hf (x : ZMod p) : |indicator A x| ≤ 1 := by unfold indicator; split <;> norm_num
  have hg (x : ZMod p) : |α * indicator (Icc 1 N) x| ≤ 1 := by
    unfold indicator
    split <;> simp [abs_of_nonneg ha, show α ≤ 1 from basic_density hA]
  have hdiff := compare_counts hk hc _ _ hf hg (bal_bound hA)
  have h1 := upper_count hp hk hA h
  have h2 := lower_count hp hp' hk (by omega) ha
  have h3 : (64 * k ^ 2) * (k + 1) * t ^ k ≤ b := by
    calc
      _ ≤ (t ^ 6 * (t ^ k) ^ 2) * (t ^ k) * t ^ k := by
        have h64 : 64 ≤ t ^ 6 := Nat.pow_le_pow_left ht 6
        gcongr; omega
      _ = t ^ (6 + 2 * k + k + k) := by rw [← pow_mul', ← pow_add, ← pow_add, ← pow_add]
      _ ≤ b := hb.symm ▸ Nat.pow_le_pow_right ht0 (by omega)
  have h4 : (64 * (k : ℝ) ^ 2) * (k + 1) * t ^ k ≤ b := by exact_mod_cast h3
  have h5 : ((k : ℝ) + 1) * (b : ℝ)⁻¹ ≤ α ^ k / (64 * (k : ℝ) ^ 2) := by
    apply le_trans _
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ha' k) (by positivity))
    rw [inv_pow]
    field_simp
    linarith
  have h6 : (p : ℝ)⁻¹ ≤ (b : ℝ)⁻¹ := by gcongr; omega
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < k by positivity)
  unfold balanced
  change _ ≤
    (k : ℝ) *
    gowersNorm (k - 1) (fun x : ZMod p => ((indicator A x - α * indicator (Icc 1 N) x : ℝ) : ℂ))
  linarith only [h1, h2, h5, h6, hdiff]

private theorem crop {p N k L D : ℕ} [Fact p.Prime] (hp : 2 * N < p) (hL : 0 < L) (hD : 0 < D)
    {A : Finset ℕ} (hA : A ⊆ Icc 1 N) (h : ¬ HasProgression k A)
    (hbias : HasBias (p := p) N L D (balanced A N)) :
    ∃ M : ℕ, L ≤ M * D ∧ ∃ B : Finset ℕ, B ⊆ Icc 1 M ∧ ¬ HasProgression k B ∧
      ((A.card : ℝ) / N + (D : ℝ)⁻¹) * M ≤ B.card := by
  obtain ⟨x, q, hq, hq', hs⟩ := hbias
  let v (i : ℕ) := (x + (↑(i * q) : ZMod p)).val
  let S := (range L).filter fun i => v i ∈ Icc 1 N
  let T := (range L).filter fun i => v i ∈ A
  have he (C : Finset ℕ) : (∑ i ∈ range L, indicator C (x + (↑(i * q) : ZMod p))) =
      (((range L).filter fun i => v i ∈ C).card : ℝ) := by
    rw [card_filter, Nat.cast_sum]
    simp only [indicator, v, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  simp only [balanced, sum_sub_distrib, ← mul_sum, he] at hs
  change (L : ℝ) / D ≤ T.card - (A.card : ℝ) / N * S.card at hs
  have hTS : T ⊆ S := fun _ hi => mem_filter.mpr ⟨(mem_filter.mp hi).1, hA (mem_filter.mp hi).2⟩
  have ht := card_le_card hTS
  have hts : (T.card : ℝ) ≤ S.card := by exact_mod_cast ht
  have hpos : 0 < (L : ℝ) / D := by positivity
  have haux : 0 ≤ (A.card : ℝ) / N * S.card := by positivity
  have hne : S.Nonempty := card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp (by linarith))
  let a := S.min' hne
  let b := S.max' hne
  have ha : a ∈ S := min'_mem _ _
  have hb : b ∈ S := max'_mem _ _
  have hmin : ∀ i ∈ S, a ≤ i := fun i hi => min'_le _ _ hi
  have hmax : ∀ i ∈ S, i ≤ b := fun i hi => le_max' _ _ hi
  have hab := hmin _ hb
  have hbl : b < L := mem_range.mp (mem_filter.mp hb).1
  have hva : 1 ≤ v a ∧ v a ≤ N := mem_Icc.mp (mem_filter.mp ha).2
  have hvb : 1 ≤ v b ∧ v b ≤ N := mem_Icc.mp (mem_filter.mp hb).2
  have hv (i : ℕ) (hai : a ≤ i) (hi : i < L) : v i = v a + (i - a) * q := by
    have heq : (v a + (i - a) * q : ℕ) < p := by
      have hh := (Nat.mul_le_mul_right q (show i - a ≤ L by omega)).trans hq'
      omega
    rw [← ZMod.val_natCast_of_lt heq, Nat.cast_add]
    change (x + ↑(i * q)).val = (↑(x + (↑(a * q) : ZMod p)).val + ↑((i - a) * q) : ZMod p).val
    rw [ZMod.natCast_zmod_val, add_assoc, ← Nat.cast_add, ← Nat.add_mul, Nat.add_sub_of_le hai]
  have heS : S = Icc a b := by
    ext i
    constructor
    · exact fun hi => mem_Icc.mpr ⟨hmin i hi, hmax i hi⟩
    · intro hi
      obtain ⟨hai, hib⟩ := mem_Icc.mp hi
      refine mem_filter.mpr ⟨mem_range.mpr (by omega), mem_Icc.mpr ?_⟩
      have h1 := Nat.mul_le_mul_right q (Nat.sub_le_sub_right hib a)
      rw [hv i hai (by omega)]
      rw [hv b hab hbl] at hvb
      omega
  have hcard : S.card = b + 1 - a := by rw [heS, Nat.card_Icc]
  let B := T.image fun i => i + 1 - a
  have hinj : Set.InjOn (fun i => i + 1 - a) (↑T : Set ℕ) := by
    intro i hi j hj heq
    have := hmin i (hTS hi)
    have := hmin j (hTS hj)
    simp only at heq
    omega
  have hcB : B.card = T.card := card_image_of_injOn hinj
  refine ⟨S.card, ?_, B, ?_, ?_, ?_⟩
  · have h1 : (L : ℝ) / D ≤ S.card := by linarith
    exact_mod_cast (div_le_iff₀ (by positivity : (0 : ℝ) < D)).mp h1
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    have := hmin i (hTS hi)
    have := hmax i (hTS hi)
    rw [hcard, mem_Icc]; omega
  · rintro ⟨u, d, hd, hh⟩
    apply h
    refine ⟨v a + (u - 1) * q, d * q, by positivity, fun j hj => ?_⟩
    obtain ⟨i, hi, heq⟩ := mem_image.mp (hh j hj)
    have hai := hmin i (hTS hi)
    have hu : 1 ≤ u := by
      obtain ⟨w, hw, he⟩ := mem_image.mp (hh 0 (by omega))
      have := hmin w (hTS hw)
      simp only [zero_mul, add_zero] at he
      omega
    have he : i - a = u - 1 + j * d := by omega
    obtain ⟨hil, hvi⟩ := mem_filter.mp hi
    rw [hv i hai (mem_range.mp hil), he, add_mul] at hvi
    simpa [add_assoc, mul_assoc] using hvi
  · have hsl : (S.card : ℝ) ≤ L := by
      exact_mod_cast (card_le_card (filter_subset _ (range L))).trans_eq (card_range L)
    have hh := div_le_div_of_nonneg_right hsl (Nat.cast_nonneg D)
    rw [hcB, add_mul, inv_mul_eq_div]
    linarith

private lemma sum_bal {p N : ℕ} [NeZero p] {A : Finset ℕ} (hA : A ⊆ Icc 1 N) (hn : 0 < N)
    (hp : N < p) :
    (∑ x : ZMod p, balanced A N x) = 0 := by
  have hsum (C : Finset ℕ) (hc : C ⊆ Icc 1 N) : (∑ x : ZMod p, indicator C x) = C.card := by
    have he : (univ.filter fun x : ZMod p => x.val ∈ C).card = C.card := by
      apply card_bij (fun x _ => x.val)
      · exact fun _ h => (mem_filter.mp h).2
      · exact fun _ _ _ _ heq => ZMod.val_injective p heq
      · intro n hn
        have hlt := (mem_Icc.mp (hc hn)).2.trans_lt hp
        exact ⟨n, by simp [ZMod.val_natCast_of_lt hlt, hn], ZMod.val_natCast_of_lt hlt⟩
    rw [← he, card_filter, Nat.cast_sum]
    simp only [indicator, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  simp only [balanced, sum_sub_distrib, ← mul_sum, hsum A hA, hsum (Icc 1 N) (Subset.refl _)]
  rw [Nat.card_Icc, Nat.add_sub_cancel, div_mul_cancel₀ _ (by positivity), sub_self]

private lemma size_large {D : ℕ} (hd : 2 ≤ D) (n : ℕ) : D ≤ iterationSize D n := by
  have h1 : D ≤ 2 * D * (n + 1) := by nlinarith
  exact h1.trans ((Nat.lt_two_pow_self.le).trans Nat.lt_two_pow_self.le)

private lemma size_succ {D : ℕ} (hd : 2 ≤ D) (n : ℕ) :
    (iterationSize D n * D) ^ (2 ^ D : ℕ) ≤ iterationSize D (n + 1) := by
  have hs := size_large hd n
  calc
    _ ≤ (iterationSize D n * iterationSize D n) ^ (2 ^ D : ℕ) := by gcongr
    _ = 2 ^ (2 ^ (2 * D * (n + 1) + 1 + D) : ℕ) := by
      rw [← sq, ← pow_mul, iterationSize, ← pow_mul, pow_add _ _ D, pow_succ _ (2 * D * (n + 1)),
        ← mul_assoc]
    _ ≤ iterationSize D (n + 1) :=
      Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by nlinarith))

private theorem iterate {k t b D : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t) (hb : b = t ^ (16 * k))
    (hb' : 2 ≤ b) (hD : b ≤ D) (hi : LocalInverse k b D) (n : ℕ) {N : ℕ}
    (hN : iterationSize D n ≤ N) {A : Finset ℕ} (hA : A ⊆ Icc 1 N) (hd : (t : ℝ)⁻¹ * N ≤ A.card)
    (h : ¬ HasProgression k A) :
    (A.card : ℝ) / N + n * (D : ℝ)⁻¹ ≤ 1 := by
  have hd2 : 2 ≤ D := hb'.trans hD
  have hd0 : 0 < D := by omega
  induction n generalizing N A with
  | zero => simpa using basic_density hA
  | succ n ih =>
    have hDN := (size_large hd2 (n + 1)).trans hN
    have hn : 0 < N := by omega
    obtain ⟨p, hpr, hp, hp'⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
    let _ : Fact p.Prime := ⟨hpr⟩
    have hp4 : p ≤ 4 * N := by omega
    have hU := nonuniform hk ht hb (hD.trans hDN) hp hp4 hA hd h
    have hs := size_large hd2 n
    have hL : D ≤ iterationSize D n * D := by nlinarith
    have hv := hi p N (iterationSize D n * D) hp hp4 hL ((size_succ hd2 n).trans hN)
      _ (bal_bound hA) (by
        rw [Fintype.expect_eq_sum_div_card, sum_bal hA hn (by omega), zero_div]
        exact neg_nonpos.mpr (by positivity)) hU
    obtain ⟨M, hM, B, hB, hnB, hden⟩ := crop hp (hd0.trans_le hL) hd0 hA h hv
    have hM' : iterationSize D n ≤ M := Nat.le_of_mul_le_mul_right hM hd0
    have hm : 0 < M := hd0.trans_le (hs.trans hM')
    have hde : (t : ℝ)⁻¹ ≤ A.card / (N : ℝ) := (le_div_iff₀ (by positivity)).mpr hd
    have hde' := (le_div_iff₀ (by positivity : (0 : ℝ) < M)).mpr hden
    have hdeB : (t : ℝ)⁻¹ * M ≤ B.card := by
      rw [← le_div_iff₀ (by positivity : (0 : ℝ) < M)]
      exact hde.trans ((le_add_of_nonneg_right (by positivity)).trans hde')
    rw [Nat.cast_succ]
    linarith only [ih hM' hB hdeB hnB, hde']

private lemma exponent_le (k : ℕ) :
    2 * (16 * k) * 2 ^ (2 ^ (k + 7) : ℕ) * 4 ≤ 2 ^ (2 ^ (k + 9) : ℕ) := by
  have h : 128 * k ≤ 2 ^ (2 ^ (k + 7) : ℕ) := by
    refine le_trans ?_ (Nat.lt_two_pow_self (n := 2 ^ (k + 7))).le
    have := Nat.lt_two_pow_self (n := k)
    rw [pow_add]; omega
  calc
    _ = (128 * k) * 2 ^ (2 ^ (k + 7) : ℕ) := by ring
    _ ≤ 2 ^ (2 ^ (k + 7) : ℕ) * 2 ^ (2 ^ (k + 7) : ℕ) := Nat.mul_le_mul_right _ h
    _ = 2 ^ (2 ^ (k + 7) + 2 ^ (k + 7) : ℕ) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
      rw [show k + 9 = k + 7 + 2 by omega, pow_add 2 (k + 7)]; omega)

private lemma iterationSize_le {D N : ℕ} {x : ℝ} (hm : ((2 * D * (D + 1) : ℕ) : ℝ) ≤ x)
    (hN : (2 : ℝ) ^ ((2 : ℝ) ^ x) ≤ N) : iterationSize D D ≤ N := by
  refine (Nat.cast_le (α := ℝ)).mp (le_trans ?_ hN)
  unfold iterationSize
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat,
    ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hm)

private theorem initial {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) {k : ℕ} (hk : 2 ≤ k) {N : ℕ}
    (hN : (2 : ℝ) ^ ((2 : ℝ) ^ (δ⁻¹ ^ (2 ^ (2 ^ (k + 9)) : ℕ))) ≤ N) :
    ∃ t b D : ℕ, 2 ≤ t ∧ (t : ℝ)⁻¹ ≤ δ ∧ b = t ^ (16 * k) ∧ 2 ≤ b ∧ b ≤ D ∧
      D = tower (k + 7) b ∧ iterationSize D D ≤ N := by
  let u := δ⁻¹
  let t := ⌈u⌉₊
  have hu : 2 ≤ u := by
    unfold u
    rw [← one_div, le_div_iff₀ hδ]; linarith
  have hut : u ≤ (t : ℝ) := Nat.le_ceil u
  have ht : 2 ≤ t := by exact_mod_cast (hu.trans hut)
  have htu : (t : ℝ) ≤ u ^ 2 := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ u by linarith)
    unfold t; nlinarith
  have ht' : (t : ℝ)⁻¹ ≤ δ := by
    simpa [u] using one_div_le_one_div_of_le (show 0 < u by linarith) hut
  let b := t ^ (16 * k)
  have hb : 2 ≤ b := ht.trans (Nat.le_self_pow (by omega) _)
  have hd : b ≤ tower (k + 7) b := Nat.le_self_pow (by positivity) _
  refine ⟨t, b, _, ht, ht', rfl, hb, hd, rfl, iterationSize_le ?_ hN⟩
  have hs {D : ℕ} (hD : 2 ≤ D) : 2 * D * (D + 1) ≤ D ^ 4 := by
    have hh : 2 * (D + 1) ≤ D ^ 3 := by
      nlinarith [Nat.mul_le_mul_left D (show 4 ≤ D ^ 2 by nlinarith)]
    nlinarith [Nat.mul_le_mul_left D hh]
  calc
    _ ≤ ((tower (k + 7) b ^ 4 : ℕ) : ℝ) := Nat.cast_le.mpr (hs (hb.trans hd))
    _ = (((t : ℝ) ^ (16 * k)) ^ (2 ^ (2 ^ (k + 7) : ℕ))) ^ 4 := by
      simp only [tower, b, Nat.cast_pow]
    _ ≤ (((u ^ 2) ^ (16 * k)) ^ (2 ^ (2 ^ (k + 7) : ℕ))) ^ 4 := by gcongr
    _ = u ^ (2 * (16 * k) * 2 ^ (2 ^ (k + 7) : ℕ) * 4) := by simp only [← pow_mul]
    _ ≤ _ := pow_le_pow_right₀ (by linarith : 1 ≤ u) (exponent_le k)

private theorem reduce {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) {k : ℕ} (hk : 0 < k)
    (hI : 2 ≤ k → ∀ b : ℕ, 2 ≤ b → LocalInverse k b (tower (k + 7) b)) {N : ℕ}
    (hN : (2 : ℝ) ^ ((2 : ℝ) ^ (δ⁻¹ ^ (2 ^ (2 ^ (k + 9)) : ℕ))) ≤ N) {A : Finset ℕ}
    (hA : A ⊆ Icc 1 N) (hdens : δ * N ≤ A.card) : HasProgression k A := by
  have hn : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN
  have ha := (mul_pos hδ hn).trans_le hdens
  by_cases hk' : 2 ≤ k
  · obtain ⟨t, b, D, ht, ht', hb, hb', hd, rfl, hsize⟩ := initial hδ hδ' hk' hN
    by_contra h
    have hbad := iterate hk' ht hb hb' hd (hI hk' b hb') _ hsize hA
      ((mul_le_mul_of_nonneg_right ht' hn.le).trans hdens) h
    have hd0 : (0 : ℝ) < tower (k + 7) b := by exact_mod_cast (show 0 < tower (k + 7) b by omega)
    rw [mul_inv_cancel₀ hd0.ne'] at hbad
    linarith [div_pos ha hn]
  · obtain ⟨a, ha⟩ := card_pos.mp (Nat.cast_pos.mp ha)
    refine ⟨a, 1, by decide, fun i hi => ?_⟩
    simpa [show i = 0 by omega] using ha

/-- **Gowers's bound for Szemerédi's theorem.** Let `0 < δ ≤ 1/2`, let `k` be a positive integer
and let `N ≥ 2^(2^((1/δ)^(2^(2^(k+9)))))`. Then every subset of `{1, …, N}` of size at least
`δN` contains an arithmetic progression of length `k`: Theorem 18.6 of Gowers [G01], whose
bound `2 ↑ 2 ↑ δ⁻¹ ↑ 2 ↑ 2 ↑ (k + 9)` is right-associated. Progressions have nonzero common
difference here; Gowers's Corollary 3.6 counts exactly such "genuine" progressions. The
qualitative statement is `MathlibExt.Combinatorics.Additive.SzemerediWanted.szemeredi`. -/
public theorem szemeredi_gowers_bound (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (k : ℕ)
    (hk : 0 < k) (N : ℕ)
    (hN : (2 : ℝ) ^ ((2 : ℝ) ^ (δ⁻¹ ^ (2 ^ (2 ^ (k + 9)) : ℕ))) ≤ N)
    (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N) (hdens : δ * N ≤ A.card) :
    ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a + i * d ∈ A :=
  reduce hδ hδ' hk (fun hk b hb =>
    localInverse_of_tensorRecurrence (fun d b _ hb => tensorRecurrence d b hb) k b hk hb)
    hN hA hdens

end MathlibExt.Combinatorics.Additive.GowersUniformityWanted
