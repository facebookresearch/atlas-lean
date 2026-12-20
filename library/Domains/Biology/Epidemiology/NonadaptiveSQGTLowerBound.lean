/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Combinatorics.SetFamily.FourFunctions

/-!
# Lower bound for nonadaptive semi-quantitative group testing

`WantedExt.Biology.NonadaptiveSQGTLowerBoundWanted.outcomes` records capped pool counts.
`WantedExt.Biology.NonadaptiveSQGTLowerBoundWanted.errorProbability` measures whole-vector
reconstruction error with an independent finite seed.

## Main results

* `WantedExt.Biology.NonadaptiveSQGTLowerBoundWanted.nonadaptive_test_lower_bound`:
  there exists a positive error threshold `ε`, depending only on `m` and `p` and uniform over
  population sizes, test counts, pools, decoders and independent finite seeds distributed by
  a probability measure `μ` on `Fin r`, such that
  `errorProbability m p μ pools decode < ε` implies `n ≤ m * t` whenever `m ≥ 1` and `0 < p < 1`.

## References

A. Nambiar, C. Pan, V. Rana and M. Cheraghchi,
"Semi-quantitative group testing for efficient and accurate qPCR screening of pathogens
with a wide range of loads", BMC Bioinformatics 25(1) (2024), 195,
Supplementary Information, Theorem 1 (nonadaptive probabilistic SQGT lower bound),
https://doi.org/10.1186/s12859-024-05798-3 (preprint arXiv:2307.16352).
-/

@[expose] public section

namespace WantedExt.Biology.NonadaptiveSQGTLowerBoundWanted

open MeasureTheory ProbabilityTheory
open scoped unitInterval BigOperators

/-- The outcomes of fixed pools, with `m` representing at least `m` infections. -/
def outcomes {n t : ℕ} (m : ℕ) (pools : Fin t → Finset (Fin n))
    (infected : Fin n → Bool) : Fin t → Fin (m + 1) :=
  fun j => ⟨min ((pools j).filter (fun i => infected i = true)).card m,
    Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

/-- Whole-vector reconstruction error under independent Bernoulli(`p`) infections.
The finite random seed is independent of infections and selects all pools and the decoder
before any outcomes are observed. A one-point seed gives a deterministic scheme. -/
noncomputable def errorProbability {n t r : ℕ} (m : ℕ) (p : I) (μ : Measure (Fin r))
    (pools : Fin r → Fin t → Finset (Fin n))
    (decode : Fin r → (Fin t → Fin (m + 1)) → (Fin n → Bool)) : ℝ :=
  (μ.prod (Measure.pi fun _ : Fin n => bernoulliMeasure true false p)).real
    {z : Fin r × (Fin n → Bool) | decode z.1 (outcomes m (pools z.1) z.2) ≠ z.2}

private theorem exists_light_individual (n t m : ℕ) (hm : 1 ≤ m)
    (pools : Fin t → Finset (Fin n)) (hnt : m * t < n) :
    ∃ i : Fin n, (∑ j : Fin t, if i ∈ pools j then ((pools j).card : ℝ)⁻¹ else 0)
      < (m : ℝ)⁻¹ := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hsum : (∑ i : Fin n, ∑ j : Fin t,
      if i ∈ pools j then ((pools j).card : ℝ)⁻¹ else 0) ≤ t := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _j : Fin t, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        simp only [← Finset.sum_filter]
        have hfilter : Finset.univ.filter (fun i => i ∈ pools j) = pools j := by
          ext i
          simp
        rw [hfilter, Finset.sum_const, nsmul_eq_mul]
        by_cases hcard : (pools j).card = 0
        · simp [hcard]
        · simp [hcard]
      _ = t := by simp
  by_contra h
  push Not at h
  have hlow : (n : ℝ) * (m : ℝ)⁻¹ ≤ ∑ i : Fin n, ∑ j : Fin t,
      if i ∈ pools j then ((pools j).card : ℝ)⁻¹ else 0 := by
    simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h i)
  have hlt : (t : ℝ) < (n : ℝ) * (m : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv, lt_div_iff₀ hmpos]
    exact_mod_cast (by simpa [Nat.mul_comm] using hnt)
  linarith

private theorem outcomes_update_eq (n t m : ℕ) (pools : Fin t → Finset (Fin n))
    (x : Fin n → Bool) (i : Fin n)
    (h : ∀ j, i ∈ pools j →
      m ≤ ((pools j).erase i |>.filter (fun k => x k = true)).card) :
    outcomes m pools (Function.update x i false) =
      outcomes m pools (Function.update x i true) := by
  funext j
  apply Fin.ext
  change min ((pools j).filter (fun k => Function.update x i false k = true)).card m =
    min ((pools j).filter (fun k => Function.update x i true k = true)).card m
  by_cases hi : i ∈ pools j
  · have hs : ∀ b : Bool,
        m ≤ ((pools j).filter (fun k => Function.update x i b k = true)).card := by
      intro b
      apply (h j hi).trans
      apply Finset.card_le_card
      intro k hk
      obtain ⟨hk, hx⟩ := Finset.mem_filter.mp hk
      obtain ⟨hki, hkp⟩ := Finset.mem_erase.mp hk
      simp [Finset.mem_filter, hkp, Function.update_of_ne hki, hx]
    rw [Nat.min_eq_right (hs false), Nat.min_eq_right (hs true)]
  · congr 1
    apply congrArg Finset.card
    ext k
    by_cases hk : k ∈ pools j
    · have hki : k ≠ i := by intro e; subst k; exact hi hk
      simp [Finset.mem_filter, hk, Function.update_of_ne hki]
    · simp [Finset.mem_filter, hk]

private theorem bernoulli_weight (n : ℕ) (p : I) (x : Fin n → Bool) :
    (Measure.pi fun _ : Fin n => bernoulliMeasure true false p).real {x}
      = ∏ i : Fin n, if x i = true then (p : ℝ) else 1 - p := by
  rw [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Measure.real, bernoulliMeasure_real_apply _ (measurableSet_singleton _)]
  cases x i <;> simp

private theorem bernoulli_weight_sum (n : ℕ) (p : I) :
    (∑ x : Fin n → Bool, ∏ i : Fin n, if x i = true then (p : ℝ) else 1 - p) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) =>
    if b = true then (p : ℝ) else 1 - p)]
  simp

private theorem mul_pow_pred_le (a : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a < 1)
    (k : ℕ) : (k : ℝ) * a ^ (k - 1) ≤ (1 - a)⁻¹ := by
  have hsum : (k : ℝ) * a ^ (k - 1) ≤ ∑ i ∈ Finset.range k, a ^ i := by
    calc
      _ = ∑ _i ∈ Finset.range k, a ^ (k - 1) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        exact pow_le_pow_of_le_one ha₀ ha₁.le (Nat.le_pred_of_lt (Finset.mem_range.mp hi))
  apply hsum.trans
  simpa only [Finset.range_eq_Ico, pow_zero, one_div] using
    (geom_sum_Ico_le_of_lt_one (m := 0) (n := k) ha₀ ha₁)

private theorem log_lower_of_failure_bound (a c d b : ℝ) (k : ℕ)
    (ha₀ : 0 ≤ a) (ha₁ : a < 1) (hc : 0 < c)
    (hbc : b ≤ c) (hb : 0 < b) (hd : 0 ≤ d)
    (hc₁ : c ≤ 1) (hfail : 1 - c ≤ d * a ^ (k - 1)) :
    -(d / ((1 - a) * b)) ≤ (k : ℝ) * Real.log c := by
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hc)
  rw [Real.log_inv] at hlog
  have hgeom := mul_pow_pred_le a ha₀ ha₁ k
  have hk₀ : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hden : 0 < (1 - a) * b := mul_pos (sub_pos.mpr ha₁) hb
  have hlog'' : -Real.log c * c ≤ 1 - c := by
    have hh := mul_le_mul_of_nonneg_right hlog hc.le
    rw [sub_mul, inv_mul_cancel₀ hc.ne', one_mul] at hh
    linarith
  have hnonneg : 0 ≤ -Real.log c := by
    exact neg_nonneg.mpr (Real.log_nonpos hc.le hc₁)
  have hl : -Real.log c * b ≤ d * a ^ (k - 1) :=
    (mul_le_mul_of_nonneg_left hbc hnonneg).trans (hlog''.trans hfail)
  have hlk := mul_le_mul_of_nonneg_left hl hk₀
  have hgeom' : (k : ℝ) * a ^ (k - 1) * (1 - a) ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right hgeom (sub_nonneg.mpr ha₁.le)
    rw [inv_mul_cancel₀ (sub_pos.mpr ha₁).ne'] at hh
    exact hh
  have hlk' := mul_le_mul_of_nonneg_right hlk (sub_nonneg.mpr ha₁.le)
  have htail' := mul_le_mul_of_nonneg_left hgeom' hd
  have hh : -(k : ℝ) * Real.log c * ((1 - a) * b) ≤ d := by
    nlinarith [hlk', htail']
  have hh' := (le_div_iff₀ hden).mpr hh
  linarith

private theorem pool_product_sum (n : ℕ) (p : I) (s : Finset (Fin n)) (a b : ℝ) :
    (∑ x : Fin n → Bool,
      (∏ i : Fin n, if x i = true then (p : ℝ) else 1 - p) *
        ∏ i ∈ s, if x i = true then a else b) =
      ((p : ℝ) * a + (1 - p) * b) ^ s.card := by
  have hprod : ∀ x : Fin n → Bool,
      (∏ i : Fin n, if x i = true then (p : ℝ) else 1 - p) *
        (∏ i ∈ s, if x i = true then a else b) =
      ∏ i : Fin n, (if x i = true then (p : ℝ) else 1 - p) *
        (if i ∈ s then (if x i = true then a else b) else 1) := by
    intro x
    rw [Finset.prod_mul_distrib]
    congr 1
    simp
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (i : Fin n) (z : Bool) =>
    (if z = true then (p : ℝ) else 1 - p) *
      (if i ∈ s then (if z = true then a else b) else 1))]
  have hcoord : ∀ i : Fin n,
      (∑ z : Bool, (if z = true then (p : ℝ) else 1 - p) *
        (if i ∈ s then (if z = true then a else b) else 1)) =
      if i ∈ s then (p : ℝ) * a + (1 - p) * b else 1 := by
    intro i
    by_cases hi : i ∈ s <;> simp [hi]
  simp_rw [hcoord]
  simp

private theorem pool_success_bound (n m : ℕ) (p : I) (s : Finset (Fin n))
    (hms : m ≤ s.card) :
    (p : ℝ) ^ m ≤ ∑ x : Fin n → Bool,
      (∏ i : Fin n, if x i = true then (p : ℝ) else 1 - p) *
        (if m ≤ (s.filter (fun i => x i = true)).card then 1 else 0) := by
  classical
  obtain ⟨u, hus, hu⟩ := Finset.exists_subset_card_eq hms
  have hprod : ∀ x : Fin n → Bool,
      (∏ i ∈ u, if x i = true then (1 : ℝ) else 0) ≤
        if m ≤ (s.filter (fun i => x i = true)).card then 1 else 0 := by
    intro x
    rw [Finset.prod_boole]
    split
    · rename_i hx
      have hcount : m ≤ (s.filter (fun i => x i = true)).card := by
        rw [← hu]
        apply Finset.card_le_card
        intro i hi
        exact Finset.mem_filter.mpr ⟨hus hi, hx i hi⟩
      rw [ite_eq_left hcount]
    · split <;> simp
  calc
    _ = ∑ x : Fin n → Bool,
        (∏ i : Fin n, if x i = true then (p : ℝ) else 1 - p) *
          ∏ i ∈ u, if x i = true then (1 : ℝ) else 0 := by
      rw [pool_product_sum]
      simp [hu]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left (hprod x)
      apply Finset.prod_nonneg
      intro i _
      split
      · exact p.2.1
      · exact sub_nonneg.mpr p.2.2

private theorem pool_failure_bound (n m : ℕ) (p : I) (s : Finset (Fin n)) :
    1 - (∑ x : Fin n → Bool,
      (∏ i : Fin n, if x i = true then (p : ℝ) else 1 - p) *
        (if m ≤ (s.filter (fun i => x i = true)).card then 1 else 0)) ≤
      2 ^ m * (1 - (p : ℝ) / 2) ^ s.card := by
  classical
  have hprod : ∀ x : Fin n → Bool,
      (if m ≤ (s.filter (fun i => x i = true)).card then (0 : ℝ) else 1) ≤
        2 ^ m * ∏ i ∈ s, if x i = true then (1 / 2 : ℝ) else 1 := by
    intro x
    have heq : (∏ i ∈ s, if x i = true then (1 / 2 : ℝ) else 1) =
        (1 / 2 : ℝ) ^ (s.filter (fun i => x i = true)).card := by
      simp [Finset.prod_ite]
    rw [heq]
    split
    · positivity
    · rename_i hx
      have hpow := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1) (Nat.le_of_lt (Nat.lt_of_not_ge hx))
      have hh := mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ 2 ^ m)
      have htwo : (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m = 1 := by
        rw [← mul_pow]
        norm_num
      rw [htwo] at hh
      exact hh
  have hsum := bernoulli_weight_sum n p
  calc
    _ = ∑ x : Fin n → Bool,
        (∏ i : Fin n, if x i = true then (p : ℝ) else 1 - p) *
          (if m ≤ (s.filter (fun i => x i = true)).card then (0 : ℝ) else 1) := by
      rw [← hsum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro x _
      split <;> simp_all
    _ ≤ ∑ x : Fin n → Bool,
        (∏ i : Fin n, if x i = true then (p : ℝ) else 1 - p) *
          (2 ^ m * ∏ i ∈ s, if x i = true then (1 / 2 : ℝ) else 1) := by
      apply Finset.sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left (hprod x)
      apply Finset.prod_nonneg
      intro i _
      split
      · exact p.2.1
      · exact sub_nonneg.mpr p.2.2
    _ = _ := by
      have heq : ∀ x : Fin n → Bool,
          (∏ i : Fin n, if x i = true then (p : ℝ) else 1 - p) *
            (2 ^ m * ∏ i ∈ s, if x i = true then (1 / 2 : ℝ) else 1) =
          2 ^ m * ((∏ i : Fin n, if x i = true then (p : ℝ) else 1 - p) *
            ∏ i ∈ s, if x i = true then (1 / 2 : ℝ) else 1) := by
        intro x
        ring
      simp_rw [heq]
      rw [← Finset.mul_sum, pool_product_sum]
      congr 2
      ring

private theorem masking_product_bound (n t m : ℕ) (p : I)
    (pools : Fin t → Finset (Fin n)) (i : Fin n) :
    (∏ j : Fin t, ∑ x : Fin n → Bool,
      (∏ k : Fin n, if x k = true then (p : ℝ) else 1 - p) *
        (if i ∈ pools j → m ≤ ((pools j).erase i |>.filter (fun k => x k = true)).card
          then 1 else 0)) ≤
    ∑ x : Fin n → Bool,
      (∏ k : Fin n, if x k = true then (p : ℝ) else 1 - p) *
        (if ∀ j, i ∈ pools j → m ≤ ((pools j).erase i |>.filter (fun k => x k = true)).card
          then 1 else 0) := by
  classical
  let w : (Fin n → Bool) → ℝ := fun x =>
    ∏ k : Fin n, if x k = true then (p : ℝ) else 1 - p
  let f : Fin t → (Fin n → Bool) → ℝ := fun j x =>
    if i ∈ pools j → m ≤ ((pools j).erase i |>.filter (fun k => x k = true)).card
      then 1 else 0
  have hw₀ : 0 ≤ w := by
    intro x
    apply Finset.prod_nonneg
    intro k _
    split
    · exact p.2.1
    · exact sub_nonneg.mpr p.2.2
  have hw : ∑ x, w x = 1 := bernoulli_weight_sum n p
  have hlattice : ∀ x y, w x * w y ≤ w (x ⊓ y) * w (x ⊔ y) := by
    intro x y
    apply le_of_eq
    dsimp [w]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro k _
    change ((if x k = true then (p : ℝ) else 1 - p) *
      (if y k = true then (p : ℝ) else 1 - p)) =
      (if (x k ⊓ y k) = true then (p : ℝ) else 1 - p) *
        (if (x k ⊔ y k) = true then (p : ℝ) else 1 - p)
    rcases le_total (x k) (y k) with h | h
    · rw [inf_eq_left.mpr h, sup_eq_right.mpr h]
    · rw [inf_eq_right.mpr h, sup_eq_left.mpr h, mul_comm]
  have hf₀ : ∀ j, 0 ≤ f j := by
    intro j x
    dsimp [f]
    split <;> positivity
  have hf : ∀ j, Monotone (f j) := by
    intro j x y hxy
    dsimp [f]
    split
    · rename_i hx
      have hy : i ∈ pools j →
          m ≤ ((pools j).erase i |>.filter (fun k => y k = true)).card := by
        intro hi
        apply (hx hi).trans
        apply Finset.card_le_card
        intro k hk
        obtain ⟨hk, htrue⟩ := Finset.mem_filter.mp hk
        apply Finset.mem_filter.mpr
        refine ⟨hk, ?_⟩
        have h := hxy k
        exact (Bool.le_iff_imp.mp h) htrue
      rw [ite_eq_left hy]
    · split <;> positivity
  have hprod : ∀ s : Finset (Fin t),
      (∏ j ∈ s, ∑ x, w x * f j x) ≤ ∑ x, w x * ∏ j ∈ s, f j x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [hw]
    | @insert j s hjs ih =>
      have hg₀ : 0 ≤ fun x => ∏ k ∈ s, f k x := by
        intro x
        exact Finset.prod_nonneg (fun k _ => hf₀ k x)
      have hg : Monotone (fun x => ∏ k ∈ s, f k x) := by
        intro x y hxy
        exact Finset.prod_le_prod₀ (fun k _ => hf₀ k x) (fun k _ => hf k hxy)
      have h := fkg (f j) (fun x => ∏ k ∈ s, f k x) w hw₀ (hf₀ j) hg₀
        (hf j) hg hlattice
      rw [hw, one_mul] at h
      rw [Finset.prod_insert hjs]
      apply (mul_le_mul_of_nonneg_left ih
        (Finset.sum_nonneg (fun x _ => mul_nonneg (hw₀ x) (hf₀ j x)))).trans
      simpa only [Finset.prod_insert hjs] using h
  have h := hprod Finset.univ
  simpa [w, f, Finset.prod_boole] using h

private theorem light_pool_card (n t m : ℕ)
    (pools : Fin t → Finset (Fin n)) (i : Fin n)
    (hi : (∑ j : Fin t, if i ∈ pools j then ((pools j).card : ℝ)⁻¹ else 0)
      < (m : ℝ)⁻¹) (j : Fin t) (hij : i ∈ pools j) : m < (pools j).card := by
  have hc : 0 < (pools j).card := Finset.card_pos.mpr ⟨i, hij⟩
  have hsingle : ((pools j).card : ℝ)⁻¹ < (m : ℝ)⁻¹ := by
    have h := Finset.single_le_sum
      (f := fun j : Fin t => if i ∈ pools j then ((pools j).card : ℝ)⁻¹ else 0)
      (fun j _ => by split <;> positivity) (Finset.mem_univ j)
    have hh : ((pools j).card : ℝ)⁻¹ ≤ ∑ j : Fin t,
        if i ∈ pools j then ((pools j).card : ℝ)⁻¹ else 0 := by
      simpa only [ite_eq_left hij] using h
    exact hh.trans_lt hi
  by_contra h
  have hle : (pools j).card ≤ m := Nat.le_of_not_gt h
  have hc' : (0 : ℝ) < (pools j).card := by exact_mod_cast hc
  have hle' : ((pools j).card : ℝ) ≤ m := by exact_mod_cast hle
  have hinv := one_div_le_one_div_of_le hc' hle'
  rw [one_div, one_div] at hinv
  exact not_lt_of_ge hinv hsingle

private theorem pool_log_bound (n m : ℕ) (p : I) (hp₀ : 0 < (p : ℝ))
    (s : Finset (Fin n)) (hms : m ≤ s.card) (q : ℝ)
    (hq : q = ∑ x : Fin n → Bool,
      (∏ i : Fin n, if x i = true then (p : ℝ) else 1 - p) *
        (if m ≤ (s.filter (fun i => x i = true)).card then 1 else 0)) :
    -(2 ^ (m + 1) / (p : ℝ) ^ (m + 1)) ≤ (s.card + 1 : ℕ) * Real.log q := by
  have hqc : (p : ℝ) ^ m ≤ q := by rw [hq]; exact pool_success_bound n m p s hms
  have hq₀ : 0 < q := (pow_pos hp₀ m).trans_le hqc
  have hq₁ : q ≤ 1 := by
    rw [hq]
    apply le_trans (b := ∑ x : Fin n → Bool,
      ∏ i : Fin n, if x i = true then (p : ℝ) else 1 - p)
    rotate_left
    · exact (bernoulli_weight_sum n p).le
    apply Finset.sum_le_sum
    intro x _
    have hw₀ : 0 ≤ ∏ i : Fin n, if x i = true then (p : ℝ) else 1 - p := by
      apply Finset.prod_nonneg
      intro i _
      split
      · exact p.2.1
      · exact sub_nonneg.mpr p.2.2
    split <;> simp [hw₀]
  have hfail : 1 - q ≤ 2 ^ m * (1 - (p : ℝ) / 2) ^ s.card := by
    rw [hq]
    exact pool_failure_bound n m p s
  have ha₀ : 0 ≤ 1 - (p : ℝ) / 2 := by linarith [p.2.2]
  have ha₁ : 1 - (p : ℝ) / 2 < 1 := by linarith
  have hlog := log_lower_of_failure_bound (1 - (p : ℝ) / 2) q (2 ^ m)
    ((p : ℝ) ^ m) (s.card + 1) ha₀ ha₁ hq₀ hqc (pow_pos hp₀ m)
    (by positivity) hq₁ (by simpa using hfail)
  have heq : (2 : ℝ) ^ m / ((1 - (1 - (p : ℝ) / 2)) * (p : ℝ) ^ m) =
      2 ^ (m + 1) / (p : ℝ) ^ (m + 1) := by
    rw [pow_succ, pow_succ]
    field_simp [hp₀.ne']
    ring
  rwa [heq] at hlog

private theorem masking_probability_lower_bound (n t m : ℕ) (hm : 1 ≤ m)
    (p : I) (hp₀ : 0 < (p : ℝ)) (pools : Fin t → Finset (Fin n)) (i : Fin n)
    (hi : (∑ j : Fin t, if i ∈ pools j then ((pools j).card : ℝ)⁻¹ else 0)
      < (m : ℝ)⁻¹) :
    Real.exp (-(2 ^ (m + 1) / (p : ℝ) ^ (m + 1)) / m) ≤
    ∑ x : Fin n → Bool,
      (∏ k : Fin n, if x k = true then (p : ℝ) else 1 - p) *
        (if ∀ j, i ∈ pools j → m ≤ ((pools j).erase i |>.filter (fun k => x k = true)).card
          then 1 else 0) := by
  classical
  let C : ℝ := 2 ^ (m + 1) / (p : ℝ) ^ (m + 1)
  let q : Fin t → ℝ := fun j => ∑ x : Fin n → Bool,
    (∏ k : Fin n, if x k = true then (p : ℝ) else 1 - p) *
      (if i ∈ pools j → m ≤ ((pools j).erase i |>.filter (fun k => x k = true)).card
        then 1 else 0)
  have hq : ∀ j, 0 < q j ∧
      -C * (if i ∈ pools j then ((pools j).card : ℝ)⁻¹ else 0) ≤ Real.log (q j) := by
    intro j
    by_cases hij : i ∈ pools j
    · have hcard := light_pool_card n t m pools i hi j hij
      have hms : m ≤ ((pools j).erase i).card := by
        rw [Finset.card_erase_of_mem hij]
        exact Nat.le_pred_of_lt hcard
      have hqeq : q j = ∑ x : Fin n → Bool,
          (∏ k : Fin n, if x k = true then (p : ℝ) else 1 - p) *
            (if m ≤ ((pools j).erase i |>.filter (fun k => x k = true)).card
              then 1 else 0) := by simp only [q, hij, true_implies]
      have hqc : (p : ℝ) ^ m ≤ q j := by
        rw [hqeq]
        exact pool_success_bound n m p ((pools j).erase i) hms
      refine ⟨(pow_pos hp₀ m).trans_le hqc, ?_⟩
      have hlog := pool_log_bound n m p hp₀ ((pools j).erase i) hms (q j) hqeq
      have hcard₀ : 0 < (pools j).card := lt_of_lt_of_le (by omega : 0 < m) hcard.le
      have hcardeq : ((pools j).erase i).card + 1 = (pools j).card := by
        rw [Finset.card_erase_of_mem hij]
        exact Nat.sub_add_cancel hcard₀
      rw [hcardeq] at hlog
      have hcard₀' : (0 : ℝ) < (pools j).card := by exact_mod_cast hcard₀
      have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hcard₀'.le)
      rw [← mul_assoc, inv_mul_cancel₀ hcard₀'.ne', one_mul] at hmul
      simpa only [C, ite_eq_left hij, mul_comm] using hmul
    · have hqeq : q j = 1 := by simp [q, hij, bernoulli_weight_sum]
      simp [hqeq, hij]
  have hsum : -C * (m : ℝ)⁻¹ ≤ ∑ j : Fin t, Real.log (q j) := by
    have hC : 0 ≤ C := by dsimp [C]; positivity
    calc
      _ ≤ -C * (∑ j : Fin t, if i ∈ pools j then ((pools j).card : ℝ)⁻¹ else 0) :=
        mul_le_mul_of_nonpos_left hi.le (neg_nonpos.mpr hC)
      _ = ∑ j : Fin t,
          -C * (if i ∈ pools j then ((pools j).card : ℝ)⁻¹ else 0) := Finset.mul_sum _ _ _
      _ ≤ _ := Finset.sum_le_sum (fun j _ => (hq j).2)
  calc
    _ ≤ Real.exp (∑ j : Fin t, Real.log (q j)) := by
      apply Real.exp_le_exp.mpr
      simpa only [C, div_eq_mul_inv] using hsum
    _ = ∏ j : Fin t, q j := by
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl (fun j _ => Real.exp_log (hq j).1)
    _ ≤ _ := masking_product_bound n t m p pools i


private def flipAt (n : ℕ) (i : Fin n) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun x := Function.update x i (Bool.not (x i))
  invFun x := Function.update x i (Bool.not (x i))
  left_inv x := by
    funext k
    by_cases hk : k = i
    · subst k; simp
    · simp [Function.update_of_ne hk]
  right_inv x := by
    funext k
    by_cases hk : k = i
    · subst k; simp
    · simp [Function.update_of_ne hk]

private theorem flip_weight_lower_bound (n : ℕ) (p : I) (i : Fin n) (x : Fin n → Bool) :
    min (p : ℝ) (1 - p) * (∏ k : Fin n, if x k = true then (p : ℝ) else 1 - p) ≤
      ∏ k : Fin n, if flipAt n i x k = true then (p : ℝ) else 1 - p := by
  let v : ℝ := ∏ k ∈ Finset.univ.erase i, if x k = true then (p : ℝ) else 1 - p
  have hv : 0 ≤ v := by
    apply Finset.prod_nonneg
    intro k _
    split
    · exact p.2.1
    · exact sub_nonneg.mpr p.2.2
  have hrest : (∏ k ∈ Finset.univ.erase i,
      if flipAt n i x k = true then (p : ℝ) else 1 - p) = v := by
    apply Finset.prod_congr rfl
    intro k hk
    have hki := (Finset.mem_erase.mp hk).1
    simp [flipAt, Function.update_of_ne hki]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), hrest]
  have hflipval : flipAt n i x i = Bool.not (x i) := by
    simp [flipAt]
  rw [hflipval]
  change min (p : ℝ) (1 - p) * (v * (if x i = true then (p : ℝ) else 1 - p)) ≤
    v * (if Bool.not (x i) = true then (p : ℝ) else 1 - p)
  have hc₀ : 0 ≤ min (p : ℝ) (1 - p) := le_min p.2.1 (sub_nonneg.mpr p.2.2)
  have hcp := min_le_left (p : ℝ) (1 - p)
  have hcq := min_le_right (p : ℝ) (1 - p)
  have hc₁ : min (p : ℝ) (1 - p) ≤ 1 := hcp.trans p.2.2
  have hq₀ : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have hq₁ : 1 - (p : ℝ) ≤ 1 := by linarith [p.2.1]
  have hpbound := mul_le_mul_of_nonneg_left p.2.2 hc₀
  have hqbound := mul_le_mul_of_nonneg_left hq₁ hc₀
  have hcoord : min (p : ℝ) (1 - p) * (if x i = true then (p : ℝ) else 1 - p) ≤
      if Bool.not (x i) = true then (p : ℝ) else 1 - p := by
    cases x i <;> simp <;> linarith
  have hh := mul_le_mul_of_nonneg_left hcoord hv
  simpa only [mul_left_comm] using hh

private theorem deterministic_error_lower_bound (n t m : ℕ) (hm : 1 ≤ m)
    (p : I) (hp₀ : 0 < (p : ℝ))
    (pools : Fin t → Finset (Fin n))
    (decode : (Fin t → Fin (m + 1)) → (Fin n → Bool)) (i : Fin n)
    (hi : (∑ j : Fin t, if i ∈ pools j then ((pools j).card : ℝ)⁻¹ else 0)
      < (m : ℝ)⁻¹) :
    min (p : ℝ) (1 - p) * Real.exp (-(2 ^ (m + 1) / (p : ℝ) ^ (m + 1)) / m) / 2 ≤
      ∑ x : Fin n → Bool,
        (∏ k : Fin n, if x k = true then (p : ℝ) else 1 - p) *
          (if decode (outcomes m pools x) ≠ x then 1 else 0) := by
  classical
  let w : (Fin n → Bool) → ℝ := fun x =>
    ∏ k : Fin n, if x k = true then (p : ℝ) else 1 - p
  let e : (Fin n → Bool) → ℝ := fun x => if decode (outcomes m pools x) ≠ x then 1 else 0
  let mask : (Fin n → Bool) → ℝ := fun x =>
    if ∀ j, i ∈ pools j → m ≤ ((pools j).erase i |>.filter (fun k => x k = true)).card
      then 1 else 0
  let c : ℝ := min (p : ℝ) (1 - p)
  have hc₀ : 0 ≤ c := le_min p.2.1 (sub_nonneg.mpr p.2.2)
  have hc₁ : c ≤ 1 := (min_le_left _ _).trans p.2.2
  have hw₀ : ∀ x, 0 ≤ w x := by
    intro x
    apply Finset.prod_nonneg
    intro k _
    split
    · exact p.2.1
    · exact sub_nonneg.mpr p.2.2
  have he₀ : ∀ x, 0 ≤ e x := by intro x; dsimp [e]; split <;> positivity
  have hpoint : ∀ x, c * (w x * mask x) ≤ w x * e x + w (flipAt n i x) * e (flipAt n i x) := by
    intro x
    by_cases hmask : ∀ j, i ∈ pools j →
        m ≤ ((pools j).erase i |>.filter (fun k => x k = true)).card
    · have hcollision := outcomes_update_eq n t m pools x i hmask
      have hcommon : ∀ b : Bool, outcomes m pools (Function.update x i b) =
          outcomes m pools (Function.update x i false) := by
        intro b
        cases b
        · rfl
        · exact hcollision.symm
      have hxcommon := hcommon (x i)
      rw [Function.update_eq_self] at hxcommon
      have hflipcommon := hcommon (Bool.not (x i))
      have hsame : outcomes m pools x = outcomes m pools (flipAt n i x) :=
        hxcommon.trans hflipcommon.symm
      have hne : flipAt n i x ≠ x := by
        intro h
        have hh := congrFun h i
        change Function.update x i (Bool.not (x i)) i = x i at hh
        simp only [Function.update_self] at hh
        cases hx : x i <;> simp_all
      by_cases hex : decode (outcomes m pools x) ≠ x
      · have hce : c * w x ≤ w x := by nlinarith [hw₀ x]
        have hfe := mul_nonneg (hw₀ (flipAt n i x)) (he₀ (flipAt n i x))
        simpa only [mask, e, ite_eq_left hmask, ite_eq_left hex, mul_one] using
          hce.trans (le_add_of_nonneg_right hfe)
      · have hcorrect : decode (outcomes m pools x) = x := not_ne_iff.mp hex
        have hbad : decode (outcomes m pools (flipAt n i x)) ≠ flipAt n i x := by
          intro h
          rw [← hsame, hcorrect] at h
          exact hne h.symm
        simpa only [mask, e, ite_eq_left hmask, ite_eq_right hex, ite_eq_left hbad,
          mul_one, mul_zero, zero_add] using flip_weight_lower_bound n p i x
    · have hsum₀ := add_nonneg (mul_nonneg (hw₀ x) (he₀ x))
        (mul_nonneg (hw₀ (flipAt n i x)) (he₀ (flipAt n i x)))
      simpa only [mask, ite_eq_right hmask, mul_zero] using hsum₀
  have hsum := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hpoint x)
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  have hflip := (flipAt n i).sum_comp (fun x => w x * e x)
  rw [hflip] at hsum
  have hmask := masking_probability_lower_bound n t m hm p hp₀ pools i hi
  have hh := mul_le_mul_of_nonneg_left hmask hc₀
  change c * Real.exp (-(2 ^ (m + 1) / (p : ℝ) ^ (m + 1)) / m) ≤
    c * (∑ x : Fin n → Bool, w x * mask x) at hh
  change c * Real.exp (-(2 ^ (m + 1) / (p : ℝ) ^ (m + 1)) / m) / 2 ≤
    ∑ x : Fin n → Bool, w x * e x
  linarith

private theorem randomized_error_sum (n t r m : ℕ) (p : I) (μ : Measure (Fin r))
    (hμ : IsProbabilityMeasure μ) (pools : Fin r → Fin t → Finset (Fin n))
    (decode : Fin r → (Fin t → Fin (m + 1)) → (Fin n → Bool)) :
    errorProbability m p μ pools decode = ∑ s : Fin r, μ.real {s} *
      ∑ x : Fin n → Bool,
        (∏ k : Fin n, if x k = true then (p : ℝ) else 1 - p) *
          (if decode s (outcomes m (pools s) x) ≠ x then 1 else 0) := by
  classical
  let := hμ
  have hset : {z : Fin r × (Fin n → Bool) |
      decode z.1 (outcomes m (pools z.1) z.2) ≠ z.2} =
      ↑(Finset.univ.filter (fun z : Fin r × (Fin n → Bool) =>
        decode z.1 (outcomes m (pools z.1) z.2) ≠ z.2)) := by
    ext z
    simp
  unfold errorProbability
  rw [hset, ← sum_measureReal_singleton, Finset.sum_filter]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  have hsingleton : ({(s, x)} : Set (Fin r × (Fin n → Bool))) = {s} ×ˢ {x} := by
    ext z
    simp [Prod.ext_iff]
  rw [hsingleton, measureReal_prod_prod]
  rw [bernoulli_weight]
  split <;> simp_all

/-- For every saturation level `m ≥ 1` and constant infection probability `p ∈ (0,1)`,
there is a positive error threshold depending only on `m` and `p` such that every
nonadaptive semi-quantitative group testing scheme below this threshold uses at least
`n / m` tests. The conclusion `n ≤ m * t` expresses this bound without rounded division.
The threshold is uniform over population sizes, test counts, pools and decoders.
Independent finite randomization is allowed; deterministic schemes use a one-point seed.
All pool families and decoder tables are finite, so any independent randomization can be
represented by a distribution over finitely many such tables.

Source: A. Nambiar, C. Pan, V. Rana and M. Cheraghchi,
"Semi-quantitative group testing for efficient and accurate qPCR screening of pathogens
with a wide range of loads", BMC Bioinformatics 25(1) (2024), 195,
Supplementary Information, Theorem 1 (nonadaptive probabilistic SQGT lower bound),
https://doi.org/10.1186/s12859-024-05798-3 (preprint arXiv:2307.16352). -/
public theorem nonadaptive_test_lower_bound (m : ℕ) (hm : 1 ≤ m) (p : I)
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (n t r : ℕ) (μ : Measure (Fin r)) (hμ : IsProbabilityMeasure μ)
        (pools : Fin r → Fin t → Finset (Fin n))
        (decode : Fin r → (Fin t → Fin (m + 1)) → (Fin n → Bool))
        (herror : errorProbability m p μ pools decode < ε), n ≤ m * t
    := by
  classical
  let ε : ℝ := min (p : ℝ) (1 - p) *
    Real.exp (-(2 ^ (m + 1) / (p : ℝ) ^ (m + 1)) / m) / 2
  have hε : 0 < ε := by
    dsimp [ε]
    exact div_pos (mul_pos (lt_min hp₀ (sub_pos.mpr hp₁)) (Real.exp_pos _))
      (by norm_num)
  refine ⟨ε, hε, ?_⟩
  intro n t r μ hμ pools decode herror
  by_contra hnt
  have hnt' : m * t < n := Nat.lt_of_not_ge hnt
  have hdet : ∀ s : Fin r, ε ≤ ∑ x : Fin n → Bool,
      (∏ k : Fin n, if x k = true then (p : ℝ) else 1 - p) *
        (if decode s (outcomes m (pools s) x) ≠ x then 1 else 0) := by
    intro s
    obtain ⟨i, hi⟩ := exists_light_individual n t m hm (pools s) hnt'
    exact deterministic_error_lower_bound n t m hm p hp₀ (pools s) (decode s) i hi
  let := hμ
  have hsum : ∑ s : Fin r, μ.real {s} = 1 := by
    rw [sum_measureReal_singleton]
    simp
  have hprob : ε ≤ errorProbability m p μ pools decode := by
    rw [randomized_error_sum n t r m p μ hμ pools decode]
    calc
      _ = ∑ s : Fin r, μ.real {s} * ε := by rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ _ := Finset.sum_le_sum (fun s _ =>
        mul_le_mul_of_nonneg_left (hdet s) (measureReal_nonneg))
  exact not_lt_of_ge hprob herror

end WantedExt.Biology.NonadaptiveSQGTLowerBoundWanted
