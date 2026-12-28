/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import MathlibExt.Combinatorics.Shamir.Avoidance
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exponential tilts and discrepancy in uniform subsets -/

public section

namespace MathlibExt.Combinatorics.Shamir

/-! ## Exponential bounds for hypergeometric sampling -/

section
open Finset Real

private lemma marked_moment {α : Type*} [DecidableEq α] {A U : Finset α} (hA : A ⊆ U)
    {j k : ℕ} (hj : j ≤ k) : ∑ E ∈ U.powersetCard k, (E ∩ A).card.choose j =
      A.card.choose j * (U.card - j).choose (k - j) := by
  let R := fun (E S : Finset α) => S ⊆ E
  have h₁ (E : Finset α) : (A.powersetCard j).bipartiteAbove R E = (E ∩ A).powersetCard j := by
    ext S
    simp only [bipartiteAbove, R, mem_filter, mem_powersetCard, subset_inter_iff]
    tauto
  calc
    _ = ∑ E ∈ U.powersetCard k, ((A.powersetCard j).bipartiteAbove R E).card := by simp [h₁]
    _ = ∑ S ∈ A.powersetCard j, ((U.powersetCard k).bipartiteBelow R S).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
    _ = ∑ _S ∈ A.powersetCard j, (U.card - j).choose (k - j) := by
      apply sum_congr rfl
      intro S hS
      obtain ⟨hSA, hSj⟩ := mem_powersetCard.mp hS
      change ((U.powersetCard k).filter (S ⊆ ·)).card = _
      rw [card_filter_powersetCard_subset S U k (hSA.trans hA) (hSj ▸ hj), hSj]
    _ = _ := by simp

private lemma binomial_expand {m k : ℕ} (hm : m ≤ k) (t : ℝ) :
    (1 + t) ^ m = ∑ j ∈ range (k + 1), t ^ j * m.choose j := by
  rw [add_comm, add_pow]
  simp only [one_pow, mul_one]
  apply sum_subset (range_mono (Nat.succ_le_succ hm))
  intro j _ hj
  rw [Nat.choose_eq_zero_of_lt (by simpa using hj : m < j), Nat.cast_zero, mul_zero]

private lemma marked_moment_le {α : Type*} [DecidableEq α] {A U : Finset α} (hA : A ⊆ U)
    (hu : 0 < U.card) {j k : ℕ} (hj : j ≤ k) (hk : k ≤ U.card) :
    (∑ E ∈ U.powersetCard k, ((E ∩ A).card.choose j : ℝ)) ≤
      (U.card.choose k : ℝ) * k.choose j * ((A.card : ℝ) / U.card) ^ j := by
  have hcount : (∑ E ∈ U.powersetCard k, ((E ∩ A).card.choose j : ℝ)) =
      A.card.choose j * ((U.card - j).choose (k - j) : ℝ) := by exact_mod_cast marked_moment hA hj
  have hid : (U.card.choose k : ℝ) * k.choose j =
      U.card.choose j * ((U.card - j).choose (k - j) : ℝ) := by exact_mod_cast Nat.choose_mul hj
  have hpos : (0 : ℝ) < U.card.choose j := by exact_mod_cast Nat.choose_pos (hj.trans hk)
  have hc := (div_le_iff₀ hpos).mp (choose_ratio_le_pow hu (card_le_card hA) j)
  rw [hcount, hid]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg ((U.card - j).choose (k - j)))
    _ = _ := by ring

private lemma marked_pgf_nonneg {α : Type*} [DecidableEq α] {A U : Finset α} (hA : A ⊆ U)
    (hu : 0 < U.card) {k : ℕ} (hk : k ≤ U.card) {t : ℝ} (ht : 0 ≤ t) :
    ∑ E ∈ U.powersetCard k, (1 + t) ^ (E ∩ A).card ≤
      U.card.choose k * (1 + t * (A.card / (U.card : ℝ))) ^ k := by
  calc
    _ = ∑ E ∈ U.powersetCard k, ∑ j ∈ range (k + 1), t ^ j * (E ∩ A).card.choose j := by
      apply sum_congr rfl
      intro E hE
      exact binomial_expand ((card_le_card inter_subset_left).trans_eq (mem_powersetCard.mp hE).2) t
    _ = ∑ j ∈ range (k + 1), t ^ j * (∑ E ∈ U.powersetCard k, ((E ∩ A).card.choose j : ℝ)) := by
      rw [sum_comm]
      simp only [mul_sum]
    _ ≤ ∑ j ∈ range (k + 1), t ^ j *
        (U.card.choose k * k.choose j * ((A.card : ℝ) / U.card) ^ j) := by
      apply sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (marked_moment_le hA hu (by simpa using hj) hk)
        (pow_nonneg ht j)
    _ = _ := by
      rw [binomial_expand (le_refl k), mul_sum]
      apply sum_congr rfl
      intro j _
      rw [mul_pow]
      ring

-- Comparison with replacement holds for every positive generating-function argument.
private lemma marked_pgf_le {α : Type*} [DecidableEq α] {A U : Finset α} (hA : A ⊆ U)
    (hu : 0 < U.card) {k : ℕ} (hk : k ≤ U.card) {z : ℝ} (hz : 0 < z) :
    ∑ E ∈ U.powersetCard k, z ^ (E ∩ A).card ≤
      U.card.choose k * (1 + (z - 1) * (A.card / (U.card : ℝ))) ^ k := by
  rcases le_or_gt 1 z with h | h
  · simpa only [add_sub_cancel] using marked_pgf_nonneg hA hu hk (sub_nonneg.mpr h)
  have ht : 0 ≤ z⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ hz).mpr h.le)
  have hc := marked_pgf_nonneg (sdiff_subset : U \ A ⊆ U) hu hk ht
  have hsz (E : Finset α) (hE : E ∈ U.powersetCard k) :
      (E ∩ (U \ A)).card + (E ∩ A).card = k := by
    obtain ⟨heU, hek⟩ := mem_powersetCard.mp hE
    rw [← inter_sdiff_assoc, inter_eq_left.mpr heU, card_sdiff_add_card_inter, hek]
  calc
    _ = z ^ k * (∑ E ∈ U.powersetCard k, (1 + (z⁻¹ - 1)) ^ (E ∩ (U \ A)).card) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro E hE
      rw [← hsz E hE, pow_add, add_sub_cancel, inv_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (pow_nonneg hz.le k)
    _ = _ := by
      rw [mul_left_comm, ← mul_pow]
      congr 2
      rw [card_sdiff_of_subset hA, Nat.cast_sub (card_le_card hA)]
      have hU : (U.card : ℝ) ≠ 0 := by exact_mod_cast hu.ne'
      field_simp
      ring

end

/-! ## Chernoff bounds for samples of fixed size -/

section
open Real Finset

private lemma exp_weight_bound {α : Type*} [DecidableEq α] {A U : Finset α} (hA : A ⊆ U)
    (hu : 0 < U.card) {k : ℕ} (hk : k ≤ U.card) (θ : ℝ) :
    ∑ E ∈ U.powersetCard k, exp (θ * (E ∩ A).card) ≤ (U.card.choose k : ℝ) *
      exp ((k * (A.card / (U.card : ℝ))) * (exp θ - 1)) := by
  let p := A.card / (U.card : ℝ)
  have hp₀ : 0 ≤ p := by dsimp [p]; positivity
  have hp₁ : p ≤ 1 := (div_le_one (by exact_mod_cast hu)).mpr (by exact_mod_cast card_le_card hA)
  have hb := marked_pgf_le hA hu hk (exp_pos θ)
  have hbase : 0 ≤ 1 + (exp θ - 1) * p := by nlinarith [mul_nonneg (exp_pos θ).le hp₀]
  calc
    _ = ∑ E ∈ U.powersetCard k, exp θ ^ (E ∩ A).card := by
      apply sum_congr rfl
      intro E _
      rw [mul_comm, exp_nat_mul]
    _ ≤ _ := hb
    _ ≤ (U.card.choose k : ℝ) * exp ((exp θ - 1) * p) ^ k := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact pow_le_pow_left₀ hbase (by linarith [add_one_le_exp ((exp θ - 1) * p)]) _
    _ = _ := by
      rw [← exp_nat_mul]
      congr 2
      dsimp [p]
      ring

/-- **Exponential tilt on a uniform layer.** Let $E$ be a uniform $k$-subset of a nonempty finite
set $U$, with $k\le |U|$ and $A\subseteq U$. If an event implies $\theta x\le\theta|E\cap A|$, its
probability is at most $\exp((k|A|/|U|)(e^\theta-1)-\theta x)$, for arbitrary real $x,\theta$.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 3, Theorem 3.1)][kahn2023shamir]. -/
lemma count_tail {α : Type*} [DecidableEq α] {A U : Finset α} (hA : A ⊆ U)
    (hu : 0 < U.card) {k : ℕ} (hk : k ≤ U.card) (θ x : ℝ) (P : Finset α → Prop)
    [DecidablePred P] (hP : ∀ E ∈ U.powersetCard k, P E → θ * x ≤ θ * (E ∩ A).card) :
    (((U.powersetCard k).filter P).card : ℝ) / (U.powersetCard k).card ≤
      exp ((k * (A.card / (U.card : ℝ))) * (exp θ - 1) - θ * x) := by
  let F := U.powersetCard k
  have hF : (F.card : ℝ) = U.card.choose k := by simp [F]
  have h₁ : ((F.filter P).card : ℝ) * exp (θ * x) ≤ ∑ E ∈ F, exp (θ * (E ∩ A).card) := by
    calc
      _ = ∑ E ∈ F, if P E then exp (θ * x) else 0 := by rw [← sum_filter]; simp
      _ ≤ _ := sum_le_sum fun E hE => by
        by_cases h : P E
        · simpa [h] using exp_le_exp.mpr (hP E hE h)
        · simp [h, (exp_pos _).le]
  have h₂ := h₁.trans (exp_weight_bound hA hu hk θ)
  change ((F.filter P).card : ℝ) / F.card ≤ _
  rw [hF, exp_sub, div_le_div_iff₀ (by exact_mod_cast Nat.choose_pos hk) (exp_pos _)]
  simpa [mul_comm] using h₂

-- For a strictly positive lower-tail level the same optimizer has the opposite sign.
private lemma marked_lower_tail {α : Type*} [DecidableEq α] {A U : Finset α} (hA : A ⊆ U)
    (hu : 0 < U.card) {k : ℕ} (hk : k ≤ U.card) {μ d : ℝ} (hμ : μ = k * (A.card / (U.card : ℝ)))
    (hd : 0 ≤ d) (hd' : d < 1) :
    (((U.powersetCard k).filter (fun E => ((E ∩ A).card : ℝ) ≤ μ * (1 - d))).card : ℝ) /
      (U.powersetCard k).card ≤ exp (-μ * ((1 - d) * log (1 - d) + d)) := by
  have hpos : 0 < 1 - d := by linarith
  have hlog := log_nonpos hpos.le (by linarith : 1 - d ≤ 1)
  apply (count_tail hA hu hk (log (1 - d)) (μ * (1 - d)) _
    (fun _ _ h => mul_le_mul_of_nonpos_left h hlog)).trans_eq
  rw [← hμ, exp_log hpos]
  congr 1
  ring

end

/-! ## Quadratic and large-deviation bounds for hypergeometric tails -/

section
open Real Set Finset

private lemma chernoff_rate_lower {x : ℝ} (hx : -1 < x) :
    3 * x ^ 2 / (2 * (3 + x)) ≤ (1 + x) * log (1 + x) - x := by
  let f := fun y : ℝ => (1 + y) * log (1 + y) - y - 3 * y ^ 2 / (2 * (3 + y))
  let g := fun y : ℝ => log (1 + y) - 3 / 2 + 27 / (2 * (3 + y) ^ 2)
  let h := fun y : ℝ => (1 + y)⁻¹ - 27 / (3 + y) ^ 3
  have hfg (y : ℝ) (hy : -1 < y) : HasDerivAt f (g y) y := by
    have h₁ : (1 + y) ≠ 0 := by linarith
    have h₃ : (3 + y) ≠ 0 := by linarith
    have d := (hasDerivAt_id y).const_add 1
    have dq := (((hasDerivAt_id y).pow 2).const_mul 3).div
      (((hasDerivAt_id y).const_add 3).const_mul 2) (by dsimp; positivity)
    convert (((d.mul (d.log h₁)).sub (hasDerivAt_id y)).sub dq) using 1 <;> try rfl
    dsimp [g]
    field_simp
    ring
  have hgh (y : ℝ) (hy : -1 < y) : HasDerivAt g (h y) y := by
    have h₁ : (1 + y) ≠ 0 := by linarith
    have h₃ : (3 + y) ≠ 0 := by linarith
    have d := ((hasDerivAt_id y).const_add 1).log h₁
    have dq := (hasDerivAt_const y (27 : ℝ)).div
      ((((hasDerivAt_id y).const_add 3).pow 2).const_mul 2) (by dsimp; positivity)
    convert (d.sub_const (3 / 2) |>.add dq) using 1 <;> try rfl
    dsimp [h]
    field_simp
    ring
  have hh (y : ℝ) (hy : -1 < y) : 0 ≤ h y := by
    have hy₁ : 0 < 1 + y := by linarith
    have hy₃ : 0 < 3 + y := by linarith
    dsimp [h]
    field_simp
    nlinarith [mul_nonneg (sq_nonneg y) (show 0 ≤ 9 + y by linarith)]
  have hconv : ConvexOn ℝ (Ioi (-1)) f := convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi _)
    (fun y hy => (hfg y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hfg y (interior_subset hy)).hasDerivWithinAt)
    (fun y hy => (hgh y (interior_subset hy)).hasDerivWithinAt)
    (fun y hy => hh y (interior_subset hy))
  have hg₀ : g 0 = 0 := by norm_num [g]
  have h₀ : HasDerivAt f 0 0 := by simpa only [hg₀] using hfg 0 (by norm_num)
  have hf₀ : f 0 = 0 := by simp [f]
  have hmin : 0 ≤ f x := by
    rcases lt_trichotomy x 0 with hx' | rfl | hx'
    · have hd := hconv.slope_le_of_hasDerivAt hx (by norm_num : -1 < (0 : ℝ)) hx' h₀
      rw [slope_def_field, hf₀] at hd
      have he := (div_le_iff₀ (sub_pos.mpr hx')).mp hd
      linarith
    · exact hf₀.ge
    · have hd := hconv.le_slope_of_hasDerivAt (by norm_num : -1 < (0 : ℝ)) hx hx' h₀
      rw [slope_def_field, hf₀, sub_zero, sub_zero] at hd
      simpa using (le_div_iff₀ hx').mp hd
  exact sub_nonneg.mp hmin

-- The lower-tail exponent can drop the cubic correction.
private lemma marked_lower_gaussian {α : Type*} [DecidableEq α] {A U : Finset α} (hA : A ⊆ U)
    (hu : 0 < U.card) {k : ℕ} (hk : k ≤ U.card) {μ d : ℝ} (hμ : μ = k * (A.card / (U.card : ℝ)))
    (hd : 0 ≤ d) (hd' : d < 1) :
    (((U.powersetCard k).filter (fun E => ((E ∩ A).card : ℝ) ≤ μ * (1 - d))).card : ℝ) /
      (U.powersetCard k).card ≤ exp (-μ * (d ^ 2 / 2)) := by
  apply (marked_lower_tail hA hu hk hμ hd hd').trans
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr (by rw [hμ]; positivity))
  have h := chernoff_rate_lower (by linarith : -1 < -d)
  simp only [← sub_eq_add_neg, sub_neg_eq_add, neg_sq] at h
  apply le_trans _ h
  have h₃ : 0 < 3 - d := by linarith
  field_simp
  nlinarith [mul_nonneg hd (sq_nonneg d)]

end

/-! ## Lower tails when almost every sampled term is large -/

section
open Finset Real

/-- **Lower tail for a weighted subset.** In a nonempty finite pool $U$, suppose weights are
nonnegative and at most $\rho|U|$ are below $b>0$. For a uniform $k$-subset $T$, $k\le |U|$, real
$\eta$, and $\theta\ge0$, the chance that the weight sum on $T$ is below $(1-\eta)kb$ is at most
$\exp(k[\rho(e^\theta-1)-\theta\eta])$.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 7, (74)–(75))][kahn2023shamir]. -/
lemma sample_sum_lower_tail {α : Type*} (U : Finset α) (hu : 0 < U.card)
    (w : α → ℝ) (hw : ∀ x ∈ U, 0 ≤ w x) {k : ℕ} (hk : k ≤ U.card) {b η ρ θ : ℝ}
    (hb : 0 < b) (hθ : 0 ≤ θ) (hρ : ((U.filter (fun x => w x < b)).card : ℝ) ≤ ρ * U.card) :
    (((U.powersetCard k).filter (fun J => (∑ x ∈ J, w x) < (1 - η) * k * b)).card : ℝ) /
      (U.powersetCard k).card ≤ exp (k * (ρ * (exp θ - 1) - θ * η)) := by
  classical
  let A := U.filter (fun x => w x < b)
  have hprob : A.card / (U.card : ℝ) ≤ ρ := (div_le_iff₀ (Nat.cast_pos.mpr hu)).mpr hρ
  apply (count_tail (filter_subset _ _ : A ⊆ U) hu hk θ (η * k) _ ?_).trans
  · apply exp_le_exp.mpr
    have hx : 0 ≤ exp θ - 1 := sub_nonneg.mpr (one_le_exp hθ)
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hprob hx) (Nat.cast_nonneg k)
    linarith only [h]
  intro J hJ hbad
  obtain ⟨hJU, hcard⟩ := mem_powersetCard.mp hJ
  have hlow : ((J \ A).card : ℝ) * b ≤ ∑ x ∈ J, w x := by
    calc
      _ = ∑ _x ∈ J \ A, b := by simp
      _ ≤ ∑ x ∈ J \ A, w x := by
        apply sum_le_sum
        intro x hx
        obtain ⟨hj, ha⟩ := mem_sdiff.mp hx
        exact le_of_not_gt fun h => ha (mem_filter.mpr ⟨hJU hj, h⟩)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun x hx _ => hw x (hJU hx))
  have hcnt : ((J \ A).card : ℝ) + (J ∩ A).card = k := by
    exact_mod_cast (card_sdiff_add_card_inter J A).trans hcard
  apply mul_le_mul_of_nonneg_left _ hθ
  apply le_of_lt
  apply (mul_lt_mul_iff_left₀ hb).mp
  change (∑ x ∈ J, w x) < (1 - η) * k * b at hbad
  linarith only [hlow, hbad, congrArg (· * b) hcnt]

end

/-! ## Uniform sampling cannot hide a large tail of a fixed list of weights -/

section
open Finset Real

private lemma big_tail {α : Type*} [DecidableEq α] {U B : Finset α} (hB : B ⊆ U)
    (hu : 0 < U.card) {k : ℕ} (hk : k ≤ U.card) {p : ℝ} (hlarge : p * U.card ≤ B.card) :
    (((U.powersetCard k).filter (fun T => ((T ∩ B).card : ℝ) ≤ p * k / 2)).card : ℝ) /
      (U.powersetCard k).card ≤ exp (-(p * k) / 8) := by
  let μ := k * (B.card / (U.card : ℝ))
  have hpk : p * k ≤ μ := by
    rw [mul_comm p]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (Nat.cast_pos.mpr hu)).mpr hlarge)
      (Nat.cast_nonneg _)
  have h := marked_lower_gaussian hB hu hk (μ := μ) rfl (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  apply le_trans _ (h.trans (exp_le_exp.mpr (by linarith)))
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Nat.cast_le.mpr (card_le_card fun T hT => mem_filter.mpr
    ⟨(mem_filter.mp hT).1, by linarith [(mem_filter.mp hT).2]⟩)

private lemma lower_rep {α : Type*} (U : Finset α) (w : α → ℝ) (l : ℝ)
    (h : (U.filter (fun x => w x < l)).Nonempty) :
    ∃ a ∈ U, U.filter (fun x => w x < l) = U.filter (fun x => w x ≤ w a) := by
  classical
  obtain ⟨a, ha, hm⟩ := (U.filter (fun x => w x < l)).exists_max_image w h
  refine ⟨a, (mem_filter.mp ha).1, ?_⟩
  ext x
  exact ⟨fun hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, hm x hx⟩, fun hx =>
    mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.trans_lt (mem_filter.mp ha).2⟩⟩

open Classical in
/-- **Discrepancy for an interval selected after sampling.** Let $U$ be nonempty with arbitrary
real scores, and $T$ a uniform $k$-subset, $k\le |U|$. For $p>0$, the chance that some real
endpoints $l,r$ have at least $2p|U|$ population scores but at most $pk/2$ sample scores
satisfying $w<l$ or $w>r$ is at most $2|U|\exp(-pk/8)$.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 9, (86)–(87))][kahn2023shamir]. -/
lemma sample_interval_discrepancy {α : Type*} (U : Finset α) (hu : 0 < U.card)
    (w : α → ℝ) {k : ℕ} (hk : k ≤ U.card) {p : ℝ} (hp : 0 < p) :
    (((U.powersetCard k).filter (fun T => ∃ l r : ℝ,
      2 * p * U.card ≤ ((U.filter (fun x => w x < l ∨ r < w x)).card : ℝ) ∧
      ((T.filter (fun x => w x < l ∨ r < w x)).card : ℝ) ≤ p * k / 2)).card : ℝ) /
      (U.powersetCard k).card ≤ 2 * U.card * exp (-(p * k) / 8) := by
  classical
  let C := U.biUnion fun a => ({U.filter (fun x => w x ≤ w a), U.filter (fun x => w a ≤ w x)} :
    Finset (Finset α))
  let C' := C.filter fun B => p * U.card ≤ (B.card : ℝ)
  let S := U.powersetCard k
  let fail := fun B : Finset α => S.filter (fun T => ((T ∩ B).card : ℝ) ≤ p * k / 2)
  have hC : C.card ≤ 2 * U.card := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _a ∈ U, 2 := sum_le_sum fun a _ => card_le_two
      _ = 2 * U.card := by simp [Nat.mul_comm]
  have hsub (B : Finset α) (hB : B ∈ C') : B ⊆ U := by
    obtain ⟨a, _, ha⟩ := mem_biUnion.mp (mem_filter.mp hB).1
    rcases mem_insert.mp ha with rfl | h
    · exact filter_subset _ _
    · rw [mem_singleton.mp h]; exact filter_subset _ _
  have hm (B : Finset α) (hB : B ∈ C') : ((fail B).card : ℝ) ≤ exp (-(p * k) / 8) * S.card :=
    (div_le_iff₀ (by exact_mod_cast (by simp [S, Nat.choose_pos hk] : 0 < S.card))).mp
      (big_tail (hsub B hB) hu hk (mem_filter.mp hB).2)
  let bad := S.filter (fun T => ∃ l r : ℝ,
    2 * p * U.card ≤ ((U.filter (fun x => w x < l ∨ r < w x)).card : ℝ) ∧
      ((T.filter (fun x => w x < l ∨ r < w x)).card : ℝ) ≤ p * k / 2)
  have hcover : bad ⊆ C'.biUnion fail := by
    intro T hT
    obtain ⟨hTS, l, r, hmany, hfew⟩ := mem_filter.mp hT
    let A := U.filter (fun x => w x < l)
    let B := U.filter (fun x => r < w x)
    have heq : U.filter (fun x => w x < l ∨ r < w x) = A ∪ B := by ext x; simp [A, B]; tauto
    rw [heq] at hmany
    have hcount : ((A ∪ B).card : ℝ) ≤ A.card + B.card := by exact_mod_cast card_union_le A B
    have aux (D : Finset α) (hD : D ∈ C) (hbig : p * U.card ≤ (D.card : ℝ))
        (hDU : D ⊆ A ∪ B) : T ∈ C'.biUnion fail := by
      refine mem_biUnion.mpr ⟨D, mem_filter.mpr ⟨hD, hbig⟩, mem_filter.mpr ⟨hTS, ?_⟩⟩
      apply le_trans _ hfew
      apply Nat.cast_le.mpr
      apply card_le_card
      intro x hx
      have h := hDU (mem_inter.mp hx).2
      rw [← heq] at h
      exact mem_filter.mpr ⟨(mem_inter.mp hx).1, (mem_filter.mp h).2⟩
    have hpos : 0 < p * (U.card : ℝ) := mul_pos hp (Nat.cast_pos.mpr hu)
    by_cases hA : p * U.card ≤ (A.card : ℝ)
    · obtain ⟨a, ha, he⟩ := lower_rep U w l (card_pos.mp (by exact_mod_cast hpos.trans_le hA))
      exact aux A (mem_biUnion.mpr ⟨a, ha, mem_insert.mpr (Or.inl he)⟩) hA subset_union_left
    · have hB : p * U.card ≤ (B.card : ℝ) := by linarith
      have hrep : ∃ a ∈ U, B = U.filter (fun x => w a ≤ w x) := by
        simpa [B] using lower_rep U (fun x => -w x) (-r)
          (by simpa [B] using card_pos.mp (by exact_mod_cast hpos.trans_le hB : 0 < B.card))
      obtain ⟨a, ha, he⟩ := hrep
      exact aux B (mem_biUnion.mpr ⟨a, ha, mem_insert_of_mem (mem_singleton.mpr he)⟩)
        hB subset_union_right
  have hnum : (bad.card : ℝ) ≤ ∑ B ∈ C', ((fail B).card : ℝ) := by
    exact_mod_cast (card_le_card hcover).trans card_biUnion_le
  have hc' : (C'.card : ℝ) ≤ 2 * U.card := by exact_mod_cast (card_filter_le ..).trans hC
  change (bad.card : ℝ) / S.card ≤ _
  apply (div_le_iff₀ (by exact_mod_cast (by simp [S, Nat.choose_pos hk] : 0 < S.card))).mpr
  apply (hnum.trans (sum_le_sum hm)).trans
  rw [sum_const, nsmul_eq_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_right hc' (mul_nonneg (exp_pos _).le (Nat.cast_nonneg _))

end

end MathlibExt.Combinatorics.Shamir
