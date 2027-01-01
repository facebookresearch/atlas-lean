/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.VinogradovMeanValue.Iteration
import MathlibExt.NumberTheory.VinogradovMeanValue.Broad
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Improvement of the decoupling exponent

Split the second sum far enough for the gain in the mixed estimate to outweigh the cost
of the split. A smaller exponent then suffices for distinct first digits. For the contribution
of a single digit we use induction on depth, with the new exponent. The decrement depends
on the target exponent, not on how close the old exponent is to the target.
-/

open Finset
open scoped BigOperators

noncomputable section

namespace VinogradovMeanValue

variable {p k n b r : ℕ} [Fact p.Prime] {u v t δ s C K : ℝ}
  {ι Ω : Type} [Fintype Ω] [Nonempty Ω] {x : ι → ℤ} {f : ι → Ω → ℂ} {A B T : Finset ι}

private lemma big (hk : 2 ≤ k) : 2 ≤ q k ∧ 4 ≤ P k ∧ 2 * (q k - 1) = P k - 2 := by
  have h : 4 ≤ P k := (show 4 ≤ 2 * 3 by decide).trans (Nat.mul_le_mul hk (by omega))
  have := two_q k
  omega

private def Cross (p : ℕ) [Fact p.Prime] (k : ℕ) (v C : ℝ) : Prop :=
  ∀ (n : ℕ) {ι Ω : Type} [Fintype Ω] [Nonempty Ω] (x : ι → ℤ) (f : ι → Ω → ℂ)
    (T A B : Finset ι), System p k n x f T → A ⊆ T → B ⊆ T →
    ∀ c d : ℤ, OnCap p 1 x A c → OnCap p 1 x B d → (c : ZMod p) ≠ d →
      mix 1 (q k - 1) f A B ≤ C * (p : ℝ) ^ (v * n) *
        (budget p k n x f A * budget p k n x f B ^ (q k - 1))

private lemma split_second (hk : 2 ≤ k) (hb : b ≤ n) (hK : 0 ≤ K)
    (h : ∀ i, mix 1 (q k - 1) f A (cap p b x B i) ≤ K *
      (budget p k n x f A * budget p k n x f (cap p b x B i) ^ (q k - 1))) :
    mix 1 (q k - 1) f A B ≤ ((p : ℝ) ^ b) ^ (P k - 2) * K *
      (budget p k n x f A * budget p k n x f B ^ (q k - 1)) := by
  obtain ⟨hq, hP, he⟩ := big hk
  have hg := Broad.grouped (ZMod (p ^ b)) Ω (P k - 2) (by omega)
    (fun w ↦ ‖total f A w‖ ^ 2) (fun _ ↦ by positivity) (fun i ↦ total f (cap p b x B i))
  have hm : mix 1 (q k - 1) f A B ≤ ((p : ℝ) ^ b) ^ (P k - 2) *
      ∑ i, mix 1 (q k - 1) f A (cap p b x B i) := by
    simpa only [ZMod.card, Nat.cast_pow, mix, sum_total, mul_one, he] using hg
  refine hm.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (sum_le_sum fun i _ ↦ h i).trans ?_
  rw [← mul_sum, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (sum_budget_pow (by omega : 1 ≤ k) hb (by omega : 1 ≤ q k - 1)) budget_nonneg) hK

private lemma saving {H : ℕ} (hk : 2 ≤ k) (hH : 1 ≤ H) (hb : b = n / H)
    (hr : (P k : ℝ) + 1 ≤ u * (r * ((k - 1 : ℕ) : ℝ))) :
    (b : ℝ) * (P k - 2 : ℕ) +
        (((P k : ℝ) * u + 1 / (2 * H)) * n - u * (r * ((k - 1 : ℕ) : ℝ)) * b) ≤
      3 + ((P k : ℝ) * u - 1 / H) * n := by
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  have hf : (n : ℝ) / H ≤ b + 1 := by
    apply (div_le_iff₀ hH').mpr
    rw [hb, mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ n hH).le
  have hP := (big hk).2.1
  rw [Nat.cast_sub (by omega : 2 ≤ P k), Nat.cast_ofNat]
  have h₁ : 1 / (2 * (H : ℝ)) * n = (n : ℝ) / H / 2 := by ring
  have h₂ : 1 / (H : ℝ) * n = (n : ℝ) / H := by ring
  linarith only [h₁, h₂, hf, Nat.cast_nonneg (α := ℝ) b,
    mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) b)]

private lemma cross_bound (hk : 2 ≤ k) (D : Decouples p k u)
    (hr : (P k : ℝ) + 1 ≤ u * (r * ((k - 1 : ℕ) : ℝ)))
    (HM : MixedBound p k r 1 u (r * ((k - 1 : ℕ) : ℝ))) :
    ∃ C : ℝ, 0 < C ∧ Cross p k ((P k : ℝ) * u - 1 / (k ^ r : ℕ)) C := by
  let H := k ^ r
  have hH : 1 ≤ H := pow_pos (by omega : 0 < k) _
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp' := zero_lt_one.trans hp
  obtain ⟨C, hC, h⟩ := HM (1 / (2 * H)) (by positivity)
  obtain ⟨E, hE, h'⟩ := D
  let v := (P k : ℝ) * u - 1 / H
  refine ⟨max (C * (p : ℝ) ^ 3) (E * p), lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro n ι Ω _ _ x f T A B hT hAT hBT c d hA hB hne
  have hX : 0 ≤ budget p k n x f A := budget_nonneg
  have hY : 0 ≤ budget p k n x f B := budget_nonneg
  by_cases hn : H ≤ n
  · let b := n / H
    have hb : 1 ≤ b := (Nat.one_le_div_iff hH).mpr hn
    let α := ((P k : ℝ) * u + 1 / (2 * H)) * n - u * (r * ((k - 1 : ℕ) : ℝ)) * b
    have aux (i : ZMod (p ^ b)) : mix 1 (q k - 1) f A (cap p b x B i) ≤
        C * (p : ℝ) ^ α * (budget p k n x f A * budget p k n x f (cap p b x B i) ^ (q k - 1)) := by
      obtain ⟨d', hd', he⟩ := hB.child i
      have h₁ := h n b hb (Nat.mul_div_le _ _) x f T A _ hT hAT ((cap_subset i).trans hBT)
        c d' hA hd' (by rw [he]; exact hne)
      simpa only [show q 1 = 1 by rfl, pow_one] using h₁
    refine (split_second hk (Nat.div_le_self n H) (by positivity) aux).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have he := Real.rpow_le_rpow_of_exponent_le hp.le (saving hk hH (b := b) (n := n) rfl hr)
    rw [Real.rpow_add hp', Real.rpow_add hp', Real.rpow_mul_natCast hp'.le,
      Real.rpow_natCast, Real.rpow_ofNat] at he
    convert mul_le_mul_of_nonneg_left he hC.le using 1 <;> ring
  · have h₁ := Bound.mixed (h' n) (zero_le_one.trans hE) le_rfl hk hT hAT hBT
    rw [show q 1 = 1 by rfl, pow_one] at h₁
    refine h₁.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    rw [mul_assoc E (p : ℝ)]
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hE)
    have he : (1 : ℝ) / H * n ≤ 1 := by
      rw [one_div, inv_mul_le_iff₀ hH', mul_one]
      exact_mod_cast (lt_of_not_ge hn).le
    have hv : (P k : ℝ) * u * n ≤ 1 + v * n := by unfold v; linarith
    simpa only [Real.rpow_add hp', Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hp.le hv

private lemma broad_average (hk : 2 ≤ k) (hδ : 0 < δ) (p : ℕ) [Fact p.Prime] :
    ∃ K : ℝ, 0 < K ∧ ∀ {ι Ω : Type} [Fintype Ω] [Nonempty Ω] (x : ι → ℤ) (f : ι → Ω → ℂ)
      (T : Finset ι), moment k f T ≤
        (1 + δ) ^ P k * (∑ i, moment k f (cap p 1 x T i)) +
        K * ∑ i, ∑ j ∈ univ.erase i, mix 1 (q k - 1) f (cap p 1 x T i) (cap p 1 x T j) := by
  obtain ⟨_, hP, he⟩ := big hk
  obtain ⟨K, hK, h⟩ := Broad.broad_narrow (ZMod (p ^ 1)) (P k) (by omega) δ hδ
  refine ⟨K, hK, ?_⟩
  intro ι Ω _ _ x f T
  have H := expect_le_expect (s := univ) fun w _ ↦ h (fun i ↦ total f (cap p 1 x T i) w)
  simpa only [sum_total, moment, mix, he, mul_one, expect_add_distrib,
    ← mul_expect, expect_sum_comm] using H

private lemma sum_cross (hk : 2 ≤ k) (hn : 1 ≤ n) (H : System p k n x f T)
    (hC : 0 < C) (hc : Cross p k v C) :
    ∑ i, ∑ j ∈ univ.erase i, mix 1 (q k - 1) f (cap p 1 x T i) (cap p 1 x T j) ≤
      C * (p : ℝ) ^ (v * n) * budget p k n x f T ^ q k := by
  have hq := (big hk).1
  have hk' : 1 ≤ k := by omega
  let E (i : ZMod (p ^ 1)) := budget p k n x f (cap p 1 x T i)
  have hE (i) : 0 ≤ E i := budget_nonneg
  let L := C * (p : ℝ) ^ (v * n)
  have hL : 0 ≤ L := by unfold L; positivity
  have hrow (i : ZMod (p ^ 1)) :
      ∑ j ∈ univ.erase i, mix 1 (q k - 1) f (cap p 1 x T i) (cap p 1 x T j) ≤
        L * (E i * budget p k n x f T ^ (q k - 1)) := by
    have hpairs (j : ZMod (p ^ 1)) (hj : j ∈ univ.erase i) :
        mix 1 (q k - 1) f (cap p 1 x T i) (cap p 1 x T j) ≤ L * (E i * E j ^ (q k - 1)) := by
      apply hc n x f T _ _ H (cap_subset i) (cap_subset j) _ _ (cap_center i) (cap_center j)
      intro he
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at he
      apply (mem_erase.mp hj).1.symm
      have he' : ((i.val : ℤ) : ZMod (p ^ 1)) = (j.val : ℤ) := by
        rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
        exact (show ((p ^ 1 : ℕ) : ℤ) = p by simp).symm ▸ he
      simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using he'
    refine (sum_le_sum hpairs).trans ?_
    rw [← mul_sum, ← mul_sum]
    apply mul_le_mul_of_nonneg_left _ hL
    exact mul_le_mul_of_nonneg_left ((sum_le_univ_sum_of_nonneg
      (fun j ↦ pow_nonneg (hE j) (q k - 1))).trans
        (sum_budget_pow hk' hn (by omega))) (hE i)
  refine (sum_le_sum fun i _ ↦ hrow i).trans_eq ?_
  rw [← mul_sum, ← sum_mul, show ∑ i, E i = budget p k n x f T from sum_budget hk' hn,
    ← pow_succ', Nat.sub_add_cancel (by omega)]

private lemma sum_pure (hk : 1 ≤ k) (hp : k < p) (H : System p k (n + 1) x f T)
    (hK : 1 ≤ K) (ih : Bound p k n v K) :
    ∑ i, moment k f (cap p 1 x T i) ≤ K * (p : ℝ) ^ ((P k : ℝ) * v * n) *
      budget p k (n + 1) x f T ^ q k := by
  have he (i : ZMod (p ^ 1)) := Bound.onCap (n := n + 1) (a := 1) (u := v) (C₀ := K)
    (A := cap p 1 x T i) (p := p) (k := k) ih hk hp H (cap_subset i)
    (cap_center i) le_rfl (Nat.succ_pos n)
  refine (sum_le_sum fun i _ ↦ he i).trans ?_
  rw [← mul_sum, Nat.add_sub_cancel]
  exact mul_le_mul_of_nonneg_left (sum_budget_pow hk (by omega) (q_pos hk))
    (mul_nonneg (zero_le_one.trans hK) (by positivity))

private lemma bootstrap (hk : 2 ≤ k) (hp : k < p) (hv : 0 < v) (hs : s ≤ (P k : ℝ) * v)
    (hC : 0 < C) (hc : Cross p k s C) : Decouples p k v := by
  have hp₁ : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp₀ := zero_lt_one.trans hp₁
  have hk' : 1 ≤ k := by omega
  have hP : 0 < (P k : ℝ) := by exact_mod_cast Nat.mul_pos hk' (Nat.succ_pos k)
  let δ := (p : ℝ) ^ (v / 2) - 1
  have hδ : 0 < δ := sub_pos.mpr (Real.one_lt_rpow hp₁ (by positivity))
  obtain ⟨K, hK, H⟩ := broad_average hk hδ p
  let ρ := (p : ℝ) ^ (-((P k : ℝ) * v / 2))
  have hρ : ρ < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hp₁ (neg_neg_of_pos (by positivity))
  let D := max 1 (K * C / (1 - ρ))
  have hD : 1 ≤ D := le_max_left _ _
  have hcons : ρ * D + K * C ≤ D := by
    have h := (div_le_iff₀ (sub_pos.mpr hρ)).mp (show K * C / (1 - ρ) ≤ D from le_max_right _ _)
    linarith
  refine ⟨D, hD, ?_⟩
  intro n
  induction n with
  | zero =>
    intro ι Ω _ _ x f T _
    have hz : OnCap p 0 x T 0 := fun i _ ↦ by simp
    rw [budget, hz.sum _ (square_empty hk' _), square_pow hk', Nat.cast_zero, mul_zero,
      Real.rpow_zero, mul_one]
    exact le_mul_of_one_le_left moment_nonneg hD
  | succ n ih =>
    intro ι Ω _ _ x f T hT
    let Z := (p : ℝ) ^ ((P k : ℝ) * v * (n + 1 : ℕ))
    let W := budget p k (n + 1) x f T ^ q k
    have hW : 0 ≤ W := pow_nonneg budget_nonneg _
    have hZ : 0 ≤ Z := by unfold Z; positivity
    have hmul : (1 + δ) ^ P k * (p : ℝ) ^ ((P k : ℝ) * v * n) = ρ * Z := by
      rw [show 1 + δ = (p : ℝ) ^ (v / 2) by unfold δ; ring,
        ← Real.rpow_mul_natCast hp₀.le, ← Real.rpow_add hp₀]
      unfold ρ Z
      rw [← Real.rpow_add hp₀, Nat.cast_add, Nat.cast_one]
      congr 1
      ring
    have h₁ := sum_pure hk' hp hT hD ih
    have h₂ := sum_cross hk (by omega) hT hC hc
    have h₃ : (p : ℝ) ^ (s * (n + 1 : ℕ)) ≤ Z :=
      Real.rpow_le_rpow_of_exponent_le hp₁.le (mul_le_mul_of_nonneg_right hs (by positivity))
    refine (H x f T).trans ((add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
      (mul_le_mul_of_nonneg_left (h₂.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h₃ hC.le) hW)) hK.le)).trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcons hZ) hW)
    change (1 + δ) ^ P k * (D * _ * W) + K * (C * Z * W) ≤ _
    rw [show (1 + δ) ^ P k * (D * (p : ℝ) ^ ((P k : ℝ) * v * n) * W) =
        (1 + δ) ^ P k * (p : ℝ) ^ ((P k : ℝ) * v * n) * D * W by ring, hmul]
    exact le_of_eq (by ring)

private lemma improve (hk : 2 ≤ k) (hp : k < p) (ht : 0 < t)
    (lower : ∀ j, 1 ≤ j → j < k → ∀ v : ℝ, 0 < v → Decouples p j v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℝ, t ≤ u → Decouples p k u → Decouples p k (u - δ) := by
  have hm : 0 < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
  have hP : 0 < (P k : ℝ) := by exact_mod_cast Nat.mul_pos (by omega : 0 < k) (Nat.succ_pos k)
  obtain ⟨r, hr⟩ := exists_nat_ge (((P k : ℝ) + 1) / (t * (k - 1 : ℕ)))
  have hr' := (div_le_iff₀ (mul_pos ht hm)).mp hr
  let H := k ^ r
  have hH : 0 < (H : ℝ) := by exact_mod_cast pow_pos (by omega : 0 < k) r
  let δ := min (t / 2) ((1 / H : ℝ) / (2 * P k))
  refine ⟨δ, by unfold δ; positivity, ?_⟩
  intro u hu D
  have hgain : (P k : ℝ) + 1 ≤ u * (r * ((k - 1 : ℕ) : ℝ)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hu (by positivity))
    linarith only [hr']
  have h := mixed_iteration hk hp (ht.trans_le hu) D lower r 1 le_rfl hk
  rw [Nat.cast_one, mul_one] at h
  obtain ⟨C, hC, hc⟩ := cross_bound hk D hgain h
  have hd : δ ≤ t / 2 := min_le_left _ _
  refine bootstrap hk hp (by linarith : 0 < u - δ) ?_ hC hc
  have he := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * P k)).mp
    (show δ ≤ (1 / H : ℝ) / (2 * P k) from min_le_right _ _)
  change (P k : ℝ) * u - 1 / H ≤ _
  linarith only [he, show 0 < (1 / H : ℝ) by positivity]

private lemma descend (hk : 2 ≤ k) (hp : k < p) (ht : 0 < t)
    (lower : ∀ j, 1 ≤ j → j < k → ∀ v : ℝ, 0 < v → Decouples p j v) :
    Decouples p k t := by
  obtain ⟨δ, hδ, step⟩ := improve hk hp ht lower
  have h (j : ℕ) : Decouples p k t ∨ Decouples p k (1 / 2 - j * δ) := by
    induction j with
    | zero => exact Or.inr (by simpa using decouples_half p (show 1 ≤ k by omega))
    | succ j ih =>
      rcases ih with ht' | hu
      · exact Or.inl ht'
      rcases le_total t (1 / 2 - j * δ) with hle | hle
      · right
        rw [Nat.cast_succ, show 1 / 2 - ((j : ℝ) + 1) * δ = 1 / 2 - j * δ - δ by ring]
        exact step _ hle hu
      · exact Or.inl (hu.mono hle)
  obtain ⟨j, hj⟩ := exists_nat_ge ((1 / 2 - t) / δ)
  exact (h j).elim id fun hu ↦ hu.mono (by linarith only [(div_le_iff₀ hδ).mp hj])

/-- Critical finite decoupling for every positive degree less than the prime `p` and every
positive exponent. The constant is independent of the depth, the finite nonempty sample
space, the labels, the functions and their finite index set. -/
public theorem decoupling (hk : 1 ≤ k) (hp : k < p) (u : ℝ) (hu : 0 < u) : Decouples p k u := by
  induction k using Nat.strong_induction_on generalizing u with
  | ind k ih =>
    by_cases h : k = 1
    · subst k
      exact decouples_one p hu.le
    exact descend (by omega) hp hu fun j hj hjk v hv ↦ ih j hjk hj (hjk.trans hp) v hv

end VinogradovMeanValue
