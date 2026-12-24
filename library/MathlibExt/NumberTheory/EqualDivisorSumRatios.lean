/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Int.CardIntervalMod
import MathlibExt.NumberTheory.PrimeCounting.CalzadoTotientsFifthToHalf
import MathlibExt.NumberTheory.PrimeCounting.PrimeReciprocalBounds
import Mathlib.Tactic

/-!
# Density of ratios of integers with equal sums of divisors

For every real `α > 1`, ratios of positive integers with equal divisor sums converge to `α`
along a suitable sequence.

Source: T. F. Bloom, Erdős Problems, Problem #823, https://www.erdosproblems.com/823 (status
PROVED) (not read; unverified). UnsolvedMath record UM-30007051 (`EP-823`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0 (not read; unverified).
-/

open Finset Filter Real
open ArithmeticFunction (sigma isMultiplicative_sigma)

namespace MathlibExt.NumberTheory.EqualDivisorSumRatios

noncomputable section

private def mass (S : Finset ℕ) : ℝ := ∑ p ∈ S, (p : ℝ)⁻¹

-- A separated rectangle of shifted primes, with distinct off-diagonal corners.
private def Rect (S : Finset ℕ) : Prop :=
  ∃ p q r s : ℕ, p ∈ S ∧ q ∈ S ∧ r ∈ S ∧ s ∈ S ∧
    2 * (p + 1) ≤ q + 1 ∧ 2 * (p + 1) ≤ r + 1 ∧ q ≠ r ∧
    (p + 1) * (s + 1) = (q + 1) * (r + 1)

-- The row interval lies below the column interval. The pool has unbounded reciprocal
-- mass, even though the number of dyadic intervals needed for its columns is at most n^52.
private def scale (n k : ℕ) : ℕ := 2 ^ (n ^ k)

private def rows (n : ℕ) := (scale n 48).primesLE \ (scale n 20).primesLE

private def cols (n : ℕ) := Ioc (scale n 50) (scale n 52)

private def pool (n : ℕ) := (scale n 51).primesLE \ ((scale n 50)^2).primesLE

private def missed (n : ℕ) (S : Finset ℕ) :=
  S.filter fun p => ∀ a ∈ rows n, ¬ a ∣ p + 1

private theorem scale_ge {n k : ℕ} (hk : k ≠ 0) : n ≤ scale n k :=
  (Nat.le_self_pow hk n).trans Nat.lt_two_pow_self.le

open MetaMathlibExt.calzado_sum_inv_totient_fifth_to_half_tendsto in
private theorem mertens : ∀ᶠ x : ℕ in atTop, ∀ y : ℕ, x ≤ y →
    |mass (y.primesLE \ x.primesLE) - (log (log y) - log (log x))| ≤ 1 := by
  obtain ⟨C, hc⟩ := exists_tendsto_sum_prime_recip_sub_loglog
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hc (1 / 2) (by norm_num)
  filter_upwards [eventually_ge_atTop N] with x hx
  intro y hy
  have h := hN x hx
  have h' := hN y (hx.trans hy)
  unfold mass
  rw [sum_sdiff_eq_sub (Nat.primesLE_mono hy)]
  simp only [Real.dist_eq, abs_lt, one_div] at h h'
  rw [abs_le]
  constructor <;> linarith

private theorem scale_log {n : ℕ} (hn : 0 < n) (k : ℕ) :
    log (log (scale n k)) = k * log n + log (log 2) := by
  unfold scale
  rw [Nat.cast_pow, Nat.cast_ofNat, log_pow, Nat.cast_pow,
    log_mul (by positivity) (by positivity), log_pow]

private theorem abundant : Tendsto (fun n => mass (pool n)) atTop atTop := by
  have ht : Tendsto (fun n : ℕ => (scale n 50)^2) atTop atTop :=
    tendsto_atTop_mono (fun n => (scale_ge (n := n) (by decide : 50 ≠ 0)).trans
      (Nat.le_self_pow (by decide : 2 ≠ 0) _)) tendsto_id
  have hlog : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop.2 fun t => ?_
  filter_upwards [ht.eventually mertens, eventually_ge_atTop 2,
    hlog.eventually (eventually_ge_atTop (t + 1 + log 2))] with n h hn hl
  have hle : (scale n 50)^2 ≤ scale n 51 := by
    unfold scale
    rw [← pow_mul, pow_succ n 50]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hn)
  have he := (abs_le.mp (h _ hle)).1
  have hn' : 0 < n := by omega
  have hh : 0 < log (scale n 50) := log_pos (by exact_mod_cast
    (show 1 < scale n 50 from hn.trans (scale_ge (by decide))))
  rw [Nat.cast_pow, log_pow, log_mul (by norm_num) hh.ne', scale_log hn' 50, scale_log hn' 51] at he
  unfold pool
  push_cast at he
  linarith

private theorem mass_mono {S T : Finset ℕ} (h : S ⊆ T) : mass S ≤ mass T :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity

private theorem mass_div {S : Finset ℕ} {x : ℕ} (hx : 0 < x) (hs : ∀ b ∈ S, x < b) :
    mass S ≤ S.card / (x : ℝ) := by
  rw [div_eq_mul_inv, ← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun b hb => inv_anti₀ (by exact_mod_cast hx)
    (Nat.cast_le.mpr (hs b hb).le)

private theorem dyadic (S : Finset ℕ) (L k : ℕ) (C : ℝ) (hl : 0 < L)
    (h : ∀ T ⊆ S, ∀ x : ℕ, L ≤ x → T ⊆ Ioc x (2*x) → mass T ≤ C)
    (hs : S ⊆ Ioc L (2^k)) : mass S ≤ k * C := by
  induction k generalizing S with
  | zero =>
    have hem : S = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
      have := mem_Ioc.mp (hs hx); simp at this; omega
    simp [hem, mass]
  | succ k ih =>
    let T := S.filter (· ≤ 2^k)
    have ht : T ⊆ S := filter_subset _ _
    have hlow : mass T ≤ k * C := ih T (fun t hsub => h t (hsub.trans ht)) fun b hb =>
      mem_Ioc.mpr ⟨(mem_Ioc.mp (hs (ht hb))).1, (mem_filter.mp hb).2⟩
    have hhigh : mass (S \ T) ≤ C := by
      apply h _ sdiff_subset (max L (2^k)) (le_max_left _ _)
      intro b hb
      obtain ⟨hb, hnot⟩ := mem_sdiff.mp hb
      have hgt : 2^k < b := lt_of_not_ge fun he => hnot (mem_filter.mpr ⟨hb, he⟩)
      obtain ⟨hl, hu⟩ := mem_Ioc.mp (hs hb)
      rw [pow_succ'] at hu
      exact mem_Ioc.mpr ⟨max_lt hl hgt, hu.trans (Nat.mul_le_mul_left _ (le_max_right _ _))⟩
    have he : mass (S \ T) + mass T = mass S := sum_sdiff ht
    push_cast
    linarith

private theorem cols_mass (n : ℕ) : mass (cols n) ≤ (n : ℝ)^52 := by
  have h := dyadic (cols n) (scale n 50) (n^52) 1 (by unfold scale; positivity)
  rw [Nat.cast_pow, mul_one] at h
  refine h ?_ (Subset.refl _)
  intro T _ x hx ht
  have hx' : 0 < x := lt_of_lt_of_le (by unfold scale; positivity) hx
  refine (mass_div hx' (fun b hb => (mem_Ioc.mp (ht hb)).1)).trans ?_
  rw [div_le_one (by exact_mod_cast hx')]
  have hc := card_le_card ht
  rw [Nat.card_Ioc] at hc
  exact_mod_cast (show T.card ≤ x by omega)

private theorem scale_mono {n i j : ℕ} (hn : 0 < n) (h : i ≤ j) :
    scale n i ≤ scale n j := Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right hn h)

private theorem rows_mass : ∀ᶠ n in atTop, mass (rows n) ≤ (n : ℝ)^2 := by
  have ht : Tendsto (fun n => scale n 20) atTop atTop :=
    tendsto_atTop_mono (fun n => scale_ge (n := n) (by decide)) tendsto_id
  filter_upwards [ht.eventually mertens, eventually_ge_atTop 30] with n h hn
  have hn' : 0 < n := by omega
  have h' := (abs_le.mp (h (scale n 48) (scale_mono hn' (by decide)))).2
  rw [scale_log hn' 20, scale_log hn' 48] at h'
  unfold rows
  push_cast at h'
  have hn'' : 30 ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith [log_le_sub_one_of_pos (by positivity : 0 < (n : ℝ))]

private theorem row_info {n a : ℕ} (ha : a ∈ rows n) :
    a.Prime ∧ scale n 20 < a ∧ a ≤ scale n 48 := by
  obtain ⟨hp, hnot⟩ := mem_sdiff.mp ha
  obtain ⟨hu, hp⟩ := Nat.mem_primesLE.mp hp
  exact ⟨hp, lt_of_not_ge fun h => hnot (Nat.mem_primesLE.mpr ⟨h, hp⟩), hu⟩

private theorem close_mass {n a : ℕ} (hn : 0 < n) (ha : a ∈ rows n) :
    mass ((rows n).filter fun c => a < c ∧ c < 2*a) ≤ 4 / (n : ℝ)^20 := by
  let T := (2*a).primesLE \ a.primesLE
  have hsub : ((rows n).filter fun c => a < c ∧ c < 2*a) ⊆ T := by
    intro c hc
    obtain ⟨hc, h₁, h₂⟩ := mem_filter.mp hc
    have hpr := (row_info hc).1
    exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨h₂.le, hpr⟩,
      fun h => h₁.not_ge (Nat.mem_primesLE.mp h).1⟩
  apply (mass_mono hsub).trans
  have hl : 0 < log 2 := log_pos (by norm_num)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hl
  rw [mul_assoc, mass, sum_mul]
  calc
    _ ≤ ∑ p ∈ T, log p / p := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hp, hnot⟩ := mem_sdiff.mp hp
      have hap : a < p := lt_of_not_ge fun h => hnot (Nat.mem_primesLE.mpr
        ⟨h, Nat.prime_of_mem_primesLE hp⟩)
      have hlog := log_le_log (by positivity : 0 < ((2 : ℝ) ^ (n^20)))
        (show (2 : ℝ) ^ (n^20) ≤ p by exact_mod_cast ((row_info ha).2.1.trans hap).le)
      rw [log_pow, Nat.cast_pow] at hlog
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right hlog (by positivity)
    _ ≤ 2 * log 4 := Nat.sum_primesLE_sdiff_log_div_le a
    _ = _ := by rw [show (4 : ℝ) = 2^2 by norm_num, log_pow]; norm_num; ring

private def sift (X d t : ℕ) (P : Finset ℕ) (u v : ℕ → ℕ) : Finset ℕ :=
  (range X).filter fun b => b ≡ t [MOD d] ∧
    ∀ p ∈ P, ¬ b ≡ u p [MOD p] ∧ ¬ b ≡ v p [MOD p]

private theorem progression (X d t : ℕ) (hd : 0 < d) :
    |(((range X).filter fun b => b ≡ t [MOD d]).card : ℝ) - X / (d : ℝ)| ≤ 1 := by
  rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card X hd, Nat.cast_add]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h₁ : ((X / d : ℕ) : ℝ) ≤ X / (d : ℝ) :=
    (le_div_iff₀ hd').mpr (by exact_mod_cast Nat.div_mul_le_self X d)
  have h₂ : X / (d : ℝ) < ((X / d : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hd', add_mul, one_mul]
    exact_mod_cast Nat.lt_div_mul_add hd
  rw [abs_le]
  split_ifs <;> push_cast <;> constructor <;> linarith

private theorem sift_split (X d t p : ℕ) (P : Finset ℕ) (u v : ℕ → ℕ)
    (hcop : d.Coprime p) (hne : ¬ u p ≡ v p [MOD p]) :
    ((sift X d t (insert p P) u v).card : ℝ) = (sift X d t P u v).card -
      (sift X (d*p) (Nat.chineseRemainder hcop t (u p)) P u v).card -
      (sift X (d*p) (Nat.chineseRemainder hcop t (v p)) P u v).card := by
  let A := sift X d t P u v
  have hres (r b : ℕ) : b ≡ Nat.chineseRemainder hcop t r [MOD d*p] ↔
      b ≡ t [MOD d] ∧ b ≡ r [MOD p] := by
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop]
    obtain ⟨h₁, h₂⟩ := (Nat.chineseRemainder hcop t r).property
    exact ⟨fun h => ⟨h.1.trans h₁, h.2.trans h₂⟩, fun h => ⟨h.1.trans h₁.symm, h.2.trans h₂.symm⟩⟩
  have h₁ : sift X (d*p) (Nat.chineseRemainder hcop t (u p)) P u v =
      A.filter (fun b => b ≡ u p [MOD p]) := by
    ext b; simp only [A, sift, mem_filter, hres]; tauto
  have h₂ : sift X (d*p) (Nat.chineseRemainder hcop t (v p)) P u v =
      (A.filter (fun b => ¬ b ≡ u p [MOD p])).filter (fun b => b ≡ v p [MOD p]) := by
    ext b
    have hx : b ≡ v p [MOD p] → ¬ b ≡ u p [MOD p] := fun hv hu => hne (hu.symm.trans hv)
    simp only [A, sift, mem_filter, hres]; tauto
  have h₃ : sift X d t (insert p P) u v =
      (A.filter (fun b => ¬ b ≡ u p [MOD p])).filter (fun b => ¬ b ≡ v p [MOD p]) := by
    ext b; simp only [A, sift, mem_filter, forall_mem_insert]; tauto
  rw [h₁, h₂, h₃]
  have he₁ := card_filter_add_card_filter_not (s := A) (fun b => b ≡ u p [MOD p])
  have he₂ := card_filter_add_card_filter_not (s := A.filter fun b => ¬ b ≡ u p [MOD p])
    (fun b => b ≡ v p [MOD p])
  change _ = (A.card : ℝ) - _ - _
  rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq, add_comm _ (_ : ℝ), add_comm]
  exact_mod_cast (by omega : _)

private def mainWeight (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1 - 2 / (p : ℝ))

private def errWeight (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1 + 4 / (p : ℝ))

private theorem round_error (m k : ℕ) :
    (1 + 2 * (m : ℝ))^(k+1) + 2 * (1 + 2 * (m : ℝ))^k ≤
      (1 + 2 * ((m : ℝ) + 1))^(k+1) := by
  rw [pow_succ, pow_succ, mul_comm (2 : ℝ) ((1 + 2 * (m : ℝ))^k), ← mul_add]
  rw [show (1 + 2 * (m : ℝ) + 2) = 1 + 2 * ((m : ℝ) + 1) by ring]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _)
    (by positivity)

-- Truncation depth k counts how many times an excluded residue is imposed. Each such
-- restriction costs a factor p in the modulus and one level of depth in the error bound.
private theorem sift_error (X d t k : ℕ) (P : Finset ℕ) (u v : ℕ → ℕ)
    (hd : 0 < d)
    (hp : ∀ p ∈ P, p.Prime ∧ d.Coprime p ∧ ¬ u p ≡ v p [MOD p]) :
    |((sift X d t P u v).card : ℝ) - (X : ℝ) / d * mainWeight P| ≤
      (1 + 2 * (P.card : ℝ))^k + (X : ℝ) / d / 2^k * errWeight P := by
  induction P using Finset.induction_on generalizing d t k with
  | empty =>
    simpa [sift, mainWeight, errWeight] using (progression X d t hd).trans
      (le_add_of_nonneg_right (by positivity : (0 : ℝ) ≤ (X : ℝ) / d / 2^k))
  | @insert p P hnot ih =>
    obtain ⟨hpp, hcop, hne⟩ := hp p (mem_insert_self _ _)
    have hp' := fun q (hq : q ∈ P) => hp q (mem_insert_of_mem hq)
    cases k with
    | zero =>
      let Q := insert p P
      have hb : (0 : ℝ) ≤ mainWeight Q := by
        refine prod_nonneg fun q hq => sub_nonneg.mpr ?_
        have hq' := (hp q hq).1
        have hq0 : (0 : ℝ) < q := by exact_mod_cast hq'.pos
        rw [div_le_one hq0]; exact_mod_cast hq'.two_le
      have hu : mainWeight Q ≤ 1 :=
        prod_le_one₀ (fun q hq => by
          have hq' := (hp q hq).1
          have hq0 : (0 : ℝ) < q := by exact_mod_cast hq'.pos
          rw [sub_nonneg, div_le_one hq0]; exact_mod_cast hq'.two_le)
          (fun _ _ => sub_le_self _ (by positivity))
      have he : 1 ≤ errWeight Q := one_le_prod₀ (fun _ _ => le_add_of_nonneg_right (by positivity))
      have hs : sift X d t Q u v ⊆ (range X).filter (fun b => b ≡ t [MOD d]) := by
        intro b hb
        obtain ⟨hb, ht, -⟩ := mem_filter.mp hb
        exact mem_filter.mpr ⟨hb, ht⟩
      have hc : ((sift X d t Q u v).card : ℝ) ≤ _ := Nat.cast_le.mpr (card_le_card hs)
      have hX : 0 ≤ (X : ℝ) / d := by positivity
      have h₁ := mul_le_mul_of_nonneg_left hu hX
      have h₂ := mul_le_mul_of_nonneg_left he hX
      have h₃ := mul_nonneg hX hb
      rw [pow_zero, pow_zero, div_one, abs_le]
      change -(1 + (X : ℝ) / d * errWeight Q) ≤ ((sift X d t Q u v).card : ℝ) -
        X / (d : ℝ) * mainWeight Q ∧ _
      constructor <;> linarith only [hc, h₁, h₂, h₃, (abs_le.mp (progression X d t hd)).2,
        Nat.cast_nonneg (α := ℝ) (sift X d t Q u v).card]
    | succ k =>
      have hi := ih d t (k+1) hd hp'
      have hd' := Nat.mul_pos hd hpp.pos
      have ih' (r : ℕ) := ih (d*p) (Nat.chineseRemainder hcop t r) k hd' (by
        intro q hq
        obtain ⟨hq', hcop', hne'⟩ := hp' q hq
        exact ⟨hq', hcop'.mul_left ((Nat.coprime_primes hpp hq').mpr
          (by rintro rfl; contradiction)), hne'⟩)
      have err := add_le_add (add_le_add hi (ih' (u p))) (ih' (v p))
      rw [sift_split X d t p P u v hcop hne, card_insert_of_notMem hnot, Nat.cast_add,
        Nat.cast_one, show mainWeight (insert p P) = (1 - 2 / p) * mainWeight P by
          exact prod_insert hnot, show errWeight (insert p P) = (1 + 4 / p) * errWeight P by
          exact prod_insert hnot]
      have hm : (X : ℝ) / d * ((1 - 2 / (p : ℝ)) * mainWeight P) = (X : ℝ) / d * mainWeight P -
          X / ((d*p : ℕ) : ℝ) * mainWeight P - X / ((d*p : ℕ) : ℝ) * mainWeight P := by
        push_cast; ring
      rw [hm, show ∀ a b c x y : ℝ, a-b-c-(x-y-y) = a-x-(b-y)-(c-y) by intros; ring]
      refine (abs_sub _ _).trans ((add_le_add_left (abs_sub _ _) _).trans (err.trans ?_))
      have hr := round_error P.card k
      push_cast
      rw [pow_succ (2 : ℝ)]
      linear_combination hr

private theorem exp_beats (k : ℕ) : ∀ᶠ n : ℕ in atTop, (n : ℝ)^k ≤ 2^n := by
  filter_upwards [(tendsto_pow_const_div_const_pow_of_one_lt k
    (by norm_num : (1 : ℝ) < 2)).eventually (gt_mem_nhds zero_lt_one)] with n h
  exact ((div_lt_one (by positivity : (0 : ℝ) < 2^n)).mp h).le

private def sieving (n j D : ℕ) :=
  ((scale n 48).primesLE \ (scale n j).primesLE) \ D.primeFactors

private theorem mass_sieving (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 48) :
    ∀ᶠ n in atTop, ∀ D : ℕ, 0 < D → D ≤ (scale n 48)^3 →
      (48 - (j : ℝ)) * log n - 2 ≤ mass (sieving n j D) ∧
      mass (sieving n j D) ≤ 48 * log n + 1 := by
  have ht : Tendsto (fun n => scale n j) atTop atTop :=
    tendsto_atTop_mono (fun n => scale_ge (n := n) (by omega)) tendsto_id
  filter_upwards [ht.eventually mertens, exp_beats 49, eventually_ge_atTop 3] with n hm he hn
  intro D hD hD'
  have hn' : 0 < n := by omega
  have h₁ := abs_le.mp (hm (scale n 48) (scale_mono hn' hj'))
  rw [scale_log hn' j, scale_log hn' 48] at h₁
  let A := (scale n 48).primesLE \ (scale n j).primesLE
  have hA : sieving n j D ⊆ A := sdiff_subset
  have hcount : 2 ^ D.primeFactors.card ≤ D := by
    calc
      _ = ∏ _p ∈ D.primeFactors, (2 : ℕ) := by simp
      _ ≤ ∏ p ∈ D.primeFactors, p := prod_le_prod₀ (fun _ _ => by decide)
        (fun _ hp => (Nat.mem_primeFactors.mp hp).1.two_le)
      _ ≤ _ := Nat.le_of_dvd hD (Nat.prod_primeFactors_dvd D)
  have hcard : D.primeFactors.card ≤ n^48 * 3 := by
    unfold scale at hD'
    rw [← pow_mul] at hD'
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hcount.trans hD')
  have hb : mass (A \ sieving n j D) ≤ 1 := by
    have hsub : A \ sieving n j D ⊆ D.primeFactors := by
      intro p hp
      obtain ⟨hp, hnot⟩ := mem_sdiff.mp hp
      exact by_contra fun h => hnot (mem_sdiff.mpr ⟨hp, h⟩)
    have hlo : ∀ b ∈ A \ sieving n j D, scale n j < b := by
      intro b hb
      obtain ⟨hb, hnot⟩ := Finset.mem_sdiff.mp (mem_sdiff.mp hb).1
      exact lt_of_not_ge fun h => hnot (Nat.mem_primesLE.mpr ⟨h, Nat.prime_of_mem_primesLE hb⟩)
    apply (mass_div (by unfold scale; positivity) hlo).trans
    rw [div_le_one (by unfold scale; positivity)]
    apply Nat.cast_le.mpr
    refine (card_le_card hsub).trans (hcard.trans ?_)
    calc
      _ ≤ n^48 * n := Nat.mul_le_mul_left _ hn
      _ = n^49 := by ring
      _ ≤ 2^n := by exact_mod_cast he
      _ ≤ scale n j := Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by omega) _)
  have hsum : mass (A \ sieving n j D) + mass (sieving n j D) = mass A := sum_sdiff hA
  have hmono := mass_mono hA
  have hlog := Real.log_natCast_nonneg n
  unfold A at hsum hmono
  push_cast at h₁
  constructor <;> nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hlog]

private theorem weights {n j l D : ℕ} (hn : 0 < n) (hl : l + 1 + 2 * j = 96)
    (h : (48 - (j : ℝ)) * log n - 2 ≤ mass (sieving n j D) ∧
      mass (sieving n j D) ≤ 48 * log n + 1) :
    mainWeight (sieving n j D) ≤ exp 4 / (n : ℝ)^(l+1) ∧
      errWeight (sieving n j D) ≤ exp 4 * (n : ℝ)^192 := by
  let P := sieving n j D
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hprod (t : ℝ) (ht : ∀ p ∈ P, 0 ≤ 1 + t / p) :
      ∏ p ∈ P, (1 + t / p) ≤ exp (t * mass P) := by
    rw [mass, mul_sum, exp_sum]
    refine prod_le_prod₀ ht fun p _ => ?_
    rw [div_eq_mul_inv, add_comm]
    exact add_one_le_exp _
  have hl' : ((l+1 : ℕ) : ℝ) + 2 * j = 96 := by exact_mod_cast hl
  constructor
  · have hmain := hprod (-2) (fun p hp => by
      have hp' := Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp (mem_sdiff.mp hp).1).1
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp'.pos
      rw [neg_div, ← sub_eq_add_neg, sub_nonneg, div_le_one hp0]
      exact_mod_cast hp'.two_le)
    simp only [neg_div, ← sub_eq_add_neg] at hmain
    apply hmain.trans
    rw [← exp_log hn', ← exp_nat_mul, ← exp_sub, exp_le_exp]
    unfold P
    nlinarith [h.1, congrArg (· * log n) hl']
  · apply (hprod 4 (fun _ _ => by positivity)).trans
    rw [← exp_log hn', ← exp_nat_mul, ← exp_add, exp_le_exp]
    unfold P
    push_cast; linarith [h.2]

private theorem rounding_bound {n x : ℕ} (hn : 5 ≤ n) (hx : scale n 50 ≤ x)
    (j D : ℕ) : (1 + 2 * ((sieving n j D).card : ℝ))^n * 2^n ≤ (x : ℝ) := by
  have hc : (sieving n j D).card ≤ scale n 48 := by
    have hs : sieving n j D ⊆ Icc 1 (scale n 48) := by
      intro p hp
      obtain ⟨h₁,h₂⟩ := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp (mem_sdiff.mp hp).1).1
      exact mem_Icc.mpr ⟨h₂.one_le, h₁⟩
    simpa using card_le_card hs
  have hn0 : 0 < n := by omega
  have hbig : (1 + 2 * (sieving n j D).card) * 2 ≤ 2 ^ (n^48 + 3) := by
    rw [pow_add]
    have ht : 0 < scale n 48 := by unfold scale; positivity
    unfold scale at hc ht
    omega
  have ht : (n^48 + 3)*n ≤ n^50 := by
    have hh1 : 1 ≤ n^48 := Nat.one_le_pow _ _ hn0
    have hh2 := Nat.mul_le_mul_left (n^48) hn
    rw [pow_succ n 49, pow_succ n 48]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [← mul_pow]
  exact_mod_cast (Nat.pow_le_pow_left hbig n).trans (by
    rw [← pow_mul]; exact (Nat.pow_le_pow_right (by decide) ht).trans hx)

-- Two excluded classes at each prime give exponent 2(48-j), with one power of n
-- reserved for the constants. D allows the omission of primes where classes coincide.
private theorem uniform_sieve (j l : ℕ) (hj : 1 ≤ j) (hl : l + 1 + 2 * j = 96) :
    ∀ᶠ n in atTop, ∀ D : ℕ, 0 < D → D ≤ (scale n 48)^3 →
      ∀ u v : ℕ → ℕ, (∀ p ∈ sieving n j D, ¬ u p ≡ v p [MOD p]) →
      ∀ x : ℕ, scale n 50 ≤ x → ∀ T ⊆ Ioc x (2*x),
        (∀ b ∈ T, ∀ p ∈ sieving n j D, ¬ b ≡ u p [MOD p] ∧ ¬ b ≡ v p [MOD p]) →
        mass T ≤ 1 / (n : ℝ)^l := by
  have hbig : ∀ᶠ n : ℕ in atTop, 6 * exp 4 + 1 ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [mass_sieving j hj (by omega), exp_beats (l+1+192), hbig,
    eventually_ge_atTop 5] with n hm he hlarge hn
  intro D hd hu u v hne x hx T hT hf
  have hn' : 0 < n := by omega
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hx' : 0 < x := hn'.trans_le ((scale_ge (by decide : 50 ≠ 0)).trans hx)
  have hx0 : 0 < (x : ℝ) := by exact_mod_cast hx'
  let P := sieving n j D
  have hs : T ⊆ sift (3*x) 1 0 P u v := by
    intro b hb
    refine mem_filter.mpr ⟨mem_range.mpr ?_, Nat.modEq_one, hf b hb⟩
    have h := (mem_Ioc.mp (hT hb)).2; omega
  have hc := (abs_le.mp (sift_error (3*x) 1 0 n P u v one_pos (fun p hp =>
    ⟨Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp (mem_sdiff.mp hp).1).1,
      Nat.coprime_one_left p, hne p hp⟩))).2
  simp only [Nat.cast_one, div_one, Nat.cast_mul, Nat.cast_ofNat] at hc
  have hct : (T.card : ℝ) ≤ ((sift (3*x) 1 0 P u v).card : ℝ) := Nat.cast_le.mpr (card_le_card hs)
  obtain ⟨hmain,herr⟩ := weights hn' hl (hm D hd hu)
  have hmain' := mul_le_mul_of_nonneg_left hmain (show (0 : ℝ) ≤ 3*x by positivity)
  have herr' : 3*(x : ℝ) / 2^n * errWeight P ≤ 3*x * exp 4 / (n : ℝ)^(l+1) := by
    calc
      _ ≤ 3*(x : ℝ) / (n : ℝ)^(l+1+192) * (exp 4 * (n : ℝ)^192) := by
        exact (mul_le_mul_of_nonneg_left herr (by positivity : (0 : ℝ) ≤ 3*x/2^n)).trans
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) (by positivity) he)
            (by positivity))
      _ = _ := by rw [pow_add _ (l+1) 192]; field_simp
  have hr : (1 + 2 * (P.card : ℝ))^n ≤ (x : ℝ) / (n : ℝ)^(l+1) := by
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hn1 (Nat.le_add_right (l+1) 192)).trans he)
      (by positivity)).trans (rounding_bound hn hx j D)
  have hb : (T.card : ℝ) ≤ (x : ℝ) * (6 * exp 4 + 1) / (n : ℝ)^(l+1) := by
    unfold P at *
    simp only [div_eq_mul_inv] at hc hmain' herr' hr ⊢
    linarith only [hc, hct, hmain', herr', hr]
  apply (mass_div hx' (fun b hb => (mem_Ioc.mp (hT hb)).1)).trans
  apply (div_le_div_of_nonneg_right hb hx0.le).trans
  field_simp
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right hlarge (by positivity)

private theorem few_missed : ∀ᶠ n in atTop, mass (missed n (pool n)) ≤ 1 := by
  filter_upwards [uniform_sieve 20 55 (by decide) (by decide), eventually_ge_atTop 2] with n H hn
  have hn' : 0 < n := by omega
  have hrows : sieving n 20 1 = rows n := by simp [sieving, rows]
  have h := H 1 one_pos (Nat.one_le_pow _ _ (by unfold scale; positivity))
    (fun _ => 0) (fun p => p - 1) (by
      rw [hrows]
      intro p hp he
      have hp' := (row_info hp).1.two_le
      have hd := Nat.modEq_zero_iff_dvd.mp he.symm
      have hh := Nat.le_of_dvd (show 0 < p-1 by omega) hd
      omega)
  rw [hrows] at h
  have hpool {b} (hb : b ∈ missed n (pool n)) :
      scale n 50 < b ∧ b ≤ scale n 51 ∧ b.Prime := by
    obtain ⟨h₁, h₂⟩ := mem_sdiff.mp (mem_filter.mp hb).1
    obtain ⟨hu, hp⟩ := Nat.mem_primesLE.mp h₁
    exact ⟨lt_of_not_ge fun hle => h₂ (Nat.mem_primesLE.mpr
      ⟨hle.trans (Nat.le_self_pow (by decide) _), hp⟩), hu, hp⟩
  have hdy := dyadic (missed n (pool n)) (scale n 50) (n^51) (1 / (n : ℝ)^55)
    (by unfold scale; positivity) (by
      intro T hT x hx htx
      apply h x hx T htx
      intro b hb p hp
      obtain ⟨hb', -, hbp⟩ := hpool (hT hb)
      obtain ⟨hp', -, hpl⟩ := row_info hp
      constructor
      · intro he
        have heq := (Nat.prime_dvd_prime_iff_eq hp' hbp).mp (Nat.modEq_zero_iff_dvd.mp he)
        exact (hpl.trans (scale_mono hn' (by decide : 48 ≤ 50))).not_gt (heq.symm ▸ hb')
      · intro he
        have he' := he.add_right 1
        rw [Nat.sub_add_cancel hp'.one_le] at he'
        exact (mem_filter.mp (hT hb)).2 p hp ((he'.dvd_iff (dvd_refl _)).mpr (dvd_refl _)))
      (fun _ hb => mem_Ioc.mpr ⟨(hpool hb).1, (hpool hb).2.1⟩)
  apply hdy.trans
  rw [Nat.cast_pow, ← mul_div_assoc, mul_one, div_le_one (by positivity)]
  exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ n by omega)) (by decide)

private def inverseResidue (a p : ℕ) : ℕ := ((a : ZMod p)⁻¹).val

private theorem inverse_spec {a p : ℕ} (h : a.Coprime p) :
    a * inverseResidue a p ≡ 1 [MOD p] := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_one]
  exact ZMod.mul_val_inv h

private theorem inverse_avoid {a b p : ℕ} (hp : p.Prime) (hcop : a.Coprime p)
    (hpr : (a * b - 1).Prime) (hlt : p < a * b - 1) : ¬ b ≡ inverseResidue a p [MOD p] := by
  intro h
  have h' : a*b ≡ 1 [MOD p] := (h.mul_left a).trans (inverse_spec hcop)
  have hd := (Nat.modEq_iff_dvd' (show 1 ≤ a*b by omega)).mp h'.symm
  exact hlt.ne ((Nat.prime_dvd_prime_iff_eq hp hpr).mp hd)

-- For two distinct rows, the forbidden residues for a common column are the inverses
-- of the row labels, except at primes dividing ac|a-c|.
private theorem few_common : ∀ᶠ n : ℕ in atTop, ∀ a ∈ rows n, ∀ c ∈ rows n, a ≠ c →
    ∀ T ⊆ cols n, (∀ b ∈ T, (a * b - 1).Prime ∧ (c * b - 1).Prime) →
    ∀ x : ℕ, scale n 50 ≤ x → T ⊆ Ioc x (2*x) → mass T ≤ 1 / (n : ℝ)^93 := by
  filter_upwards [uniform_sieve 1 93 (by decide) (by decide), eventually_ge_atTop 2] with n H hn
  intro a ha c hc hne T ht hpr x hx htx
  obtain ⟨hpa, -, hau⟩ := row_info ha
  obtain ⟨hpc, -, hcu⟩ := row_info hc
  let D := a * c * (max a c - min a c)
  have hD : 0 < D := Nat.mul_pos (Nat.mul_pos hpa.pos hpc.pos) (by omega)
  have hDu : D ≤ (scale n 48)^3 := by
    rw [pow_succ, sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul hau hcu) (by omega)
  have hinfo {p : ℕ} (hp : p ∈ sieving n 1 D) : p.Prime ∧ p ≤ scale n 48 ∧
      a.Coprime p ∧ c.Coprime p ∧ ¬ a ≡ c [MOD p] := by
    obtain ⟨h₁, h₂⟩ := mem_sdiff.mp hp
    obtain ⟨hpl, hpp⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp h₁).1
    have hd : ¬ p ∣ D := fun hd => h₂ (Nat.mem_primeFactors.mpr ⟨hpp, hd, hD.ne'⟩)
    simp only [D, hpp.dvd_mul, not_or] at hd
    refine ⟨hpp, hpl, (hpp.coprime_iff_not_dvd.mpr hd.1.1).symm,
      (hpp.coprime_iff_not_dvd.mpr hd.1.2).symm, fun he => hd.2 ?_⟩
    rcases le_total a c with h | h
    · rw [max_eq_right h, min_eq_left h]; exact (Nat.modEq_iff_dvd' h).mp he
    · rw [max_eq_left h, min_eq_right h]; exact (Nat.modEq_iff_dvd' h).mp he.symm
  apply H D hD hDu (inverseResidue a) (inverseResidue c) _ x hx T htx
  · intro b hb p hp
    obtain ⟨hpp, hpl, hca, hcc, -⟩ := hinfo hp
    have hlt := hpl.trans_lt ((scale_mono (n := n) (by omega) (by decide : 48 ≤ 50)).trans_lt
      (mem_Ioc.mp (ht hb)).1)
    have ha' := Nat.mul_le_mul_right b hpa.two_le
    have hc' := Nat.mul_le_mul_right b hpc.two_le
    refine ⟨inverse_avoid hpp hca (hpr b hb).1 ?_, inverse_avoid hpp hcc (hpr b hb).2 ?_⟩ <;> omega
  · intro p hp he
    obtain ⟨hpp, -, hca, hcc, hne'⟩ := hinfo hp
    have h₁ := inverse_spec hca
    have h₂ := inverse_spec hcc
    have h₃ := (he.mul_left c).trans h₂
    have hcop := Nat.coprime_of_mul_modEq_one a
      (show inverseResidue a p * a ≡ 1 [MOD p] by rw [mul_comm]; exact h₁)
    exact hne' (Nat.ModEq.cancel_right_of_coprime hcop.symm (h₁.trans h₃.symm))

-- The selector g assigns each prime to a single factorisation p+1 = ab. This makes
-- the two off-diagonal primes distinct whenever the rows are distinct.
private abbrev adj (S : Finset ℕ) (g : ℕ → ℕ) (a b : ℕ) : Prop :=
  a * b - 1 ∈ S ∧ g (a * b - 1) = a

private def common (n : ℕ) (S : Finset ℕ) (g : ℕ → ℕ) (a c : ℕ) :=
  (cols n).filter fun b => adj S g a b ∧ adj S g c b

private theorem no_far {n : ℕ} {S : Finset ℕ} (g : ℕ → ℕ) (hfree : ¬ Rect S)
    {a c : ℕ} (ha : a ∈ rows n) (hc : c ∈ rows n) (hfar : 2 * a ≤ c)
    {b d : ℕ} (hb : b ∈ common n S g a c) (hd : d ∈ common n S g a c) : d < 2*b := by
  obtain ⟨hb, ⟨hab, heab⟩, hcb, hecb⟩ := mem_filter.mp hb
  obtain ⟨hd, ⟨had, head⟩, hcd, hecd⟩ := mem_filter.mp hd
  have ha' := (row_info ha).1.pos
  have hc' := (row_info hc).1.pos
  have hb' := Nat.zero_lt_of_lt (mem_Ioc.mp hb).1
  have hd' := Nat.zero_lt_of_lt (mem_Ioc.mp hd).1
  by_contra! hbd
  refine hfree ⟨_, _, _, _, hab, had, hcb, hcd, ?_, ?_, ?_, ?_⟩
  · rw [Nat.sub_add_cancel (Nat.mul_pos ha' hb'), Nat.sub_add_cancel (Nat.mul_pos ha' hd'),
      mul_left_comm]
    exact Nat.mul_le_mul_left _ hbd
  · rw [Nat.sub_add_cancel (Nat.mul_pos ha' hb'), Nat.sub_add_cancel (Nat.mul_pos hc' hb'),
      ← mul_assoc]
    exact Nat.mul_le_mul_right _ hfar
  · intro he
    rw [he, hecb] at head
    omega
  · rw [Nat.sub_add_cancel (Nat.mul_pos ha' hb'), Nat.sub_add_cancel (Nat.mul_pos hc' hd'),
      Nat.sub_add_cancel (Nat.mul_pos ha' hd'), Nat.sub_add_cancel (Nat.mul_pos hc' hb')]
    ring

private theorem common_mass : ∀ᶠ n in atTop, ∀ S ⊆ pool n, ¬ Rect S → ∀ g : ℕ → ℕ,
    ∀ a ∈ rows n, ∀ c ∈ rows n, a < c →
      mass (common n S g a c) ≤ 2 / (n : ℝ)^93 +
        (if c < 2*a then 1 / (n : ℝ)^41 else 0) := by
  filter_upwards [few_common, eventually_ge_atTop 2] with n H hn
  intro S hs hfree g a ha c hc hac
  let T := common n S g a c
  have hsub : T ⊆ cols n := filter_subset _ _
  have hp {b : ℕ} (hb : b ∈ T) : (a*b-1).Prime ∧ (c*b-1).Prime := by
    obtain ⟨-, hb₁, hb₂⟩ := mem_filter.mp hb
    exact ⟨Nat.prime_of_mem_primesLE (mem_sdiff.mp (hs hb₁.1)).1,
      Nat.prime_of_mem_primesLE (mem_sdiff.mp (hs hb₂.1)).1⟩
  have h (V : Finset ℕ) (hv : V ⊆ T) := H a ha c hc hac.ne V (hv.trans hsub)
    (fun _ hb => hp (hv hb))
  split_ifs with hca
  · have hy := dyadic T (scale n 50) (n^52) _ (by unfold scale; positivity) h hsub
    rw [Nat.cast_pow, show (n : ℝ)^52 * (1 / (n : ℝ)^93) = 1 / (n : ℝ)^41 by
      have hn' : 0 < n := by omega
      field_simp] at hy
    exact hy.trans (le_add_of_nonneg_left (by positivity))
  · rcases T.eq_empty_or_nonempty with ht | ht
    · change mass T ≤ _
      simp only [ht, mass, sum_empty]
      positivity
    let b := T.min' ht
    have hb : b ∈ T := T.min'_mem ht
    have hb' := (mem_Ioc.mp (hsub hb)).1
    have htop {d} (hd : d ∈ T) := no_far g hfree ha hc (le_of_not_gt hca) hb hd
    have hbot {d} (hd : d ∈ T) : b ≤ d := T.min'_le d hd
    have h₁ := h {b} (singleton_subset_iff.mpr hb) (b-1) (by omega)
      (singleton_subset_iff.mpr (mem_Ioc.mpr (by
        have := scale_ge (n := n) (by decide : 50 ≠ 0); omega)))
    have h₂ := h (T \ {b}) sdiff_subset b hb'.le (by
      intro d hd
      obtain ⟨hd, hne⟩ := mem_sdiff.mp hd
      exact mem_Ioc.mpr ⟨lt_of_le_of_ne (hbot hd) (Ne.symm (mt mem_singleton.mpr hne)),
        (htop hd).le⟩)
    have hsum : mass (T \ {b}) + mass {b} = mass T := sum_sdiff (singleton_subset_iff.mpr hb)
    rw [← hsum, add_zero, show (2 : ℝ) = 1 + 1 by norm_num, add_div]
    exact add_le_add h₂ h₁

-- For a ≤ c the three terms cover the diagonal, separated rows (common columns
-- within a factor two in the absence of a rectangle), and nearby rows respectively.
private def cost (n a c : ℕ) : ℝ :=
  (if a = c then (n : ℝ)^52 else 0) + 2 / (n : ℝ)^93 +
    (if a < c ∧ c < 2*a then 1 / (n : ℝ)^41 else 0)

private theorem cost_nonneg (n a c : ℕ) : 0 ≤ cost n a c := by
  unfold cost
  split_ifs <;> positivity

private theorem cost_sum : ∀ᶠ n in atTop, ∀ a ∈ rows n,
    ∑ c ∈ rows n, (c : ℝ)⁻¹ * cost n a c ≤ 7 / (n : ℝ)^61 := by
  filter_upwards [rows_mass, exp_beats 113, eventually_ge_atTop 2] with n hm he hn
  intro a ha
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have ha' : (n : ℝ)^113 ≤ a := by
    refine he.trans (le_trans ?_ (Nat.cast_le.mpr (row_info ha).2.1.le))
    exact_mod_cast (show 2^n ≤ scale n 20 from
        Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide) _))
  have hdiag : (a : ℝ)⁻¹ * (n : ℝ)^52 ≤ 1 / (n : ℝ)^61 := by
    have hapos : (0 : ℝ) < a := by exact_mod_cast (row_info ha).1.pos
    field_simp
    exact ha'
  have hmid : mass (rows n) * (2 / (n : ℝ)^93) ≤ 2 / (n : ℝ)^61 := by
    apply (mul_le_mul_of_nonneg_right hm (by positivity : (0 : ℝ) ≤ 2 / n^93)).trans
    field_simp
    exact one_le_pow₀ hn'
  have hclose := close_mass (n := n) (by omega) ha
  have hnear : mass ((rows n).filter (fun c => a < c ∧ c < 2*a)) * (1 / (n : ℝ)^41) ≤
      4 / (n : ℝ)^61 := by
    apply (mul_le_mul_of_nonneg_right hclose (by positivity : (0 : ℝ) ≤ 1 / n^41)).trans
    field_simp; exact le_rfl
  unfold cost
  simp only [mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq, ite_eq_left ha]
  rw [← sum_mul, ← sum_filter, ← sum_mul]
  refine (add_le_add (add_le_add hdiag hmid) hnear).trans ?_
  rw [← add_div, ← add_div]; norm_num

private def degree (n : ℕ) (S : Finset ℕ) (g : ℕ → ℕ) (b : ℕ) : ℝ :=
  ∑ a ∈ rows n, if adj S g a b then (a : ℝ)⁻¹ else 0

private theorem energy (n : ℕ) (S : Finset ℕ) (g : ℕ → ℕ) :
    ∑ b ∈ cols n, (b : ℝ)⁻¹ * degree n S g b ^ 2 =
      ∑ a ∈ rows n, ∑ c ∈ rows n, (a : ℝ)⁻¹ * (c : ℝ)⁻¹ * mass (common n S g a c) := by
  simp only [degree, sq, sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [mass, common, sum_filter, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  split_ifs <;> first | tauto | ring

private theorem small_energy : ∀ᶠ n in atTop, ∀ S ⊆ pool n, ¬ Rect S → ∀ g : ℕ → ℕ,
    ∑ b ∈ cols n, (b : ℝ)⁻¹ * degree n S g b ^ 2 ≤ 14 / (n : ℝ)^59 := by
  filter_upwards [common_mass, cost_sum, rows_mass, eventually_ge_atTop 2] with n H hc hm hn
  intro S hs hfree g
  have hcost : ∀ a ∈ rows n, ∀ c ∈ rows n, a ≤ c → mass (common n S g a c) ≤ cost n a c := by
    intro a ha c hca hac
    rcases hac.eq_or_lt with h | h
    · subst c
      have hle := (mass_mono (show common n S g a a ⊆ cols n from filter_subset _ _)).trans
        (cols_mass n)
      simp only [cost, ite_true, lt_self_iff_false, false_and, ite_false, add_zero]
      exact hle.trans (le_add_of_nonneg_right (by positivity))
    · simpa [cost, h, h.ne] using H S hs hfree g a ha c hca h
  let u := fun a c : ℕ => (a : ℝ)⁻¹ * ((c : ℝ)⁻¹ * cost n a c)
  have hu : ∑ a ∈ rows n, ∑ c ∈ rows n, u a c ≤ 7 / (n : ℝ)^59 := by
    unfold u
    simp_rw [← mul_sum]
    calc
      _ ≤ ∑ a ∈ rows n, (a : ℝ)⁻¹ * (7 / (n : ℝ)^61) :=
        sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hc a ha) (by positivity)
      _ ≤ (n : ℝ)^2 * (7 / (n : ℝ)^61) := by
        rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hm (by positivity)
      _ = 7 / (n : ℝ)^59 := by
        have hn' : 0 < n := by omega
        field_simp
  rw [energy]
  calc
    _ ≤ ∑ a ∈ rows n, ∑ c ∈ rows n, (u a c + u c a) := by
      refine sum_le_sum fun a ha => sum_le_sum fun c hca => ?_
      unfold u
      rw [← mul_assoc, ← mul_assoc (c : ℝ)⁻¹, mul_comm (c : ℝ)⁻¹, ← mul_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases le_total a c with h | h
      · exact (hcost a ha c hca h).trans (le_add_of_nonneg_right (cost_nonneg _ _ _))
      · rw [show common n S g a c = common n S g c a by simp [common, and_comm]]
        exact (hcost c hca a ha h).trans (le_add_of_nonneg_left (cost_nonneg _ _ _))
    _ ≤ _ := by
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun a c => u c a)]
      exact (add_le_add hu hu).trans (by rw [← add_div]; norm_num)

private theorem small_degree : ∀ᶠ n in atTop, ∀ S ⊆ pool n, ¬ Rect S → ∀ g : ℕ → ℕ,
    ∑ b ∈ cols n, (b : ℝ)⁻¹ * degree n S g b ≤ 1 / 2 := by
  filter_upwards [small_energy, eventually_ge_atTop 60] with n he hn
  intro S hs hfree g
  let f := fun b : ℕ => √((b : ℝ)⁻¹)
  have hsq (b : ℕ) : f b ^ 2 = (b : ℝ)⁻¹ := sq_sqrt (by positivity)
  have hcs := sum_mul_sq_le_sq_mul_sq (cols n) f (fun b => f b * degree n S g b)
  simp only [← mul_assoc, ← sq, mul_pow, hsq] at hcs
  have hnonneg : 0 ≤ ∑ b ∈ cols n, (b : ℝ)⁻¹ * degree n S g b ^ 2 := by positivity
  have h := hcs.trans (mul_le_mul (cols_mass n) (he S hs hfree g) hnonneg (by positivity))
  have h60 : (60 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by linarith
  have he' : (n : ℝ)^52 * (14 / (n : ℝ)^59) ≤ (1/2 : ℝ)^2 := by
    field_simp
    linarith [le_self_pow₀ (by linarith : 1 ≤ (n : ℝ)) (by decide : 7 ≠ 0)]
  exact le_of_sq_le_sq (h.trans he') (by norm_num)

private theorem cover {n : ℕ} (hn : 2 ≤ n) {S : Finset ℕ} (hs : S ⊆ pool n) :
    ∃ g, mass (S \ missed n S) ≤ 2 * ∑ b ∈ cols n, (b : ℝ)⁻¹ * degree n S g b := by
  let T := S \ missed n S
  have hrepr : ∀ p : ℕ, ∃ a : ℕ, p ∈ T → a ∈ rows n ∧ a ∣ p + 1 := by
    intro p
    by_cases hp : p ∈ T
    · obtain ⟨hp, hno⟩ := mem_sdiff.mp hp
      have hdiv : ∃ a ∈ rows n, a ∣ p + 1 := by
        by_contra! h
        exact hno (mem_filter.mpr ⟨hp, h⟩)
      obtain ⟨a, ha⟩ := hdiv
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose g hg using hrepr
  let b := fun p => (p + 1) / g p
  have he {p} (hp : p ∈ T) : g p * b p = p + 1 := Nat.mul_div_cancel' (hg p hp).2
  have hb {p} (hp : p ∈ T) : b p ∈ cols n := by
    have hn0 : 0 < n := by omega
    obtain ⟨h₁, h₂⟩ := mem_sdiff.mp (hs (mem_sdiff.mp hp).1)
    obtain ⟨hp', hpr⟩ := Nat.mem_primesLE.mp h₁
    have hlo : (scale n 50)^2 < p := lt_of_not_ge fun h => h₂ (Nat.mem_primesLE.mpr ⟨h,hpr⟩)
    have ha := row_info (hg p hp).1
    have hg' : g p ≤ scale n 50 := ha.2.2.trans (scale_mono hn0 (by decide))
    refine mem_Ioc.mpr ⟨lt_of_not_ge fun h => ?_, ?_⟩
    · have hm := Nat.mul_le_mul hg' h
      rw [he hp, ← sq] at hm
      omega
    · have hle := Nat.mul_le_mul_left (g p) (scale_mono (n := n) hn0 (by decide : 51 ≤ 52))
      apply (Nat.mul_le_mul_left_iff ha.1.pos).mp
      rw [he hp]
      have hbig := Nat.mul_le_mul_right (scale n 51) ha.1.two_le
      have := scale_ge (n := n) (by decide : 51 ≠ 0)
      omega
  let F := fun x : ℕ × ℕ => 2 * ((x.1 : ℝ)⁻¹ *
    (if adj S g x.2 x.1 then (x.2 : ℝ)⁻¹ else 0))
  have hinj : Set.InjOn (fun p => (b p, g p)) (T : Set ℕ) := by
    intro p hp q hq h
    have h' := congrArg (fun x : ℕ × ℕ => x.2 * x.1) h
    exact Nat.succ.inj ((he hp).symm.trans (h'.trans (he hq)))
  refine ⟨g, le_trans ?_ (show ∑ x ∈ cols n ×ˢ rows n, F x ≤ _ from le_of_eq ?_)⟩
  · apply sum_le_sum_of_injOn _ hinj
    · rintro _ hx
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      exact mem_product.mpr ⟨hb hp, (hg p hp).1⟩
    · intro p hp
      have hpr := Nat.prime_of_mem_primesLE (mem_sdiff.mp (hs (mem_sdiff.mp hp).1)).1
      have ha : adj S g (g p) (b p) := by simp [adj, he hp, (mem_sdiff.mp hp).1]
      simp only [F, ite_eq_left ha, ← mul_inv, mul_comm (b p : ℝ), ← Nat.cast_mul, he hp]
      have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hpr.one_le
      have hp0 : (0 : ℝ) < p := by linarith
      push_cast
      field_simp
      linarith
    · intro x _ _; unfold F; split_ifs <;> positivity
  · rw [sum_product]
    simp only [F, degree, mul_sum]

private theorem thin : ∀ᶠ n in atTop, ∀ S ⊆ pool n, ¬ Rect S → mass S ≤ 2 := by
  filter_upwards [small_degree, few_missed, eventually_ge_atTop 2] with n hd hm hn
  intro S hs hfree
  obtain ⟨g, hg⟩ := cover hn hs
  have h := hd S hs hfree g
  have hle : mass (missed n S) ≤ 1 := (mass_mono (filter_subset_filter _ hs)).trans hm
  have he : mass (S \ missed n S) + mass (missed n S) = mass S := sum_sdiff (filter_subset _ _)
  linarith

private theorem enough (P : ℕ) (M : ℝ) : ∃ U : Finset ℕ,
    (∀ p ∈ U, p.Prime ∧ P < p) ∧ M + 2 ≤ mass U ∧ ∀ S ⊆ U, ¬ Rect S → mass S ≤ 2 := by
  obtain ⟨n, hn, hM, hP⟩ := (thin.and ((abundant.eventually (eventually_ge_atTop (M + 2))).and
    (eventually_ge_atTop P))).exists
  refine ⟨pool n, ?_, hM, hn⟩
  intro p hp
  obtain ⟨hp, hnot⟩ := mem_sdiff.mp hp
  have hpr := Nat.prime_of_mem_primesLE hp
  refine ⟨hpr, lt_of_not_ge fun h => hnot (Nat.mem_primesLE.mpr ⟨h.trans ?_, hpr⟩)⟩
  exact hP.trans ((Nat.le_self_pow (by decide : 50 ≠ 0) n).trans
    ((Nat.lt_two_pow_self).le.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)))

private theorem step_ratio {p q r s : ℕ} (hp : 0 < p)
    (hq : 2 * (p + 1) ≤ q + 1) (hr : 2 * (p + 1) ≤ r + 1)
    (he : (p + 1) * (s + 1) = (q + 1) * (r + 1)) :
    1 + 1 / (4 * (p : ℝ)) ≤ (q : ℝ) * r / (p * s) ∧
      (q : ℝ) * r / (p * s) ≤ 1 + 1 / (p : ℝ) := by
  have hs : q < s := by
    apply Nat.lt_of_succ_lt_succ
    apply Nat.lt_of_mul_lt_mul_left (a := p + 1)
    rw [he, mul_comm (p + 1)]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hs' : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have h₁ : 2 * ((p : ℝ) + 1) ≤ q + 1 := by exact_mod_cast hq
  have h₂ : 2 * ((p : ℝ) + 1) ≤ r + 1 := by exact_mod_cast hr
  have he' : ((p : ℝ) + 1) * (s + 1) = (q + 1) * (r + 1) := by exact_mod_cast he
  constructor
  · have h := mul_le_mul (show (q : ℝ) + 1 ≤ 2 * (q - (p : ℝ)) by linarith)
      (show (r : ℝ) + 1 ≤ 2 * (r - (p : ℝ)) by linarith) (by positivity) (by linarith)
    have h' : (s : ℝ) ≤ 4 * (p + (s : ℝ) - q - r) := by
      apply le_of_mul_le_mul_left _ (show (0 : ℝ) < p + 1 by positivity)
      nlinarith only [h, he', hp']
    field_simp
    linarith
  · field_simp
    linarith [Nat.cast_nonneg (α := ℝ) r]

-- Removing the four primes costs at most 4/p in reciprocal mass, whereas multiplying
-- the ratio by qr/(ps) gains at least 1/(4p) until the target is reached.
private theorem pack (α δ : ℝ) (hα : 1 < α) (hδ : 0 < δ) (U : Finset ℕ)
    (hu : ∀ p ∈ U, p.Prime ∧ 1 / (p : ℝ) ≤ δ)
    (hfree : ∀ S ⊆ U, ¬ Rect S → mass S ≤ 2) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ sigma 1 m = sigma 1 n ∧
      (∀ p : ℕ, p.Prime → p ∣ m * n → p ∈ U) ∧
      1 ≤ (m : ℝ) / n ∧ (α ≤ (m : ℝ) / n ∨ 1 + (mass U - 2) / 16 ≤ (m : ℝ) / n) ∧
      (m : ℝ) / n ≤ α * (1 + δ) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
  have htop : 1 ≤ α * (1 + δ) := by nlinarith
  by_cases hrect : Rect U
  · obtain ⟨p, q, r, s, hp, hq, hr, hs, h₁, h₂, hqr, he⟩ := hrect
    have pp := (hu p hp).1
    have pq := (hu q hq).1
    have pr := (hu r hr).1
    have ps := (hu s hs).1
    have hqs : q < s := by
      apply Nat.lt_of_succ_lt_succ
      apply Nat.lt_of_mul_lt_mul_left (a := p + 1)
      rw [he, mul_comm (p + 1)]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    let D : Finset ℕ := {p, q, r, s}
    have hD : D ⊆ U := by
      intro x hx
      simp only [D, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hsub : U \ D ⊂ U := ⟨sdiff_subset, fun h => (mem_sdiff.mp (h hp)).2 (by simp [D])⟩
    obtain ⟨m, n, hm, hn, hsig, hdvd, hrel, hlo, hhi⟩ := ih _ hsub
      (fun x hx => hu x (hsub.1 hx)) (fun S hS => hfree S (hS.trans hsub.1))
    by_cases hstop : α ≤ (m : ℝ) / n
    · exact ⟨m, n, hm, hn, hsig, fun x hx hd => hsub.1 (hdvd x hx hd), hrel, .inl hstop, hhi⟩
    have hl := hlo.resolve_left hstop
    have hcop (x : ℕ) (hx : x ∈ D) : x.Coprime (m * n) :=
      ((hu x (hD hx)).1.coprime_iff_not_dvd).mpr fun hd =>
        (mem_sdiff.mp (hdvd x (hu x (hD hx)).1 hd)).2 hx
    have hcopM : m.Coprime (q * r) :=
      (Nat.Coprime.of_dvd_right (dvd_mul_right _ _) (hcop q (by simp [D]))).symm.mul_right
        (Nat.Coprime.of_dvd_right (dvd_mul_right _ _) (hcop r (by simp [D]))).symm
    have hcopN : n.Coprime (p * s) :=
      (Nat.Coprime.of_dvd_right (dvd_mul_left _ _) (hcop p (by simp [D]))).symm.mul_right
        (Nat.Coprime.of_dvd_right (dvd_mul_left _ _) (hcop s (by simp [D]))).symm
    have hprime {x : ℕ} (hx : x.Prime) : sigma 1 x = x + 1 := by
      simpa [sum_range_succ, add_comm] using
        (ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hx)
    have hmass : mass D ≤ 4 * (p : ℝ)⁻¹ := by
      have hcard : D.card ≤ 4 := by
        unfold D
        exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
          (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))
      have hd : ∀ x ∈ D, (x : ℝ)⁻¹ ≤ (p : ℝ)⁻¹ := by
        intro x hx
        have hpx : p ≤ x := by simp only [D, mem_insert, mem_singleton] at hx; omega
        exact inv_anti₀ (by exact_mod_cast pp.pos) (Nat.cast_le.mpr hpx)
      have hsum := sum_le_card_nsmul D _ _ hd
      rw [nsmul_eq_mul] at hsum
      exact hsum.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity))
    have hadd : mass (U \ D) + mass D = mass U := sum_sdiff hD
    have hratio : ((m * (q * r) : ℕ) : ℝ) / (n * (p * s) : ℕ) =
        (m : ℝ) / n * ((q : ℝ) * r / (p * s)) := by push_cast; rw [div_mul_div_comm]
    obtain ⟨hbot, htop'⟩ := step_ratio pp.pos h₁ h₂ he
    refine ⟨m * (q * r), n * (p * s), Nat.mul_pos hm (Nat.mul_pos pq.pos pr.pos),
      Nat.mul_pos hn (Nat.mul_pos pp.pos ps.pos), ?_, ?_, ?_, Or.inr ?_, ?_⟩
    · rw [isMultiplicative_sigma.map_mul_of_coprime hcopM,
        isMultiplicative_sigma.map_mul_of_coprime hcopN,
        isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_primes pq pr).mpr hqr),
        isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_primes pp ps).mpr (by omega)),
        hprime pp, hprime pq, hprime pr, hprime ps, hsig, he]
    · intro x hx hdiv
      rw [show m * (q * r) * (n * (p * s)) = m * n * (q * r * (p * s)) by ring] at hdiv
      simp only [hx.dvd_mul, Nat.prime_dvd_prime_iff_eq hx pq,
        Nat.prime_dvd_prime_iff_eq hx pr, Nat.prime_dvd_prime_iff_eq hx pp,
        Nat.prime_dvd_prime_iff_eq hx ps] at hdiv
      rcases hdiv with (h | h) | ((h | h) | h | h)
      · exact hsub.1 (hdvd x hx (dvd_mul_of_dvd_left h n))
      · exact hsub.1 (hdvd x hx (dvd_mul_of_dvd_right h m))
      all_goals subst x; assumption
    · rw [hratio]
      exact one_le_mul_of_one_le_of_one_le hrel (le_trans (by simp) hbot)
    · rw [hratio]
      have hh := mul_le_mul_of_nonneg_left hbot (by positivity : 0 ≤ (m : ℝ) / n)
      have hpos : 0 < (p : ℝ) := by exact_mod_cast pp.pos
      rw [show 1 / (4 * (p : ℝ)) = (p : ℝ)⁻¹ / 4 by ring] at hh
      nlinarith [mul_le_mul_of_nonneg_right hrel (by positivity : 0 ≤ (p : ℝ)⁻¹)]
    · rw [hratio]
      exact mul_le_mul (le_of_not_ge hstop) (htop'.trans (by linarith [(hu p hp).2]))
        (by positivity) (by linarith)
  · have h := hfree U (Subset.refl _) hrect
    refine ⟨1, 1, one_pos, one_pos, rfl, ?_, by simp, Or.inr ?_, ?_⟩
    · intro p hp hd
      exact (hp.not_dvd_one (by simpa using hd)).elim
    · simp only [Nat.cast_one, div_one]; linarith
    · simpa using htop

private theorem exists_near (α : ℝ) (hα : 1 < α) (ε : ℝ) (hε : 0 < ε) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ sigma 1 m = sigma 1 n ∧ |(m : ℝ) / n - α| < ε := by
  have hα0 : 0 < α := by linarith
  let δ := ε / (2 * α)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨P, hP⟩ := exists_nat_one_div_lt hδ
  obtain ⟨U, hU, hM, hfree⟩ := enough P (16 * α)
  have hu (p : ℕ) (hp : p ∈ U) : p.Prime ∧ 1 / (p : ℝ) ≤ δ := by
    refine ⟨(hU p hp).1, le_trans ?_ hP.le⟩
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (hU p hp).2)
  obtain ⟨m, n, hm, hn, hs, -, -, hlo, hhi⟩ := pack α δ hα hδ U hu hfree
  refine ⟨m, n, hm, hn, hs, ?_⟩
  have he : α * δ = ε / 2 := by unfold δ; field_simp
  rw [abs_lt]
  rcases hlo with h | h <;> constructor <;> linarith

end

end MathlibExt.NumberTheory.EqualDivisorSumRatios

namespace MathlibExt.NumberTheory.EqualDivisorSumRatioErdosProblem823Wanted

open MathlibExt.NumberTheory.EqualDivisorSumRatios

@[expose] public section

/-- Erdős Problem 823 for `α > 1` (`α = 1` is met by `n_k = m_k`): for every real `α > 1` there
are sequences of positive integers `n_k`, `m_k` with `n_k / m_k → α` and `σ(n_k) = σ(m_k)` for
all `k`. -/
def equalDivisorSumRatios : Prop :=
  ∀ α : ℝ, 1 < α → ∃ a b : ℕ → ℕ, (∀ k, 0 < a k ∧ 0 < b k ∧
      ArithmeticFunction.sigma 1 (a k) = ArithmeticFunction.sigma 1 (b k)) ∧
    Filter.Tendsto (fun k => (a k : ℝ) / b k) Filter.atTop (nhds α)

/--
Resolved true: Pollack proved that every positive real number is a limit of ratios `m / n` with
`σ(m) = σ(n)` (Theorem 1; Erdős wrote that the analogue for `φ` is easy); erdosproblems.com/823
lists the problem as proved. Source: T. F. Bloom, Erdős Problems, Problem #823,
https://www.erdosproblems.com/823 (status PROVED) (not read; unverified); resolution:
P. Pollack, Remarks on fibers of the sum-of-divisors function, in Analytic Number Theory,
in honor of Helmut Maier's 60th birthday, Springer (2015), 305-320, Theorem 1: for every β > 0
and every ε > 0 there are integers m and n with σ(m) = σ(n) and |m/n - β| < ε, answering in the
affirmative a 1959 question of Erdős (not read; unverified).
-/
public theorem equalDivisorSumRatios_holds : equalDivisorSumRatios := by
  intro α hα
  have h := fun k : ℕ => exists_near α hα (1 / ((k : ℝ) + 1)) Nat.one_div_pos_of_nat
  choose a b ha hb hs hd using h
  refine ⟨a, b, fun k => ⟨ha k, hb k, hs k⟩, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun k hk => ?_⟩
  rw [Real.dist_eq]
  refine (hd k).trans_le (le_trans ?_ hN.le)
  gcongr

end

end MathlibExt.NumberTheory.EqualDivisorSumRatioErdosProblem823Wanted
