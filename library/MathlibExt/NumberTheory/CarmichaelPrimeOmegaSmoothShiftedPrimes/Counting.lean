/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CarmichaelPrimeOmegaSmoothShiftedPrimes.PrimeMass
import Mathlib.Analysis.Complex.ExponentialBounds
import MathlibExt.NumberTheory.PrimeCounting.ExplicitPrimeEstimates
import Mathlib.Tactic

/-!
# Counting prime predecessors with a divisor near the square root

Subtracting two smoothed sums caps the weight without losing the main term. Each index
contributes at most its von Mangoldt weight times `log X`, so the cost of discarding
small indices and higher prime powers can be estimated using Chebyshev's functions.
-/

open Finset Real Chebyshev
open scoped ArithmeticFunction.vonMangoldt

namespace MetaMathlibExt.SmoothShiftedPrimes

noncomputable section

private def cap (X : ℝ) (n : ℕ) := weight X n - weight (X / 2) n

private lemma cap_bounds {X : ℝ} (hx : 0 < X) (n : ℕ) : 0 ≤ cap X n ∧ cap X n ≤ 1 := by
  unfold cap weight
  rw [log_div hx.ne' (by norm_num)]
  have hl := log_two_gt_d9
  have hu := log_two_lt_d9
  constructor
  · exact sub_nonneg.mpr (max_le_max (by linarith) le_rfl)
  · rw [sub_le_iff_le_add]
    exact max_le (by linarith [le_max_left (log X - log 2 - log n) 0])
      (by linarith [le_max_right (log X - log 2 - log n) 0])

private def divisorWeight (S : Finset ℕ) (n : ℕ) := ∑ p ∈ S with p ∣ n - 1, log p

private def term (S : Finset ℕ) (X : ℝ) (n : ℕ) := Λ n * cap X n * divisorWeight S n

private lemma main_term {X : ℝ} (hx : 65536 ≤ X / 2) :
    X / 4 ≤ ∑ n ∈ Ioc 0 ⌊X⌋₊, Λ n * cap X n := by
  have hpos : 0 < X := by linarith
  have hψ := (ExplicitPrimeEstimates.theta_bounds_of_65536_le _ hx).2.trans
    (theta_le_psi (X / 2))
  calc
    X / 4 ≤ psi (X / 2) * log 2 := by
      have h := mul_le_mul hψ log_two_gt_d9.le (by norm_num) (psi_nonneg _)
      linarith
    _ = ∑ n ∈ Ioc 0 ⌊X / 2⌋₊, Λ n * cap X n := by
      rw [psi, sum_mul]
      refine sum_congr rfl fun n hn ↦ ?_
      obtain ⟨hn, hn'⟩ := mem_Ioc.mp hn
      have he := (Nat.le_floor_iff (by positivity : 0 ≤ X / 2)).mp hn'
      have hl := log_le_log (by positivity) he
      have hl' := log_le_log (by positivity) (he.trans (by linarith : X / 2 ≤ X))
      unfold cap weight
      rw [max_eq_left (sub_nonneg.mpr hl'), max_eq_left (sub_nonneg.mpr hl),
        log_div hpos.ne' (by norm_num)]
      ring
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (Ioc_subset_Ioc_right (Nat.floor_mono (by linarith : X / 2 ≤ X)))
      (fun n _ _ ↦ mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (cap_bounds hpos n).1)

private lemma lower {X γ : ℝ} {S : Finset ℕ} (hx : 65536 ≤ X / 2) (hγ : 0 < γ)
    (hl : 28 ≤ γ * log X)
    (hm : 16 * γ * log X ≤ ∑ p ∈ S, log p / p)
    (he : ∀ T : ℝ, 1 ≤ T → T ≤ X →
      |∑ n ∈ Ioc 0 ⌊X⌋₊, Λ n * (errorWeight S n * weight T n)| ≤ 14 * X) :
    3 * γ * X * log X ≤ ∑ n ∈ Ioc 0 ⌊X⌋₊, term S X n := by
  have hpos : 0 < X := by linarith
  have hlog : 0 ≤ log X := log_nonneg (by linarith)
  have hd (n : ℕ) (hn : 0 < n) :
      divisorWeight S n = errorWeight S n + ∑ p ∈ S, log p / p := by
    rw [divisorWeight, sum_filter, errorWeight, ← sum_add_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    have h : (n : ZMod p) = 1 ↔ p ∣ n - 1 := by
      rw [← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff, Nat.ModEq.comm,
        Nat.modEq_iff_dvd' hn]
    simp only [delta, h]
    split <;> ring
  have e := (abs_le.mp (he X (by linarith) le_rfl)).1
  have e' := (abs_le.mp (he (X / 2) (by linarith) (by linarith))).2
  have eq : (∑ n ∈ Ioc 0 ⌊X⌋₊, term S X n) =
      (∑ n ∈ Ioc 0 ⌊X⌋₊, Λ n * cap X n) * (∑ p ∈ S, log p / p) +
      (∑ n ∈ Ioc 0 ⌊X⌋₊, Λ n * (errorWeight S n * weight X n)) -
      ∑ n ∈ Ioc 0 ⌊X⌋₊, Λ n * (errorWeight S n * weight (X / 2) n) := by
    rw [sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun n hn ↦ ?_
    rw [term, hd n (mem_Ioc.mp hn).1, cap]
    ring
  rw [eq]
  have hmain := mul_le_mul (main_term hx) hm (by positivity)
    (le_trans (by positivity) (main_term hx))
  linarith only [hmain, e, e', mul_le_mul_of_nonneg_right hl hpos.le]

/-- For `y > 0` and a natural `1 < q ≤ X`, if a prime divisor of `q-1` lies in `(X/y,y]`,
then every prime divisor of `q-1` is at most `y`. -/
public lemma smooth_of_divisor {p q : ℕ} {X y : ℝ} (hy : 0 < y) (hq : 1 < q)
    (hX : (q : ℝ) ≤ X) (hp : p.Prime) (hd : p ∣ q - 1)
    (hlo : X / y < p) (hhi : (p : ℝ) ≤ y) :
    ∀ r : ℕ, r.Prime → r ∣ q - 1 → (r : ℝ) ≤ y := by
  intro r hr hrd
  by_cases he : r = p
  · exact he ▸ hhi
  have hcop := hp.coprime_iff_not_dvd.mpr (fun h ↦
    ((Nat.dvd_prime hr).mp h).elim hp.ne_one (Ne.symm he))
  have hpr := Nat.le_of_dvd (by omega : 0 < q - 1) (hcop.mul_dvd_of_dvd_of_dvd hd hrd)
  have h : (p : ℝ) * r ≤ X := by
    rw [← Nat.cast_mul]
    exact (Nat.cast_le.mpr (hpr.trans (Nat.sub_le _ _))).trans hX
  exact le_of_mul_le_mul_left (h.trans ((div_lt_iff₀ hy).mp hlo).le) (by exact_mod_cast hp.pos)

private lemma term_le {S : Finset ℕ} {X : ℝ} (hx : 1 ≤ X)
    (hS : ∀ p ∈ S, Nat.Prime p) {n : ℕ} (hn : n ∈ Ioc 0 ⌊X⌋₊) :
    term S X n ≤ Λ n * log X := by
  have hpos := zero_lt_one.trans_le hx
  by_cases he : n = 1
  · simp [he, term]
  have hn1 : 0 < n - 1 := by have := (mem_Ioc.mp hn).1; omega
  have hsub : (S.filter (fun p ↦ p ∣ n - 1)) ⊆ (n - 1).divisors := by
    intro p hp
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hp).2, hn1.ne'⟩
  have hD : divisorWeight S n ≤ log X := by
    calc
      _ = ∑ p ∈ S with p ∣ n - 1, Λ p := sum_congr rfl fun p hp ↦
        (ArithmeticFunction.vonMangoldt_apply_prime (hS _ (mem_filter.mp hp).1)).symm
      _ ≤ ∑ p ∈ (n - 1).divisors, Λ p := sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
      _ ≤ log X := by
        rw [ArithmeticFunction.vonMangoldt_sum]
        exact log_le_log (by positivity) ((Nat.cast_le.mpr
          ((Nat.sub_le _ _).trans (mem_Ioc.mp hn).2)).trans (Nat.floor_le hpos.le))
  exact (mul_le_mul_of_nonneg_left hD (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (cap_bounds hpos n).1)).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (cap_bounds hpos n).2)
      (log_nonneg hx))

private lemma upper {X y Z : ℝ} {S : Finset ℕ} (hx : 1 ≤ X) (hy : 0 < y)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ X / y < p ∧ (p : ℝ) ≤ y) :
    (∑ n ∈ Ioc 0 ⌊X⌋₊, term S X n) ≤ (psi X - theta X) * log X + psi Z * log X +
      ({q : ℕ | q.Prime ∧ Z ≤ q ∧ (q : ℝ) ≤ X ∧
        ∀ p : ℕ, p.Prime → p ∣ q - 1 → (p : ℝ) ≤ y}.ncard : ℝ) * log X ^ 2 := by
  classical
  let A := {q : ℕ | q.Prime ∧ Z ≤ q ∧ (q : ℝ) ≤ X ∧
    ∀ p : ℕ, p.Prime → p ∣ q - 1 → (p : ℝ) ≤ y}
  let I := Ioc 0 ⌊X⌋₊
  have hf : A.Finite := (Set.finite_Iic ⌊X⌋₊).subset fun _ hn ↦ Nat.le_floor hn.2.2.1
  have hcard : ((I.filter (· ∈ A)).card : ℝ) ≤ A.ncard := by
    rw [← Set.ncard_coe_finset]
    exact Nat.cast_le.mpr (Set.ncard_le_ncard (fun _ hn ↦ (mem_filter.mp hn).2) hf)
  have hs : (∑ n ∈ I.filter (fun n : ℕ ↦ (n : ℝ) < Z), Λ n) ≤ psi Z := by
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
    exact fun n hn ↦ mem_Ioc.mpr ⟨(mem_Ioc.mp (mem_filter.mp hn).1).1,
      Nat.le_floor (mem_filter.mp hn).2.le⟩
  have hl := log_nonneg hx
  refine le_trans ?_ (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hs hl))
    (mul_le_mul_of_nonneg_right hcard (sq_nonneg _)))
  rw [psi_sub_theta_eq_sum_not_prime, ← nsmul_eq_mul, ← sum_const, sum_filter,
    sum_filter, sum_filter, sum_mul, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun n hn ↦ ?_
  have h := term_le hx (fun p hp ↦ (hS p hp).1) hn
  have hnX := (Nat.le_floor_iff (zero_le_one.trans hx)).mp (mem_Ioc.mp hn).2
  have hpos : 0 ≤ Λ n * log X := mul_nonneg ArithmeticFunction.vonMangoldt_nonneg hl
  by_cases hp : n.Prime
  · by_cases hz : (n : ℝ) < Z
    · simp only [hp, not_true_eq_false, hz, ↓reduceIte, zero_mul, zero_add]
      exact h.trans (le_add_of_nonneg_right (by split <;> positivity))
    simp only [hp, not_true_eq_false, hz, ↓reduceIte, zero_mul, zero_add]
    by_cases ha : n ∈ A
    · rw [ite_eq_left ha, sq]
      exact h.trans (mul_le_mul_of_nonneg_right (ArithmeticFunction.vonMangoldt_le_log.trans
        (log_le_log (by exact_mod_cast hp.pos) hnX)) hl)
    rw [ite_eq_right ha, term, divisorWeight, sum_eq_zero, mul_zero]
    intro p hp'
    obtain ⟨hp', hd⟩ := mem_filter.mp hp'
    obtain ⟨hp₀, hp₁, hp₂⟩ := hS p hp'
    exact (ha ⟨hp, le_of_not_gt hz, hnX, smooth_of_divisor hy hp.one_lt hnX hp₀ hd hp₁ hp₂⟩).elim
  · rw [ite_eq_left hp]
    refine h.trans (le_add_of_le_of_nonneg (le_add_of_nonneg_right ?_) ?_)
    · split <;> simp [hpos]
    · split <;> positivity

/-- Let `X/2 ≥ 65536`, `y,γ > 0`, `γ log X ≥ 28`, and suppose `ψ(X)-θ(X)` and `ψ(Z)`
are both at most `γ X`. For a finite set `S` of primes in `(X/y,y]`, assume the sum of
`log p / p` is at least `16 γ log X` and for each `1 ≤ T ≤ X` the sum of
`Λ(n) errorWeight(S,n) weight(T,n)` on `1 ≤ n ≤ X` has absolute value at most `14 X`.
Then at least `γ X / log X` primes `q` in `[Z,X]` have all prime divisors of `q-1` at most `y`. -/
public lemma count_le {X y Z γ : ℝ} {S : Finset ℕ} (hx : 65536 ≤ X / 2) (hy : 0 < y)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ X / y < p ∧ (p : ℝ) ≤ y)
    (hγ : 0 < γ) (hl : 28 ≤ γ * log X) (hp : psi X - theta X ≤ γ * X) (hz : psi Z ≤ γ * X)
    (hm : 16 * γ * log X ≤ ∑ p ∈ S, log p / p)
    (he : ∀ T : ℝ, 1 ≤ T → T ≤ X →
      |∑ n ∈ Ioc 0 ⌊X⌋₊, Λ n * (errorWeight S n * weight T n)| ≤ 14 * X) :
    γ * X / log X ≤ ({q : ℕ | q.Prime ∧ Z ≤ q ∧ (q : ℝ) ≤ X ∧
      ∀ p : ℕ, p.Prime → p ∣ q - 1 → (p : ℝ) ≤ y}.ncard : ℝ) := by
  have hx' : 1 < X := by linarith
  have hl' := log_pos hx'
  rw [div_le_iff₀ hl']
  apply le_of_mul_le_mul_right _ hl'
  have h := (lower hx hγ hl hm he).trans (upper hx'.le hy hS (Z := Z))
  linarith only [h, mul_le_mul_of_nonneg_right hp hl'.le, mul_le_mul_of_nonneg_right hz hl'.le]

end

end MetaMathlibExt.SmoothShiftedPrimes
