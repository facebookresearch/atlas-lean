/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Data.Set.Density
public import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Divisors in dyadic intervals

`dyadicDivisorClassCountSmallAlmostAlways_refuted` gives the negative answer to Erdős Problem 448:
the set of `n` with `τ⁺(n) < τ(n) / 4` does not have natural density `1`.

The proof is elementary. A divisor `d` of `n` with no other divisor in `(d / 2, 2 d)` is alone in
its dyadic interval, so `τ⁺(n)` is at least the number of such isolated divisors. For squarefree
products of primes taken from a long range of large primes, weighted by the reciprocal of the
product, a mean-value argument over divisors shows that on average at most a quarter of the divisors
are not isolated. Comparing this weighted mass with the logarithmic mass of the integers outside a
density-one set gives the contradiction.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DyadicDivisorClassesErdosProblem448Wanted

/-- `τ⁺(n)`: the number of `k` such that `n` has a divisor in `[2^k, 2^(k+1))`, i.e. the number of
distinct values `⌊log₂ d⌋` over the divisors `d` of `n`. -/
def dyadicDivisorClassCount (n : ℕ) : ℕ :=
  (n.divisors.image (Nat.log 2)).card

/-- Erdős Problem 448: for every `ε > 0`, `τ⁺(n) < ε τ(n)` for almost all `n` (the set of such
`n` has natural density `1`). -/
def dyadicDivisorClassCountSmallAlmostAlways : Prop :=
  ∀ ε : ℝ, 0 < ε →
    {n : ℕ | (dyadicDivisorClassCount n : ℝ) < ε * n.divisors.card}.HasDensity 1

section Helpers

open Finset Filter
open scoped Topology

private def primeProduct (S : Finset ℕ) : ℕ := ∏ p ∈ S, p

private lemma primeProduct_ne_zero {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    primeProduct S ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).ne_zero

private lemma divisors_primeProduct {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (primeProduct S).divisors = S.powerset.image primeProduct := by
  ext d
  rw [Nat.mem_divisors, mem_image]
  constructor
  · rintro ⟨hd, hn⟩
    have hs : Squarefree (primeProduct S) := by
      have h := (Nat.squarefree_prod_primeFactors (primeProduct S))
      simpa only [primeProduct, Nat.primeFactors_prod hS] using h
    refine ⟨d.primeFactors, mem_powerset.mpr ?_, Nat.prod_primeFactors_of_squarefree
      (hs.squarefree_of_dvd hd)⟩
    simpa [primeProduct, Nat.primeFactors_prod hS] using Nat.primeFactors_mono hd hn
  · rintro ⟨D, hD, rfl⟩
    exact ⟨Finset.prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp hD),
      primeProduct_ne_zero hS⟩

private lemma card_divisors_primeProduct {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (primeProduct S).divisors.card = 2 ^ S.card := by
  rw [divisors_primeProduct hS, card_image_of_injOn, card_powerset]
  intro A hA B hB hab
  have ha := Nat.primeFactors_prod (fun p hp => hS p (mem_powerset.mp hA hp))
  have hb := Nat.primeFactors_prod (fun p hp => hS p (mem_powerset.mp hB hp))
  exact ha.symm.trans ((congrArg Nat.primeFactors hab).trans hb)

private lemma lt_double_of_log_eq {d e : ℕ} (hd : d ≠ 0)
    (h : Nat.log 2 d = Nat.log 2 e) : e < 2 * d := by
  calc
    e < 2 ^ (Nat.log 2 e + 1) := Nat.lt_pow_succ_log_self (by decide) e
    _ = 2 * 2 ^ Nat.log 2 d := by rw [← h, pow_succ']
    _ ≤ 2 * d := Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hd)

private lemma card_isolated_le (n : ℕ) :
    (n.divisors.filter fun d =>
      ∀ e ∈ n.divisors, e < 2 * d → d < 2 * e → e = d).card ≤
      dyadicDivisorClassCount n := by
  rw [dyadicDivisorClassCount, ← card_image_of_injOn (f := Nat.log 2)
    (s := n.divisors.filter _)]
  · exact card_le_card (image_subset_image (filter_subset _ _))
  · intro d hd e he hde
    have hdm := mem_filter.mp hd
    have hem := mem_filter.mp he
    have hd0 := (Nat.pos_of_mem_divisors hdm.1).ne'
    have he0 := (Nat.pos_of_mem_divisors hem.1).ne'
    exact (hdm.2 e hem.1 (lt_double_of_log_eq hd0 hde)
      (lt_double_of_log_eq he0 hde.symm)).symm

private noncomputable def divisorMean (A : Finset ℕ) (f : Finset ℕ → ℝ) : ℝ :=
  (∑ D ∈ A.powerset, f D) / 2 ^ A.card

private noncomputable def subsetMean (P : Finset ℕ)
    (f : Finset ℕ → Finset ℕ → ℝ) : ℝ :=
  (∑ A ∈ P.powerset, (primeProduct A : ℝ)⁻¹ * divisorMean A (f A)) /
    ∏ p ∈ P, (1 + (p : ℝ)⁻¹)

private lemma divisorMean_const (A : Finset ℕ) (r : ℝ) :
    divisorMean A (fun _ => r) = r := by
  simp [divisorMean, nsmul_eq_mul, show (2 : ℝ) ^ A.card ≠ 0 by positivity]

private lemma divisorMean_insert {p : ℕ} {A : Finset ℕ} (hp : p ∉ A) (f : Finset ℕ → ℝ) :
    divisorMean (insert p A) f =
      (divisorMean A f + divisorMean A (fun D => f (insert p D))) / 2 := by
  rw [divisorMean, sum_powerset_insert hp, card_insert_of_notMem hp, pow_succ]
  simp only [divisorMean, add_div, div_div]

private lemma subsetMean_insert {p : ℕ} {P : Finset ℕ} (hp : p ∉ P)
    (f : Finset ℕ → Finset ℕ → ℝ) :
    subsetMean (insert p P) f =
      (subsetMean P f + (p : ℝ)⁻¹ * ((subsetMean P (fun A D => f (insert p A) D) +
        subsetMean P (fun A D => f (insert p A) (insert p D))) / 2)) /
        (1 + (p : ℝ)⁻¹) := by
  unfold subsetMean
  rw [prod_insert hp, sum_powerset_insert hp]
  have hsum :
      (∑ A ∈ P.powerset, (primeProduct (insert p A) : ℝ)⁻¹ *
        divisorMean (insert p A) (f (insert p A))) =
      (p : ℝ)⁻¹ * (((∑ A ∈ P.powerset, (primeProduct A : ℝ)⁻¹ *
        divisorMean A (f (insert p A))) +
        (∑ A ∈ P.powerset, (primeProduct A : ℝ)⁻¹ *
          divisorMean A (fun D => f (insert p A) (insert p D)))) / 2) := by
    simp only [add_div, mul_add, sum_div, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun A hA => ?_
    have hpA := notMem_mono (mem_powerset.mp hA) hp
    rw [primeProduct, prod_insert hpA, Nat.cast_mul, mul_inv, divisorMean_insert hpA]
    unfold primeProduct
    ring
  rw [hsum, div_eq_mul_inv, mul_inv]
  ring

private lemma subsetMean_mono {P : Finset ℕ} {f g : Finset ℕ → Finset ℕ → ℝ}
    (h : ∀ A ⊆ P, ∀ D ⊆ A, f A D ≤ g A D) :
    subsetMean P f ≤ subsetMean P g := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun A hA => mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum fun D hD => h A (mem_powerset.mp hA) D (mem_powerset.mp hD)

private lemma subsetMean_congr {P : Finset ℕ} {f g : Finset ℕ → Finset ℕ → ℝ}
    (h : ∀ A ⊆ P, ∀ D ⊆ A, f A D = g A D) :
    subsetMean P f = subsetMean P g :=
  le_antisymm (subsetMean_mono fun A hA D hD => (h A hA D hD).le)
    (subsetMean_mono fun A hA D hD => (h A hA D hD).ge)

private lemma subsetMean_const (P : Finset ℕ) (r : ℝ) :
    subsetMean P (fun _ _ => r) = r := by
  induction P using Finset.induction_on with
  | empty => simp [subsetMean, divisorMean, primeProduct]
  | @insert p P hp ih =>
    rw [subsetMean_insert hp, ih]
    have h : 0 < 1 + (p : ℝ)⁻¹ := by positivity
    apply (div_eq_iff h.ne').mpr
    ring

private lemma subsetMean_add (P : Finset ℕ) (f g : Finset ℕ → Finset ℕ → ℝ) :
    subsetMean P (fun A D => f A D + g A D) = subsetMean P f + subsetMean P g := by
  simp only [subsetMean, divisorMean, sum_add_distrib, add_div, mul_add]

private lemma subsetMean_mul (P : Finset ℕ) (c : ℝ) (f : Finset ℕ → Finset ℕ → ℝ) :
    subsetMean P (fun A D => c * f A D) = c * subsetMean P f := by
  simp only [subsetMean, divisorMean, ← mul_sum, mul_div_assoc]
  simp only [mul_left_comm ((primeProduct _ : ℝ)⁻¹) c, ← mul_sum, mul_div_assoc]

private lemma subsetMean_sum {ι : Type*} (P : Finset ℕ) (I : Finset ι)
    (f : ι → Finset ℕ → Finset ℕ → ℝ) :
    subsetMean P (fun A D => ∑ i ∈ I, f i A D) = ∑ i ∈ I, subsetMean P (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [subsetMean_const]
  | @insert i I hi ih => simp only [sum_insert hi, subsetMean_add, ih]

private lemma subsetMean_inter {Q P : Finset ℕ} (h : Q ⊆ P)
    (f : Finset ℕ → Finset ℕ → ℝ) :
    subsetMean P (fun A D => f (A ∩ Q) (D ∩ Q)) = subsetMean Q f := by
  induction P using Finset.induction_on generalizing Q f with
  | empty =>
    have : Q = ∅ := subset_empty.mp h
    subst Q
    simp [subsetMean, divisorMean]
  | @insert p P hp ih =>
    rw [subsetMean_insert hp]
    by_cases hpQ : p ∈ Q
    · let R := Q.erase p
      have hR : R ⊆ P := by
        intro r hr
        exact (mem_insert.mp (h (mem_of_mem_erase hr))).resolve_left (ne_of_mem_erase hr)
      have hQR : insert p R = Q := insert_erase hpQ
      have hpR : p ∉ R := notMem_erase _ _
      conv_rhs => rw [← hQR, subsetMean_insert hpR]
      congr 1
      congr 1
      · rw [← ih hR f]
        apply subsetMean_congr
        intro A hA D hD
        have hAp := notMem_mono hA hp
        have hDp := notMem_mono hD hAp
        simp only [R, inter_erase, erase_eq_of_notMem (notMem_mono inter_subset_left hAp),
          erase_eq_of_notMem (notMem_mono inter_subset_left hDp)]
      · congr 1
        congr 1
        congr 1
        · rw [← ih hR (fun A D => f (insert p A) D)]
          apply subsetMean_congr
          intro A hA D hD
          have hAp := notMem_mono hA hp
          have hDp := notMem_mono hD hAp
          simp [R, insert_inter_of_mem hpQ, inter_erase,
            erase_eq_of_notMem (notMem_mono inter_subset_left hAp),
            erase_eq_of_notMem (notMem_mono inter_subset_left hDp)]
        · rw [← ih hR (fun A D => f (insert p A) (insert p D))]
          apply subsetMean_congr
          intro A hA D hD
          have hAp := notMem_mono hA hp
          have hDp := notMem_mono hD hAp
          simp [R, insert_inter_of_mem hpQ, inter_erase,
            erase_eq_of_notMem (notMem_mono inter_subset_left hAp),
            erase_eq_of_notMem (notMem_mono inter_subset_left hDp)]
    · have hQ : Q ⊆ P := fun q hq =>
        (mem_insert.mp (h hq)).resolve_left (fun he => hpQ (he ▸ hq))
      simp only [insert_inter_of_notMem hpQ, ih hQ f]
      apply (div_eq_iff (show 1 + (p : ℝ)⁻¹ ≠ 0 by positivity)).mpr
      ring

private noncomputable def flag (p : Prop) : ℝ := open scoped Classical in if p then 1 else 0

private lemma flag_of_true {p : Prop} (h : p) : flag p = 1 := by
  classical
  simp [flag, h]

private lemma flag_of_false {p : Prop} (h : ¬ p) : flag p = 0 := by
  classical
  simp [flag, h]

private lemma flag_nonneg (p : Prop) : 0 ≤ flag p := by
  classical
  by_cases h : p <;> simp [flag, h]

private lemma flag_le_one (p : Prop) : flag p ≤ 1 := by
  classical
  by_cases h : p <;> simp [flag, h]

private lemma flag_le_sum {ι : Type*} (I : Finset ι) (p : ι → Prop) :
    flag (∃ i ∈ I, p i) ≤ ∑ i ∈ I, flag (p i) := by
  by_cases h : ∃ i ∈ I, p i
  · obtain ⟨i, hi, hp⟩ := h
    rw [flag_of_true ⟨i, hi, hp⟩, ← flag_of_true hp]
    exact single_le_sum (fun i _ => flag_nonneg (p i)) hi
  · rw [flag_of_false h]
    exact sum_nonneg fun i _ => flag_nonneg (p i)

private lemma subsetMean_delete {P : Finset ℕ} {p : ℕ} (hp : p ∈ P)
    (f : Finset ℕ → Finset ℕ → ℝ) :
    subsetMean P (fun A D => flag (p ∈ A) * f (A.erase p) (D.erase p)) =
      (p : ℝ)⁻¹ * subsetMean P (fun A D => flag (p ∉ A) * f A D) := by
  conv_lhs => rw [← insert_erase hp, subsetMean_insert (notMem_erase _ _)]
  conv_rhs => rw [← insert_erase hp, subsetMean_insert (notMem_erase _ _)]
  have h₁ : subsetMean (P.erase p)
      (fun A D => flag (p ∈ A) * f (A.erase p) (D.erase p)) = 0 := by
    rw [← subsetMean_const (P.erase p) 0]
    apply subsetMean_congr
    intro A hA _ _
    rw [flag_of_false (notMem_mono hA (notMem_erase _ _)), zero_mul]
  have h₂ : subsetMean (P.erase p) (fun A D => flag (p ∈ insert p A) *
      f ((insert p A).erase p) (D.erase p)) = subsetMean (P.erase p) f := by
    apply subsetMean_congr
    intro A hA D hD
    simp [flag, erase_insert (notMem_mono hA (notMem_erase _ _)),
      erase_eq_of_notMem (notMem_mono (hD.trans hA) (notMem_erase _ _))]
  have h₃ : subsetMean (P.erase p) (fun A D => flag (p ∈ insert p A) *
      f ((insert p A).erase p) ((insert p D).erase p)) = subsetMean (P.erase p) f := by
    apply subsetMean_congr
    intro A hA D hD
    simp [flag, erase_insert (notMem_mono hA (notMem_erase _ _)),
      erase_insert (notMem_mono (hD.trans hA) (notMem_erase _ _))]
  have h₄ : subsetMean (P.erase p) (fun A D => flag (p ∉ A) * f A D) =
      subsetMean (P.erase p) f := by
    apply subsetMean_congr
    intro A hA _ _
    rw [flag_of_true (notMem_mono hA (notMem_erase _ _)), one_mul]
  rw [h₁, h₂, h₃, h₄]
  simp only [mem_insert_self, not_true_eq_false,
    flag_of_false (not_false), zero_mul, subsetMean_const]
  ring

private lemma pow_card_mean (P : Finset ℕ) (r : ℝ) :
    subsetMean P (fun A _ => r ^ A.card) =
      ∏ p ∈ P, (1 + r * (p : ℝ)⁻¹) / (1 + (p : ℝ)⁻¹) := by
  induction P using Finset.induction_on with
  | empty => simp [subsetMean, divisorMean, primeProduct]
  | @insert p P hp ih =>
    have h : subsetMean P (fun A _ => r ^ (insert p A).card) =
        r * subsetMean P (fun A _ => r ^ A.card) := by
      rw [← subsetMean_mul]
      apply subsetMean_congr
      intro A hA _ _
      rw [card_insert_of_notMem (notMem_mono hA hp), pow_succ']
    rw [subsetMean_insert hp, h, prod_insert hp, ih]
    ring

private noncomputable def weight (S : Finset ℕ) : ℝ :=
  ∏ p ∈ S, (1 + (p : ℝ)⁻¹)

private lemma weight_pos (S : Finset ℕ) : 0 < weight S := by
  unfold weight
  positivity

private lemma weight_eq_sum (P : Finset ℕ) :
    weight P = ∑ A ∈ P.powerset, (primeProduct A : ℝ)⁻¹ := by
  have h := subsetMean_const P 1
  simp only [subsetMean, divisorMean_const, mul_one] at h
  simpa [weight] using ((div_eq_iff (weight_pos P).ne').mp h).symm

private lemma prime_log_weight_le (x : ℕ) :
    (∑ p ∈ Nat.primesLE x, Real.log p / (p : ℝ)) ≤ 8 * Real.log x := by
  have hstep (k : ℕ) :
      (∑ p ∈ Nat.primesLE (2 ^ (k + 1)) \ Nat.primesLE (2 ^ k),
        Real.log p / (p : ℝ)) ≤ 4 * Real.log 2 := by
    let S := Nat.primesLE (2 ^ (k + 1)) \ Nat.primesLE (2 ^ k)
    have ht : 0 < (2 : ℝ) ^ k := by positivity
    apply le_of_mul_le_mul_left _ ht
    calc
      (2 : ℝ) ^ k * ∑ p ∈ S, Real.log p / (p : ℝ) ≤ ∑ p ∈ S, Real.log p := by
        rw [mul_sum]
        refine sum_le_sum fun p hp => ?_
        obtain ⟨hp, hpn⟩ := mem_sdiff.mp hp
        have hp0 : (0 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos
        have hl : 2 ^ k ≤ p := le_of_lt (lt_of_not_ge fun hh =>
          hpn (Nat.mem_primesLE.mpr ⟨hh, Nat.prime_of_mem_primesLE hp⟩))
        rw [← mul_div_assoc, div_le_iff₀ hp0, mul_comm (Real.log p)]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (Real.log_natCast_nonneg p)
      _ ≤ Chebyshev.theta (↑(2 ^ (k + 1) : ℕ)) := by
        rw [Chebyshev.theta_eq_sum_primesLE_log]
        exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun p _ _ => Real.log_natCast_nonneg p)
      _ ≤ Real.log 4 * (↑(2 ^ (k + 1) : ℕ)) := Chebyshev.theta_le_log4_mul_x (by positivity)
      _ = _ := by
        rw [show Real.log (4 : ℝ) = 2 * Real.log 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num,
          Nat.cast_pow, Nat.cast_ofNat, pow_succ]
        ring
  have hdy (k : ℕ) : (∑ p ∈ Nat.primesLE (2 ^ k), Real.log p / (p : ℝ)) ≤
      4 * Real.log 2 * k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      have hsub : Nat.primesLE (2 ^ k) ⊆ Nat.primesLE (2 ^ (k + 1)) :=
        Nat.primesLE_mono (by gcongr; omega)
      have h := sum_sdiff (f := fun p : ℕ => Real.log p / (p : ℝ)) hsub
      push_cast
      rw [← h]
      linarith [hstep k]
  by_cases hx : 2 ≤ x
  · let k := Nat.log 2 x
    have hk : 1 ≤ k := Nat.le_log_of_pow_le (by decide) (by simpa using hx)
    have hpow : 2 ^ k ≤ x := Nat.pow_log_le_self 2 (by omega)
    have hu : x ≤ 2 ^ (k + 1) := (Nat.lt_pow_succ_log_self (by decide) x).le
    have hlog := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ k)
      (by exact_mod_cast hpow : (2 : ℝ) ^ k ≤ x)
    rw [Real.log_pow] at hlog
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h₀ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    calc
      _ ≤ ∑ p ∈ Nat.primesLE (2 ^ (k + 1)), Real.log p / (p : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (Nat.primesLE_mono hu) (fun p _ _ => by positivity)
      _ ≤ _ := (hdy (k + 1)).trans (by push_cast; nlinarith)
  · obtain rfl | rfl : x = 0 ∨ x = 1 := by omega
    · simp
    · simp

private lemma subsetMean_log_le {P : Finset ℕ} {x : ℕ} (hP : P ⊆ Nat.primesLE x) :
    subsetMean P (fun A _ => Real.log (primeProduct A : ℝ)) ≤ 8 * Real.log x := by
  have h (A : Finset ℕ) (ha : A ⊆ P) : Real.log (primeProduct A : ℝ) =
      ∑ p ∈ P, Real.log p * flag (p ∈ A) := by
    simp only [primeProduct, Nat.cast_prod]
    rw [Real.log_prod (fun p hp => Nat.cast_ne_zero.mpr
      (Nat.prime_of_mem_primesLE (hP (ha hp))).ne_zero)]
    classical
    simp only [flag, mul_ite, mul_one, mul_zero, ← sum_filter]
    congr 1
    ext p
    simp only [mem_filter]
    exact ⟨fun hp => ⟨ha hp, hp⟩, And.right⟩
  calc
    _ = subsetMean P (fun A _ => ∑ p ∈ P, Real.log p * flag (p ∈ A)) :=
      subsetMean_congr fun A hA _ _ => h A hA
    _ = ∑ p ∈ P, Real.log p * subsetMean P (fun A _ => flag (p ∈ A)) := by
      rw [subsetMean_sum]
      exact sum_congr rfl fun p _ => subsetMean_mul _ _ _
    _ ≤ ∑ p ∈ P, Real.log p / (p : ℝ) := by
      apply sum_le_sum
      intro p hp
      have heq := subsetMean_delete hp (fun _ _ => 1)
      simp only [mul_one] at heq
      rw [heq, div_eq_mul_inv, ← mul_assoc]
      apply mul_le_of_le_one_right (by positivity)
      exact (subsetMean_mono (fun A _ _ _ => flag_le_one (p ∉ A))).trans_eq
        (subsetMean_const P 1)
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg hP (fun p _ _ => by positivity)).trans
      (prime_log_weight_le x)

private lemma subsetMean_large_product {P : Finset ℕ} {x : ℕ} (hx : 2 ≤ x)
    (hP : P ⊆ Nat.primesLE x) (k : ℕ) (hk : k ≠ 0) :
    subsetMean P (fun A _ => flag (x ^ k < primeProduct A)) ≤ 8 / (k : ℝ) := by
  have hlog : 0 < Real.log x := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  have hc : 0 < (k : ℝ) * Real.log x := mul_pos hk' hlog
  calc
    _ ≤ subsetMean P (fun A _ => ((k : ℝ) * Real.log x)⁻¹ * Real.log (primeProduct A : ℝ)) := by
      apply subsetMean_mono
      intro A hA _ _
      by_cases ha : x ^ k < primeProduct A
      · rw [flag_of_true ha, inv_mul_eq_div, le_div_iff₀ hc, one_mul, ← Real.log_pow]
        exact Real.log_le_log (by positivity) (by exact_mod_cast ha.le)
      · rw [flag_of_false ha]
        positivity
    _ ≤ 8 / (k : ℝ) := by
      rw [subsetMean_mul]
      refine (mul_le_mul_of_nonneg_left (subsetMean_log_le hP) (inv_nonneg.mpr hc.le)).trans_eq ?_
      field_simp

private lemma flag_sum_harmonic {P : Finset ℕ} {X : ℕ} (hP : ∀ p ∈ P, p.Prime)
    (g : ℕ → Prop) :
    weight P * subsetMean P (fun A _ => flag (g (primeProduct A) ∧ primeProduct A ≤ X)) ≤
      ∑ n ∈ Icc 1 X, (n : ℝ)⁻¹ * flag (g n) := by
  unfold subsetMean
  rw [← weight, mul_div_cancel₀ _ (weight_pos P).ne']
  simp only [divisorMean_const]
  classical
  have hflag (A : Finset ℕ) : flag (g (primeProduct A) ∧ primeProduct A ≤ X) =
      if primeProduct A ≤ X then flag (g (primeProduct A)) else 0 := by
    by_cases hX : primeProduct A ≤ X <;> simp [flag, hX]
  simp only [hflag, mul_ite, mul_zero, ← sum_filter]
  rw [← sum_image (g := primeProduct) (f := fun n : ℕ => (n : ℝ)⁻¹ * flag (g n))]
  · refine sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => ?_)
    · intro n hn
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hn
      obtain ⟨hA, hX⟩ := mem_filter.mp hA
      exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero
        (primeProduct_ne_zero (fun p hp => hP p (mem_powerset.mp hA hp))), hX⟩
    · exact mul_nonneg (by positivity) (flag_nonneg _)
  · intro A hA B hB hab
    have hA' := Nat.primeFactors_prod (fun p hp => hP p (mem_powerset.mp (mem_filter.mp hA).1 hp))
    have hB' := Nat.primeFactors_prod (fun p hp => hP p (mem_powerset.mp (mem_filter.mp hB).1 hp))
    exact hA'.symm.trans ((congrArg Nat.primeFactors hab).trans hB')

private lemma weight_upper {x : ℕ} (hx : 2 ≤ x) :
    weight (Nat.primesLE x) ≤ 2 * (1 + 16 * Real.log x) := by
  let P := Nat.primesLE x
  have hT := subsetMean_large_product hx (P := P) (by rfl) 16 (by decide)
  have hM : subsetMean P (fun A _ => flag (True ∧ primeProduct A ≤ x ^ 16)) +
      subsetMean P (fun A _ => flag (x ^ 16 < primeProduct A)) = 1 := by
    rw [← subsetMean_add, ← subsetMean_const P 1]
    apply subsetMean_congr
    intro A _ _ _
    by_cases h : primeProduct A ≤ x ^ 16
    · rw [flag_of_true ⟨trivial, h⟩, flag_of_false (not_lt_of_ge h), add_zero]
    · rw [flag_of_false (fun h' => h h'.2), flag_of_true (lt_of_not_ge h), zero_add]
  have hhalf : 1 / 2 ≤ subsetMean P (fun A _ => flag (True ∧ primeProduct A ≤ x ^ 16)) := by
    norm_num at hT
    linarith
  have h := flag_sum_harmonic (X := x ^ 16) (P := P) (fun _ => Nat.prime_of_mem_primesLE)
    (fun _ => True)
  simp only [flag_of_true trivial, mul_one] at h
  have hharm : ∑ n ∈ Icc 1 (x ^ 16), (n : ℝ)⁻¹ ≤ 1 + 16 * Real.log x := by
    have hbound := harmonic_le_one_add_log (x ^ 16)
    simpa [harmonic_eq_sum_Icc, Rat.cast_sum, Nat.cast_pow, Real.log_pow] using hbound
  have hw := mul_le_mul_of_nonneg_left hhalf (weight_pos P).le
  change weight P ≤ _
  linarith only [hw, h, hharm]

private lemma prime_reciprocal_upper :
    ∃ C : ℝ, ∀ x : ℕ, 2 ≤ x →
      (∑ p ∈ Nat.primesLE x, (p : ℝ)⁻¹) ≤ Real.log (Real.log x) + C := by
  refine ⟨Real.log 36 + 2, fun x hx => ?_⟩
  have h₂ : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h ⊢
    linarith
  have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hlog := h₂.trans (Real.log_le_log (by norm_num) hx')
  have hsq : (∑ p ∈ Nat.primesLE x, (p : ℝ)⁻¹ ^ 2) ≤ 2 := by
    calc
      _ ≤ ∑ p ∈ Ioc 1 x, (p : ℝ)⁻¹ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (fun p hp => mem_Ioc.mpr
          ⟨(Nat.prime_of_mem_primesLE hp).one_lt, (Nat.mem_primesLE.mp hp).1⟩)
          (fun _ _ _ => sq_nonneg _)
      _ ≤ 2 := by
        simpa only [← inv_pow, Nat.cast_one, div_one] using
          (sum_Ioc_inv_sq_le_sub (α := ℝ) (k := 1) (n := x) one_ne_zero (by omega)).trans
            ((sub_le_self _ (by positivity)).trans (by norm_num))
  have hest : (∑ p ∈ Nat.primesLE x, (p : ℝ)⁻¹) ≤ Real.log (weight (Nat.primesLE x)) + 2 := by
    rw [weight, Real.log_prod (fun p _ => by positivity)]
    have ht (p : ℕ) : (p : ℝ)⁻¹ ≤ Real.log (1 + (p : ℝ)⁻¹) + (p : ℝ)⁻¹ ^ 2 := by
      let z : ℝ := (p : ℝ)⁻¹
      have hz : 0 ≤ z := by positivity
      change z ≤ Real.log (1 + z) + z ^ 2
      have h := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + z by positivity)
      have h' : z - z ^ 2 ≤ 1 - (1 + z)⁻¹ := by
        rw [le_sub_comm, ← one_div, div_le_iff₀ (show 0 < 1 + z by positivity)]
        nlinarith only [mul_nonneg (sq_nonneg z) hz]
      linarith
    exact (sum_le_sum (fun p _ => ht p)).trans
      (by rw [sum_add_distrib]; linarith)
  calc
    _ ≤ _ := hest
    _ ≤ _ := by
      have hw : weight x.primesLE ≤ 36 * Real.log x := by linarith [weight_upper hx]
      have h := Real.log_le_log (weight_pos x.primesLE) hw
      rw [Real.log_mul (by norm_num) (by linarith : Real.log (x : ℝ) ≠ 0)] at h
      linarith

private def primeCutoff (j : ℕ) : ℕ := 2 ^ (16 ^ j)

private lemma primeCutoff_mono : Monotone primeCutoff := by
  intro i j hij
  unfold primeCutoff
  gcongr

private lemma primeCutoff_two_le (j : ℕ) : 2 ≤ primeCutoff j := by
  calc
    2 = primeCutoff 0 := by decide
    _ ≤ _ := primeCutoff_mono (Nat.zero_le j)

private lemma log_primeCutoff (j : ℕ) :
    Real.log (primeCutoff j : ℝ) = (16 : ℝ) ^ j * Real.log 2 := by
  simp [primeCutoff, Real.log_pow]

private lemma near_prime_mass (j : ℕ) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime ∧ primeCutoff j < p) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (∑ p ∈ T, (p : ℝ)⁻¹ *
      flag ((p : ℝ) * v < 2 * u ∧ u < 2 * ((p : ℝ) * v))) ≤ 8 * (1 / 16 : ℝ) ^ j := by
  classical
  let t := u / (2 * v)
  have ht : 0 < t := by dsimp [t]; positivity
  let U := T.filter fun p : ℕ => (p : ℝ) * v < 2 * u ∧ u < 2 * ((p : ℝ) * v)
  have hU (p : ℕ) (hp : p ∈ U) : p ∈ Nat.primesLE ⌊4 * t⌋₊ ∧ t ≤ p ∧
      Real.log (primeCutoff j : ℝ) ≤ Real.log p := by
    obtain ⟨hpT, hlow, hhigh⟩ := mem_filter.mp hp
    obtain ⟨hprime, hcut⟩ := hT p hpT
    have hl : t ≤ p := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hh : (p : ℝ) ≤ 4 * t := by
      dsimp [t]
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      linarith
    exact ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff (by positivity)).mpr hh, hprime⟩, hl,
      Real.log_le_log (by exact_mod_cast (show 0 < primeCutoff j from
        Nat.zero_lt_two.trans_le (primeCutoff_two_le j))) (by exact_mod_cast hcut.le)⟩
  have hl : 0 < Real.log (primeCutoff j : ℝ) := by
    rw [log_primeCutoff]
    exact mul_pos (by positivity) (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  simp only [flag, mul_ite, mul_one, mul_zero, ← sum_filter]
  change (∑ p ∈ U, (p : ℝ)⁻¹) ≤ _
  apply (le_of_mul_le_mul_left _ (mul_pos ht hl))
  calc
    (t * Real.log (primeCutoff j : ℝ)) * ∑ p ∈ U, (p : ℝ)⁻¹ ≤ ∑ p ∈ U, Real.log p := by
      rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      have hp0 : 0 < (p : ℝ) := ht.trans_le (hU p hp).2.1
      rw [← div_eq_mul_inv, div_le_iff₀ hp0]
      rw [mul_comm (Real.log p)]
      exact mul_le_mul (hU p hp).2.1 (hU p hp).2.2 hl.le hp0.le
    _ ≤ ∑ p ∈ Nat.primesLE ⌊4 * t⌋₊, Real.log p :=
      sum_le_sum_of_subset_of_nonneg (fun p hp => (hU p hp).1) (fun p _ _ =>
        Real.log_natCast_nonneg p)
    _ = Chebyshev.theta (4 * t) := by
      rw [Chebyshev.theta_eq_theta_coe_floor, Chebyshev.theta_eq_sum_primesLE_log]
    _ ≤ Real.log 4 * (4 * t) := Chebyshev.theta_le_log4_mul_x (by positivity)
    _ = (t * Real.log (primeCutoff j : ℝ)) * (8 * (1 / 16 : ℝ) ^ j) := by
      rw [log_primeCutoff, show Real.log (4 : ℝ) = 2 * Real.log 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num, div_pow, one_pow, one_div]
      field_simp
      ring

private lemma prime_count_tail :
    ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧
      ∀ j : ℕ, ∀ P ⊆ Nat.primesLE (primeCutoff (j + 1)),
        subsetMean P (fun A _ => flag (3 * j < A.card)) ≤ C * q ^ j := by
  obtain ⟨B, hB⟩ := prime_reciprocal_upper
  let r : ℝ := 17 / 16
  let q := Real.exp (Real.log 16 / 16 - 3 * Real.log r)
  let C := Real.exp ((Real.log 16 + Real.log (Real.log 2) + B) / 16)
  have hr : 1 ≤ r := by norm_num [r]
  have hq : q < 1 := by
    change Real.exp (Real.log 16 / 16 - 3 * Real.log r) < 1
    rw [← Real.exp_zero, Real.exp_lt_exp, sub_lt_zero]
    have h : (1 : ℝ) / 17 ≤ Real.log r := by
      have h' := Real.one_sub_inv_le_log_of_pos (show 0 < r by norm_num [r])
      norm_num [r] at h' ⊢
      linarith
    have h₂ : Real.log 2 < (7 : ℝ) / 10 := by
      exact Real.log_two_lt_d9.trans (by norm_num)
    rw [show Real.log (16 : ℝ) = 4 * Real.log 2 by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num]
    linarith
  refine ⟨C, q, (Real.exp_pos _).le, (Real.exp_pos _).le, hq, fun j P hP => ?_⟩
  have hrp : 0 < r ^ (3 * j) := pow_pos (zero_lt_one.trans_le hr) _
  calc
    _ ≤ subsetMean P (fun A _ => (r ^ (3 * j))⁻¹ * r ^ A.card) := by
      apply subsetMean_mono
      intro A _ _ _
      by_cases h : 3 * j < A.card
      · rw [flag_of_true h, inv_mul_eq_div, one_le_div hrp]
        exact pow_le_pow_right₀ hr h.le
      · rw [flag_of_false h]
        positivity
    _ ≤ (r ^ (3 * j))⁻¹ * Real.exp ((Real.log (Real.log (primeCutoff (j + 1) : ℝ)) + B) / 16) := by
      rw [subsetMean_mul, pow_card_mean]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hrp.le)
      calc
        _ ≤ ∏ p ∈ P, Real.exp ((p : ℝ)⁻¹ / 16) := by
          refine Finset.prod_le_prod₀ (fun p _ => by positivity) fun p _ => ?_
          let z : ℝ := (p : ℝ)⁻¹
          have hz : 0 ≤ z := by positivity
          change (1 + r * z) / (1 + z) ≤ _
          apply le_trans _ (Real.add_one_le_exp (z / 16))
          rw [add_comm, div_le_iff₀ (show 0 < 1 + z by positivity)]
          dsimp [r]
          nlinarith only [sq_nonneg z]
        _ = Real.exp ((∑ p ∈ P, (p : ℝ)⁻¹) / 16) := by rw [← Real.exp_sum, sum_div]
        _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact (sum_le_sum_of_subset_of_nonneg hP (fun p _ _ => by positivity)).trans
            (hB _ (primeCutoff_two_le _))
    _ = C * q ^ j := by
      dsimp only [C, q]
      rw [log_primeCutoff, Real.log_mul (by positivity)
        (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne', Real.log_pow]
      have h : r ^ (3 * j) = Real.exp (((3 * j : ℕ) : ℝ) * Real.log r) := by
        rw [Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans_le hr)]
      rw [h, ← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      push_cast
      ring

private def comparable (p : ℕ) (u v : ℕ) : Prop :=
  p * v < 2 * u ∧ u < 2 * (p * v)

private def companion (A D : Finset ℕ) (p : ℕ) : Prop :=
  ∃ E ∈ A.powerset, comparable p (primeProduct D) (primeProduct E) ∨
    comparable p (primeProduct E) (primeProduct D)

private def band (P : Finset ℕ) (j : ℕ) : Finset ℕ :=
  P.filter (fun p => primeCutoff j < p)

private def blockCollision (P : Finset ℕ) (j : ℕ) (A D : Finset ℕ) : Prop :=
  ∃ p ∈ band P j, p ∈ A ∧ companion (A.erase p) (D.erase p) p

private lemma flag_or_le (p q : Prop) : flag (p ∨ q) ≤ flag p + flag q := by
  classical
  by_cases hp : p <;> by_cases hq : q <;> norm_num [flag, hp, hq]

private lemma flag_mono {p q : Prop} (h : p → q) : flag p ≤ flag q := by
  by_cases hp : p
  · rw [flag_of_true hp, flag_of_true (h hp)]
  · rw [flag_of_false hp]
    exact flag_nonneg q

private lemma companion_mass {P A D : Finset ℕ} {j : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hA : A ⊆ P) (hD : D ⊆ A) :
    (∑ p ∈ band P j, (p : ℝ)⁻¹ * flag (companion A D p)) ≤
      (2 : ℝ) ^ A.card * (16 * (1 / 16 : ℝ) ^ j) := by
  have hband (p : ℕ) (hp : p ∈ band P j) := mem_filter.mp hp
  have hm (u v : ℕ) (hu : 0 < u) (hv : 0 < v) :
      (∑ p ∈ band P j, (p : ℝ)⁻¹ * flag (comparable p u v)) ≤ 8 * (1 / 16 : ℝ) ^ j := by
    have h := near_prime_mass j (band P j)
      (fun p hp => ⟨hP p (hband p hp).1, (hband p hp).2⟩)
      (Nat.cast_pos.mpr hu) (Nat.cast_pos.mpr hv)
    refine le_trans (sum_le_sum fun p _ => ?_) h
    gcongr
    apply flag_mono
    rintro ⟨ha, hb⟩
    exact ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩
  have hpos (E : Finset ℕ) (hE : E ⊆ A) : 0 < primeProduct E :=
    Nat.pos_of_ne_zero (primeProduct_ne_zero (fun p hp => hP p (hA (hE hp))))
  let a := primeProduct D
  calc
    _ ≤ ∑ p ∈ band P j, (p : ℝ)⁻¹ * ∑ E ∈ A.powerset,
        (flag (comparable p a (primeProduct E)) + flag (comparable p (primeProduct E) a)) := by
      refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (flag_le_sum _ _).trans (sum_le_sum fun E _ => flag_or_le _ _)
    _ = ∑ E ∈ A.powerset, ((∑ p ∈ band P j, (p : ℝ)⁻¹ * flag (comparable p a (primeProduct E))) +
        ∑ p ∈ band P j, (p : ℝ)⁻¹ * flag (comparable p (primeProduct E) a)) := by
      simp only [mul_sum, mul_add, ← sum_add_distrib]
      exact sum_comm
    _ ≤ ∑ _E ∈ A.powerset, (16 * (1 / 16 : ℝ) ^ j) := by
      refine sum_le_sum fun E hE => ?_
      have hE' := hpos E (mem_powerset.mp hE)
      have h₁ := hm a (primeProduct E) (hpos D hD) hE'
      have h₂ := hm (primeProduct E) a hE' (hpos D hD)
      linarith
    _ = _ := by simp [nsmul_eq_mul, card_powerset]

private lemma block_collision_bound {P : Finset ℕ} {j : ℕ}
    (hP : ∀ p ∈ P, p.Prime) :
    subsetMean P (fun A D => flag (blockCollision P j A D)) ≤
      subsetMean P (fun A _ => flag (3 * j < A.card)) + 16 * (1 / 2 : ℝ) ^ j := by
  let f (p : ℕ) (A D : Finset ℕ) := flag (A.card ≤ 3 * j ∧ companion A D p)
  calc
    _ ≤ subsetMean P (fun A D => flag (3 * j < A.card) +
        ∑ p ∈ band P j, flag (p ∈ A) * f p (A.erase p) (D.erase p)) := by
      apply subsetMean_mono
      intro A _ D _
      by_cases hlarge : 3 * j < A.card
      · rw [flag_of_true hlarge]
        exact (flag_le_one _).trans (le_add_of_nonneg_right (sum_nonneg fun _ _ =>
          mul_nonneg (flag_nonneg _) (flag_nonneg _)))
      · rw [flag_of_false hlarge, zero_add]
        by_cases h : blockCollision P j A D
        · obtain ⟨p, hp, hpa, hcom⟩ := h
          rw [flag_of_true ⟨p, hp, hpa, hcom⟩]
          have hterm : flag (p ∈ A) * f p (A.erase p) (D.erase p) = 1 := by
            rw [flag_of_true hpa, one_mul]
            exact flag_of_true ⟨(card_le_card (erase_subset p A)).trans
              (le_of_not_gt hlarge), hcom⟩
          rw [← hterm]
          exact single_le_sum (f := fun i => flag (i ∈ A) * f i (A.erase i) (D.erase i))
            (fun i _ => mul_nonneg (flag_nonneg (i ∈ A)) (flag_nonneg _)) hp
        · rw [flag_of_false h]
          exact sum_nonneg fun _ _ => mul_nonneg (flag_nonneg _) (flag_nonneg _)
    _ ≤ _ := by
      rw [subsetMean_add, subsetMean_sum]
      apply add_le_add_right
      calc
        _ ≤ ∑ p ∈ band P j, (p : ℝ)⁻¹ * subsetMean P (f p) := by
          refine sum_le_sum fun p hp => ?_
          rw [subsetMean_delete (mem_filter.mp hp).1 (f p)]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply subsetMean_mono
          intro A _ D _
          exact mul_le_of_le_one_left (flag_nonneg _) (flag_le_one _)
        _ = subsetMean P (fun A D => ∑ p ∈ band P j, (p : ℝ)⁻¹ * f p A D) := by
          rw [subsetMean_sum]
          exact sum_congr rfl fun p _ => (subsetMean_mul _ _ _).symm
        _ ≤ _ := by
          rw [← subsetMean_const P (16 * (1 / 2 : ℝ) ^ j)]
          apply subsetMean_mono
          intro A hA D hD
          by_cases h : A.card ≤ 3 * j
          · have he (p : ℕ) : f p A D = flag (companion A D p) := by simp [f, h]
            simp only [he]
            refine (companion_mass hP hA hD).trans ?_
            calc
              _ ≤ (2 : ℝ) ^ (3 * j) * (16 * (1 / 16 : ℝ) ^ j) :=
                mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) (by positivity)
              _ = _ := by rw [pow_mul, mul_left_comm, ← mul_pow]; norm_num
          · simp [f, flag_of_false, h]

private def collision (A D : Finset ℕ) : Prop :=
  ∃ E ⊆ A, E ≠ D ∧ comparable 1 (primeProduct D) (primeProduct E)

private lemma prime_mem_band {J N p : ℕ} (hlo : primeCutoff J < p)
    (hhi : p ≤ primeCutoff N) : ∃ j ∈ Ico J N, primeCutoff j < p ∧ p ≤ primeCutoff (j + 1) := by
  induction N with
  | zero => exact False.elim ((not_lt_of_ge (hhi.trans (primeCutoff_mono (Nat.zero_le J)))) hlo)
  | succ N ih =>
    by_cases h : p ≤ primeCutoff N
    · obtain ⟨j, hj, h₁, h₂⟩ := ih h
      exact ⟨j, mem_Ico.mpr ⟨(mem_Ico.mp hj).1, Nat.lt_succ_of_lt (mem_Ico.mp hj).2⟩, h₁, h₂⟩
    · have hJN : J ≤ N := by
        by_contra hn
        exact (not_lt_of_ge (hhi.trans (primeCutoff_mono (by omega : N + 1 ≤ J)))) hlo
      exact ⟨N, mem_Ico.mpr ⟨hJN, Nat.lt_succ_self _⟩, lt_of_not_ge h, hhi⟩

private def smallPrimes (P : Finset ℕ) (j : ℕ) : Finset ℕ :=
  P.filter (fun p => p ≤ primeCutoff (j + 1))

private lemma collision_in_block {P A D : Finset ℕ} {J N : ℕ}
    (hP : P ⊆ Nat.primesLE (primeCutoff N) \ Nat.primesLE (primeCutoff J))
    (hA : A ⊆ P) (hD : D ⊆ A) (h : collision A D) :
    ∃ j ∈ Ico J N, blockCollision (smallPrimes P j) j (A ∩ smallPrimes P j)
      (D ∩ smallPrimes P j) := by
  obtain ⟨E, hE, hne, hcomp⟩ := h
  let L := (D \ E) ∪ (E \ D)
  have hL : L.Nonempty := by
    by_contra he
    apply hne
    ext p
    have h₁ : p ∉ L := by simp [not_nonempty_iff_eq_empty.mp he]
    simp only [L, mem_union, Finset.mem_sdiff] at h₁
    tauto
  let p := L.max' hL
  have hpL : p ∈ L := max'_mem _ _
  have hpA : p ∈ A := by
    rcases mem_union.mp hpL with h | h
    · exact hD (mem_sdiff.mp h).1
    · exact hE (mem_sdiff.mp h).1
  obtain ⟨hpN, hpJ⟩ := mem_sdiff.mp (hP (hA hpA))
  have hprime := Nat.prime_of_mem_primesLE hpN
  have hpLo : primeCutoff J < p :=
    lt_of_not_ge fun hh => hpJ (Nat.mem_primesLE.mpr ⟨hh, hprime⟩)
  obtain ⟨j, hj, hlow, hhigh⟩ := prime_mem_band hpLo (Nat.mem_primesLE.mp hpN).1
  let Q := smallPrimes P j
  have hpQ : p ∈ Q := mem_filter.mpr ⟨hA hpA, hhigh⟩
  refine ⟨j, hj, p, mem_filter.mpr ⟨hpQ, hlow⟩, mem_inter.mpr ⟨hpA, hpQ⟩, ?_⟩
  have hEq : D \ Q = E \ Q := by
    ext t
    have hif (B : Finset ℕ) (hB : B ⊆ P) (ht : t ∈ B) (hn : t ∉ Q) :
        primeCutoff (j + 1) < t :=
      lt_of_not_ge fun hh => hn (mem_filter.mpr ⟨hB ht, hh⟩)
    constructor
    · intro ht
      obtain ⟨htD, htQ⟩ := mem_sdiff.mp ht
      refine mem_sdiff.mpr ⟨?_, htQ⟩
      by_contra hn
      have htL : t ∈ L := mem_union_left _ (mem_sdiff.mpr ⟨htD, hn⟩)
      exact (not_lt_of_ge (le_max' _ _ htL)) (hhigh.trans_lt (hif D (hD.trans hA) htD htQ))
    · intro ht
      obtain ⟨htE, htQ⟩ := mem_sdiff.mp ht
      refine mem_sdiff.mpr ⟨?_, htQ⟩
      by_contra hn
      have htL : t ∈ L := mem_union_right _ (mem_sdiff.mpr ⟨htE, hn⟩)
      exact (not_lt_of_ge (le_max' _ _ htL)) (hhigh.trans_lt (hif E (hE.trans hA) htE htQ))
  have hprod (B : Finset ℕ) : primeProduct B =
      primeProduct (B \ Q) * primeProduct (B ∩ Q) := by
    have he : B \ (B ∩ Q) = B \ Q := by
      ext t
      simp only [Finset.mem_sdiff, mem_inter]
      tauto
    unfold primeProduct
    rw [← he, prod_sdiff inter_subset_left]
  have hcomp' : comparable 1 (primeProduct (D ∩ Q)) (primeProduct (E ∩ Q)) := by
    simp only [comparable, one_mul] at hcomp ⊢
    rw [hprod D, hprod E, ← hEq] at hcomp
    have hmul (b : ℕ) : 2 * (primeProduct (D \ Q) * b) =
        primeProduct (D \ Q) * (2 * b) := by ring
    simp only [hmul] at hcomp
    exact ⟨Nat.lt_of_mul_lt_mul_left hcomp.1, Nat.lt_of_mul_lt_mul_left hcomp.2⟩
  have hsub : (E ∩ Q).erase p ⊆ (A ∩ Q).erase p := by
    intro t ht
    obtain ⟨htp, hmem⟩ := mem_erase.mp ht
    obtain ⟨htE, htQ⟩ := mem_inter.mp hmem
    exact mem_erase.mpr ⟨htp, mem_inter.mpr ⟨hE htE, htQ⟩⟩
  refine ⟨(E ∩ Q).erase p, mem_powerset.mpr hsub, ?_⟩
  have hsplit {B : Finset ℕ} (hpB : p ∈ B ∩ Q) :
      primeProduct (B ∩ Q) = p * primeProduct ((B ∩ Q).erase p) := by
    unfold primeProduct
    conv_lhs => rw [← insert_erase hpB, prod_insert (notMem_erase _ _)]
  rcases mem_union.mp hpL with hpDE | hpED
  · obtain ⟨hpD, hpE⟩ := mem_sdiff.mp hpDE
    have hn : p ∉ E ∩ Q := fun hp => hpE (mem_inter.mp hp).1
    rw [erase_eq_of_notMem hn]
    right
    rw [comparable, one_mul, hsplit (mem_inter.mpr ⟨hpD, hpQ⟩)] at hcomp'
    exact hcomp'.symm
  · obtain ⟨hpE, hpD⟩ := mem_sdiff.mp hpED
    have hn : p ∉ D ∩ Q := fun hp => hpD (mem_inter.mp hp).1
    rw [erase_eq_of_notMem hn]
    left
    simpa [comparable, hsplit (mem_inter.mpr ⟨hpE, hpQ⟩)] using hcomp'

private lemma collision_mean_small :
    ∃ J : ℕ, ∀ N : ℕ, ∀ P ⊆ Nat.primesLE (primeCutoff N) \ Nat.primesLE (primeCutoff J),
      subsetMean P (fun A D => flag (collision A D)) ≤ 1 / 4 := by
  obtain ⟨C, q, hC, hq0, hq1, hcount⟩ := prime_count_tail
  have hq : Tendsto (fun j : ℕ => q ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have hh : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have ht : Tendsto (fun j : ℕ => C * q ^ j / (1 - q) + 32 * (1 / 2 : ℝ) ^ j)
      atTop (𝓝 0) := by
    simpa using ((hq.const_mul C).div_const (1 - q)).add (hh.const_mul 32)
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (ht.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4))
  refine ⟨J, fun N P hP => ?_⟩
  calc
    _ ≤ ∑ j ∈ Ico J N, subsetMean P (fun A D => flag
        (blockCollision (smallPrimes P j) j (A ∩ smallPrimes P j) (D ∩ smallPrimes P j))) := by
      rw [← subsetMean_sum]
      apply subsetMean_mono
      intro A hA D hD
      exact (flag_mono (collision_in_block hP hA hD)).trans (flag_le_sum _ _)
    _ ≤ ∑ j ∈ Ico J N, (C * q ^ j + 16 * (1 / 2 : ℝ) ^ j) := by
      apply sum_le_sum
      intro j _
      have hs : smallPrimes P j ⊆ Nat.primesLE (primeCutoff (j + 1)) := fun p hp =>
        Nat.mem_primesLE.mpr ⟨(mem_filter.mp hp).2,
          Nat.prime_of_mem_primesLE (mem_sdiff.mp (hP (mem_filter.mp hp).1)).1⟩
      rw [subsetMean_inter (show smallPrimes P j ⊆ P from filter_subset _ _)
        (fun A D => flag (blockCollision (smallPrimes P j) j A D))]
      exact (block_collision_bound (fun p hp => Nat.prime_of_mem_primesLE (hs hp))).trans
        (add_le_add (hcount j _ hs) le_rfl)
    _ ≤ C * q ^ J / (1 - q) + 32 * (1 / 2 : ℝ) ^ J := by
      have hgeom (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
          (∑ j ∈ Ico J N, t ^ j) ≤ t ^ J / (1 - t) := by
        have hLt : |t| < 1 := by rwa [abs_of_nonneg ht0]
        have hs : HasSum (fun i : ℕ => t ^ (i + J)) (t ^ J / (1 - t)) := by
          simpa only [pow_add, div_eq_mul_inv, mul_comm (t ^ J)] using
            (hasSum_geometric_of_abs_lt_one hLt).mul_left (t ^ J)
        rw [← hs.tsum_eq]
        refine (sum_le_sum_of_injOn (fun j : ℕ => j - J) ?_ ?_ ?_ ?_ :
          ∑ j ∈ Ico J N, t ^ j ≤ ∑ i ∈ range N, t ^ (i + J)).trans
          (hs.summable.sum_le_tsum _ (fun i _ => pow_nonneg ht0 _))
        · intro a ha b hb hab
          have ha' := (mem_Ico.mp ha).1
          have hb' := (mem_Ico.mp hb).1
          change a - J = b - J at hab
          omega
        · intro i hi
          obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
          exact mem_range.mpr ((Nat.sub_le _ _).trans_lt (mem_Ico.mp ha).2)
        · intro a ha
          rw [Nat.sub_add_cancel (mem_Ico.mp ha).1]
        · exact fun _ _ _ => pow_nonneg ht0 _
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      refine add_le_add ((mul_le_mul_of_nonneg_left (hgeom q hq0 hq1) hC).trans_eq (by ring)) ?_
      refine (mul_le_mul_of_nonneg_left (hgeom (1 / 2) (by norm_num) (by norm_num))
        (by norm_num : (0 : ℝ) ≤ 16)).trans_eq ?_
      ring
    _ ≤ _ := (hJ J le_rfl).le

private lemma mean_isolated_eq (A : Finset ℕ) (hA : ∀ p ∈ A, p.Prime) :
    divisorMean A (fun D => flag (¬ collision A D)) ≤
      (dyadicDivisorClassCount (primeProduct A) : ℝ) / (2 : ℝ) ^ A.card := by
  classical
  have hh (D : Finset ℕ) (hD : D ∈ A.powerset) :
      (¬collision A D) ↔ ∀ e ∈ (primeProduct A).divisors,
        e < 2 * primeProduct D → primeProduct D < 2 * e → e = primeProduct D := by
    have inj : Set.InjOn primeProduct (↑A.powerset : Set (Finset ℕ)) := by
      intro B hB C hC h
      have hb := Nat.primeFactors_prod fun p hp => hA p (mem_powerset.mp hB hp)
      have hc := Nat.primeFactors_prod fun p hp => hA p (mem_powerset.mp hC hp)
      exact hb.symm.trans ((congrArg Nat.primeFactors h).trans hc)
    rw [divisors_primeProduct hA]
    constructor
    · intro h e he h₁ h₂
      obtain ⟨E, hE, rfl⟩ := mem_image.mp he
      by_contra hne
      exact h ⟨E, mem_powerset.mp hE, fun h => hne (congrArg primeProduct h),
        by simpa [comparable] using And.intro h₁ h₂⟩
    · rintro h ⟨E, hE, hne, hcomp⟩
      have hmem : E ∈ A.powerset := mem_powerset.mpr hE
      have hcomp' : primeProduct E < 2 * primeProduct D ∧ primeProduct D < 2 * primeProduct E := by
        simpa [comparable] using hcomp
      exact hne (inj hmem hD (h _ (mem_image_of_mem _ hmem) hcomp'.1 hcomp'.2))
  unfold divisorMean
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ = ((A.powerset.filter (fun D => ¬ collision A D)).card : ℝ) := by
      rw [natCast_card_filter]
      refine sum_congr rfl fun D _ => ?_
      by_cases h : collision A D <;> simp [flag, h]
    _ ≤ _ := by
      exact_mod_cast (card_le_card_of_injOn primeProduct
        (fun D hD => by
          obtain ⟨hD, hiso⟩ := mem_filter.mp hD
          exact mem_filter.mpr ⟨by rw [divisors_primeProduct hA]; exact mem_image_of_mem _ hD,
            (hh D hD).mp hiso⟩)
        (fun D hD E hE h => by
          have hd := Nat.primeFactors_prod fun p hp =>
            hA p (mem_powerset.mp (mem_filter.mp hD).1 hp)
          have he := Nat.primeFactors_prod fun p hp =>
            hA p (mem_powerset.mp (mem_filter.mp hE).1 hp)
          exact hd.symm.trans ((congrArg Nat.primeFactors h).trans he))).trans
            (card_isolated_le (primeProduct A))

private lemma weight_lower {x : ℕ} (hx : 2 ≤ x) :
    Real.log x ≤ 2 * weight (Nat.primesLE x) := by
  let P := Nat.primesLE x
  let A (n : ℕ) := n.primeFactors.filter (fun p => n.factorization p % 2 = 1)
  let b (n : ℕ) := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)
  have hf (n : ℕ) (hn : n ≠ 0) : primeProduct (A n) * b n ^ 2 = n := by
    conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hn]
    simp only [primeProduct, A, b, prod_filter, ← prod_pow, ← prod_mul_distrib]
    apply prod_congr rfl
    intro p _
    have hpar : n.factorization p % 2 + n.factorization p / 2 * 2 =
        n.factorization p := by omega
    conv_rhs => rw [← hpar]
    rw [pow_add, pow_mul]
    congr 1
    split_ifs with hh
    · simp [hh]
    · have : n.factorization p % 2 = 0 := by omega
      simp [this]
  have hsum : (∑ n ∈ Icc 1 x, (n : ℝ)⁻¹) ≤
      ∑ t ∈ P.powerset ×ˢ Icc 1 x, (primeProduct t.1 : ℝ)⁻¹ * ((t.2 : ℝ) ^ 2)⁻¹ := by
    refine sum_le_sum_of_injOn (fun n => (A n, b n)) ?_ ?_ ?_ ?_
    · intro n hn m hm h
      rw [← hf n (by have := (mem_Icc.mp hn).1; omega),
        ← hf m (by have := (mem_Icc.mp hm).1; omega), Prod.mk.inj h |>.1, Prod.mk.inj h |>.2]
    · intro t ht
      obtain ⟨n, hn, rfl⟩ := mem_image.mp ht
      obtain ⟨hn₁, hnx⟩ := mem_Icc.mp hn
      have hdiv : b n ∣ n := ⟨primeProduct (A n) * b n, by
        calc
          n = primeProduct (A n) * b n ^ 2 := (hf n (by omega)).symm
          _ = _ := by ring⟩
      refine mem_product.mpr ⟨mem_powerset.mpr ?_, mem_Icc.mpr
        ⟨Nat.pos_of_dvd_of_pos hdiv hn₁,
          (Nat.le_of_dvd hn₁ hdiv).trans hnx⟩⟩
      intro p hp
      obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp (mem_filter.mp hp).1
      exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hn₁ hdvd).trans hnx, hprime⟩
    · intro n hn
      have he := congrArg (fun k : ℕ => (k : ℝ)) (hf n (ne_of_gt (mem_Icc.mp hn).1))
      push_cast at he
      rw [← mul_inv, he]
    · exact fun _ _ _ => by positivity
  have hsquare : (∑ n ∈ Icc 1 x, ((n : ℝ) ^ 2)⁻¹) ≤ 2 := by
    rw [Icc_eq_cons_Ioc (by omega : 1 ≤ x), sum_cons]
    have h := sum_Ioc_inv_sq_le_sub (α := ℝ) (k := 1) (n := x) (by decide) (by omega)
    norm_num at h ⊢
    linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) x)]
  have h := log_add_one_le_harmonic x
  have hlo : Real.log x ≤ ∑ n ∈ Icc 1 x, (n : ℝ)⁻¹ := by
    refine (Real.log_le_log (by positivity)
      (le_add_of_nonneg_right (zero_le_one : (0 : ℝ) ≤ 1))).trans ?_
    simpa [harmonic_eq_sum_Icc, Rat.cast_sum] using h
  simp only [sum_product] at hsum
  rw [← sum_mul_sum, ← weight_eq_sum] at hsum
  have hfin := mul_le_mul_of_nonneg_left hsquare (weight_pos P).le
  exact hlo.trans (hsum.trans (by simpa [mul_comm] using hfin))

private noncomputable def reciprocalMass (g : ℕ → Prop) (x : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 x, (n : ℝ)⁻¹ * flag (g n)

private lemma reciprocalMass_complement {S : Set ℕ} (hS : S.HasDensity 1)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ k : ℕ, reciprocalMass (· ∉ S) (2 ^ k) ≤ C + 4 * δ * k := by
  classical
  rw [Set.hasDensity_nat_iff] at hS
  obtain ⟨B, hB⟩ := eventually_atTop.mp (hS.eventually_const_lt (show 1 - δ < 1 by linarith))
  have hcount (x : ℕ) (hx : B ≤ x + 1) :
      ((Icc 1 x).filter (· ∉ S)).card ≤ δ * (x + 1 : ℝ) := by
    let G := (range (x + 1)).filter (· ∈ S)
    let F := (range (x + 1)).filter (· ∉ S)
    have hG : (G : Set ℕ) = S ∩ Set.Iio (x + 1) := by
      ext n
      simp [G, and_comm]
    have hlo := hB (x + 1) hx
    rw [← hG, Set.ncard_coe_finset] at hlo
    have hmul := (lt_div_iff₀ (show 0 < ((x + 1 : ℕ) : ℝ) by positivity)).mp hlo
    have hcard : G.card + F.card = x + 1 := by
      simpa [G, F] using card_filter_add_card_filter_not (s := range (x + 1)) (· ∈ S)
    have hcard' : (G.card : ℝ) + F.card = x + 1 := by exact_mod_cast hcard
    have hsub : (Icc 1 x).filter (· ∉ S) ⊆ F := by
      intro n hn
      obtain ⟨hn, hs⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hn).2), hs⟩
    refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
    push_cast at hmul
    linarith
  have hstep (k : ℕ) (hk : B ≤ k) :
      reciprocalMass (· ∉ S) (2 ^ (k + 1)) ≤ reciprocalMass (· ∉ S) (2 ^ k) + 4 * δ := by
    have hpow : (2 : ℕ) ^ k ≤ 2 ^ (k + 1) := by gcongr; omega
    have hpos : 1 ≤ (2 : ℕ) ^ k := Nat.one_le_two_pow
    unfold reciprocalMass
    have hIcc (m : ℕ) : Icc 1 m = Ioc 0 m := by
      ext a
      simp only [mem_Icc, mem_Ioc]
      omega
    rw [hIcc, hIcc, ← sum_Ioc_consecutive _ (Nat.zero_le _) hpow]
    refine add_le_add le_rfl ?_
    let F := (Ioc (2 ^ k) (2 ^ (k + 1))).filter (· ∉ S)
    have hF : F ⊆ (Icc 1 (2 ^ (k + 1))).filter (· ∉ S) := by
      intro n hn
      obtain ⟨hn, hs⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos.trans (mem_Ioc.mp hn).1.le,
        (mem_Ioc.mp hn).2⟩, hs⟩
    have hB' : B ≤ 2 ^ (k + 1) + 1 := by
      have h := Nat.lt_two_pow_self (n := k + 1)
      omega
    have hsize := (Nat.cast_le.mpr (card_le_card hF)).trans (hcount _ hB')
    simp only [flag, mul_ite, mul_one, mul_zero, ← sum_filter]
    change (∑ n ∈ F, (n : ℝ)⁻¹) ≤ _
    calc
      _ ≤ ∑ _n ∈ F, ((2 : ℝ) ^ k)⁻¹ := by
        refine sum_le_sum fun n hn => inv_anti₀ (by positivity) ?_
        exact_mod_cast (mem_Ioc.mp (mem_filter.mp hn).1).1.le
      _ = (F.card : ℝ) / (2 : ℝ) ^ k := by simp [div_eq_mul_inv, nsmul_eq_mul]
      _ ≤ 4 * δ := by
        apply (div_le_iff₀ (by positivity)).mpr
        have hh : (F.card : ℝ) ≤ δ * (2 * (2 : ℝ) ^ k + 1) := by
          simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ'] using hsize
        have hone : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        nlinarith only [hh, mul_nonneg hδ.le (sub_nonneg.mpr hone)]
  refine ⟨reciprocalMass (· ∉ S) (2 ^ B), fun k => ?_⟩
  by_cases hk : B ≤ k
  · induction k, hk using Nat.le_induction with
    | base => apply le_add_of_nonneg_right; positivity
    | succ k hk ih =>
      have := hstep k hk
      push_cast
      linarith
  · apply le_add_of_le_of_nonneg _ (by positivity)
    apply sum_le_sum_of_subset_of_nonneg _ (fun n _ _ => mul_nonneg (by positivity) (flag_nonneg _))
    exact Icc_subset_Icc_right (pow_le_pow_right₀ (by norm_num) (le_of_not_ge hk))

private lemma large_ratio_mean {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hcol : subsetMean P (fun A D => flag (collision A D)) ≤ 1 / 4) :
    1 / 2 ≤ subsetMean P (fun A _ =>
      flag (¬ (dyadicDivisorClassCount (primeProduct A) : ℝ) <
        (1 / 4 : ℝ) * (primeProduct A).divisors.card)) := by
  let g (n : ℕ) := ¬ (dyadicDivisorClassCount n : ℝ) < (1 / 4 : ℝ) * n.divisors.card
  change 1 / 2 ≤ subsetMean P (fun A _ => flag (g (primeProduct A)))
  have he : subsetMean P (fun A D => flag (collision A D)) +
      subsetMean P (fun A D => flag (¬ collision A D)) = 1 := by
    rw [← subsetMean_add, ← subsetMean_const P 1]
    apply subsetMean_congr
    intro A _ D _
    by_cases h : collision A D
    · rw [flag_of_true h, flag_of_false (not_not.mpr h), add_zero]
    · rw [flag_of_false h, flag_of_true h, zero_add]
  suffices hi : subsetMean P (fun A D => flag (¬ collision A D)) ≤
      1 / 4 + subsetMean P (fun A _ => flag (g (primeProduct A))) by linarith
  rw [← subsetMean_const P (1 / 4), ← subsetMean_add]
  unfold subsetMean
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun A hA => mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [divisorMean_const]
  by_cases hg : g (primeProduct A)
  · rw [flag_of_true hg]
    refine le_trans ?_ (by norm_num : (1 : ℝ) ≤ 1 / 4 + 1)
    rw [← divisorMean_const A 1]
    unfold divisorMean
    exact div_le_div_of_nonneg_right (sum_le_sum fun _ _ => flag_le_one _) (by positivity)
  · rw [flag_of_false hg, add_zero]
    have ha : ∀ p ∈ A, p.Prime := fun p hp => hP p (mem_powerset.mp hA hp)
    apply (mean_isolated_eq A ha).trans
    apply (div_le_iff₀ (by positivity)).mpr
    have h := not_not.mp hg
    rw [card_divisors_primeProduct ha, Nat.cast_pow, Nat.cast_ofNat] at h
    exact h.le

private lemma quarter_fails :
    ¬ {n : ℕ | (dyadicDivisorClassCount n : ℝ) < (1 / 4 : ℝ) * n.divisors.card}.HasDensity 1 := by
  intro hS
  let S : Set ℕ := {n : ℕ | (dyadicDivisorClassCount n : ℝ) < (1 / 4 : ℝ) * n.divisors.card}
  obtain ⟨J, hJ⟩ := collision_mean_small
  let a := 2 * weight (Nat.primesLE (primeCutoff J))
  have ha : 0 < a := mul_pos (by norm_num) (weight_pos _)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let δ := Real.log 2 / (2048 * a)
  have hδ : 0 < δ := div_pos hlog2 (by positivity)
  obtain ⟨C, hC⟩ := reciprocalMass_complement (S := S) hS δ hδ
  have ht : Tendsto (fun n : ℕ => (16 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨N, _, hN, hCN⟩ := ((eventually_ge_atTop 0).and
      ((eventually_ge_atTop J).and
      (ht.eventually_ge_atTop (8 * max C 0 * a / Real.log 2)))).exists
  let x := primeCutoff N
  let P := Nat.primesLE x \ Nat.primesLE (primeCutoff J)
  have hp : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1
  have hP : P ⊆ Nat.primesLE x := sdiff_subset
  have hw : Real.log x ≤ a * weight P := by
    have hsplit := prod_sdiff (f := fun p : ℕ => (1 : ℝ) + (p : ℝ)⁻¹)
      (Nat.primesLE_mono (primeCutoff_mono hN))
    change weight P * weight (Nat.primesLE (primeCutoff J)) = weight (Nat.primesLE x) at hsplit
    have h := weight_lower (primeCutoff_two_le N)
    rw [← hsplit] at h
    dsimp [a]
    linarith
  have hlarge : 1 / 2 ≤ subsetMean P (fun A _ => flag (primeProduct A ∉ S)) :=
    large_ratio_mean hp (hJ N P (by rfl))
  have htrunc : subsetMean P (fun A _ => flag (primeProduct A ∉ S ∧ primeProduct A ≤ x ^ 64)) +
      subsetMean P (fun A _ => flag (x ^ 64 < primeProduct A)) ≥ 1 / 2 := by
    rw [← subsetMean_add]
    refine hlarge.trans (subsetMean_mono fun A _ _ _ => ?_)
    by_cases hn : primeProduct A ≤ x ^ 64
    · rw [flag_of_false (not_lt_of_ge hn), add_zero]
      exact flag_mono fun hnS => ⟨hnS, hn⟩
    · rw [flag_of_true (lt_of_not_ge hn)]
      exact (flag_le_one _).trans (le_add_of_nonneg_left (flag_nonneg _))
  have ht := subsetMean_large_product (primeCutoff_two_le N) hP 64 (by decide)
  have htrunc' : 3 / 8 ≤ subsetMean P (fun A _ =>
      flag (primeProduct A ∉ S ∧ primeProduct A ≤ x ^ 64)) := by
    norm_num at ht
    linarith
  have hmass := flag_sum_harmonic (X := x ^ 64) hp (· ∉ S)
  have hcutoff : x ^ 64 = 2 ^ (64 * 16 ^ N) := by
    simp [x, primeCutoff, pow_mul, mul_comm]
  change _ ≤ reciprocalMass (· ∉ S) (x ^ 64) at hmass
  rw [hcutoff] at hmass
  have hbound := hC (64 * 16 ^ N)
  have hlx : 0 < Real.log (x : ℝ) := by
    change 0 < Real.log (primeCutoff N : ℝ)
    rw [log_primeCutoff]
    positivity
  have hsmall : C + 4 * δ * (↑(64 * 16 ^ N : ℕ) : ℝ) ≤ Real.log x / (4 * a) := by
    change _ ≤ Real.log (primeCutoff N : ℝ) / (4 * a)
    rw [log_primeCutoff]
    push_cast
    dsimp [δ]
    apply (le_div_iff₀ (show 0 < 4 * a by positivity)).mpr
    have hC' := (div_le_iff₀ hlog2).mp hCN
    have hC'' : C * a ≤ max C 0 * a := mul_le_mul_of_nonneg_right (le_max_left _ _) ha.le
    field_simp [ha.ne']
    nlinarith only [hC', hC'']
  have hw' : Real.log x / (4 * a) ≤ weight P / 4 := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * a)).mpr
    convert hw using 1
    ring
  have hlow := mul_le_mul_of_nonneg_left htrunc' (weight_pos P).le
  rw [hcutoff] at hlow
  linarith only [hlow, hmass, hbound, hsmall, hw', weight_pos P]

end Helpers

/--
Resolved false: Erdős and Tenenbaum (Théorème 1) proved that for every `η > 0` there is `c(η)` such
that for every `0 < ε < 1` the upper density of `{n : τ⁺(n) < ε τ(n)}` is at most `c(η) ε^{1 - η}`,
which is less than `1` for small `ε`; Hall and Tenenbaum sharpened this to `≪ ε log(2/ε)`
(erdosproblems.com/448). These bounds are not proved here. Source: T. F. Bloom, Erdős Problems,
Problem #448, https://www.erdosproblems.com/448 (status DISPROVED (LEAN)); resolution: P. Erdős and
G. Tenenbaum, Sur la structure de la suite des diviseurs d'un entier, Ann. Inst. Fourier (Grenoble)
31 (1981), 17-37, Théorème 1: for every η > 0, the upper density of {n : τ⁺(n) < ε τ(n)} is at most
c(η) ε^{1-η} for 0 < ε < 1.
-/
public theorem dyadicDivisorClassCountSmallAlmostAlways_refuted :
    ¬ dyadicDivisorClassCountSmallAlmostAlways
    := by
  intro h
  exact quarter_fails (h (1 / 4) (by norm_num))

end MathlibExt.NumberTheory.DyadicDivisorClassesErdosProblem448Wanted
