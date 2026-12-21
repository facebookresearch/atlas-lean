/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.HypergeometricNIntegrality

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The least hypergeometric rescaling is an integer multiple of the base constant

This file proves `least_scaling_nat_mul_baseConstant`, the first part of Theorem 4 of
E. Delaygue, T. Rivoal and J. Roques, *On Dwork's `p`-adic formal congruences theorem and
hypergeometric mirror maps*, Mem. Amer. Math. Soc. **246** (2017), no. 1163.  If `α` and `β`
are admissible and the series is `N`-integral, then for some positive integer `K` the product
`K * baseConstant α β` is the least positive good scaling.

The proof shows that `C / baseConstant α β` is a positive integer for every positive good
scaling `C`.  Fix a prime `p` and take `n = p ^ m`.  For a parameter `t` with `p ∣ t.den`, every
factor of `(t)ₙ` has valuation `-v_p(t.den)`.  For a parameter `t = a / d` with `p ∤ d`, the
valuation of `(t)ₙ` is `∑_{k < n} v_p(a + k d)`.  Counting the `k` with `p ^ ℓ ∣ a + k d`, this
sum is `(p ^ m - 1) / (p - 1)` up to a bounded error.  So for large `m` the valuation of the
`n`-th coefficient is below `n * (1 - v_p(baseConstant α β))`, and integrality of
`C ^ n` times the coefficient forces `v_p(C) ≥ v_p(baseConstant α β)`.  The least positive
integer `K` for which `K * baseConstant α β` is a good scaling then works.
-/

@[expose] public section

namespace MathlibExt.Analysis.SpecialFunctions.ChristolHypergeometricIntegralityWanted

open MetaMathlibExt.HypergeometricNIntegrality

section Helpers

open Finset

/-- The number `∑_{1 ≤ ℓ ≤ m} p ^ (m - ℓ) = (p ^ m - 1) / (p - 1)`. -/
private def blockSum (p m : ℕ) : ℕ := ∑ ℓ ∈ Ico 1 (m + 1), p ^ (m - ℓ)

private lemma blockSum_eq (p m : ℕ) : blockSum p m = ∑ i ∈ range m, p ^ i := by
  unfold blockSum
  rw [Finset.sum_Ico_eq_sum_range, ← Finset.sum_range_reflect (fun i => p ^ i) m]
  refine Finset.sum_congr (by simp) ?_
  intro i hi
  rw [Finset.mem_range] at hi
  congr 1
  omega

private lemma blockSum_geom (p m : ℕ) :
    ((p : ℤ) - 1) * (blockSum p m : ℤ) + 1 = ((p ^ m : ℕ) : ℤ) := by
  rw [blockSum_eq]
  push_cast
  linear_combination geom_sum_mul (p : ℤ) m

private lemma le_blockSum (p m : ℕ) (hp : 0 < p) : m ≤ blockSum p m := by
  rw [blockSum_eq]
  calc m = ∑ _i ∈ range m, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => Nat.one_le_pow _ _ hp

private lemma padicValRat_natCast_of_not_dvd (p n : ℕ) (h : ¬ p ∣ n) :
    padicValRat p (n : ℚ) = 0 := by
  have : padicValRat p ((n : ℤ) : ℚ) = 0 := by
    rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd (by exact_mod_cast h)]
    rfl
  simpa using this

private lemma padicValRat_prod {ι : Type*} (p : ℕ) [Fact p.Prime] (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValRat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValRat p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, padicValRat.mul (hf i (mem_insert_self i s))
      (prod_ne_zero_iff.mpr fun j hj => hf j (mem_insert_of_mem hj)),
      ih fun j hj => hf j (mem_insert_of_mem hj)]

private lemma eval_eq_prod (n : ℕ) (t : ℚ) :
    (ascPochhammer ℚ n).eval t = ∏ k ∈ range n, (t + k) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, ih, prod_range_succ]

/-- Exactly `p ^ (m - ℓ)` of the `k < p ^ m` satisfy `p ^ ℓ ∣ a + k d`, when `p ∤ d`. -/
private lemma card_filter_dvd (p : ℕ) [hp : Fact p.Prime] (a : ℤ) (d : ℕ) (hd : ¬ p ∣ d)
    {ℓ m : ℕ} (hℓ : ℓ ≤ m) :
    #{k ∈ range (p ^ m) | (p : ℤ) ^ ℓ ∣ a + ((k : ℕ) : ℤ) * d} = p ^ (m - ℓ) := by
  have hcop : IsCoprime ((p ^ ℓ : ℕ) : ℤ) (d : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr
      (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hd))
  obtain ⟨u, w, huw⟩ := hcop
  push_cast at huw
  have hP : (0 : ℤ) < (p : ℤ) ^ ℓ := by have := hp.out.pos; positivity
  set c : ℕ := ((-(w * a)) % ((p : ℤ) ^ ℓ)).toNat with hc
  have hcz : (c : ℤ) = (-(w * a)) % ((p : ℤ) ^ ℓ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hP.ne')
  have key : ∀ k : ℕ, ((p : ℤ) ^ ℓ ∣ a + ((k : ℕ) : ℤ) * d ↔ k ≡ c [MOD p ^ ℓ]) := by
    intro k
    have step : (p : ℤ) ^ ℓ ∣ a + ((k : ℕ) : ℤ) * d ↔ (p : ℤ) ^ ℓ ∣ (k : ℤ) - -(w * a) := by
      constructor
      · intro h
        have e : (k : ℤ) - -(w * a) = w * (a + ((k : ℕ) : ℤ) * d) + (k * u) * (p : ℤ) ^ ℓ := by
          linear_combination (-(k : ℤ)) * huw
        rw [e]
        exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_left _ _)
      · intro h
        have e : a + ((k : ℕ) : ℤ) * d = (a * u) * (p : ℤ) ^ ℓ + d * ((k : ℤ) - -(w * a)) := by
          linear_combination (-a) * huw
        rw [e]
        exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right h _)
    rw [step, ← Int.modEq_iff_dvd]
    have hc' : (c : ℤ) ≡ -(w * a) [ZMOD (p : ℤ) ^ ℓ] := by
      rw [hcz]
      exact Int.mod_modEq _ _
    constructor
    · intro h
      have h2 : (c : ℤ) ≡ k [ZMOD ((p ^ ℓ : ℕ) : ℤ)] := by
        push_cast
        exact hc'.trans h
      exact (Int.natCast_modEq_iff.mp h2).symm
    · intro h
      have h2 : (c : ℤ) ≡ k [ZMOD ((p ^ ℓ : ℕ) : ℤ)] := Int.natCast_modEq_iff.mpr h.symm
      push_cast at h2
      exact hc'.symm.trans h2
  rw [Finset.filter_congr (fun k _ => key k), ← Nat.count_eq_card_filter_range,
    Nat.count_modEq_card _ (by have := hp.out.pos; positivity) c,
    Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow p hℓ), Nat.pow_div hℓ hp.out.pos]
  simp

/-- Bounds for `∑_{k < p ^ m} v_p(a + k d)` when `p ∤ d`. -/
private lemma sum_padicValInt_bounds (p : ℕ) [hp : Fact p.Prime] (a : ℤ) (d : ℕ) (hd0 : 0 < d)
    (hd : ¬ p ∣ d) (m : ℕ) (hne : ∀ k : ℕ, a + ((k : ℕ) : ℤ) * d ≠ 0) :
    blockSum p m ≤ ∑ k ∈ range (p ^ m), padicValInt p (a + ((k : ℕ) : ℤ) * d) ∧
      ∑ k ∈ range (p ^ m), padicValInt p (a + ((k : ℕ) : ℤ) * d) ≤
        blockSum p m + (a.natAbs + d) := by
  have hp1 := hp.out.one_lt
  have hv : ∀ k ∈ range (p ^ m),
      padicValInt p (a + ((k : ℕ) : ℤ) * d) < m + 1 + (a.natAbs + d) := by
    intro k hk
    rw [Finset.mem_range] at hk
    set v := padicValInt p (a + ((k : ℕ) : ℤ) * d)
    have hdv : p ^ v ∣ (a + ((k : ℕ) : ℤ) * d).natAbs := by
      rw [← Int.natCast_dvd, Nat.cast_pow]
      exact padicValInt_dvd _
    have hle : p ^ v ≤ (a + ((k : ℕ) : ℤ) * d).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr (hne k)) hdv
    have habs : (a + ((k : ℕ) : ℤ) * d).natAbs ≤ a.natAbs + k * d := by
      calc (a + ((k : ℕ) : ℤ) * d).natAbs ≤ a.natAbs + ((k : ℤ) * d).natAbs := Int.natAbs_add_le _ _
        _ = a.natAbs + k * d := by rw [Int.natAbs_mul]; simp
    have hpm : 1 ≤ p ^ m := Nat.one_le_pow _ _ hp.out.pos
    have e1 : k * d < p ^ m * d := Nat.mul_lt_mul_of_pos_right hk hd0
    have e2 : a.natAbs ≤ p ^ m * a.natAbs := Nat.le_mul_of_pos_left _ hpm
    have e3 : p ^ m * (a.natAbs + d) < p ^ m * p ^ (a.natAbs + d) :=
      Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_self hp1) hpm
    have e4 : p ^ m * (a.natAbs + d) = p ^ m * a.natAbs + p ^ m * d := Nat.mul_add _ _ _
    have e5 : p ^ v < p ^ (m + (a.natAbs + d)) := by
      rw [pow_add]
      omega
    have := (Nat.pow_lt_pow_iff_right hp1).mp e5
    omega
  have hcount : ∀ k ∈ range (p ^ m), padicValInt p (a + ((k : ℕ) : ℤ) * d) =
      #{ℓ ∈ Ico 1 (m + 1 + (a.natAbs + d)) | (p : ℤ) ^ ℓ ∣ a + ((k : ℕ) : ℤ) * d} := by
    intro k hk
    have hvk := hv k hk
    have : {ℓ ∈ Ico 1 (m + 1 + (a.natAbs + d)) | (p : ℤ) ^ ℓ ∣ a + ((k : ℕ) : ℤ) * d} =
        Ico 1 (padicValInt p (a + ((k : ℕ) : ℤ) * d) + 1) := by
      ext ℓ
      simp only [mem_filter, mem_Ico, padicValInt_dvd_iff, hne k, false_or]
      omega
    rw [this, Nat.card_Ico]
    omega
  rw [sum_congr rfl hcount]
  have hswap : ∑ k ∈ range (p ^ m),
        #{ℓ ∈ Ico 1 (m + 1 + (a.natAbs + d)) | (p : ℤ) ^ ℓ ∣ a + ((k : ℕ) : ℤ) * d} =
      ∑ ℓ ∈ Ico 1 (m + 1 + (a.natAbs + d)),
        #{k ∈ range (p ^ m) | (p : ℤ) ^ ℓ ∣ a + ((k : ℕ) : ℤ) * d} := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap, ← Finset.sum_Ico_consecutive _ (show 1 ≤ m + 1 by omega)
    (show m + 1 ≤ m + 1 + (a.natAbs + d) by omega)]
  have h1 : ∑ ℓ ∈ Ico 1 (m + 1), #{k ∈ range (p ^ m) | (p : ℤ) ^ ℓ ∣ a + ((k : ℕ) : ℤ) * d} =
      blockSum p m := by
    unfold blockSum
    refine sum_congr rfl fun ℓ hℓ => ?_
    rw [mem_Ico] at hℓ
    exact card_filter_dvd p a d hd (by omega)
  have h2 : ∑ ℓ ∈ Ico (m + 1) (m + 1 + (a.natAbs + d)),
      #{k ∈ range (p ^ m) | (p : ℤ) ^ ℓ ∣ a + ((k : ℕ) : ℤ) * d} ≤ a.natAbs + d := by
    calc _ ≤ ∑ _ℓ ∈ Ico (m + 1) (m + 1 + (a.natAbs + d)), 1 := by
          refine sum_le_sum fun ℓ hℓ => ?_
          rw [mem_Ico] at hℓ
          calc #{k ∈ range (p ^ m) | (p : ℤ) ^ ℓ ∣ a + ((k : ℕ) : ℤ) * d}
              ≤ #{k ∈ range (p ^ m) | (p : ℤ) ^ m ∣ a + ((k : ℕ) : ℤ) * d} := by
                refine card_le_card fun k hk => ?_
                simp only [mem_filter] at hk ⊢
                exact ⟨hk.1, (pow_dvd_pow _ (by omega)).trans hk.2⟩
            _ = 1 := by rw [card_filter_dvd p a d hd le_rfl, Nat.sub_self, pow_zero]
      _ = a.natAbs + d := by simp
  rw [h1]
  omega

/-- Per-parameter valuation bounds for `(t)_{p ^ m}`. -/
private lemma elem_bounds (p : ℕ) [hp : Fact p.Prime] (m : ℕ) (t : ℚ)
    (ht : ∀ k : ℕ, t ≠ -(k : ℚ)) :
    0 ≤ padicValRat p ((ascPochhammer ℚ (p ^ m)).eval t) +
        ((p ^ m : ℕ) : ℤ) * padicValRat p (t.den : ℚ) -
        (if p ∣ t.den then 0 else (blockSum p m : ℤ)) ∧
      padicValRat p ((ascPochhammer ℚ (p ^ m)).eval t) +
        ((p ^ m : ℕ) : ℤ) * padicValRat p (t.den : ℚ) -
        (if p ∣ t.den then 0 else (blockSum p m : ℤ)) ≤ ((t.num.natAbs + t.den : ℕ) : ℤ) := by
  have hne : ∀ k : ℕ, t + k ≠ 0 := fun k h => ht k (by linarith)
  rw [eval_eq_prod, padicValRat_prod p _ _ fun k _ => hne k]
  by_cases hdvd : p ∣ t.den
  · have hk : ∀ k : ℕ, padicValRat p (t + k) = -padicValRat p (t.den : ℚ) := by
      intro k
      rw [padicValRat_def, Rat.add_natCast_den, padicValRat.of_nat,
        padicValInt.eq_zero_of_not_dvd]
      · simp
      · intro hnum
        have h1 := (t + k).reduced
        rw [Rat.add_natCast_den] at h1
        have h2 : p ∣ (t + k).num.natAbs := Int.natCast_dvd.mp hnum
        exact hp.out.one_lt.ne'
          (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left h2 h1) hdvd)
    rw [sum_congr rfl fun k _ => hk k, sum_const, card_range, smul_neg, nsmul_eq_mul,
      ite_eq_left hdvd]
    exact ⟨by linarith, by linarith [Nat.cast_nonneg (α := ℤ) (t.num.natAbs + t.den)]⟩
  · have hd0 : padicValRat p (t.den : ℚ) = 0 := padicValRat_natCast_of_not_dvd p _ hdvd
    have htk : ∀ k : ℕ, t + k = ((t.num + k * t.den : ℤ) : ℚ) / (t.den : ℚ) := by
      intro k
      rw [eq_div_iff (by positivity)]
      push_cast
      rw [add_mul, Rat.mul_den_eq_num]
    have hne' : ∀ k : ℕ, t.num + k * t.den ≠ 0 := by
      intro k h
      apply hne k
      rw [htk k, h, Int.cast_zero, zero_div]
    have hk : ∀ k : ℕ, padicValRat p (t + k) = padicValInt p (t.num + k * t.den) := by
      intro k
      rw [htk k, padicValRat.div (by exact_mod_cast hne' k) (by positivity), padicValRat.of_int,
        hd0, sub_zero]
    rw [sum_congr rfl fun k _ => hk k, hd0, mul_zero, add_zero, ite_eq_right hdvd,
      ← Nat.cast_sum]
    obtain ⟨h1, h2⟩ := sum_padicValInt_bounds p t.num t.den t.den_pos hdvd m hne'
    constructor <;> omega

/-- Valuation bounds for `∏_{t ∈ γ} (t)_{p ^ m}`, summed over a multiset of parameters. -/
private lemma multiset_bounds (p : ℕ) [hp : Fact p.Prime] (m : ℕ) (γ : Multiset ℚ)
    (hγ : AdmissibleParams γ) :
    0 ≤ padicValRat p (γ.map fun t => (ascPochhammer ℚ (p ^ m)).eval t).prod +
        ((p ^ m : ℕ) : ℤ) * padicValRat p (γ.map fun t => (t.den : ℚ)).prod -
        ((γ.filter fun t => ¬ p ∣ t.den).card : ℤ) * blockSum p m ∧
      padicValRat p (γ.map fun t => (ascPochhammer ℚ (p ^ m)).eval t).prod +
        ((p ^ m : ℕ) : ℤ) * padicValRat p (γ.map fun t => (t.den : ℚ)).prod -
        ((γ.filter fun t => ¬ p ∣ t.den).card : ℤ) * blockSum p m ≤
        (γ.map fun t => ((t.num.natAbs + t.den : ℕ) : ℤ)).sum := by
  induction γ using Multiset.induction_on with
  | empty => simp
  | cons t γ ih =>
    have ht : ∀ k : ℕ, t ≠ -(k : ℚ) := hγ t (Multiset.mem_cons_self t γ)
    have hγ' : AdmissibleParams γ := fun s hs => hγ s (Multiset.mem_cons_of_mem hs)
    obtain ⟨ih1, ih2⟩ := ih hγ'
    obtain ⟨e1, e2⟩ := elem_bounds p m t ht
    have hP : (γ.map fun t => (ascPochhammer ℚ (p ^ m)).eval t).prod ≠ 0 := by
      refine Multiset.prod_ne_zero fun h => ?_
      obtain ⟨s, hs, h0⟩ := Multiset.mem_map.mp h
      exact ascPochhammer_eval_ne_zero_of_ne_neg_natCast (hγ' s hs) _ h0
    have hD : (γ.map fun t => (t.den : ℚ)).prod ≠ 0 := by
      refine Multiset.prod_ne_zero fun h => ?_
      obtain ⟨s, -, h0⟩ := Multiset.mem_map.mp h
      exact (Nat.cast_ne_zero.mpr s.den_pos.ne') h0
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
      padicValRat.mul (ascPochhammer_eval_ne_zero_of_ne_neg_natCast ht _) hP,
      padicValRat.mul (Nat.cast_ne_zero.mpr t.den_pos.ne') hD, Multiset.map_cons,
      Multiset.sum_cons]
    by_cases hdvd : p ∣ t.den
    · rw [Multiset.filter_cons_of_neg (p := fun s : ℚ => ¬ p ∣ s.den) _ (not_not_intro hdvd)]
      rw [ite_eq_left hdvd] at e1 e2
      constructor <;> linarith
    · rw [Multiset.filter_cons_of_pos (p := fun s : ℚ => ¬ p ∣ s.den) _ hdvd, Multiset.card_cons]
      rw [ite_eq_right hdvd] at e1 e2
      rw [Nat.cast_succ]
      constructor <;> linarith

/-- The `p`-adic valuation of `baseConstant α β`. -/
private lemma padicValRat_baseConstant (p : ℕ) [hp : Fact p.Prime] (α β : Multiset ℚ) :
    padicValRat p (baseConstant α β) =
      padicValRat p (α.map fun t => (t.den : ℚ)).prod -
        padicValRat p (β.map fun t => (t.den : ℚ)).prod -
        (if p ∈ exceptionalPrimes α β then lambda α β p / ((p : ℤ) - 1) else 0) := by
  have hden : ∀ γ : Multiset ℚ, (γ.map fun t => (t.den : ℚ)).prod ≠ 0 := by
    intro γ
    refine Multiset.prod_ne_zero fun h => ?_
    obtain ⟨s, -, h0⟩ := Multiset.mem_map.mp h
    exact (Nat.cast_ne_zero.mpr s.den_pos.ne') h0
  have hq : ∀ q ∈ exceptionalPrimes α β,
      (q : ℚ) ^ (-(lambda α β q / ((q : ℤ) - 1))) ≠ 0 := fun q hq =>
    zpow_ne_zero _ (Nat.cast_ne_zero.mpr (mem_exceptionalPrimes.mp hq).1.ne_zero)
  unfold baseConstant
  rw [padicValRat.mul (div_ne_zero (hden α) (hden β)) (prod_ne_zero_iff.mpr hq),
    padicValRat.div (hden α) (hden β), padicValRat_prod p _ _ hq]
  have hterm : ∀ q ∈ exceptionalPrimes α β,
      padicValRat p ((q : ℚ) ^ (-(lambda α β q / ((q : ℤ) - 1)))) =
        if q = p then -(lambda α β p / ((p : ℤ) - 1)) else 0 := by
    intro q hq'
    rw [padicValRat.zpow]
    by_cases hqp : q = p
    · subst hqp
      rw [padicValRat.self hp.out.one_lt, mul_one, ite_eq_left rfl]
    · have hqprime := (mem_exceptionalPrimes.mp hq').1
      rw [ite_eq_right hqp, padicValRat_natCast_of_not_dvd p q
        (fun h => hqp ((Nat.prime_dvd_prime_iff_eq hp.out hqprime).mp h).symm), mul_zero]
  rw [sum_congr rfl hterm, sum_ite_eq']
  split_ifs <;> ring

/-- Every positive good scaling has `p`-adic valuation at least that of `baseConstant α β`. -/
private lemma padicValRat_baseConstant_le (α β : Multiset ℚ) (hα : AdmissibleParams α)
    (hβ : AdmissibleParams β) (C : ℚ) (hC : 0 < C) (hgood : GoodScaling α β C) (p : ℕ)
    [hp : Fact p.Prime] :
    padicValRat p (baseConstant α β) ≤ padicValRat p C := by
  obtain ⟨q', hq'⟩ : ∃ q' : ℤ,
      q' = if p ∈ exceptionalPrimes α β then lambda α β p / ((p : ℤ) - 1) else 0 := ⟨_, rfl⟩
  have hb := padicValRat_baseConstant p α β
  rw [← hq'] at hb
  have hp2 := hp.out.two_le
  have hrem : lambda α β p - ((p : ℤ) - 1) * q' ≤ (p : ℤ) - 2 := by
    by_cases hE : p ∈ exceptionalPrimes α β
    · rw [hq', ite_eq_left hE]
      have h1 := Int.emod_def (lambda α β p) ((p : ℤ) - 1)
      have h2 := Int.emod_lt_of_pos (lambda α β p) (show (0 : ℤ) < (p : ℤ) - 1 by omega)
      linarith
    · rw [hq', ite_eq_right hE, mul_zero, sub_zero]
      have hE' : ¬ (p ∣ paramDenLcm α β ∨ p + β.card ≤ α.card + 1) := fun h =>
        hE (mem_exceptionalPrimes.mpr ⟨hp.out, h⟩)
      push Not at hE'
      have hfβ : (β.filter fun t => ¬ p ∣ t.den) = β := by
        refine Multiset.filter_eq_self.mpr fun t ht h => hE'.1 (h.trans ?_)
        exact Multiset.dvd_lcm (Multiset.mem_map_of_mem _ (Multiset.mem_add.mpr (Or.inr ht)))
      have hfα : (α.filter fun t => ¬ p ∣ t.den).card ≤ α.card :=
        Multiset.card_le_card (Multiset.filter_le _ _)
      unfold lambda
      rw [hfβ]
      omega
  set Mα : ℤ := (α.map fun t => ((t.num.natAbs + t.den : ℕ) : ℤ)).sum with hMα
  set m : ℕ := (Mα - q').toNat with hm
  have hmle : Mα - q' ≤ m := Int.self_le_toNat _
  have hS : (m : ℤ) ≤ blockSum p m := by exact_mod_cast le_blockSum p m hp.out.pos
  have hgeo := blockSum_geom p m
  obtain ⟨-, hα2⟩ := multiset_bounds p m α hα
  obtain ⟨hβ1, -⟩ := multiset_bounds p m β hβ
  have hPα : (α.map fun t => (ascPochhammer ℚ (p ^ m)).eval t).prod ≠ 0 := by
    refine Multiset.prod_ne_zero fun h => ?_
    obtain ⟨s, hs, h0⟩ := Multiset.mem_map.mp h
    exact ascPochhammer_eval_ne_zero_of_ne_neg_natCast (hα s hs) _ h0
  have hPβ : (β.map fun t => (ascPochhammer ℚ (p ^ m)).eval t).prod ≠ 0 := by
    refine Multiset.prod_ne_zero fun h => ?_
    obtain ⟨s, hs, h0⟩ := Multiset.mem_map.mp h
    exact ascPochhammer_eval_ne_zero_of_ne_neg_natCast (hβ s hs) _ h0
  obtain ⟨z, hz⟩ := hgood (p ^ m)
  have hcoef : pochhammerCoeff α β (p ^ m) ≠ 0 := div_ne_zero hPα hPβ
  have hv : 0 ≤ padicValRat p (C ^ (p ^ m) * pochhammerCoeff α β (p ^ m)) := by
    rw [hz, padicValRat.of_int]
    positivity
  rw [padicValRat.mul (pow_ne_zero _ hC.ne') hcoef, padicValRat.pow, pochhammerCoeff,
    padicValRat.div hPα hPβ] at hv
  have hlam : lambda α β p = ((α.filter fun t => ¬ p ∣ t.den).card : ℤ) -
      ((β.filter fun t => ¬ p ∣ t.den).card : ℤ) := rfl
  rw [hb]
  by_contra hlt
  push Not at hlt
  have hlt' : padicValRat p C ≤ padicValRat p (α.map fun t => (t.den : ℚ)).prod -
      padicValRat p (β.map fun t => (t.den : ℚ)).prod - q' - 1 := by omega
  have k1 := mul_le_mul_of_nonneg_left hlt' (Nat.cast_nonneg (α := ℤ) (p ^ m))
  have k2 := mul_le_mul_of_nonneg_right hrem (Nat.cast_nonneg (α := ℤ) (blockSum p m))
  have k3 := congrArg (q' * ·) hgeo
  rw [hlam] at k2
  linarith

end Helpers

/-- **Least rescaling, general form** (Delaygue–Rivoal–Roques,
Theorem 4, first part).  If the parameters `α` and `β` are admissible
and the series is `N`-integral, then for some positive integer `K`,
the product `K * baseConstant α β` is the least positive good scaling: it makes every coefficient
integral, and no smaller positive rational does.  In general `K`
is not specified further; see `least_scaling_eq_baseConstant` for
the case `K = 1`.

Source: E. Delaygue, T. Rivoal, J. Roques, *On Dwork's `p`-adic
formal congruences theorem and hypergeometric mirror maps*, Mem.
Amer. Math. Soc. **246** (2017), no. 1163, Theorem 4. -/
public theorem least_scaling_nat_mul_baseConstant (α β : Multiset ℚ)
    (hα : AdmissibleParams α) (hβ : AdmissibleParams β) (hN : NIntegral α β) :
    ∃ K : ℕ, 0 < K ∧ GoodScaling α β ((K : ℚ) * baseConstant α β) ∧
      ∀ C : ℚ, 0 < C → GoodScaling α β C → (K : ℚ) * baseConstant α β ≤ C
    := by
  have hB := baseConstant_pos α β
  have key : ∀ C : ℚ, 0 < C → GoodScaling α β C → ∃ k : ℕ, 0 < k ∧ C = k * baseConstant α β := by
    intro C hC hg
    have hq : 0 < C / baseConstant α β := div_pos hC hB
    have hden : (C / baseConstant α β).den = 1 := by
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      have := Fact.mk hp
      have h1 : padicValRat p (C / baseConstant α β) < 0 := by
        rw [padicValRat_def, padicValInt.eq_zero_of_not_dvd]
        · have := one_le_multiplicity_of_dvd (p := p) (Rat.den_pos _).ne' hpd
          omega
        · intro hnum
          have h2 : p ∣ (C / baseConstant α β).num.natAbs := Int.natCast_dvd.mp hnum
          exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd
            (Nat.Coprime.coprime_dvd_left h2 (C / baseConstant α β).reduced) hpd)
      have h2 : 0 ≤ padicValRat p (C / baseConstant α β) := by
        rw [padicValRat.div hC.ne' hB.ne']
        linarith [padicValRat_baseConstant_le α β hα hβ C hC hg p]
      omega
    have hnum : 0 < (C / baseConstant α β).num := Rat.num_pos.mpr hq
    refine ⟨(C / baseConstant α β).num.toNat, by omega, ?_⟩
    have e : (((C / baseConstant α β).num.toNat : ℕ) : ℤ) = (C / baseConstant α β).num :=
      Int.toNat_of_nonneg hnum.le
    have hcast : (((C / baseConstant α β).num.toNat : ℕ) : ℚ) = C / baseConstant α β := by
      calc (((C / baseConstant α β).num.toNat : ℕ) : ℚ)
          = ((((C / baseConstant α β).num.toNat : ℕ) : ℤ) : ℚ) := (Int.cast_natCast _).symm
        _ = ((C / baseConstant α β).num : ℚ) := by rw [e]
        _ = C / baseConstant α β := Rat.intCast_num_of_den_eq_one hden
    rw [hcast, div_mul_cancel₀ _ hB.ne']
  obtain ⟨C₀, hC₀, hg₀⟩ := hN
  have hex : ∃ k : ℕ, 0 < k ∧ GoodScaling α β (k * baseConstant α β) := by
    obtain ⟨k, hk, rfl⟩ := key C₀ hC₀ hg₀
    exact ⟨k, hk, hg₀⟩
  classical
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun C hC hg => ?_⟩
  obtain ⟨k, hk, rfl⟩ := key C hC hg
  have hmin := Nat.find_min' hex ⟨hk, hg⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmin) hB.le

end MathlibExt.Analysis.SpecialFunctions.ChristolHypergeometricIntegralityWanted
