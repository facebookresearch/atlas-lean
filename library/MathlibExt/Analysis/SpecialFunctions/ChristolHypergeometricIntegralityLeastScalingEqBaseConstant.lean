/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.HypergeometricNIntegrality

import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Algebra.Order.Floor.BigOperators

/-!
# Exact least rescaling of hypergeometric series

`least_scaling_eq_baseConstant` identifies the least positive good scaling for
equal numbers of upper and lower parameters in `(0, 1]`.
-/

@[expose] public section

namespace MathlibExt.Analysis.SpecialFunctions.ChristolHypergeometricIntegralityWanted

open MetaMathlibExt.HypergeometricNIntegrality Finset

section Helpers

-- Count translates of y by integers in the interval (0, x].
private def steps (y x : ℚ) : ℤ := ⌊x - y⌋ - ⌊-y⌋

private lemma steps_nat (y : ℚ) (n : ℕ) : steps y n = n := by
  simp [steps, sub_eq_add_neg, Int.floor_natCast_add]

private lemma num_eq (t : ℚ) : (t.num : ℚ) = t * t.den :=
  (div_eq_iff (by exact_mod_cast t.den_ne_zero : (t.den : ℚ) ≠ 0)).mp t.num_div_den

private lemma inv_mod {a d : ℕ} (hd : d ≠ 0) (ha : a.Coprime d) :
    ∃ b : ℕ, a * b ≡ 1 [MOD d] := by
  let : NeZero d := ⟨hd⟩
  refine ⟨((a : ZMod d)⁻¹).val, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  simp [ZMod.coe_mul_inv_eq_one _ ha]

private def term (t : ℚ) (i : ℕ) : ℤ := t.num + i * (t.den : ℤ)

private lemma term_eq (t : ℚ) (i : ℕ) : (term t i : ℚ) = (t + i) * t.den := by
  simp [term, add_mul]

private def hits (t : ℚ) (q n : ℕ) : ℤ :=
  ∑ i ∈ range n, if (q : ℤ) ∣ term t i then (1 : ℤ) else 0

-- For each index i, divisibility is equivalent to (i + t) / q lying in b t + ℤ.
-- The restriction 0 < t ≤ 1 makes the endpoints of the counting interval exact.
private lemma hits_steps {t : ℚ} (ht : 0 < t ∧ t ≤ 1) {q b : ℕ}
    (hq : 0 < q) (hb : q * b ≡ 1 [MOD t.den]) (n : ℕ) :
    hits t q n = steps (b * t) (n / (q : ℚ)) := by
  obtain ⟨z, hz⟩ := hb.symm.dvd
  push_cast at hz
  have hc : q.Coprime t.den :=
    (Nat.coprime_mul_iff_left.mp (show (q * b).Coprime t.den from
      by rw [Nat.coprime_iff_gcd_eq_one, hb.gcd_eq, Nat.gcd_one_left])).1
  have hq' : (0 : ℚ) < q := by positivity
  have hu : (q : ℚ) * (b * t) = t + ((z * t.num : ℤ) : ℚ) := by
    have he : (q : ℚ) * b - 1 = t.den * (z : ℚ) := by exact_mod_cast hz
    rw [Int.cast_mul, num_eq]
    linear_combination t * he
  induction n with
  | zero => simp [hits, steps]
  | succ i ih =>
    have hd : (q : ℤ) ∣ term t i ↔ ∃ k : ℤ, (i : ℚ) + t = q * (k + b * t) := by
      constructor
      · intro h
        have h' : (q : ℤ) ∣ (i - z * t.num) * (t.den : ℤ) := by
          convert dvd_sub h (dvd_mul_right (q : ℤ) (b * t.num)) using 1
          unfold term
          linear_combination t.num * hz
        obtain ⟨k, hk⟩ := hc.isCoprime.dvd_of_dvd_mul_right h'
        have he : (i : ℚ) - (↑(z * t.num : ℤ) : ℚ) = q * (k : ℚ) := by exact_mod_cast hk
        exact ⟨k, by linear_combination he - hu⟩
      · rintro ⟨k, hk⟩
        refine ⟨k * t.den + b * t.num, ?_⟩
        apply Int.cast_injective (α := ℚ)
        rw [term_eq, add_comm t, hk]
        push_cast
        rw [num_eq]
        ring
    let a : ℚ := (i : ℚ) / q - b * t
    let c : ℚ := ((i : ℚ) + 1) / q - b * t
    have h1 : ⌊a⌋ ≤ ⌊c⌋ := Int.floor_mono (by
      unfold a c
      gcongr
      linarith)
    have h2 : ⌊c⌋ ≤ ⌊a⌋ + 1 := by
      rw [← Int.floor_add_one]
      apply Int.floor_mono
      unfold a c
      field_simp
      linarith [show (1 : ℚ) ≤ q by exact_mod_cast hq]
    have he : (q : ℤ) ∣ term t i ↔ ⌊a⌋ < ⌊c⌋ := by
      rw [hd]
      constructor
      · rintro ⟨k, hk⟩
        apply lt_of_lt_of_le (b := k)
        · rw [Int.floor_lt]
          unfold a
          rw [sub_lt_iff_lt_add, div_lt_iff₀ hq']
          linarith [ht.1]
        · rw [Int.le_floor]
          unfold c
          rw [le_sub_iff_add_le, le_div_iff₀ hq']
          linarith [ht.2]
      · intro h
        have hl := Int.floor_lt.mp h
        have hr := Int.floor_le c
        unfold a at hl
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hq'] at hl
        change (⌊c⌋ : ℚ) ≤ ((i : ℚ) + 1) / q - b * t at hr
        rw [le_sub_iff_add_le, le_div_iff₀ hq'] at hr
        have l : (i : ℤ) - 1 < (q : ℤ) * ⌊c⌋ + z * t.num := by
          apply (Int.cast_lt (R := ℚ)).mp
          push_cast at *
          linarith [ht.2]
        have r : (q : ℤ) * ⌊c⌋ + z * t.num < (i : ℤ) + 1 := by
          apply (Int.cast_lt (R := ℚ)).mp
          push_cast at *
          linarith [ht.1]
        have hi : (i : ℚ) = q * (⌊c⌋ : ℚ) + ↑(z * t.num : ℤ) := by
          exact_mod_cast (show (i : ℤ) = q * ⌊c⌋ + z * t.num by omega)
        exact ⟨⌊c⌋, by linear_combination hi - hu⟩
    rw [hits, sum_range_succ, ← hits, ih, steps, steps, Nat.cast_succ]
    change ⌊a⌋ - _ + _ = ⌊c⌋ - _
    split <;> omega

private noncomputable def val (p : ℕ) (t : ℚ) (n : ℕ) : ℤ :=
  padicValRat p ((ascPochhammer ℚ n).eval t) + n * padicValRat p t.den

private lemma poch_ne {t : ℚ} (ht : 0 < t) (n : ℕ) :
    (ascPochhammer ℚ n).eval t ≠ 0 :=
  ascPochhammer_eval_ne_zero_of_ne_neg_natCast (fun k => by
    linarith [Nat.cast_nonneg (α := ℚ) k]) n

-- Count one contribution for every prime power dividing each cleared factor.
private lemma val_hits {p : ℕ} [hp : Fact p.Prime] {t : ℚ} (ht : 0 < t ∧ t ≤ 1)
    (n K : ℕ) (hK : n * t.den < p ^ (K + 1)) :
    val p t n = ∑ k ∈ range K, hits t (p ^ (k + 1)) n := by
  induction n with
  | zero => simp [val, hits]
  | succ i ih =>
    have hd : (0 : ℚ) < t.den := by exact_mod_cast t.den_pos
    have hl : 0 < term t i := by
      rw [← Int.cast_pos (R := ℚ), term_eq]
      exact mul_pos (by linarith [ht.1, Nat.cast_nonneg (α := ℚ) i]) hd
    have hr : term t i < (p : ℤ) ^ (K + 1) := by
      rw [← Int.cast_lt (R := ℚ), term_eq]
      push_cast
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (show t + i ≤ (i : ℚ) + 1 by linarith [ht.2]) hd.le)
        (by exact_mod_cast hK)
    have hle : padicValInt p (term t i) ≤ K := by
      by_contra! h
      have hdv := (padicValInt_dvd_iff (p := p) (K + 1) (term t i)).mpr (Or.inr h)
      exact hr.not_ge (Int.le_of_dvd hl hdv)
    have hv : ∑ k ∈ range K, (if ((p ^ (k + 1) : ℕ) : ℤ) ∣ term t i then (1 : ℤ) else 0) =
        padicValRat p (term t i) := by
      rw [padicValRat.of_int, ← sum_filter]
      have hf : (range K).filter (fun k => ((p ^ (k + 1) : ℕ) : ℤ) ∣ term t i) =
          range (padicValInt p (term t i)) := by
        ext k
        simp only [mem_filter, mem_range, Nat.cast_pow, padicValInt_dvd_iff, hl.ne', false_or]
        omega
      rw [hf]
      simp
    rw [term_eq, padicValRat.mul (by linarith [ht.1, Nat.cast_nonneg (α := ℚ) i]) hd.ne'] at hv
    have h := ih (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ i)) hK)
    unfold hits at *
    simp only [sum_range_succ, sum_add_distrib] at *
    unfold val at *
    rw [ascPochhammer_succ_eval, padicValRat.mul (poch_ne ht.1 i)
      (by linarith [ht.1, Nat.cast_nonneg (α := ℚ) i]), Nat.cast_succ]
    linarith

private def tot (s : Multiset ℚ) (f : ℚ → ℤ) : ℤ := (s.map f).sum

private lemma tot_add (s : Multiset ℚ) (f g : ℚ → ℤ) :
    tot s (fun t => f t + g t) = tot s f + tot s g := by
  induction s using Multiset.induction <;> simp_all [tot]
  ring

private lemma tot_mul (s : Multiset ℚ) (a : ℤ) (f : ℚ → ℤ) :
    tot s (fun t => a * f t) = a * tot s f := by
  induction s using Multiset.induction <;> simp_all [tot, mul_add]

private lemma tot_sum (s : Multiset ℚ) (r : Finset ℕ) (f : ℕ → ℚ → ℤ) :
    tot s (fun t => ∑ i ∈ r, f i t) = ∑ i ∈ r, tot s (f i) := by
  induction s using Multiset.induction <;> simp_all [tot, sum_add_distrib]

private lemma tot_congr {s : Multiset ℚ} {f g : ℚ → ℤ} (h : ∀ t ∈ s, f t = g t) :
    tot s f = tot s g := congrArg Multiset.sum (Multiset.map_congr rfl h)

private def delta (α β : Multiset ℚ) (f : ℚ → ℤ) := tot α f - tot β f

private lemma delta_congr {α β : Multiset ℚ} {f g : ℚ → ℤ} (h : ∀ t ∈ α + β, f t = g t) :
    delta α β f = delta α β g := by
  unfold delta
  rw [tot_congr (s := α) (g := g) (fun t ht => h t (by simp [ht])),
    tot_congr (s := β) (g := g) (fun t ht => h t (by simp [ht]))]

private lemma delta_sum (α β : Multiset ℚ) (r : Finset ℕ) (f : ℕ → ℚ → ℤ) :
    delta α β (fun t => ∑ i ∈ r, f i t) = ∑ i ∈ r, delta α β (f i) := by
  simp only [delta, tot_sum, sum_sub_distrib]

private lemma delta_mul (α β : Multiset ℚ) (a : ℤ) (f : ℚ → ℤ) :
    delta α β (fun t => a * f t) = a * delta α β f := by simp only [delta, tot_mul, mul_sub]

private lemma delta_sub (α β : Multiset ℚ) (f g : ℚ → ℤ) :
    delta α β (fun t => f t - g t) = delta α β f - delta α β g := by
  simp only [delta, sub_eq_add_neg, ← neg_one_mul (g _), tot_add, tot_mul]
  ring

private def unitCount (p : ℕ) (t : ℚ) : ℤ := if p ∣ t.den then 0 else 1

private lemma delta_unit (α β : Multiset ℚ) (p : ℕ) :
    delta α β (unitCount p) = lambda α β p := by
  have h (s : Multiset ℚ) : tot s (unitCount p) =
      (s.filter fun t => ¬ p ∣ t.den).card := by
    induction s using Multiset.induction with
    | empty => simp [tot]
    | cons a s ih =>
      unfold tot at *
      by_cases ha : p ∣ a.den <;> simp [unitCount, ha, add_comm] at * <;> omega
  rw [delta, h, h, lambda]

private def valid (s : Multiset ℚ) := ∀ t ∈ s, 0 < t ∧ t ≤ 1

private lemma den_dvd {α β : Multiset ℚ} {t : ℚ} (ht : t ∈ α + β) :
    t.den ∣ paramDenLcm α β :=
  Multiset.dvd_lcm (Multiset.mem_map.mpr ⟨t, ht, rfl⟩)

private noncomputable def denProd (s : Multiset ℚ) := (s.map fun t => (t.den : ℚ)).prod

private lemma den_ne (s : Multiset ℚ) : denProd s ≠ 0 := by
  induction s using Multiset.induction with
  | empty => simp [denProd]
  | cons a s ih => simp [denProd, a.den_ne_zero] at *

private lemma prod_val {p : ℕ} [Fact p.Prime] (s : Multiset ℚ) (f : ℚ → ℚ)
    (h : ∀ t ∈ s, f t ≠ 0) :
    (s.map f).prod ≠ 0 ∧ padicValRat p (s.map f).prod = tot s (fun t => padicValRat p (f t)) := by
  induction s using Multiset.induction with
  | empty => simp [tot]
  | cons a s ih =>
    obtain ⟨hn, he⟩ := ih (fun t ht => h t (by simp [ht]))
    have ha := h a (by simp)
    simp only [Multiset.map_cons, Multiset.prod_cons, tot, Multiset.sum_cons]
    exact ⟨mul_ne_zero ha hn, by rw [padicValRat.mul ha hn, he]; rfl⟩

private noncomputable def offset (α β : Multiset ℚ) (p : ℕ) (C : ℚ) :=
  padicValRat p C - (padicValRat p (denProd α) - padicValRat p (denProd β))

private lemma scaled_val {α β : Multiset ℚ} (ha : AdmissibleParams α)
    (hb : AdmissibleParams β)
    {p : ℕ} [Fact p.Prime] {C : ℚ} (hc : 0 < C) (n : ℕ) :
    padicValRat p (C ^ n * pochhammerCoeff α β n) =
      n * offset α β p C + delta α β (fun t => val p t n) := by
  obtain ⟨ha', ea⟩ := prod_val (p := p) α (fun t => (ascPochhammer ℚ n).eval t)
    (fun t ht => ascPochhammer_eval_ne_zero_of_ne_neg_natCast (ha t ht) n)
  obtain ⟨hb', eb⟩ := prod_val (p := p) β (fun t => (ascPochhammer ℚ n).eval t)
    (fun t ht => ascPochhammer_eval_ne_zero_of_ne_neg_natCast (hb t ht) n)
  have ed (s : Multiset ℚ) : padicValRat p (denProd s) =
      tot s (fun t => padicValRat p t.den) :=
    (prod_val s (fun t => (t.den : ℚ)) fun t _ => by exact_mod_cast t.den_ne_zero).2
  rw [pochhammerCoeff, padicValRat.mul (pow_ne_zero _ hc.ne') (div_ne_zero ha' hb'),
    padicValRat.pow, padicValRat.div ha' hb', ea, eb, offset, ed, ed]
  simp only [delta, val, tot_add, tot_mul]
  ring

private lemma adm {s : Multiset ℚ} (h : valid s) : AdmissibleParams s := by
  intro t ht k
  linarith [(h t ht).1, Nat.cast_nonneg (α := ℚ) k]

private lemma good_bound {α β : Multiset ℚ} (ha : valid α) (hb : valid β)
    {p : ℕ} [Fact p.Prime] {C : ℚ} (hc : 0 < C) (hg : GoodScaling α β C) (n : ℕ) :
    0 ≤ n * offset α β p C + delta α β (fun t => val p t n) := by
  obtain ⟨m, hm⟩ := hg n
  rw [← scaled_val (adm ha) (adm hb) hc, hm, padicValRat.of_int]
  exact Int.natCast_nonneg _

-- At a sufficiently large prime l, only the first power contributes. Rounding
-- l n / q upwards by at most one stays below the next jump of the floor function.
private lemma large_prime_steps {t : ℚ} (ht : 0 < t ∧ t ≤ 1) {l b n q : ℕ}
    [hl : Fact l.Prime] (hq : 0 < q) (hb : l * b ≡ 1 [MOD t.den])
    (hlq : q * t.den < l) (hln : (n + 1) * t.den < l) :
    val l t (l * n / q + 1) = steps (b * t) (n / (q : ℚ)) := by
  let m := l * n / q + 1
  have hm : m ≤ l * (n + 1) := by
    unfold m
    rw [Nat.mul_succ]
    have := hl.out.pos
    have := Nat.div_le_self (l * n) q
    omega
  have hK : m * t.den < l ^ (1 + 1) := by
    calc
      _ ≤ l * (n + 1) * t.den := Nat.mul_le_mul_right _ hm
      _ < _ := by rw [mul_assoc, show l ^ (1 + 1) = l * l by ring]
                  exact Nat.mul_lt_mul_of_pos_left hln hl.out.pos
  rw [val_hits ht m 1 hK, sum_range_one, pow_one, hits_steps ht hl.out.pos hb]
  unfold steps
  congr 1
  have hl' : (0 : ℚ) < l := by exact_mod_cast hl.out.pos
  have hq' : (0 : ℚ) < q := by positivity
  have hd : (0 : ℚ) < t.den := by exact_mod_cast t.den_pos
  have hlow : (n : ℚ) / q ≤ m / (l : ℚ) := by
    rw [div_le_div_iff₀ hq' hl']
    exact_mod_cast (show n * l ≤ m * q by
      rw [mul_comm n]
      exact (Nat.lt_mul_div_succ (l * n) hq |>.trans_eq (mul_comm _ _)).le)
  have hupp : (m : ℚ) / l ≤ n / (q : ℚ) + 1 / l := by
    rw [div_le_iff₀ hl', add_mul, one_div_mul_cancel hl'.ne']
    unfold m
    push_cast
    gcongr
    rw [div_mul_eq_mul_div, le_div_iff₀ hq']
    exact_mod_cast (show l * n / q * q ≤ n * l by rw [mul_comm n]; exact Nat.div_mul_le_self _ _)
  apply le_antisymm _ (Int.floor_mono (sub_le_sub_right hlow _))
  rw [← Int.lt_add_one_iff, Int.floor_lt]
  let z := ⌊(n : ℚ) / q - b * t⌋ + 1
  have hz : (n : ℚ) / q - b * t < z := by
    unfold z
    push_cast
    exact Int.lt_floor_add_one _
  have hgap : (n : ℤ) * t.den < (z * t.den + b * t.num) * q := by
    rw [← Int.cast_lt (R := ℚ)]
    push_cast
    rw [num_eq]
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hq'] at hz
    linear_combination (t.den : ℚ) * hz
  have hgap' : (n : ℚ) * t.den + 1 ≤ ((z : ℚ) * t.den + b * t.num) * q := by
    exact_mod_cast (Int.add_one_le_iff.mpr hgap)
  rw [num_eq] at hgap'
  have hs : (1 : ℚ) / l < 1 / (q * (t.den : ℚ)) :=
    one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast hlq)
  change (m : ℚ) / l - b * t < (z : ℚ)
  apply lt_of_lt_of_le (sub_lt_sub_right (hupp.trans_lt (add_lt_add_right hs _)) _)
  field_simp
  linarith

private lemma val_nat_zero {l d : ℕ} (hd : 0 < d) (h : d < l) :
    padicValRat l d = 0 := by
  rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd
    (fun h' => h.not_ge (Nat.le_of_dvd hd h')), Nat.cast_zero]

-- Choose a prime in the inverse residue class of b, large enough to avoid
-- the numerator and denominator of the given good scaling.
private lemma step_bound {α β : Multiset ℚ} (ha : valid α) (hb : valid β)
    (hN : NIntegral α β) {b : ℕ} (hc : b.Coprime (paramDenLcm α β)) (n q : ℕ)
    (hq : 0 < q) : 0 ≤ delta α β (fun t => steps (b * t) (n / (q : ℚ))) := by
  obtain ⟨C, hC, hg⟩ := hN
  let D := paramDenLcm α β
  have hD := paramDenLcm_pos α β
  obtain ⟨a, ha'⟩ := inv_mod hD.ne' hc
  have hac : a.Coprime D := (Nat.coprime_mul_iff_left.mp (show (b * a).Coprime D from
    by rw [Nat.coprime_iff_gcd_eq_one, ha'.gcd_eq, Nat.gcd_one_left])).2
  obtain ⟨l, hl, hpl, hla⟩ := Nat.forall_exists_prime_gt_and_modEq
    (q * D + (n + 1) * D + C.num.natAbs + C.den) hD.ne' hac
  have : Fact l.Prime := ⟨hpl⟩
  have hlb : l * b ≡ 1 [MOD D] := by
    rw [mul_comm]
    exact (hla.mul_left b).trans ha'
  have hld : D < l := by rw [Nat.succ_mul] at hl; omega
  have he (s : Multiset ℚ) (hs : ∀ t ∈ s, t.den ∣ D) : padicValRat l (denProd s) = 0 := by
    rw [denProd, (prod_val (p := l) s (fun t => (t.den : ℚ))
      (fun t _ => by exact_mod_cast t.den_ne_zero)).2,
      tot_congr (g := fun _ => 0) (fun t ht =>
        val_nat_zero t.den_pos ((Nat.le_of_dvd hD (hs t ht)).trans_lt hld))]
    simp [tot]
  have hoff : offset α β l C = 0 := by
    have hn : ¬(l : ℤ) ∣ C.num := by
      rw [Int.ofNat_dvd_left]
      exact fun h => (show C.num.natAbs < l by omega).not_ge
        (Nat.le_of_dvd (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hC.ne')) h)
    rw [offset, he α (fun t ht => den_dvd (by simp [ht] : t ∈ α + β)),
      he β (fun t ht => den_dvd (by simp [ht] : t ∈ α + β)), padicValRat_def,
      padicValInt.eq_zero_of_not_dvd hn, multiplicity_eq_zero_of_not_dvd
        (fun h : l ∣ C.den => (show C.den < l by omega).not_ge (Nat.le_of_dvd C.den_pos h))]
    simp
  have hv := good_bound (p := l) ha hb hC hg (l * n / q + 1)
  rw [hoff, mul_zero, zero_add] at hv
  refine hv.trans_eq (delta_congr ?_)
  intro t ht
  have hd := den_dvd ht
  have hle := Nat.le_of_dvd hD hd
  have ht' : 0 < t ∧ t ≤ 1 := (Multiset.mem_add.mp ht).elim (ha t) (hb t)
  exact large_prime_steps ht' hq (hlb.of_dvd hd)
    ((Nat.mul_le_mul_left q hle).trans_lt (by unfold D at hl; omega))
    ((Nat.mul_le_mul_left (n + 1) hle).trans_lt (by unfold D at hl; omega))

private lemma steps_add (y x : ℚ) (z : ℤ) : steps (y + z) x = steps y x := by
  rw [steps, steps, ← sub_sub, neg_add, ← sub_eq_add_neg, Int.floor_sub_intCast,
    Int.floor_sub_intCast]
  omega

-- Write the common denominator as R e with R the full p-part. Sum over
-- all R lifts of a residue b modulo e.
private def orbit (R e b : ℕ) (x t : ℚ) :=
  ∑ j ∈ range R, steps ((↑(b + j * e : ℕ) : ℚ) * t) x

private lemma orbit_shift {t : ℚ} {R e : ℕ} (hd : t.den ∣ R * e)
    (b u : ℕ) (x y : ℚ) :
    (∑ j ∈ range R, steps (↑(b + (u + j) * e : ℕ) * t - y) x) =
      ∑ j ∈ range R, steps (↑(b + j * e : ℕ) * t - y) x := by
  induction u with
  | zero => simp
  | succ u ih =>
    let f := fun j => steps (↑(b + (u + j) * e : ℕ) * t - y) x
    have hf : f R = f 0 := by
      obtain ⟨k, hk⟩ := hd
      unfold f
      rw [add_mul u R, hk, add_zero]
      convert steps_add _ x (k * t.num) using 2
      push_cast
      rw [num_eq]
      ring
    have hs := sum_range_succ' f R
    rw [sum_range_succ, hf, add_left_inj] at hs
    rw [← ih]
    simpa only [f, Nat.succ_add, Nat.add_succ] using hs.symm

private lemma sum_blocks (f : ℕ → ℤ) (a b : ℕ) :
    (∑ j ∈ range a, ∑ i ∈ range b, f (j * b + i)) = ∑ k ∈ range (a * b), f k := by
  induction a with
  | zero => simp
  | succ a ih => rw [sum_range_succ, ih, Nat.succ_mul, sum_range_add]

private lemma orbit_split {t : ℚ} {R e : ℕ} (hd : t.den ∣ R * e)
    (b p : ℕ) (x : ℚ) :
    (p : ℤ) * orbit R e b x t =
      ∑ i ∈ range p, ∑ j ∈ range R, steps ((↑(b + (j * p + i) * e : ℕ) : ℚ) * t) x := by
  let f := fun k : ℕ => steps ((↑(b + k * e : ℕ) : ℚ) * t) x
  rw [sum_comm]
  change _ = ∑ j ∈ range R, ∑ i ∈ range p, f (j * p + i)
  rw [sum_blocks, mul_comm R, ← sum_blocks]
  conv_lhs => rw [← nsmul_eq_mul, ← card_range p, ← sum_const]
  apply sum_congr rfl
  intro j _
  simpa only [orbit, f, sub_zero] using (orbit_shift hd b (j * R) x 0).symm

private lemma shift_exists {t : ℚ} (ht : 0 < t) {p e : ℕ} (hp : p.Prime)
    (he : p.Coprime e) (hd : p ∣ t.den) :
    ∃ u : ℕ, ∃ z : ℤ, (u : ℚ) * e * t = 1 / (p : ℚ) + z := by
  have hc := (t.reduced.coprime_dvd_right hd).symm
  obtain ⟨d, hd'⟩ := hd
  obtain ⟨v, hv⟩ := inv_mod hp.ne_zero (he.mul_right hc).symm
  obtain ⟨z, hz⟩ := hv.symm.dvd
  push_cast at hz
  rw [abs_of_pos (Rat.num_pos.mpr ht)] at hz
  have eq : (e : ℚ) * t.num * v - 1 = p * (z : ℚ) := by exact_mod_cast hz
  have hdn := t.den_pos
  rw [hd'] at hdn
  have hdp := Nat.pos_of_mul_pos_left hdn
  have hpp := hp.pos
  refine ⟨v * d, z, ?_⟩
  rw [num_eq, hd', Nat.cast_mul] at eq
  rw [Nat.cast_mul]
  field_simp
  linarith

-- If p divides the denominator, translation by 1 / p permutes the orbit
-- modulo integers. Summing these translates gives Hermite’s floor identity.
private lemma orbit_bad {t : ℚ} (ht : 0 < t) {p e R : ℕ} (hp : p.Prime)
    (he : p.Coprime e) (hd : p ∣ t.den) (hr : t.den ∣ R * e) (b : ℕ) (x : ℚ) :
    (p : ℤ) * orbit R e b x t =
      ∑ j ∈ range R, steps (p * (↑(b + j * e : ℕ) * t : ℚ)) (p * x) := by
  obtain ⟨u, z, hu⟩ := shift_exists ht hp he hd
  have h (i : ℕ) : orbit R e b x t =
      ∑ j ∈ range R, steps (↑(b + j * e : ℕ) * t - i / (p : ℚ)) x := by
    rw [← orbit_shift hr b (i * u) x (i / (p : ℚ))]
    apply sum_congr rfl
    intro j _
    symm
    convert steps_add _ x (i * z) using 2
    push_cast
    linear_combination (i : ℚ) * hu
  conv_lhs => rw [← nsmul_eq_mul, ← card_range p, ← sum_const]
  apply Eq.trans (sum_congr rfl (fun i _ => h i))
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  generalize (↑(b + j * e : ℕ) : ℚ) * t = y
  have h1 (a : ℚ) : x - (y - a) = x - y + a := by ring
  have h2 (a : ℚ) : -(y - a) = -y + a := by ring
  simp only [steps, h1, h2, sum_sub_distrib, Int.sum_floor_add_div]
  rw [mul_sub, mul_neg]

private def boundary (p R e b : ℕ) (x t : ℚ) :=
  ∑ j ∈ range R, steps (p * (↑(b + j * e : ℕ) * t : ℚ)) x

-- Repeat the orbit p times and remove the lifts divisible by p. Every
-- remaining lift is coprime to the common denominator when b is coprime to e.
private def weight (p R e b : ℕ) (x t : ℚ) :=
  (p : ℤ) * orbit R e (p * b) x t - boundary p R e b x t

private lemma weight_nonneg {α β : Multiset ℚ} (ha : valid α) (hb : valid β)
    (hN : NIntegral α β) {p e A b : ℕ} (hp : p.Prime) (he : p.Coprime e)
    (hD : paramDenLcm α β = p ^ A * e) (hc : b.Coprime e) (n q : ℕ) (hq : 0 < q) :
    0 ≤ delta α β (weight p (p ^ A) e b (n / (q : ℚ))) := by
  let f (i j : ℕ) (t : ℚ) :=
    steps ((↑(p * b + (j * p + i) * e : ℕ) : ℚ) * t) (n / (q : ℚ))
  have h : delta α β (weight p (p ^ A) e b (n / (q : ℚ))) =
      delta α β (fun t => (∑ i ∈ range p, ∑ j ∈ range (p ^ A), f i j t) -
        ∑ j ∈ range (p ^ A), f 0 j t) := by
    apply delta_congr
    intro t ht
    have hd := den_dvd ht
    rw [hD] at hd
    rw [weight, orbit_split hd]
    congr 1
    unfold boundary f
    apply sum_congr rfl
    intro j _
    push_cast
    ring_nf
  rw [h, delta_sub, delta_sum, sub_nonneg]
  have h0 : 0 ∈ range p := mem_range.mpr hp.pos
  rw [← add_sum_erase _ _ h0, le_add_iff_nonneg_right]
  apply sum_nonneg
  intro i hii
  obtain ⟨hi0, hi⟩ := mem_erase.mp hii
  rw [delta_sum]
  apply sum_nonneg
  intro j _
  apply step_bound ha hb hN _ n q hq
  rw [hD, Nat.coprime_mul_iff_right, Nat.coprime_add_mul_right_left]
  refine ⟨?_, he.mul_left hc⟩
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_comm, Nat.coprime_mul_left_add_right, Nat.coprime_mul_iff_right,
    Nat.coprime_mul_right_add_right]
  exact ⟨hp.coprime_iff_not_dvd.mpr (fun h => (mem_range.mp hi).not_ge
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) h)), he⟩

private lemma weight_good {t : ℚ} {p R e b q : ℕ} (ht : 0 < t ∧ t ≤ 1)
    (hd : t.den ∣ e) (hb : q * (p * b) ≡ 1 [MOD e]) (hq : 0 < q) (n : ℕ) :
    weight p R e b (n / (q : ℚ)) t = R * ((p : ℤ) - 1) * hits t q n := by
  have h (j : ℕ) : steps ((↑(p * b + j * e : ℕ) : ℚ) * t) (n / (q : ℚ)) = hits t q n := by
    rw [hits_steps ht hq (hb.of_dvd hd)]
    obtain ⟨k, hk⟩ := hd
    rw [hk]
    convert steps_add _ _ (j * k * t.num) using 2
    push_cast
    rw [num_eq]
    ring
  have h' (j : ℕ) : steps (p * (↑(b + j * e : ℕ) * t : ℚ)) (n / (q : ℚ)) = hits t q n := by
    convert h (p * j) using 2
    push_cast
    ring
  unfold weight orbit boundary
  simp only [h, h', sum_const, card_range, nsmul_eq_mul]
  ring

private lemma steps_small (t : ℚ) (a n q : ℕ) (h : n * t.den < q) :
    steps (a * t) (n / (q : ℚ)) = 0 := by
  have hq : (0 : ℚ) < q := by exact_mod_cast (Nat.zero_le _).trans_lt h
  have hd : (0 : ℚ) < t.den := by exact_mod_cast t.den_pos
  rw [steps, sub_eq_zero]
  apply le_antisymm _ (Int.floor_mono (by linarith [div_nonneg (Nat.cast_nonneg (α := ℚ) n) hq.le]))
  rw [← Int.lt_add_one_iff, Int.floor_lt]
  let z := ⌊-((a : ℚ) * t)⌋ + 1
  have hz : -((a : ℚ) * t) < z := by
    unfold z
    push_cast
    exact Int.lt_floor_add_one _
  have hpos : 0 < z * t.den + (a : ℤ) * t.num := by
    rw [← Int.cast_pos (R := ℚ)]
    push_cast
    rw [num_eq]
    nlinarith [mul_pos (show 0 < (z : ℚ) + a * t by linarith) hd]
  have h1 : (1 : ℚ) ≤ (z : ℚ) * t.den + a * t.num := by
    exact_mod_cast (show 1 ≤ z * t.den + (a : ℤ) * t.num by omega)
  rw [num_eq] at h1
  change _ < (z : ℚ)
  rw [sub_lt_iff_lt_add]
  apply lt_of_lt_of_le (b := 1 / (t.den : ℚ))
  · rw [div_lt_div_iff₀ hq hd, one_mul]
    exact_mod_cast h
  · rw [div_le_iff₀ hd]
    linarith

private lemma hits_bad {t : ℚ} {p : ℕ} (hp : p.Prime) (hd : p ∣ t.den) (k n : ℕ) :
    hits t (p ^ (k + 1)) n = 0 := by
  unfold hits
  apply sum_eq_zero
  intro i _
  rw [ite_eq_right]
  intro h
  have hdiv : (p : ℤ) ∣ term t i :=
    dvd_trans (by exact_mod_cast dvd_pow_self p (Nat.succ_ne_zero k)) h
  have hn : (p : ℤ) ∣ t.num := (dvd_add_left
    (dvd_mul_of_dvd_right (by exact_mod_cast hd : (p : ℤ) ∣ t.den) (i : ℤ))).mp hdiv
  have h1 := Nat.dvd_gcd (Int.ofNat_dvd_left.mp hn) hd
  rw [t.reduced.gcd_eq_one] at h1
  exact absurd (Nat.eq_one_of_dvd_one h1) hp.ne_one

-- For a denominator divisible by p, the boundary terms telescope to R n.
-- For a unit denominator each level counts the hits with multiplicity R (p - 1).
private lemma weight_sum {t : ℚ} (ht : 0 < t ∧ t ≤ 1) {p e R : ℕ} [hp : Fact p.Prime]
    (he : p.Coprime e) (hr : t.den ∣ R * e) (hrp : ∀ d : ℕ, d ∣ R → ¬ p ∣ d → d = 1)
    {n K : ℕ} (hK : n * t.den < p ^ K) (b : ℕ → ℕ)
    (hb : ∀ k, k < K → b k = p * b (k + 1))
    (hi : ∀ k, k ≤ K → p ^ k * (p * b k) ≡ 1 [MOD e]) :
    (∑ k ∈ range K, weight p R e (b (k + 1)) (n / (p : ℚ) ^ (k + 1)) t) =
      R * (((p : ℤ) - 1) * val p t n + n * (1 - unitCount p t)) := by
  have hK' := hK.trans_le (Nat.pow_le_pow_right hp.out.pos (Nat.le_succ K))
  rw [val_hits ht n K hK']
  by_cases hd : p ∣ t.den
  · let f (k : ℕ) := boundary p R e (b k) (n / (p : ℚ) ^ k) t
    have h (k : ℕ) (hk : k ∈ range K) :
        weight p R e (b (k + 1)) (n / (p : ℚ) ^ (k + 1)) t = f k - f (k + 1) := by
      unfold weight f
      rw [← hb k (mem_range.mp hk), orbit_bad ht.1 hp.out he hd hr]
      have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
      rw [show (p : ℚ) * (n / (p : ℚ) ^ (k + 1)) = n / (p : ℚ) ^ k by rw [pow_succ]; field_simp]
      rfl
    have hend : f K = 0 := by
      apply sum_eq_zero
      intro j _
      simpa only [Nat.cast_pow, Nat.cast_mul, mul_assoc] using
        steps_small t (p * (b K + j * e)) n (p ^ K) hK
    have hzero : f 0 = R * (n : ℤ) := by simp [f, boundary, steps_nat]
    rw [sum_congr rfl h, sum_range_sub', hend, hzero]
    simp [unitCount, hd, hits_bad hp.out hd]
  · have hd' : t.den ∣ e := by
      have hg := hrp (t.den.gcd R) (Nat.gcd_dvd_right _ _)
        (fun h => hd (h.trans (Nat.gcd_dvd_left _ _)))
      exact (show t.den.Coprime R from hg).dvd_of_dvd_mul_left hr
    simp only [unitCount, ite_eq_right hd, sub_self, mul_zero, add_zero, ← mul_assoc, mul_sum]
    apply sum_congr rfl
    intro k hk
    have hi' := hi (k + 1) (mem_range.mp hk)
    simpa only [Nat.cast_pow] using weight_good (R := R) ht hd' hi' (pow_pos hp.out.pos _) n

private lemma delta_add (α β : Multiset ℚ) (f g : ℚ → ℤ) :
    delta α β (fun t => f t + g t) = delta α β f + delta α β g := by
  simp only [delta, tot_add]
  ring

private lemma combined {α β : Multiset ℚ} (ha : valid α) (hb : valid β) : valid (α + β) :=
  fun t ht => (Multiset.mem_add.mp ht).elim (ha t) (hb t)

private lemma lower_bound {α β : Multiset ℚ} (ha : valid α) (hb : valid β)
    (hN : NIntegral α β) (hc : α.card = β.card) {p : ℕ} [hp : Fact p.Prime] (n : ℕ) :
    n * lambda α β p ≤ ((p : ℤ) - 1) * delta α β (fun t => val p t n) := by
  have hD := paramDenLcm_pos α β
  obtain ⟨A, e, he, hd⟩ := Nat.exists_eq_pow_mul_and_not_dvd hD.ne' p hp.out.ne_one
  have he' := hp.out.coprime_iff_not_dvd.mpr he
  have he0 : e ≠ 0 := fun h => he (by rw [h]; exact dvd_zero _)
  let K := n * paramDenLcm α β
  obtain ⟨a, ha'⟩ := inv_mod he0 (he'.pow_left (K + 1))
  have hac := (Nat.coprime_mul_iff_left.mp (show (p ^ (K + 1) * a).Coprime e from
    by rw [Nat.coprime_iff_gcd_eq_one, ha'.gcd_eq, Nat.gcd_one_left])).2
  let b := fun k => p ^ (K - k) * a
  have hrec (k : ℕ) (hk : k < K) : b k = p * b (k + 1) := by
    unfold b
    rw [show K - k = K - (k + 1) + 1 by omega, pow_succ', mul_assoc]
  have hi (k : ℕ) (hk : k ≤ K) : p ^ k * (p * b k) ≡ 1 [MOD e] := by
    unfold b
    rw [← mul_assoc, ← mul_assoc, ← pow_succ, ← pow_add, show k + 1 + (K - k) = K + 1 by omega]
    exact ha'
  have hr (d : ℕ) (h : d ∣ p ^ A) (h' : ¬ p ∣ d) : d = 1 := by
    obtain ⟨k, -, rfl⟩ := (Nat.dvd_prime_pow hp.out).mp h
    cases k with
    | zero => simp
    | succ k => exact (h' (dvd_pow_self p (Nat.succ_ne_zero k))).elim
  let f := fun k => weight p (p ^ A) e (b (k + 1)) (n / (p : ℚ) ^ (k + 1))
  have hsum : 0 ≤ delta α β (fun t => ∑ k ∈ range K, f k t) := by
    rw [delta_sum]
    apply sum_nonneg
    intro k _
    have hbc : (b (k + 1)).Coprime e := (he'.pow_left _).mul_left hac
    simpa only [Nat.cast_pow, f] using
      weight_nonneg ha hb hN hp.out he' hd hbc n (p ^ (k + 1)) (pow_pos hp.out.pos _)
  have hval : delta α β (fun t => ∑ k ∈ range K, f k t) =
      delta α β (fun t => (↑(p ^ A : ℕ) : ℤ) *
        (((p : ℤ) - 1) * val p t n + n * (1 - unitCount p t))) := by
    apply delta_congr
    intro t ht
    have hdt := den_dvd ht
    have hk : n * t.den < p ^ K :=
      (Nat.mul_le_mul_left _ (Nat.le_of_dvd hD hdt)).trans_lt (Nat.lt_pow_self hp.out.one_lt)
    rw [hd] at hdt
    exact weight_sum (combined ha hb t ht) he' hdt hr hk b hrec hi
  have hzero : delta α β (fun _ => 1) = 0 := by simp [delta, tot, hc]
  rw [hval, delta_mul, delta_add, delta_mul, delta_mul, delta_sub, hzero, delta_unit] at hsum
  have hpos : (0 : ℤ) < ↑(p ^ A : ℕ) := by exact_mod_cast pow_pos hp.out.pos A
  linarith [nonneg_of_mul_nonneg_right hsum hpos]

private lemma power_hits {p : ℕ} (hp : p.Prime) {t : ℚ} (ht : 0 < t ∧ t ≤ 1)
    (hd : ¬ p ∣ t.den) (k : ℕ) :
    ((p : ℤ) - 1) * (∑ i ∈ range k, hits t (p ^ (i + 1)) (p ^ k)) = (p : ℤ) ^ k - 1 := by
  have h (i : ℕ) (hi : i ∈ range k) :
      hits t (p ^ (i + 1)) (p ^ k) = (p : ℤ) ^ (k - 1 - i) := by
    obtain ⟨b, hb⟩ := inv_mod t.den_ne_zero ((hp.coprime_iff_not_dvd.mpr hd).pow_left (i + 1))
    rw [hits_steps ht (pow_pos hp.pos _) hb]
    have he : (↑(p ^ k : ℕ) : ℚ) / ↑(p ^ (i + 1) : ℕ) = ↑(p ^ (k - 1 - i) : ℕ) := by
      rw [div_eq_iff (by exact_mod_cast pow_ne_zero (i + 1) hp.ne_zero), ← Nat.cast_mul,
        ← pow_add, show k - 1 - i + (i + 1) = k by have := mem_range.mp hi; omega]
    rw [he, steps_nat, Nat.cast_pow]
  rw [sum_congr rfl h, sum_range_reflect (fun i => (p : ℤ) ^ i) k, mul_comm, geom_sum_mul]

-- At index p ^ k the first k levels form a geometric sum for unit denominators.
-- At most t.den further levels contribute, with at most one hit each.
private lemma power_error {p : ℕ} [hp : Fact p.Prime] {t : ℚ} (ht : 0 < t ∧ t ≤ 1) :
    ∃ B : ℤ, ∀ k : ℕ, |((p : ℤ) - 1) * val p t (p ^ k) -
      ((p : ℤ) ^ k - 1) * unitCount p t| ≤ B := by
  have hpos : 0 < (p : ℤ) - 1 := by have := hp.out.one_lt; omega
  refine ⟨((p : ℤ) - 1) * t.den, fun k => ?_⟩
  have hK : p ^ k * t.den < p ^ (k + t.den + 1) := by
    rw [add_assoc, pow_add]
    exact Nat.mul_lt_mul_of_pos_left ((Nat.lt_pow_self hp.out.one_lt).trans_le
      (Nat.pow_le_pow_right hp.out.pos (Nat.le_succ _))) (pow_pos hp.out.pos _)
  rw [val_hits ht _ _ hK]
  by_cases hd : p ∣ t.den
  · simp only [hits_bad hp.out hd, sum_const_zero, unitCount, hd, ↓reduceIte, mul_zero,
      sub_zero, abs_zero]
    positivity
  rw [sum_range_add, mul_add, power_hits hp.out ht hd, unitCount, ite_eq_right hd, mul_one,
    add_sub_cancel_left, abs_mul, abs_of_pos hpos]
  apply mul_le_mul_of_nonneg_left _ hpos.le
  calc
    _ ≤ ∑ i ∈ range t.den, |hits t (p ^ (k + i + 1)) (p ^ k)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ range t.den, (1 : ℤ) := by
      apply sum_le_sum
      intro i _
      obtain ⟨b, hb⟩ := inv_mod t.den_ne_zero
        ((hp.out.coprime_iff_not_dvd.mpr hd).pow_left (k + i + 1))
      rw [hits_steps ht (pow_pos hp.out.pos _) hb, steps]
      let x := (↑(p ^ k : ℕ) : ℚ) / ↑(p ^ (k + i + 1) : ℕ)
      have hx : x ≤ 1 := div_le_one_of_le₀
        (by exact_mod_cast Nat.pow_le_pow_right hp.out.pos (show k ≤ k + i + 1 by omega))
        (by positivity)
      have hx' : 0 ≤ x := by unfold x; positivity
      change |⌊x - b * t⌋ - ⌊-((b : ℚ) * t)⌋| ≤ 1
      rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_mono (by linarith))),
        sub_le_iff_le_add', ← Int.floor_add_one]
      exact Int.floor_mono (by linarith)
    _ = _ := by simp

private lemma total_error {p : ℕ} [Fact p.Prime] {s : Multiset ℚ} (hs : valid s) :
    ∃ B : ℤ, ∀ k : ℕ, |((p : ℤ) - 1) * tot s (fun t => val p t (p ^ k)) -
      ((p : ℤ) ^ k - 1) * tot s (unitCount p)| ≤ B := by
  induction s using Multiset.induction with
  | empty => exact ⟨0, by simp [tot]⟩
  | cons a s ih =>
    obtain ⟨A, hA⟩ := power_error (p := p) (hs a (by simp))
    obtain ⟨B, hB⟩ := ih (fun t ht => hs t (by simp [ht]))
    refine ⟨A + B, fun k => ?_⟩
    simp only [tot, Multiset.map_cons, Multiset.sum_cons, mul_add, add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (hA k) (hB k))

-- A smaller integral valuation would cause a deficit growing like p ^ k,
-- contradicting the uniform error bound.
private lemma offset_bound {α β : Multiset ℚ} (ha : valid α) (hb : valid β)
    {p : ℕ} [hp : Fact p.Prime] {C : ℚ} (hc : 0 < C) (hg : GoodScaling α β C) :
    -(lambda α β p / ((p : ℤ) - 1)) ≤ offset α β p C := by
  have hpos : 0 < (p : ℤ) - 1 := by have := hp.out.one_lt; omega
  rw [neg_le, Int.le_ediv_iff_mul_le hpos]
  by_contra! h
  obtain ⟨A, hA⟩ := total_error (p := p) ha
  obtain ⟨B, hB⟩ := total_error (p := p) hb
  let k := (A + B - lambda α β p).toNat
  have hk : A + B - lambda α β p < (p : ℤ) ^ k := by
    have hlt : k < p ^ k := Nat.lt_pow_self hp.out.one_lt
    have hle : A + B - lambda α β p ≤ (k : ℤ) := by unfold k; omega
    exact hle.trans_lt (by exact_mod_cast hlt)
  have hval := good_bound (p := p) ha hb hc hg (p ^ k)
  rw [Nat.cast_pow] at hval
  have h1 := (abs_le.mp (hA k)).2
  have h2 := (abs_le.mp (hB k)).1
  have h3 := mul_le_mul_of_nonneg_left (Int.add_one_le_iff.mpr h)
    (show 0 ≤ (p : ℤ) ^ k by positivity)
  have h4 := mul_nonneg hpos.le hval
  rw [← delta_unit] at h3 hk
  unfold delta at h3 h4 hk
  linarith

private lemma integer_of_val (x : ℚ) (h : ∀ p : ℕ, p.Prime → 0 ≤ padicValRat p x) :
    ∃ m : ℤ, x = m := by
  refine ⟨x.num, (Rat.intCast_num_of_den_eq_one ?_).symm⟩
  by_contra hd
  obtain ⟨p, hp, hdv⟩ := Nat.exists_prime_and_dvd hd
  have : Fact p.Prime := ⟨hp⟩
  have hpos := one_le_multiplicity_of_dvd x.den_ne_zero hdv
  have hz := (Rat.num_or_den_zero_padicVal x hp).resolve_right (by omega)
  have hn := h p hp
  rw [padicValRat_def, hz] at hn
  omega

private lemma val_product {p : ℕ} [hp : Fact p.Prime] (s : Finset ℕ)
    (hs : ∀ q ∈ s, q.Prime) (f : ℕ → ℤ) :
    padicValRat p (∏ q ∈ s, (q : ℚ) ^ f q) = if p ∈ s then f p else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s hq ih =>
    have hprime := hs q (by simp)
    have hne (i : ℕ) (hi : i ∈ insert q s) : (i : ℚ) ^ f i ≠ 0 :=
      (zpow_pos (Nat.cast_pos.mpr (hs i hi).pos) _).ne'
    rw [prod_insert hq, padicValRat.mul (hne q (by simp))
      (prod_ne_zero_iff.mpr (fun i hi => hne i (by simp [hi]))),
      ih (fun i hi => hs i (by simp [hi])), padicValRat.zpow]
    by_cases he : p = q
    · subst q
      simp [hq, padicValRat.self hp.out.one_lt]
    · have hn : ¬p ∣ q := fun h => he ((Nat.prime_dvd_prime_iff_eq hp.out hprime).mp h)
      simp [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hn, he]

private lemma offset_base (α β : Multiset ℚ) (hc : α.card = β.card)
    (p : ℕ) [hp : Fact p.Prime] :
    offset α β p (baseConstant α β) = -(lambda α β p / ((p : ℤ) - 1)) := by
  have hs : ∀ q ∈ exceptionalPrimes α β, q.Prime := fun _ h => (mem_exceptionalPrimes.mp h).1
  let f := fun q => -(lambda α β q / ((q : ℤ) - 1))
  have hn : ∏ q ∈ exceptionalPrimes α β, (q : ℚ) ^ f q ≠ 0 :=
    prod_ne_zero_iff.mpr (fun q hq => (zpow_pos (Nat.cast_pos.mpr (hs q hq).pos) _).ne')
  unfold offset
  change padicValRat p (denProd α / denProd β * ∏ q ∈ exceptionalPrimes α β, (q : ℚ) ^ f q) -
    _ = _
  rw [padicValRat.mul (div_ne_zero (den_ne α) (den_ne β)) hn,
    padicValRat.div (den_ne α) (den_ne β), val_product _ hs, add_sub_cancel_left]
  split
  · rfl
  · rename_i h
    have h0 : lambda α β p = 0 := by
      rw [← delta_unit]
      have he : delta α β (unitCount p) = delta α β (fun _ => 1) := by
        apply delta_congr
        intro t ht
        exact ite_eq_right (fun hd => h (mem_exceptionalPrimes.mpr
          ⟨hp.out, Or.inl (hd.trans (den_dvd ht))⟩))
      rw [he]
      simp [delta, tot, hc]
    simp [h0]

end Helpers

/-- **Least rescaling, exact form** (Delaygue–Rivoal–Roques,
Theorem 4, second part).  If the admissible parameters `α` and `β`
give an `N`-integral series, have the same cardinality and every
parameter lies in `(0, 1]`, then `baseConstant α β`
itself is the least positive good scaling.  For example, with
`α = {1/2, 1/2}` and `β = {1, 1}` the base constant is `16`, and
the rescaled coefficients are the squared central binomial
coefficients.

Source: E. Delaygue, T. Rivoal, J. Roques, *On Dwork's `p`-adic
formal congruences theorem and hypergeometric mirror maps*, Mem.
Amer. Math. Soc. **246** (2017), no. 1163, Theorem 4. -/
public theorem least_scaling_eq_baseConstant (α β : Multiset ℚ)
    (hα : AdmissibleParams α) (hβ : AdmissibleParams β) (hN : NIntegral α β)
    (hcard : α.card = β.card)
    (hα01 : ∀ t ∈ α, 0 < t ∧ t ≤ 1) (hβ01 : ∀ t ∈ β, 0 < t ∧ t ≤ 1) :
    GoodScaling α β (baseConstant α β) ∧
      ∀ C : ℚ, 0 < C → GoodScaling α β C → baseConstant α β ≤ C
    := by
  have hbase := baseConstant_pos α β
  constructor
  · intro n
    apply integer_of_val
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    rw [scaled_val hα hβ hbase, offset_base α β hcard p]
    have hpos : 0 < (p : ℤ) - 1 := by have := hp.one_lt; omega
    have hle := (Int.le_ediv_iff_mul_le hpos).mp (le_refl (lambda α β p / ((p : ℤ) - 1)))
    have hmul := mul_le_mul_of_nonneg_left hle (Int.natCast_nonneg n)
    apply nonneg_of_mul_nonneg_left _ hpos
    linarith [lower_bound hα01 hβ01 hN hcard (p := p) n]
  · intro C hC hg
    obtain ⟨m, hm⟩ := integer_of_val (C / baseConstant α β) (by
      intro p hp
      have : Fact p.Prime := ⟨hp⟩
      rw [padicValRat.div hC.ne' hbase.ne']
      have h := offset_bound (p := p) hα01 hβ01 hC hg
      rw [← offset_base α β hcard p] at h
      unfold offset at h
      linarith)
    have hpos : 0 < m := Int.cast_pos.mp (hm ▸ div_pos hC hbase : (0 : ℚ) < m)
    rw [← one_le_div hbase, hm]
    exact_mod_cast (show 1 ≤ m by omega)

end MathlibExt.Analysis.SpecialFunctions.ChristolHypergeometricIntegralityWanted
