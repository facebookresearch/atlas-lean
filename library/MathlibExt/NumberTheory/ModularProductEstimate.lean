/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import MathlibExt.NumberTheory.ModularInverseProductMeanModularProductSumTwoErrorLarge
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.LSeries.Nonvanishing
import MathlibExt.NumberTheory.ModularInverseProductMean
import MathlibExt.NumberTheory.ReciprocalRootDistanceSum

/-!
# An explicit error bound for modular product sums

For `k ≥ 3`, `n ≥ 2`, and `m` coprime to `n`, the error in the modular product sum is bounded
in terms of the first moments of nonprincipal Dirichlet characters modulo `n`.
-/

namespace MetaMathlibExt

open Complex DirichletCharacter Finset

namespace ModularProductEstimate

variable {n : ℕ}

private noncomputable def moment (χ : DirichletCharacter ℂ n) : ℂ :=
  ∑ a ∈ range n, (a : ℂ) * χ a

private lemma transform [NeZero n] {χ : DirichletCharacter ℂ n} (hχ : χ.IsPrimitive) (a : ℕ) :
    χ (-1) * χ a * gaussSum χ⁻¹ ZMod.stdAddChar =
      ∑ b ∈ range n, exp (2 * Real.pi * I * (-(b * a : ℂ)) / n) * χ⁻¹ b := by
  rw [← map_mul, neg_one_mul]
  have h := hχ.inv.fourierTransform_eq_inv_mul_gaussSum (a : ZMod n)
  rw [inv_inv, ZMod.dft_apply] at h
  simp only [← h, smul_eq_mul]
  refine sum_nbij' ZMod.val (fun b : ℕ => (b : ZMod n)) (fun x _ => mem_range.mpr x.val_lt)
    (fun _ _ => mem_univ _) (fun x _ => ZMod.natCast_zmod_val x)
    (fun b hb => ZMod.val_cast_of_lt (mem_range.mp hb)) ?_
  intro x _
  have he := ZMod.stdAddChar_coe (N := n) (-((x.val : ℤ) * a))
  push_cast at he
  rw [ZMod.natCast_zmod_val] at he
  rw [he, ZMod.natCast_zmod_val]

private lemma primitive_bound [NeZero n] (hn : 2 ≤ n) {χ : DirichletCharacter ℂ n}
    (hχ : χ.IsPrimitive) : ‖moment χ‖ ≤ n * Real.sqrt n * Real.log n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := by linarith
  let F (b : ℕ) := ∑ a ∈ range n, (a : ℂ) * exp (2 * Real.pi * I * (-(b * a : ℂ)) / n)
  have heq : χ (-1) * moment χ * gaussSum χ⁻¹ ZMod.stdAddChar =
      ∑ b ∈ range n with ¬ n ∣ b, F b * χ⁻¹ b := by
    rw [sum_filter_of_ne]
    · unfold moment
      unfold F
      simp only [sum_mul]
      rw [mul_sum, sum_mul, sum_comm (s := range n) (t := range n)
        (f := fun b a => (a : ℂ) * exp (2 * Real.pi * I * (-(b * a : ℂ)) / n) * χ⁻¹ b)]
      apply sum_congr rfl
      intro a _
      rw [show χ (-1) * ((a : ℂ) * χ a) * gaussSum χ⁻¹ ZMod.stdAddChar =
          a * (χ (-1) * χ a * gaussSum χ⁻¹ ZMod.stdAddChar) by ring, transform hχ, mul_sum]
      simp only [mul_assoc]
    · intro b hb hne hd
      have : b = 0 := Nat.eq_zero_of_dvd_of_lt hd (mem_range.mp hb)
      simp [this, χ⁻¹.map_zero' (by omega : n ≠ 1)] at hne
  have hF (b : ℕ) (hb : ¬ n ∣ b) :
      F b = -(n : ℂ) / (1 - exp (2 * Real.pi * I * (-(b : ℂ)) / n)) := by
    have h := sum_mul_additive_character hn hb
    rw [← Ico_add_one_right_eq_Icc, Nat.sub_add_cancel (by omega : 1 ≤ n),
      sum_Ico_eq_sub _ (by omega : 1 ≤ n)] at h
    simpa [F] using h
  have hc := (sum_inv_norm_one_sub_additive_character hn (ℓ := 1) le_rfl
    (s := -1) (Or.inr rfl)).1
  simp only [mul_one, neg_one_mul, Int.cast_neg, Int.cast_natCast, Nat.gcd_one_left,
    Nat.cast_one] at hc
  have hlog : Real.log (Real.exp 1 * n / 2) ≤ 2 * Real.log n := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_exp]
    have htwo := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith [Real.log_le_log (by norm_num) hn']
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hpos)
  calc
    ‖moment χ‖ * Real.sqrt n = ‖χ (-1) * moment χ * gaussSum χ⁻¹ ZMod.stdAddChar‖ := by
      rw [norm_mul, norm_mul, χ.norm_neg_one, one_mul, norm_gaussSum_stdAddChar hχ.inv]
    _ ≤ ∑ b ∈ range n with ¬ n ∣ b, ‖F b * χ⁻¹ b‖ := heq ▸ norm_sum_le _ _
    _ ≤ (n : ℝ) * ∑ b ∈ range n with ¬ n ∣ b,
        1 / ‖1 - exp (2 * Real.pi * I * (-(b : ℂ)) / n)‖ := by
      rw [mul_sum]
      refine sum_le_sum fun b hb => ?_
      rw [norm_mul, hF b (mem_filter.mp hb).2, norm_div, norm_neg, Complex.norm_natCast,
        ← mul_div_assoc, mul_one]
      exact mul_le_of_le_one_right (by positivity) (χ⁻¹.norm_le_one _)
    _ ≤ n * (n / 2 * (2 * Real.log n)) := by
      exact mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_left hlog (by positivity)))
        hpos.le
    _ = _ := by rw [show (n : ℝ) * Real.sqrt n * Real.log n * Real.sqrt n =
                      n * (Real.sqrt n ^ 2) * Real.log n by ring, Real.sq_sqrt hpos.le]; ring

private lemma moment_lift [NeZero n] {χ : DirichletCharacter ℂ n} (hne : χ ≠ 1)
    {p : ℕ} (hp : p.Prime) :
    moment (changeLevel (dvd_mul_left n p) χ) = p * (1 - χ p) * moment χ := by
  have hz : ∑ a ∈ range n, χ (a : ZMod n) = 0 := by
    refine Eq.trans ?_ (MulChar.sum_eq_zero_of_ne_one hne)
    exact sum_nbij' (fun a : ℕ => (a : ZMod n)) ZMod.val (fun _ _ => mem_univ _)
      (fun x _ => mem_range.mpr x.val_lt) (fun _ h => ZMod.val_cast_of_lt (mem_range.mp h))
      (fun x _ => ZMod.natCast_zmod_val x) (fun _ _ => rfl)
  have blocks (r : ℕ) : ∑ a ∈ range (r * n), (a : ℂ) * χ a = r * moment χ := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.succ_mul, sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add, add_mul,
        sum_add_distrib, ← mul_sum, hz, moment]
  have multiples : ∑ a ∈ range (p * n) with p ∣ a, (a : ℂ) * χ a =
      (p : ℂ) * χ p * moment χ := by
    unfold moment
    rw [mul_sum]
    symm
    refine sum_bij (fun a _ => p * a) (fun a ha => mem_filter.mpr
      ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp ha) hp.pos), dvd_mul_right _ _⟩)
      (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h) ?_ ?_
    · intro b hb
      obtain ⟨hb', a, rfl⟩ := mem_filter.mp hb
      exact ⟨a, mem_range.mpr (Nat.lt_of_mul_lt_mul_left (mem_range.mp hb')), rfl⟩
    · intro a _
      rw [Nat.cast_mul, Nat.cast_mul, map_mul]
      ring
  have lift (a : ℕ) : changeLevel (dvd_mul_left n p) χ a =
      if p ∣ a then 0 else χ a := by
    by_cases h : a.Coprime (p * n)
    · obtain ⟨hap, _⟩ := Nat.coprime_mul_iff_right.mp h
      rw [ite_eq_right (hp.coprime_iff_not_dvd.mp hap.symm),
        ← ZMod.coe_unitOfCoprime a h, changeLevel_eq_cast_of_dvd, ZMod.coe_unitOfCoprime,
        ZMod.cast_natCast (dvd_mul_left n p)]
    rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp h)]
    split_ifs with hd
    · rfl
    · exact (χ.map_nonunit (fun hu => h ((hp.coprime_iff_not_dvd.mpr hd).symm.mul_right
        ((ZMod.isUnit_iff_coprime _ _).mp hu)))).symm
  calc
    _ = (∑ a ∈ range (p * n), (a : ℂ) * χ a) -
        ∑ a ∈ range (p * n) with p ∣ a, (a : ℂ) * χ a := by
      rw [sum_filter, ← sum_sub_distrib]
      refine sum_congr rfl fun a _ => ?_
      rw [lift]
      split <;> simp
    _ = _ := by rw [blocks, multiples]; ring

-- The gcd records which of the exceptional primes 2 and 3 have appeared.
private lemma lift_factor (χ : DirichletCharacter ℂ n) {p : ℕ} (hp : p.Prime) :
    ‖1 - χ p‖ * Real.sqrt (n.gcd 6) ≤ Real.sqrt p * Real.sqrt ((p * n).gcd 6) := by
  have hg : n.gcd 6 ≤ (p * n).gcd 6 :=
    Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by decide))
      (Nat.gcd_dvd_gcd_of_dvd_left 6 (dvd_mul_left n p))
  by_cases hpn : p ∣ n
  · have hz := χ.map_nonunit (mt (ZMod.isUnit_iff_coprime p n).mp
      (mt hp.coprime_iff_not_dvd.mp (not_not.mpr hpn)))
    rw [hz, sub_zero, norm_one]
    exact mul_le_mul (Real.one_le_sqrt.mpr (by exact_mod_cast hp.pos))
      (Real.sqrt_le_sqrt (by exact_mod_cast hg)) (by positivity) (by positivity)
  have h : 4 * n.gcd 6 ≤ p * (p * n).gcd 6 := by
    by_cases h4 : 4 ≤ p
    · exact Nat.mul_le_mul h4 hg
    have hp6 : p ∣ 6 := by
      have := hp.two_le
      rcases (show p = 2 ∨ p = 3 by omega) with rfl | rfl <;> decide
    have hcop := (hp.coprime_iff_not_dvd.mpr hpn).of_dvd_right (Nat.gcd_dvd_left n 6)
    have hd : p * n.gcd 6 ∣ (p * n).gcd 6 := Nat.dvd_gcd
      (mul_dvd_mul_left _ (Nat.gcd_dvd_left _ _)) (hcop.mul_dvd_of_dvd_of_dvd hp6
        (Nat.gcd_dvd_right _ _))
    calc
      _ ≤ p * p * n.gcd 6 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hp.two_le hp.two_le)
      _ ≤ _ := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left p (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by decide)) hd)
  have ht : ‖1 - χ p‖ ≤ 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num]
    exact (norm_sub_le (1 : ℂ) (χ p)).trans (add_le_add norm_one.le (χ.norm_le_one _))
  refine (mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg _)).trans ?_
  have htwo : (2 : ℝ) = Real.sqrt 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [← Real.sqrt_mul (by positivity), htwo, ← Real.sqrt_mul (by norm_num)]
  exact Real.sqrt_le_sqrt (by exact_mod_cast h)

private lemma factor_level [NeZero n] {χ : DirichletCharacter ℂ n} (hχ : ¬ χ.IsPrimitive) :
    ∃ p q : ℕ, p.Prime ∧ n = p * q ∧ χ.FactorsThrough q := by
  obtain ⟨r, hr⟩ := χ.conductor_dvd_level
  have hr1 : r ≠ 1 := by
    intro he
    rw [he, mul_one] at hr
    exact hχ hr.symm
  obtain ⟨p, hp, s, hs⟩ := Nat.exists_prime_and_dvd hr1
  have he : n = p * (χ.conductor * s) := by rw [hs] at hr; exact hr.trans (by ring)
  have hd : χ.conductor * s ∣ n := ⟨p, he.trans (mul_comm _ _)⟩
  exact ⟨p, _, hp, he, (χ.mem_conductorSet_iff_conductor_dvd hd).mpr (dvd_mul_right _ _)⟩

private lemma moment_bound (hn : 2 ≤ n) {χ : DirichletCharacter ℂ n} (hne : χ ≠ 1) :
    ‖moment χ‖ ≤ n * Real.sqrt n * Real.sqrt (n.gcd 6) * Real.log n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let : NeZero n := ⟨by omega⟩
    by_cases hχ : χ.IsPrimitive
    · refine (primitive_bound hn hχ).trans ?_
      have hg : 1 ≤ Real.sqrt (n.gcd 6) := Real.one_le_sqrt.mpr
        (by exact_mod_cast (Nat.gcd_pos_of_pos_right n (by decide : 0 < 6)))
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hg)
        (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))
    obtain ⟨p, q, hp, rfl, hd, ψ, rfl⟩ := factor_level hχ
    have hq : 0 < q := Nat.pos_of_ne_zero (by intro h; simp [h] at hn)
    let : NeZero q := ⟨hq.ne'⟩
    have hψ : ψ ≠ 1 := fun h => hne (by rw [h, map_one])
    have hq2 : 2 ≤ q := by
      have hq1 : q ≠ 1 := fun h => hψ (ψ.level_one' h)
      omega
    have hlt : q < p * q := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hq
    have hl : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
    rw [moment_lift hψ hp, norm_mul, norm_mul, Complex.norm_natCast]
    calc
      _ ≤ p * ‖1 - ψ p‖ * (q * Real.sqrt q * Real.sqrt (q.gcd 6) * Real.log q) :=
        mul_le_mul_of_nonneg_left (ih q hlt hq2 hψ) (by positivity)
      _ = (p * q : ℝ) * Real.sqrt q * (‖1 - ψ p‖ * Real.sqrt (q.gcd 6)) * Real.log q := by ring
      _ ≤ (p * q : ℝ) * Real.sqrt q * (Real.sqrt p * Real.sqrt ((p * q).gcd 6)) *
          Real.log (p * q : ℕ) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (lift_factor ψ hp) (by positivity))
          (Real.log_le_log (by positivity) (by exact_mod_cast hlt.le)) hl (by positivity)
      _ = _ := by rw [Nat.cast_mul, Real.sqrt_mul (by positivity)]; ring

private lemma principal_moment (hn : 2 ≤ n) :
    moment (1 : DirichletCharacter ℂ n) = n * (n.totient : ℂ) / 2 := by
  let s := (range n).filter (n.Coprime ·)
  have hm : moment (1 : DirichletCharacter ℂ n) = ∑ a ∈ s, (a : ℂ) := by
    unfold s moment
    rw [sum_filter]
    refine sum_congr rfl fun a _ => ?_
    split_ifs with ha
    · rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime a n).mpr ha.symm), mul_one]
    · rw [MulChar.map_nonunit _ (fun h => ha ((ZMod.isUnit_iff_coprime a n).mp h).symm),
        mul_zero]
  have hmem (a : ℕ) (ha : a ∈ s) : n - a ∈ s := by
    obtain ⟨ha', hc⟩ := mem_filter.mp ha
    have h0 : a ≠ 0 := by
      intro h
      simp [h, show n ≠ 1 by omega] at hc
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),
      (Nat.coprime_self_sub_right (mem_range.mp ha').le).mpr hc⟩
  have hinv (a : ℕ) (ha : a ∈ s) : n - (n - a) = a :=
    Nat.sub_sub_self (mem_range.mp (mem_filter.mp ha).1).le
  have hs : (∑ a ∈ s, (a : ℂ)) = ∑ a ∈ s, ((n : ℂ) - a) := by
    refine sum_nbij' (n - ·) (n - ·) hmem hmem hinv hinv ?_
    intro a ha
    rw [Nat.cast_sub (mem_range.mp (mem_filter.mp ha).1).le, sub_sub_cancel]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, show s.card = n.totient from
    (Nat.totient_eq_card_coprime n).symm] at hs
  rw [hm]
  linear_combination hs / 2

-- The endpoint terms vanish when the modulus exceeds one.
private lemma moment_eq_sum_Icc (hn : 2 ≤ n) (χ : DirichletCharacter ℂ n) :
    moment χ = ∑ a ∈ Icc 1 n, (a : ℂ) * χ a := by
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sub _ (by omega : 1 ≤ n + 1), sum_range_succ]
  simp [moment, χ.map_zero' (by omega : n ≠ 1)]

private lemma moment_pow (hn : 2 ≤ n) (χ : DirichletCharacter ℂ n) (k : ℕ) :
    moment χ ^ k = ∑ a ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 n),
      ((∏ j, a j : ℕ) : ℂ) * χ (∏ j, a j : ℕ) := by
  rw [moment_eq_sum_Icc hn, ← Fin.prod_const]
  rw [prod_univ_sum (fun _ : Fin k => Icc 1 n) (fun _ a => (a : ℂ) * χ a)]
  simp only [prod_mul_distrib, Nat.cast_prod, map_prod]

private lemma expansion [NeZero n] {m : ℕ} (hn : 2 ≤ n) (hmn : m.Coprime n) (k : ℕ) :
    (∑ χ : DirichletCharacter ℂ n, χ (m : ZMod n)⁻¹ * moment χ ^ k) =
      (n.totient : ℂ) * modularProductSum k n m := by
  have hu := (ZMod.isUnit_iff_coprime m n).mpr hmn
  simp_rw [moment_pow hn, mul_sum]
  rw [sum_comm, modularProductSum, sum_filter, Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  let b := ∏ j, a j
  have he : (∀ j, (a j).Coprime n) ∧ b ≡ m [MOD n] ↔ (m : ZMod n) = b := by
    refine ⟨fun h => ((ZMod.natCast_eq_natCast_iff b m n).mpr h.2).symm, fun h => ?_⟩
    have hc := (ZMod.isUnit_iff_coprime b n).mp (h ▸ hu)
    exact ⟨fun j => Nat.coprime_prod_left_iff.mp hc j (mem_univ _),
      (ZMod.natCast_eq_natCast_iff b m n).mp h.symm⟩
  change (∑ χ : DirichletCharacter ℂ n, χ (m : ZMod n)⁻¹ * ((b : ℂ) * χ b)) =
    (n.totient : ℂ) * ↑(if (∀ j, (a j).Coprime n) ∧ b ≡ m [MOD n] then b else 0)
  simp_rw [mul_left_comm _ (b : ℂ) _]
  rw [← mul_sum, sum_char_inv_mul_char_eq ℂ hu]
  simp only [he]
  split <;> simp [mul_comm]

private lemma error_bound {k m : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) (hmn : m.Coprime n)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ χ : DirichletCharacter ℂ n, χ ≠ 1 → ‖moment χ‖ ≤ B) :
    |(modularProductSum k n m : ℝ) - (n : ℝ) ^ k * (n.totient : ℝ) ^ (k - 1) / 2 ^ k| ≤
      B ^ k := by
  classical
  let : NeZero n := ⟨by omega⟩
  let f (χ : DirichletCharacter ℂ n) := χ (m : ZMod n)⁻¹ * moment χ ^ k
  let s := (univ : Finset (DirichletCharacter ℂ n)).erase 1
  have hu := (ZMod.isUnit_iff_coprime m n).mpr hmn
  have h1 : f 1 = n.totient * ((n : ℂ) ^ k * (n.totient : ℂ) ^ (k - 1) / 2 ^ k) := by
    unfold f
    have hi : IsUnit (m : ZMod n)⁻¹ := ⟨hu.unit⁻¹, (ZMod.inv_coe_unit hu.unit).symm⟩
    rw [MulChar.one_apply hi, one_mul, principal_moment hn, div_pow, mul_pow]
    have ht : (n.totient : ℂ) ^ k = (n.totient : ℂ) ^ (k - 1) * n.totient := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    rw [ht]
    ring
  have he : ∑ χ ∈ s, f χ = (n.totient : ℂ) *
      ((modularProductSum k n m : ℂ) - (n : ℂ) ^ k * (n.totient : ℂ) ^ (k - 1) / 2 ^ k) := by
    rw [mul_sub, ← h1, ← expansion hn hmn k, eq_sub_iff_add_eq]
    exact sum_erase_add univ f (mem_univ 1)
  have hcard : s.card ≤ n.totient := by
    rw [← card_eq_totient_of_hasEnoughRootsOfUnity ℂ n, Nat.card_eq_fintype_card]
    exact card_le_univ _
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < n.totient by
    exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < n))
  calc
    _ = ‖∑ χ ∈ s, f χ‖ := by
      rw [he, norm_mul, Complex.norm_natCast, ← Real.norm_eq_abs, ← Complex.norm_real]
      push_cast
      rfl
    _ ≤ ∑ χ ∈ s, ‖f χ‖ := norm_sum_le _ _
    _ ≤ ∑ _χ ∈ s, B ^ k := by
      refine sum_le_sum fun χ hχ => ?_
      unfold f
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)).trans
        (pow_le_pow_left₀ (norm_nonneg _) (hb χ (mem_erase.mp hχ).1) _)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

end ModularProductEstimate

open ModularProductEstimate

/-- **Weighted nonprincipal character sum.** For a nonprincipal Dirichlet character modulo
`n ≥ 2`, the norm of its first moment on `[1, n]` is at most `2 √3 n^(3/2) log n`. -/
public theorem norm_sum_mul_dirichletCharacter_le {n : ℕ} (hn : 2 ≤ n)
    {χ : DirichletCharacter ℂ n} (hχ : χ ≠ 1) :
    ‖∑ a ∈ Icc 1 n, (a : ℂ) * χ a‖ ≤ 2 * Real.sqrt 3 * (n : ℝ) ^ (3 / 2 : ℝ) * Real.log n := by
  rw [← moment_eq_sum_Icc hn, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add (by positivity), Real.rpow_one, ← Real.sqrt_eq_rpow,
    mul_comm (2 * Real.sqrt 3) ((n : ℝ) * Real.sqrt n)]
  refine (moment_bound hn hχ).trans ?_
  have hd : (n.gcd 6 : ℝ) ≤ 6 := by exact_mod_cast Nat.gcd_le_right n (by decide : 0 < 6)
  have hg : Real.sqrt (n.gcd 6) ≤ 2 * Real.sqrt 3 := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, hd.trans ?_⟩
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  gcongr

/-- **Explicit estimate for the modular product sum $S_k(n, m)$.** Let $\varphi$ be Euler's
totient function and $S_k(n, m)$ the modular product sum. For all natural numbers $k \ge 3$,
$n \ge 2$ and $m$ with $\gcd(m, n) = 1$,

$$\left| S_k(n, m) - \frac{n^k \varphi(n)^{k-1}}{2^k} \right| \le
(2\sqrt{3})^k \, n^{3k/2} (\log n)^k.$$

The condition $m \ge 1$ follows from $\gcd(m, n) = 1$ and $n \ge 2$.

Source: O. Bordellès and L. Tóth, *Mean Values of the Product of an Integer and Its Modular
Inverse*, INTEGERS 24 (2024), Article A33, Theorem 1 (not read; unverified). -/
public theorem modularProductSum_explicit_estimate {k n m : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n)
    (hmn : Nat.Coprime m n) :
    |(modularProductSum k n m : ℝ) - (n : ℝ) ^ k * (n.totient : ℝ) ^ (k - 1) / 2 ^ k| ≤
      (2 * Real.sqrt 3) ^ k * (n : ℝ) ^ ((3 * k : ℝ) / 2) * Real.log n ^ k := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hl := Real.log_nonneg hn'
  have hpow : (n : ℝ) ^ ((3 * k : ℝ) / 2) = ((n : ℝ) ^ (3 / 2 : ℝ)) ^ k := by
    rw [show (3 * k : ℝ) / 2 = (3 / 2 : ℝ) * k by ring, Real.rpow_mul_natCast (by positivity)]
  rw [hpow, ← mul_pow, ← mul_pow]
  refine error_bound (by omega) hn hmn (by positivity) fun χ hχ => ?_
  rw [moment_eq_sum_Icc hn]
  exact norm_sum_mul_dirichletCharacter_le hn hχ

end MetaMathlibExt
