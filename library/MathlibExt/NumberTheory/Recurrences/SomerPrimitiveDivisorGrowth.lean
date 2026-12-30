/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.SomerPrimitiveDivisorSeparation
public import MathlibExt.NumberTheory.LucasSequence
import MathlibExt.NumberTheory.Recurrences.LucasBinetFormula
import MathlibExt.NumberTheory.Recurrences.LucasCompanionSquare
import MathlibExt.NumberTheory.ModularForms.RankinPrimeBound
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Data.Int.Interval

/-!
# Growth after removing common factors from a Lucas pair

Let `P,Q` be integers with `Q ≠ 0`. Suppose no positive power of the quotient of the
two complex roots of `X² - P X + Q` equals one. The proof takes `g = gcd(P²,Q)`, a
positive divisor of `Q`, and uses the normalized squared roots to obtain coprime parameters
`T.p = (P² - 2Q)/g` and `T.q = (Q/g)²`. Both discriminants `D` and `E` are nonzero.

There are an integer sequence `W` and a real `c > 0` such that at every positive index
the original and normalized Lucas terms and `W(n)` are nonzero,
`g^n W(n) = D U(n)^2`, and `W(n) ∣ E U_T(n)^2`. Eventually `log |W(n)|` differs
from `cn` by at most `2 √n`.
-/

open Real Filter

namespace MetaMathlibExt.Somer

private lemma ordered_roots (L : LucasSequenceParams) :
    ∃ α β : ℂ, α + β = L.p ∧ α * β = L.q ∧ ‖β‖ ≤ ‖α‖ := by
  obtain ⟨α, β, hs, hp⟩ := RankinPrimeBound.exists_add_mul L.p L.q
  rcases le_total ‖β‖ ‖α‖ with h | h
  · exact ⟨α, β, hs, hp, h⟩
  · exact ⟨β, α, (add_comm _ _).trans hs, (mul_comm _ _).trans hp, h⟩

private lemma norm_gt_one {x y : ℂ} {B : ℤ} (hb : B ≠ 0) (hp : x * y = (B : ℂ) ^ 2)
    (hle : ‖y‖ ≤ ‖x‖) (hn : ∀ k : ℕ, 0 < k → y ^ k ≠ x ^ k)
    (V : ℕ → ℤ) (hv : ∀ k, (V k : ℂ) = x ^ k + y ^ k) : 1 < ‖x‖ := by
  by_contra! h
  have hB : 1 ≤ ‖(B : ℂ)‖ := by rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hb
  have hnrm := congrArg norm hp
  rw [norm_mul, norm_pow] at hnrm
  have hb1 : ‖(B : ℂ)‖ = 1 := by
    nlinarith [mul_le_mul h (hle.trans h) (norm_nonneg y) zero_le_one]
  rw [Complex.norm_intCast] at hb1
  have hB' : |B| = 1 := by exact_mod_cast hb1
  have he : x * y = 1 := by
    rw [hp]; exact_mod_cast (show B ^ 2 = 1 by nlinarith [sq_abs B])
  have hx := left_ne_zero_of_mul_eq_one he
  have hy : y = x⁻¹ := mul_left_cancel₀ hx (he.trans (mul_inv_cancel₀ hx).symm)
  have ho (k : ℕ) (hk : 0 < k) (heq : x ^ k = 1) : False := by
    apply hn k hk; rw [hy, inv_pow, heq, inv_one]
  have hi : Function.Injective V := by
    intro r s hrs
    apply powerTrace_injective hx ho
    simpa only [powerTrace, hv, hy, inv_pow] using congrArg (fun t : ℤ ↦ (t : ℂ)) hrs
  apply (Set.infinite_range_of_injective hi)
  refine (Set.finite_Icc (-2 : ℤ) 2).subset ?_
  rintro _ ⟨r, rfl⟩
  have hval : ‖(V r : ℂ)‖ ≤ 2 := by
    rw [hv]
    exact (norm_add_le _ _).trans (by
      rw [norm_pow, norm_pow]
      linarith [pow_le_one₀ (norm_nonneg x) h (n := r), pow_le_one₀ (norm_nonneg y) (hle.trans h)
        (n := r)])
  rw [Complex.norm_intCast, abs_le] at hval
  exact_mod_cast hval

private lemma log_growth {z x : ℂ} (hz : ‖z‖ ≤ 1) (ho : ∀ k : ℕ, 0 < k → z ^ k ≠ 1)
    {B : ℤ} (hb : B ≠ 0) (ht : ∀ r, ∃ c : ℤ, (B : ℂ) ^ r * powerTrace z r = c)
    (hx : 1 < ‖x‖) (W : ℕ → ℤ) (hw : ∀ n, (W n : ℂ) = x ^ n * (1 - z ^ n) ^ 2) :
    ∀ᶠ n : ℕ in atTop, |log (W n).natAbs - n * log ‖x‖| ≤ 2 * √(n : ℝ) := by
  have hl : ∀ᶠ n : ℕ in atTop, exp (-√(n : ℝ)) ≤ ‖z ^ n - 1‖ := by
    rcases hz.eq_or_lt with he | hlt
    · exact (eventually_pow_sub_one_lower he ho hb ht).mono fun _ h ↦ h.le
    filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hlt).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)), eventually_gt_atTop (0 : ℕ)] with n h hn
    have h1 := one_le_sqrt.mpr (by exact_mod_cast hn : 1 ≤ (n : ℝ))
    rw [exp_neg, ← one_div, norm_sub_rev]
    refine (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
      (by linarith [add_one_le_exp √(n : ℝ)])).trans ?_
    have h₂ := norm_sub_norm_le (1 : ℂ) (z ^ n)
    rw [norm_one, norm_pow] at h₂
    linarith
  filter_upwards [hl, eventually_gt_atTop (0 : ℕ)] with n hlo hn
  rw [norm_sub_rev] at hlo
  have hpos := (exp_pos _).trans_le hlo
  have h1 := one_le_sqrt.mpr (by exact_mod_cast hn : 1 ≤ (n : ℝ))
  have hhi : ‖1 - z ^ n‖ ≤ exp √(n : ℝ) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_pow]
    linarith [pow_le_one₀ (norm_nonneg _) hz (n := n), add_one_le_exp √(n : ℝ)]
  have he : ((W n).natAbs : ℝ) = ‖(W n : ℂ)‖ := by
    rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hx0 : ‖x‖ ≠ 0 := by linarith
  rw [he, hw, norm_mul, norm_pow, norm_pow, log_mul (pow_ne_zero _ hx0)
    (pow_ne_zero _ hpos.ne'), log_pow, log_pow, add_sub_cancel_left, abs_le]
  push_cast
  constructor <;> linarith [(le_log_iff_exp_le hpos).mpr hlo, (log_le_iff_le_exp hpos).mpr hhi]

/-- For integer parameters `P,Q` with `Q ≠ 0`, suppose no positive power of
`α/β` equals one for any complex `α,β` with sum `P`, product `Q`, and `β ≠ 0`.
There exist a positive divisor `g` of `Q`, a pair `T` of coprime Lucas parameters,
an integer sequence `W`, and a real number `c > 0`. Both discriminants `D,E` are
nonzero. For every `n > 0`, the two Lucas terms and `W(n)` are nonzero,
`g^n W(n) = D U(n)^2`, and `W(n) ∣ E U_T(n)^2`. For all sufficiently large `n`,
`|log |W(n)| - cn| ≤ 2 √n`. -/
public theorem normalized_growth (L : LucasSequenceParams)
    (ho : ∀ α β : ℂ, α + β = L.p → α * β = L.q → β ≠ 0 → ∀ k : ℕ, 0 < k → (α / β) ^ k ≠ 1) :
    ∃ (g : ℕ) (T : LucasSequenceParams) (W : ℕ → ℤ) (c : ℝ),
      0 < g ∧ (g : ℤ) ∣ L.q ∧ Int.gcd T.p T.q = 1 ∧ 0 < c ∧
      L.p ^ 2 - 4 * L.q ≠ 0 ∧ T.p ^ 2 - 4 * T.q ≠ 0 ∧
      (∀ n : ℕ, 0 < n → lucasU L n ≠ 0 ∧ lucasU T n ≠ 0 ∧ W n ≠ 0 ∧
        (g : ℤ) ^ n * W n = (L.p ^ 2 - 4 * L.q) * lucasU L n ^ 2 ∧
        W n ∣ (T.p ^ 2 - 4 * T.q) * lucasU T n ^ 2) ∧
      ∀ᶠ n : ℕ in atTop, |log (W n).natAbs - n * c| ≤ 2 * √(n : ℝ) := by
  obtain ⟨α, β, hs, hp, hle⟩ := ordered_roots L
  have hq : α * β ≠ 0 := hp ▸ (by exact_mod_cast L.q_ne_zero : (L.q : ℂ) ≠ 0)
  have ha := left_ne_zero_of_mul hq
  have hβ := right_ne_zero_of_mul hq
  let z := β / α
  have hn : ∀ k : ℕ, 0 < k → z ^ k ≠ 1 :=
    ho β α ((add_comm _ _).trans hs) ((mul_comm _ _).trans hp) ha
  have hpow (k : ℕ) (hk : 0 < k) : β ^ k ≠ α ^ k := by
    intro e; apply hn k hk; unfold z; rw [div_pow, e, div_self (pow_ne_zero _ ha)]
  have hab : α ≠ β := by simpa using (hpow 1 one_pos).symm
  let g := Int.gcd (L.p ^ 2) L.q
  have hg : 0 < g := Int.gcd_pos_of_ne_zero_right _ L.q_ne_zero
  have hg0 : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  let A := L.p ^ 2 / (g : ℤ)
  let B := L.q / (g : ℤ)
  have ha' : (g : ℤ) * A = L.p ^ 2 := Int.mul_ediv_cancel_of_dvd (Int.gcd_dvd_left _ _)
  have hb' : (g : ℤ) * B = L.q := Int.mul_ediv_cancel_of_dvd (Int.gcd_dvd_right _ _)
  have hb : B ≠ 0 := right_ne_zero_of_mul (hb' ▸ L.q_ne_zero : (g : ℤ) * B ≠ 0)
  have hA : (g : ℂ) * A = (L.p : ℂ) ^ 2 := by exact_mod_cast ha'
  have hB : (g : ℂ) * B = α * β := by rw [hp]; exact_mod_cast hb'
  let T : LucasSequenceParams := ⟨A - 2 * B, B ^ 2, pow_ne_zero _ hb⟩
  have hcop : Int.gcd T.p T.q = 1 := by
    apply Int.isCoprime_iff_gcd_eq_one.mp
    change IsCoprime (A - 2 * B) (B ^ 2)
    apply IsCoprime.pow_right
    apply IsCoprime.of_add_mul_right_left (z := 2)
    rw [sub_add_cancel]
    exact Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_div_gcd_div_gcd hg)
  let x := α ^ 2 / (g : ℂ)
  let y := β ^ 2 / (g : ℂ)
  have hxy (k : ℕ) (hk : 0 < k) : y ^ k ≠ x ^ k := by
    unfold y x
    rw [div_pow, div_pow, ← pow_mul, ← pow_mul]
    intro e
    apply hpow (2 * k) (by positivity)
    simpa only [div_mul_cancel₀ _ (pow_ne_zero k hg0)] using
      congrArg (fun w : ℂ ↦ w * (g : ℂ) ^ k) e
  have hne : x ≠ y := by simpa using (hxy 1 one_pos).symm
  have hsum : x + y = T.p := by
    change α ^ 2 / (g : ℂ) + β ^ 2 / g = ((A - 2 * B : ℤ) : ℂ)
    push_cast; rw [← add_div, div_eq_iff hg0]
    rw [← hs] at hA
    linear_combination -hA + 2 * hB
  have hprod : x * y = (B : ℂ) ^ 2 := by
    unfold x y; rw [div_mul_div_comm, ← mul_pow, ← hB, mul_pow, sq (g : ℂ)]
    field_simp
  have hprod' : x * y = T.q := by rw [hprod]; exact_mod_cast (rfl : B ^ 2 = T.q)
  have hbin := (lucas_binet_formulas_of_field T x y hsum hprod').1 hne
  have hv (k : ℕ) := (hbin k).2
  have hnorm : ‖y‖ ≤ ‖x‖ := by
    unfold y x; rw [norm_div, norm_div, norm_pow, norm_pow]; gcongr
  have hx := norm_gt_one hb hprod hnorm hxy (lucasV T) hv
  let W (n : ℕ) := lucasV T n - 2 * B ^ n
  have hzx : x * z = (B : ℂ) := by
    apply mul_left_cancel₀ hg0
    unfold x z; rw [hB]; field_simp
  have hzy : (B : ℂ) * z = y := by
    apply mul_left_cancel₀ hg0
    unfold y z; rw [← mul_assoc, hB]; field_simp
  have ht (n : ℕ) : (B : ℂ) ^ n * powerTrace z n = lucasV T n := by
    have hz0 := div_ne_zero hβ ha
    rw [powerTrace, mul_add, ← mul_pow, hzy, hv, add_comm]
    congr 1
    rw [← div_eq_mul_inv, div_eq_iff (pow_ne_zero _ hz0), ← mul_pow, hzx]
  have hw (n : ℕ) : (W n : ℂ) = x ^ n * (1 - z ^ n) ^ 2 := by
    dsimp [W]; push_cast; rw [hv, ← hzy, ← hzx, mul_pow, mul_pow]; ring
  have hd : ((L.p ^ 2 - 4 * L.q : ℤ) : ℂ) = (α - β) ^ 2 := by
    push_cast; rw [← hs, ← hp]; ring
  have hd' : ((T.p ^ 2 - 4 * T.q : ℤ) : ℂ) = (x - y) ^ 2 := by
    push_cast; rw [← hsum, ← hprod']; ring
  refine ⟨g, T, W, log ‖x‖, hg, Int.gcd_dvd_right _ _, hcop, log_pos hx, ?_, ?_, ?_,
    log_growth (by unfold z; rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr ha)).mpr hle)
      hn hb (fun n ↦ ⟨_, ht n⟩) hx W hw⟩
  · exact fun e ↦ (pow_ne_zero 2 (sub_ne_zero.mpr hab)) (hd.symm.trans (by rw [e, Int.cast_zero]))
  · exact fun e ↦ (pow_ne_zero 2 (sub_ne_zero.mpr hne)) (hd'.symm.trans (by rw [e, Int.cast_zero]))
  intro n hn'
  have hu := ((lucas_binet_formulas_of_field L α β hs hp).1 hab n).1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e; rw [e, Int.cast_zero] at hu
    exact div_ne_zero (sub_ne_zero.mpr (hpow n hn').symm) (sub_ne_zero.mpr hab) hu.symm
  · have hu' := (hbin n).1
    intro e; rw [e, Int.cast_zero] at hu'
    exact div_ne_zero (sub_ne_zero.mpr (hxy n hn').symm) (sub_ne_zero.mpr hne) hu'.symm
  · have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    intro e; have hh := hw n; rw [e, Int.cast_zero] at hh
    exact mul_ne_zero (pow_ne_zero n hx0) (pow_ne_zero 2 (sub_ne_zero.mpr (hn n hn').symm)) hh.symm
  · apply Int.cast_injective (α := ℂ)
    rw [Int.cast_mul, Int.cast_mul, hd, Int.cast_pow, Int.cast_natCast, Int.cast_pow, hu, hw]
    unfold x z
    rw [div_pow, div_pow, div_pow, ← pow_mul, mul_comm 2 n, pow_mul]
    have hsub := sub_ne_zero.mpr hab
    field_simp
  · refine ⟨lucasV T n + 2 * B ^ n, ?_⟩
    have h := lucasV_sq_eq T n
    change lucasV T n ^ 2 = _ + 4 * (B ^ 2) ^ n at h
    rw [← pow_mul, mul_comm 2 n, pow_mul] at h
    unfold W; linear_combination -h

end MetaMathlibExt.Somer
