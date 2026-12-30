/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.ModEq
public import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinCentralTrinomial
public import MathlibExt.Data.Set.Density
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Count
import Mathlib.Algebra.Field.ZMod
import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinModP

/-!
# Zero density of OEIS A005717 modulo a prime

Let $T_m$ be the central trinomial coefficients, the constant terms of $(x^{-1} + 1 + x)^m$, and
let $a_n$ be the constant term of $x (x^{-1} + 1 + x)^n$ (OEIS A005717). For a prime $p$, the main
result `a005717_zero_density` gives the natural density of the set of $n$ with
$a_n \equiv 0 \pmod p$: it is $1$ when $p$ divides some $T_r$ with $r < p$; otherwise, for $p > 2$,
it is $(N_1 + p N_2) / ((p - 1)(p + 1)) \ge 1/(p - 1)$, where $N_1$ and $N_2$ count the $m < p - 1$
with $T_m \equiv T_{p-1} T_{m+1}$ and with $T_m \equiv T_{m+1} \pmod p$ respectively.

## References

* Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*,
  [INTEGERS 26 (2026), Article A22](https://math.colgate.edu/~integers/aa22/aa22.pdf),
  Proposition 6 (pp. 15–16).

The proof reuses the A005717 difference identity and central trinomial recurrence from
`GeneralizedMotzkinCentralTrinomial`, and the digit law, nonvanishing criterion, and prime-index
square formula from `GeneralizedMotzkinModP`. Two results of `MathlibExt.Data.Set.Density` give
the densities: `Nat.hasDensity_one_of_forall_add_mem`, applied to the zeros of $T_m$ modulo $p$,
and `Nat.hasDensity_of_count_mul_eq`, applied to a counting recurrence at scale $p^2$.
-/

namespace MetaMathlibExt

open LaurentPolynomial Filter Topology

namespace a005717_zero_density

/-! ### The sequence in terms of central trinomial coefficients -/

/-! ### Central trinomial coefficients modulo `p` -/

/-- The central trinomial coefficient $T_n$ reduced modulo `p`. -/
private noncomputable def res (p n : ℕ) : ZMod p := (centralTrinomial 1 1 n : ZMod p)

private theorem centralTrinomial_two : centralTrinomial 1 1 2 = 3 := by
  simpa using congrArg (fun l : List ℤ => l[2]!) centralTrinomial_one_one_values

private theorem res_zero (p : ℕ) : res p 0 = 1 := by
  simp [res, centralTrinomial_zero]

private theorem res_one (p : ℕ) : res p 1 = 1 := by
  simp [res, centralTrinomial_one]

private theorem res_eq_zero_iff (p n : ℕ) : res p n = 0 ↔ centralTrinomial 1 1 n ≡ 0 [ZMOD p] := by
  rw [res, ← Int.cast_zero, ZMod.intCast_eq_intCast_iff]

private theorem res_eq_res_iff (p m n : ℕ) :
    res p m = res p n ↔ centralTrinomial 1 1 m ≡ centralTrinomial 1 1 n [ZMOD p] :=
  ZMod.intCast_eq_intCast_iff _ _ _

variable {p : ℕ}

/-- Appending a base-`p` digit multiplies the residue by the residue of the digit. -/
private theorem res_mul_add (hp : p.Prime) (u d : ℕ) (hd : d < p) :
    res p (u * p + d) = res p u * res p d := by
  have h := centralTrinomial_append_digit 1 1 hp u d hd
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_mul] at h
  exact h

/-! ### The coefficient `T (p - 1)` modulo `p` -/

/-- Two steps of the recurrence below `p` give $T_{p-3} \equiv -T_{p-2} \pmod p$. -/
private theorem res_sub_three_add_res_sub_two (hp : p.Prime) (hp5 : 5 ≤ p) :
    res p (p - 3) + res p (p - 2) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have h6 : (6 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((6 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    rcases hp.dvd_mul.1 (show p ∣ 2 * 3 by simpa using h') with h2 | h3
    · have := Nat.le_of_dvd (by norm_num) h2
      omega
    · have := Nat.le_of_dvd (by norm_num) h3
      omega
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 3 := ⟨p - 3, by omega⟩
  have hq : ((q : ℕ) : ZMod (q + 3)) = -3 := by
    have h := ZMod.natCast_self (q + 3)
    push_cast at h
    linear_combination h
  have r1 := congrArg (Int.cast : ℤ → ZMod (q + 3)) (centralTrinomial_recurrence 1 1 q)
  have r2 := congrArg (Int.cast : ℤ → ZMod (q + 3)) (centralTrinomial_recurrence 1 1 (q + 1))
  simp only [show q + 1 + 2 = q + 3 by ring, show q + 1 + 1 = q + 2 by ring] at r2
  push_cast at r1 r2
  rw [hq] at r1 r2
  simp only [show q + 3 - 3 = q by omega, show q + 3 - 2 = q + 1 by omega, res]
  have key : (6 : ZMod (q + 3)) *
      ((centralTrinomial 1 1 q : ZMod (q + 3)) + centralTrinomial 1 1 (q + 1)) = 0 := by
    linear_combination r1 + r2
  exact (mul_eq_zero.1 key).resolve_left h6

/-- For odd `p`, the sequence vanishes modulo `p` exactly when $T_{n+1} \equiv T_n$. -/
private theorem a005717_modEq_zero_iff (hp : p.Prime) (hp2 : p ≠ 2) (n : ℕ) :
    a005717 n ≡ 0 [ZMOD p] ↔ res p (n + 1) = res p n := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
  have key := congrArg (Int.cast : ℤ → ZMod p) (two_mul_a005717 n)
  push_cast at key
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_zero, res, res]
  constructor
  · intro h
    rw [h, mul_zero] at key
    linear_combination -key
  · intro h
    rw [h, sub_self] at key
    exact (mul_eq_zero.1 key).resolve_left h2

/-! ### Density one when some `T r` with `r < p` vanishes -/

/-- Let `p` be prime and let `r < p` satisfy $T_r \equiv 0 \pmod p$. For every `K` there is a real
number `C` such that, for every `N`, at least $(1 - ((p-1)/p)^K) N - C$ numbers `v < N` have
$T_v \equiv 0 \pmod p$. -/
private theorem le_count_res_eq_zero (hp : p.Prime) {r : ℕ} (hr : r < p) (hr0 : res p r = 0)
    (K : ℕ) : ∃ C : ℝ, ∀ N : ℕ,
      (1 - (((p : ℝ) - 1) / p) ^ K) * N - C ≤ Nat.count (fun v => res p v = 0) N := by
  have hstep (m : ℕ) : (p - 1) * Nat.count (fun v => res p v = 0) m + m ≤
      Nat.count (fun v => res p v = 0) (m * p) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [add_mul, one_mul, Nat.count_add _ (m * p) p, Nat.count_succ, mul_add]
      by_cases hm : res p m = 0
      · have : Nat.count (fun d => res p (m * p + d) = 0) p = p :=
          Nat.count_iff_forall.2 fun d hd => by rw [res_mul_add hp _ _ hd, hm, zero_mul]
        rw [ite_eq_left hm]
        omega
      · have : Nat.count (fun d => res p (m * p + d) = 0) p ≠ 0 :=
          Nat.count_ne_iff_exists.2 ⟨r, hr, by rw [res_mul_add hp _ _ hr, hr0, mul_zero]⟩
        rw [ite_eq_right hm]
        omega
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  induction K with
  | zero => exact ⟨0, fun N => by simp⟩
  | succ K ih =>
    obtain ⟨C, hC⟩ := ih
    set q := ((p : ℝ) - 1) / p
    have hpq : p * q = p - 1 := mul_div_cancel₀ _ hp0.ne'
    have hq1 : q ^ (K + 1) ≤ 1 :=
      pow_le_one₀ (div_nonneg (sub_nonneg.2 hp1) hp0.le) ((div_le_one hp0).2 (by linarith))
    refine ⟨(1 - q ^ (K + 1)) * p + (p - 1) * C, fun N => ?_⟩
    have h1 : ((p : ℝ) - 1) * Nat.count (fun v => res p v = 0) (N / p) + (N / p : ℕ) ≤
        Nat.count (fun v => res p v = 0) N := by
      have h := (hstep (N / p)).trans (Nat.count_monotone _ (Nat.div_mul_le_self N p))
      rw [← Nat.cast_pred hp.pos]
      exact_mod_cast h
    have h2 : (N : ℝ) ≤ ((N / p : ℕ) + 1) * p := by
      exact_mod_cast (Nat.lt_div_mul_add hp.pos).le.trans_eq (by ring)
    have h3 := mul_le_mul_of_nonneg_left (hC (N / p)) (sub_nonneg.2 hp1)
    have h4 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hq1)
    have h5 : q ^ (K + 1) * p = q ^ K * (p - 1) := by rw [pow_succ, mul_assoc, mul_comm q, hpq]
    linear_combination h1 + h3 + h4 - (N / p : ℕ) * h5

/-- If `p` is prime and $T_r \equiv 0 \pmod p$ for some `r < p`, the set of `n` with
`a005717 n` divisible by `p` has density one. The proof shows that the set of `n` with
$T_n \equiv 0 \pmod p$ has density one; `p` divides `a005717 n` when `n` and `n + 1` both lie in
that set. -/
private theorem hasDensity_one (hp : p.Prime)
    (hzero : ∃ r < p, centralTrinomial 1 1 r ≡ 0 [ZMOD p]) :
    ({n | a005717 n ≡ 0 [ZMOD p]} : Set ℕ).HasDensity 1 := by
  obtain ⟨r, hr, hr0⟩ := hzero
  rw [← res_eq_zero_iff] at hr0
  have hp2 : p ≠ 2 := by
    rintro rfl
    interval_cases r
    · simp [res_zero] at hr0
    · simp [res_one] at hr0
  have hS : {n | res p n = 0}.HasDensity 1 := by
    have hcount (N : ℕ) : ({n | res p n = 0} ∩ Set.Iio N).ncard =
        Nat.count (fun n => res p n = 0) N := by
      rw [Nat.count_eq_card_filter_range, ← Set.ncard_coe_finset]
      congr 1
      ext n
      simp [and_comm]
    simp only [Set.hasDensity_nat_iff, hcount]
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => .of_forall fun N =>
      (div_le_one_of_le₀ (Nat.cast_le.2 (Nat.count_le _)) N.cast_nonneg).trans_lt ha⟩
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (sub_pos.2 ha)
      (show ((p : ℝ) - 1) / p < 1 by rw [div_lt_one hp0]; linarith)
    obtain ⟨C, hC⟩ := le_count_res_eq_zero hp hr hr0 K
    have hlim := (tendsto_const_div_atTop_nhds_zero_nat C).const_sub (1 - (((p : ℝ) - 1) / p) ^ K)
    filter_upwards [hlim.eventually_const_lt (show a < _ by linarith), eventually_gt_atTop 0]
      with N h hN
    refine h.trans_le ?_
    rw [sub_div' (by positivity)]
    exact div_le_div_of_nonneg_right (hC N) N.cast_nonneg
  exact Nat.hasDensity_one_of_forall_add_mem hS (Finset.range 2) fun n h =>
    (a005717_modEq_zero_iff hp hp2 n).2 ((h 1 (by simp)).trans (h 0 (by simp)).symm)

/-! ### The density formula when no `T r` with `r < p` vanishes -/

/-- The number of digits `d < p - 1` with $T_{d+1} \equiv e \, T_d \pmod p$. -/
private noncomputable def digitCount (p : ℕ) (e : ZMod p) : ℕ :=
  ((Finset.range (p - 1)).filter (fun d => res p (d + 1) = e * res p d)).card

/-- Let `p` be prime and suppose that no $T_n$ vanishes modulo `p`. For every residue `e` and every
`N`, the numbers `n < N * p` with $T_{n+1} \equiv e \, T_n \pmod p$ are counted by their last
base-`p` digit: `N * digitCount p e` of them have last digit less than `p - 1`, and those with last
digit `p - 1` correspond to the `u < N` with $T_{u+1} \equiv e \, T_{p-1} T_u \pmod p$. -/
private theorem count_mul_prime (hp : p.Prime) (hne : ∀ n, res p n ≠ 0) (e : ZMod p) (N : ℕ) :
    Nat.count (fun n => res p (n + 1) = e * res p n) (N * p) =
      N * digitCount p e +
        Nat.count (fun n => res p (n + 1) = e * res p (p - 1) * res p n) N := by
  have : Fact p.Prime := ⟨hp⟩
  have hpred := Nat.sub_add_cancel hp.one_le
  induction N with
  | zero => simp
  | succ N ih =>
    have hblock : Nat.count (fun d => res p (N * p + d + 1) = e * res p (N * p + d)) (p - 1 + 1) =
        digitCount p e + if res p (N + 1) = e * res p (p - 1) * res p N then 1 else 0 := by
      rw [Nat.count_succ, Nat.count_eq_card_filter_range, digitCount]
      congr 2
      · refine Finset.filter_congr fun d hd => ?_
        have hd' := Finset.mem_range.1 hd
        rw [add_assoc, res_mul_add hp _ _ (by omega), res_mul_add hp _ _ (by omega),
          mul_left_comm, mul_right_inj' (hne N)]
      · rw [show N * p + (p - 1) + 1 = (N + 1) * p + 0 by rw [add_assoc, hpred]; ring,
          res_mul_add hp _ _ hp.pos, res_mul_add hp _ _ (by omega), res_zero, mul_one,
          mul_assoc, mul_comm (res p N)]
    rw [hpred] at hblock
    rw [add_mul, one_mul, Nat.count_add, ih, hblock, Nat.count_succ]
    ring

/-- When `p` is prime, no $T_n$ vanishes modulo `p` and $T_{p-1}^2 \equiv 1 \pmod p$, the set of
`n` with $T_{n+1} \equiv T_n \pmod p$ has the density given by the digit counts. -/
private theorem hasDensity_formula (hp : p.Prime) (hne : ∀ n, res p n ≠ 0)
    (hτ : res p (p - 1) ^ 2 = 1) :
    {n | res p (n + 1) = res p n}.HasDensity
      (((digitCount p (res p (p - 1)) : ℝ) + p * digitCount p 1) /
        (((p - 1 : ℕ) : ℝ) * (p + 1 : ℝ))) := by
  have h := Nat.hasDensity_of_count_mul_eq (P := fun n => res p (n + 1) = 1 * res p n)
    (c := digitCount p (res p (p - 1)) + p * digitCount p 1)
    (one_lt_pow₀ hp.one_lt two_ne_zero) fun N => by
      rw [pow_two, ← mul_assoc, count_mul_prime hp hne, count_mul_prime hp hne, one_mul,
        ← pow_two, hτ]
      ring
  simp only [one_mul] at h
  convert h using 2
  · push_cast
    rfl
  · rw [Nat.cast_pred hp.pos]
    push_cast
    ring

end a005717_zero_density

open a005717_zero_density in
/-- **Zero density of A005717 modulo a prime.** Let $p$ be a prime, let $T_m$ be the central
trinomial coefficient, the constant term of $(x^{-1} + 1 + x)^m$, and let $a_n$ be the constant
term of $x (x^{-1} + 1 + x)^n$ (OEIS A005717). If $T_r \equiv 0 \pmod p$ for some $r < p$, then
the set of $n \in \mathbb{N}$ with $a_n \equiv 0 \pmod p$ has natural density $1$. If instead
$T_r \not\equiv 0 \pmod p$ for every $r < p$ and $p > 2$, let $N_1$ be the number of $m < p - 1$
with $T_m \equiv T_{p-1} T_{m+1} \pmod p$ and let $N_2$ be the number of $m < p - 1$ with
$T_m \equiv T_{m+1} \pmod p$. Then that set has natural density
$D_0 = (N_1 + p N_2) / ((p - 1)(p + 1))$, and $D_0 \ge 1/(p - 1)$.

Source: Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*,
INTEGERS 26 (2026), Article A22, Proposition 6. -/
public theorem a005717_zero_density
    (p : ℕ) (hp : p.Prime) :
    ((∃ r < p, centralTrinomial 1 1 r ≡ 0 [ZMOD p]) →
      ({n | a005717 n ≡ 0 [ZMOD p]} : Set ℕ).HasDensity 1) ∧
    ((∀ r < p, ¬(centralTrinomial 1 1 r ≡ 0 [ZMOD p])) → 2 < p →
      let D₀ :=
        ((((Finset.range (p - 1)).filter (fun m =>
            centralTrinomial 1 1 m ≡
              centralTrinomial 1 1 (p - 1) * centralTrinomial 1 1 (m + 1)
              [ZMOD p])).card : ℝ) +
          p * (((Finset.range (p - 1)).filter (fun m =>
            centralTrinomial 1 1 m ≡ centralTrinomial 1 1 (m + 1)
              [ZMOD p])).card : ℝ)) /
          (((p - 1 : ℕ) : ℝ) * (p + 1 : ℝ))
      ({n | a005717 n ≡ 0 [ZMOD p]} : Set ℕ).HasDensity D₀ ∧
        1 / ((p - 1 : ℕ) : ℝ) ≤ D₀) := by
  refine ⟨hasDensity_one hp, fun hnonzero hp2 => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have hne (n : ℕ) : res p n ≠ 0 :=
    fun h => centralTrinomial_mod_prime_ne_zero 1 1 p n hp hnonzero ((res_eq_zero_iff p n).1 h)
  have hp3 : p ≠ 3 := by
    rintro rfl
    exact hnonzero 2 (by norm_num) (by rw [centralTrinomial_two]; exact Int.emod_self)
  have hp5 : 5 ≤ p := by
    by_contra h
    interval_cases p
    · exact hp3 rfl
    · exact absurd hp (by decide)
  have hτ : res p (p - 1) ^ 2 = 1 := by
    have hdisc : ¬((1 : ℤ) ^ 2 - 4 * 1 ^ 2 ≡ 0 [ZMOD p]) := by
      intro h
      rw [← ZMod.intCast_eq_intCast_iff] at h
      have h3 : (3 : ZMod p) = 0 := by
        push_cast at h
        linear_combination -h
      exact (by omega : ¬p ≤ 3) (Nat.le_of_dvd (by decide)
        ((ZMod.natCast_eq_zero_iff 3 p).mp h3))
    have h := centralTrinomial_prime_minus_one_sq 1 1 p hp hdisc
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_pow, Int.cast_one] at h
    exact h
  have hN₂ : ((Finset.range (p - 1)).filter (fun m =>
      centralTrinomial 1 1 m ≡ centralTrinomial 1 1 (m + 1) [ZMOD p])).card =
      digitCount p 1 := by
    unfold digitCount
    congr 1
    apply Finset.filter_congr
    intro m _
    rw [← res_eq_res_iff, one_mul, eq_comm]
  have hN₁ : ((Finset.range (p - 1)).filter (fun m =>
      centralTrinomial 1 1 m ≡
        centralTrinomial 1 1 (p - 1) * centralTrinomial 1 1 (m + 1) [ZMOD p])).card =
      digitCount p (res p (p - 1)) := by
    unfold digitCount
    congr 1
    apply Finset.filter_congr
    intro m _
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_mul]
    change res p m = res p (p - 1) * res p (m + 1) ↔ _
    constructor
    · intro h
      rw [h, ← mul_assoc, ← sq, hτ, one_mul]
    · intro h
      rw [h, ← mul_assoc, ← sq, hτ, one_mul]
  have hset : ({n | a005717 n ≡ 0 [ZMOD p]} : Set ℕ) = {n | res p (n + 1) = res p n} := by
    ext n
    exact a005717_modEq_zero_iff hp (by omega) n
  intro D₀
  have hD : D₀ = ((digitCount p (res p (p - 1)) : ℝ) + p * digitCount p 1) /
      (((p - 1 : ℕ) : ℝ) * (p + 1 : ℝ)) := by
    simp only [D₀, hN₁, hN₂]
  rw [hset, hD]
  refine ⟨hasDensity_formula hp hne hτ, ?_⟩
  -- Both counts are positive: `m = 0` always counts, and so does `m = p - 3` when `T (p - 1) = -1`.
  have ha : 1 ≤ digitCount p 1 := by
    unfold digitCount
    apply Finset.card_pos.2
    exact ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),
      by rw [zero_add, res_one, res_zero, one_mul]⟩⟩
  have hb : 1 ≤ digitCount p (res p (p - 1)) := by
    unfold digitCount
    apply Finset.card_pos.2
    rcases mul_self_eq_one_iff.1 (show res p (p - 1) * res p (p - 1) = 1 by rw [← sq, hτ])
      with h | h
    · exact ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),
        by rw [h, zero_add, res_one, res_zero, one_mul]⟩⟩
    · refine ⟨p - 3, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩⟩
      rw [h, show p - 3 + 1 = p - 2 by omega]
      linear_combination res_sub_three_add_res_sub_two hp hp5
  have hpm1 : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < p - 1 by omega)
  have har : (1 : ℝ) ≤ digitCount p 1 := by exact_mod_cast ha
  have hbr : (1 : ℝ) ≤ digitCount p (res p (p - 1)) := by exact_mod_cast hb
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  rw [div_le_div_iff₀ hpm1 (by positivity)]
  nlinarith [mul_nonneg hpm1.le (sub_nonneg.2 hbr),
    mul_nonneg (mul_nonneg hpm1.le hp0) (sub_nonneg.2 har)]

end MetaMathlibExt
