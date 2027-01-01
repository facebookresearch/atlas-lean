/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinCentralTrinomial
public import MathlibExt.Combinatorics.Enumerative.RiordanNumber
public import MathlibExt.Data.Set.Density
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Count
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.A005717ZeroDensity
import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinModP


/-!
# Zero density of Riordan numbers modulo a prime

For an odd prime `p`, the theorem `riordan_zero_density` computes the natural density of the
indices of Riordan numbers divisible by `p`. The density is `1` when some central trinomial
coefficient `T_r` with `r < p` vanishes modulo `p`, and is given by the explicit digit-count
formula `D₀` otherwise. The theorem gives no density conclusion at `p = 2`. The proof relates
the alternating Catalan sum to central trinomial coefficients, then uses the trinomial
recurrence and base-prime digit counts.

Source: Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*,
INTEGERS 26 (2026), Article A22, Proposition 7.
-/

namespace MetaMathlibExt

@[expose] public section

open LaurentPolynomial

private theorem catalan_sub_choose (n : ℕ) :
    (catalan n : ℤ) = ((2 * n).choose n : ℤ) - ((2 * n).choose (n + 1) : ℤ) := by
  have h₁ : ((n : ℤ) + 1) * catalan n = ((2 * n).choose n : ℤ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  have h₂ : ((2 * n).choose (n + 1) : ℤ) * ((n : ℤ) + 1) =
      ((2 * n).choose n : ℤ) * n := by
    have h := Nat.choose_succ_right_eq (2 * n) n
    rw [show 2 * n - n = n by omega] at h
    exact_mod_cast h
  nlinarith

private theorem catalan_constant_term (n : ℕ) :
    (((T (-1) + C 2 + T 1 : LaurentPolynomial ℤ) ^ n) * (1 - T (-1))).coeff 0 =
      (catalan n : ℤ) := by
  have hP : (T (-1) + C 2 + T 1 : LaurentPolynomial ℤ) =
      T (-1) * ((1 + Polynomial.X : Polynomial ℤ) ^ 2).toLaurent := by
    rw [map_pow, map_add, map_one, Polynomial.toLaurent_X, pow_two]
    simp only [mul_add, add_mul, mul_one, one_mul, ← T_add]
    norm_num
    ring
  rw [hP, mul_pow, ← map_pow, ← pow_mul, T_pow, mul_sub, mul_one]
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
  have hcoeff (k : ℕ) :
      (T (-(n : ℤ)) * ((1 + Polynomial.X : Polynomial ℤ) ^ (2 * n)).toLaurent).coeff
        ((k : ℤ) - n) = ((2 * n).choose k : ℤ) := by
    rw [T, AddMonoidAlgebra.coeff_single_mul_apply]
    simp only [one_mul]
    rw [show -(-(n : ℤ)) + ((k : ℤ) - n) = k by ring, coeff_toLaurent]
    change (Finsupp.mapDomain Nat.castEmbedding _ ) (Nat.castEmbedding k) = _
    rw [Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective,
      Polynomial.coeff_one_add_X_pow]
  have h0 := hcoeff n
  have h1 := hcoeff (n + 1)
  simp only [Nat.cast_add, Nat.cast_one] at h1
  simp only [Int.mul_neg, Int.mul_one]
  rw [show (n : ℤ) - n = 0 by ring] at h0
  rw [show (n : ℤ) + 1 - n = 1 by ring] at h1
  rw [h0]
  nth_rw 2 [T]
  rw [AddMonoidAlgebra.coeff_mul_single_apply]
  simp only [zero_add, neg_neg, mul_one]
  rw [h1, ← catalan_sub_choose]

private theorem riordan_constant_term (n : ℕ) :
    riordanNumber n =
      ((trinomialLaurent 1 1 ^ n) * (1 - T (-1))).coeff 0 := by
  have hP : trinomialLaurent 1 1 =
      (T (-1) + C 2 + T 1 : LaurentPolynomial ℤ) + C (-1) := by
    simp only [trinomialLaurent, map_one, one_mul]
    norm_num
    ring
  rw [hP, add_pow, Finset.sum_mul, riordanNumber_eq_sum]
  simp only [AddMonoidAlgebra.coeff_sum]
  rw [Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← map_pow]
  rw [show (T (-1) + C 2 + T 1 : LaurentPolynomial ℤ) ^ k * C ((-1 : ℤ) ^ (n - k)) *
      (n.choose k : LaurentPolynomial ℤ) * (1 - T (-1)) =
      ((T (-1) + C 2 + T 1 : LaurentPolynomial ℤ) ^ k * (1 - T (-1))) *
        C (((-1 : ℤ) ^ (n - k)) * (n.choose k : ℤ)) by
      simp only [map_mul, map_natCast]
      ring]
  rw [← single_eq_C (((-1 : ℤ) ^ (n - k)) * (n.choose k : ℤ)),
    AddMonoidAlgebra.coeff_mul_single_apply]
  simp only [neg_zero, add_zero, catalan_constant_term]
  ring

private theorem riordan_trinomial_identity (n : ℕ) :
    2 * riordanNumber n =
      3 * centralTrinomial 1 1 n -
        centralTrinomial 1 1 (n + 1) := by
  have hinv : invert (trinomialLaurent 1 1) =
      trinomialLaurent 1 1 := by
    simp [trinomialLaurent, add_comm, add_left_comm]
  have hsym : (trinomialLaurent 1 1 ^ n).coeff 1 =
      (trinomialLaurent 1 1 ^ n).coeff (-1) := by
    simpa only [map_pow, hinv] using invert_apply (trinomialLaurent 1 1 ^ n) 1
  rw [riordan_constant_term, centralTrinomial,
    centralTrinomial, pow_succ]
  nth_rw 4 [trinomialLaurent]
  simp only [map_one, one_mul, mul_sub, mul_one, mul_add,
    AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add,
    Finsupp.sub_apply, Finsupp.add_apply]
  simp only [T, AddMonoidAlgebra.coeff_mul_single_apply, zero_add, neg_neg, mul_one]
  rw [hsym]
  ring

private theorem riordan_eq_trinomial_sub_adjacent (n : ℕ) :
    riordanNumber n =
      centralTrinomial 1 1 n - a005717 n := by
  have hinv : invert (trinomialLaurent 1 1) =
      trinomialLaurent 1 1 := by
    simp [trinomialLaurent, add_comm, add_left_comm]
  have hsym : (trinomialLaurent 1 1 ^ n).coeff 1 =
      (trinomialLaurent 1 1 ^ n).coeff (-1) := by
    simpa only [map_pow, hinv] using invert_apply (trinomialLaurent 1 1 ^ n) 1
  rw [riordan_constant_term, centralTrinomial, a005717]
  rw [mul_sub, mul_one]
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, T,
    AddMonoidAlgebra.coeff_mul_single_apply, zero_add, neg_neg, mul_one]
  rw [hsym]

private theorem riordan_zero_of_adjacent_zeros (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (n : ℕ)
    (h0 : a005717 n ≡ 0 [ZMOD p])
    (h1 : a005717 (n + 1) ≡ 0 [ZMOD p])
    (h2 : a005717 (n + 2) ≡ 0 [ZMOD p]) :
    riordanNumber n ≡ 0 [ZMOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  let t (i : ℕ) : ZMod p := centralTrinomial 1 1 i
  have step (i : ℕ) (hi : a005717 i ≡ 0 [ZMOD p]) : t (i + 1) = t i := by
    have h := congrArg (fun z : ℤ => (z : ZMod p)) (riordan_trinomial_identity i)
    rw [riordan_eq_trinomial_sub_adjacent] at h
    have ha : (a005717 i : ZMod p) = 0 := by
      simpa only [Int.cast_zero] using (ZMod.intCast_eq_intCast_iff _ _ _).2 hi
    push_cast at h
    rw [ha] at h
    dsimp [t]
    linear_combination h
  have s0 := step n h0
  have s1 := step (n + 1) h1
  have s2 := step (n + 2) h2
  let recurrence := fun i : ℕ => congrArg (fun z : ℤ => (z : ZMod p))
    (centralTrinomial_recurrence 1 1 i)
  have e0 := recurrence n
  have e1 := recurrence (n + 1)
  push_cast at e0 e1
  simp only [one_mul, neg_mul, sub_neg_eq_add, Nat.add_assoc] at e0 e1
  change ((n : ZMod p) + 2) * t (n + 2) =
    (2 * (n : ZMod p) + 3) * t (n + 1) + 3 * ((n : ZMod p) + 1) * t n at e0
  have e1' : ((n : ZMod p) + 3) * t (n + 3) =
      (2 * (n : ZMod p) + 5) * t (n + 2) +
        3 * ((n : ZMod p) + 2) * t (n + 1) := by
    dsimp [t]
    linear_combination e1
  have s1' : t (n + 2) = t (n + 1) := by simpa only [Nat.add_assoc] using s1
  have s2' : t (n + 3) = t (n + 2) := by simpa only [Nat.add_assoc] using s2
  rw [s2', s1', s0] at e1'
  rw [s1', s0] at e0
  have ht4 : (4 : ZMod p) * t n = 0 := by linear_combination e0 - e1'
  have ht : t n = 0 := (mul_eq_zero.mp ht4).resolve_left (by
    have htwo : (2 : ZMod p) ≠ 0 := by
      exact (ZMod.natCast_eq_zero_iff 2 p).not.mpr (by
        intro h
        have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
        exact hp2 this)
    convert mul_ne_zero htwo htwo using 1; norm_num)
  rw [riordan_eq_trinomial_sub_adjacent]
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
  have ha := (ZMod.intCast_eq_intCast_iff _ _ _).2 h0
  simp only [Int.cast_zero] at ha ⊢
  simpa only [Int.cast_sub, ha, sub_zero] using ht

private theorem riordan_density_one (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hzero : ∃ r < p, centralTrinomial 1 1 r ≡ 0 [ZMOD p]) :
    ({n | riordanNumber n ≡ 0 [ZMOD p]} : Set ℕ).HasDensity 1 := by
  exact Nat.hasDensity_one_of_forall_add_mem ((a005717_zero_density p hp).1 hzero)
    (Finset.range 3) fun n h => riordan_zero_of_adjacent_zeros p hp hp2 n
      (h 0 (by simp)) (h 1 (by simp)) (h 2 (by simp))

private theorem riordan_zero_iff (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (n : ℕ) :
    riordanNumber n ≡ 0 [ZMOD p] ↔
      3 * centralTrinomial 1 1 n ≡
        centralTrinomial 1 1 (n + 1) [ZMOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff 2 p).not.mpr (by
    intro h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  have h := congrArg (fun z : ℤ => (z : ZMod p)) (riordan_trinomial_identity n)
  push_cast at h
  rw [← ZMod.intCast_eq_intCast_iff, ← ZMod.intCast_eq_intCast_iff]
  simp only [Int.cast_zero, Int.cast_mul, Int.cast_ofNat]
  constructor
  · intro hr
    rw [hr, mul_zero] at h
    exact sub_eq_zero.mp h.symm
  · intro ht
    rw [ht, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_left htwo

private noncomputable def riordan_digitCount (p : ℕ) (e : ZMod p) : ℕ :=
  Nat.count (fun m => 3 * (centralTrinomial 1 1 m : ZMod p) =
    e * (centralTrinomial 1 1 (m + 1) : ZMod p)) (p - 1)

/-- **Counts by last digit.** Let `p` be a prime, and let `T n` be the central trinomial coefficient
`centralTrinomial 1 1 n` modulo `p`. Assume that `T r ≠ 0` for every `r < p` and that
`T (p - 1) ^ 2 = 1`. For `e` modulo `p` and a natural number `N`, let `C e N` be the number of
`n < N` with `3 * T n = e * T (n + 1)`. Then
`C e (N * p) = N * riordan_digitCount p e + C (e * T (p - 1)) N`: the first term counts the `n`
whose last base-`p` digit is less than `p - 1`, and the second those whose last digit is `p - 1`. -/
private theorem riordan_count_mul (p : ℕ) (hp : p.Prime)
    (hne : ∀ r < p, ¬(centralTrinomial 1 1 r ≡ 0 [ZMOD p]))
    (hτ : (centralTrinomial 1 1 (p - 1) : ZMod p) ^ 2 = 1) (e : ZMod p) (N : ℕ) :
    let P := fun (e : ZMod p) (n : ℕ) => 3 * (centralTrinomial 1 1 n : ZMod p) =
      e * (centralTrinomial 1 1 (n + 1) : ZMod p)
    Nat.count (P e) (N * p) = N * riordan_digitCount p e +
      Nat.count (P (e * centralTrinomial 1 1 (p - 1))) N := by
  intro P
  let : Fact p.Prime := ⟨hp⟩
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
  have append (u d : ℕ) (hd : d < p) : (centralTrinomial 1 1 (u * p + d) : ZMod p) =
      centralTrinomial 1 1 u * centralTrinomial 1 1 d := by
    simpa only [Int.cast_mul] using
      (ZMod.intCast_eq_intCast_iff _ _ _).mpr (centralTrinomial_append_digit 1 1 hp u d hd)
  have interior (u d : ℕ) (hd : d < p - 1) : P e (u * p + d) ↔ P e d := by
    have hu : (centralTrinomial 1 1 u : ZMod p) ≠ 0 := fun h =>
      centralTrinomial_mod_prime_ne_zero 1 1 p u hp hne
        ((ZMod.intCast_eq_intCast_iff _ _ _).mp (h.trans Int.cast_zero.symm))
    dsimp only [P]
    rw [Nat.add_assoc, append u d (by omega), append u (d + 1) (by omega), mul_left_comm,
      mul_left_comm e, mul_right_inj' hu]
  have carry (u : ℕ) : P e (u * p + (p - 1)) ↔ P (e * centralTrinomial 1 1 (p - 1)) u := by
    have h0 := append (u + 1) 0 hp.pos
    rw [Nat.add_zero, centralTrinomial_zero, Int.cast_one, mul_one] at h0
    dsimp only [P]
    rw [Nat.add_assoc, hp1, ← Nat.add_one_mul, h0, append u (p - 1) (by omega)]
    constructor <;> intro h
    · linear_combination
        (centralTrinomial 1 1 (p - 1) : ZMod p) * h - 3 * (centralTrinomial 1 1 u : ZMod p) * hτ
    · linear_combination (centralTrinomial 1 1 (p - 1) : ZMod p) * h +
        e * (centralTrinomial 1 1 (u + 1) : ZMod p) * hτ
  induction N with
  | zero => simp
  | succ N ih =>
    have hblock : Nat.count (fun d => P e (N * p + d)) (p - 1) = riordan_digitCount p e :=
      le_antisymm (Nat.count_mono_left fun d hd => (interior N d hd).mp)
        (Nat.count_mono_left fun d hd => (interior N d hd).mpr)
    have hlast := Nat.count_succ (fun d => P e (N * p + d)) (p - 1)
    simp only [hp1, hblock, carry] at hlast
    rw [Nat.add_one_mul, Nat.count_add, ih, hlast, Nat.count_succ]
    ring

private theorem riordan_density_formula (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hne : ∀ r < p, ¬(centralTrinomial 1 1 r ≡ 0 [ZMOD p]))
    (hτ : (centralTrinomial 1 1 (p - 1) : ZMod p) ^ 2 = 1) :
    ({n | riordanNumber n ≡ 0 [ZMOD p]} : Set ℕ).HasDensity
      (((riordan_digitCount p (centralTrinomial 1 1 (p - 1) : ZMod p) : ℝ) +
        p * riordan_digitCount p 1) / (((p - 1 : ℕ) : ℝ) * (p + 1 : ℝ))) := by
  let P (n : ℕ) : Prop := 3 * (centralTrinomial 1 1 n : ZMod p) =
    (centralTrinomial 1 1 (n + 1) : ZMod p)
  have hrec (N : ℕ) : Nat.count P (N * p ^ 2) =
      N * (riordan_digitCount p (centralTrinomial 1 1 (p - 1) : ZMod p) +
        p * riordan_digitCount p 1) + Nat.count P N := by
    have h₁ := riordan_count_mul p hp hne hτ 1 (N * p)
    have h₂ := riordan_count_mul p hp hne hτ (centralTrinomial 1 1 (p - 1)) N
    simp only [one_mul, ← pow_two, hτ] at h₁ h₂
    rw [pow_two, ← mul_assoc, h₁, h₂]
    ring
  have hsets : ({n | riordanNumber n ≡ 0 [ZMOD p]} : Set ℕ) = {n | P n} := by
    ext n
    simp only [Set.mem_ofPred_eq, riordan_zero_iff p hp hp2 n]
    rw [← ZMod.intCast_eq_intCast_iff]
    simp only [Int.cast_mul, Int.cast_ofNat, P]
  rw [hsets]
  convert Nat.hasDensity_of_count_mul_eq (one_lt_pow₀ hp.one_lt two_ne_zero) hrec using 1
  push_cast [Nat.cast_sub hp.one_le]
  ring

private theorem riordan_density_lower_bound (p : ℕ) (hp : p.Prime) (hp3 : 3 < p)
    (hτ : (centralTrinomial 1 1 (p - 1) : ZMod p) ^ 2 = 1) :
    1 / ((p - 1 : ℕ) : ℝ) ≤
      (((riordan_digitCount p (centralTrinomial 1 1 (p - 1) : ZMod p) : ℝ) +
        p * riordan_digitCount p 1) / (((p - 1 : ℕ) : ℝ) * (p + 1 : ℝ))) := by
  let : Fact p.Prime := ⟨hp⟩
  have h1 : centralTrinomial 1 1 1 = 1 := by
    simpa using congrArg (fun l : List ℤ => l[1]!) centralTrinomial_one_one_values
  have h2 : centralTrinomial 1 1 2 = 3 := by
    simpa using congrArg (fun l : List ℤ => l[2]!) centralTrinomial_one_one_values
  have hC : 1 ≤ riordan_digitCount p 1 := by
    rw [riordan_digitCount, Nat.count_eq_card_filter_range]
    apply Finset.one_le_card.mpr
    refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
    simp only [show 1 + 1 = 2 by rfl, h1, h2, Int.cast_one, Int.cast_ofNat, mul_one, one_mul]
  have hB : 1 ≤ riordan_digitCount p (centralTrinomial 1 1 (p - 1) : ZMod p) := by
    rcases sq_eq_one_iff.mp hτ with hplus | hminus
    · rw [hplus]
      exact hC
    · rw [riordan_digitCount, Nat.count_eq_card_filter_range]
      apply Finset.one_le_card.mpr
      refine ⟨p - 2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
      have hr := congrArg (fun z : ℤ => (z : ZMod p))
        (centralTrinomial_recurrence 1 1 (p - 2))
      rw [show p - 2 + 2 = p by omega] at hr
      rw [show p - 2 + 1 = p - 1 by omega] at hr ⊢
      push_cast at hr
      rw [Nat.cast_sub hp.two_le, ZMod.natCast_self] at hr
      norm_num [hminus] at hr ⊢
      linear_combination hr
  have hBr : (1 : ℝ) ≤ riordan_digitCount p
      (centralTrinomial 1 1 (p - 1) : ZMod p) := by exact_mod_cast hB
  have hCr : (1 : ℝ) ≤ riordan_digitCount p 1 := by exact_mod_cast hC
  have hsub : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [le_div_iff₀ (by positivity :
    (0 : ℝ) < ((p - 1 : ℕ) : ℝ) * (p + 1 : ℝ))]
  have he : (1 / ((p - 1 : ℕ) : ℝ)) * (((p - 1 : ℕ) : ℝ) * (p + 1 : ℝ)) =
      (p + 1 : ℝ) := by field_simp
  rw [he]
  nlinarith

/-- **Zero density of Riordan numbers modulo a prime.** Let $p$ be a prime, and write $r_n$ for the
Riordan numbers and $T_m = T^{(1,1)}_m$ for the central trinomial coefficients. If
$T_m \equiv 0 \pmod p$ for some $m < p$, then the set of $n \in \mathbb{N}$ with
$r_n \equiv 0 \pmod p$ has natural density $1$. If instead $T_m \not\equiv 0 \pmod p$ for every
$m < p$ and $p > 2$, let $B$ be the number of $m < p - 1$ with
$3 T_m \equiv T_{p-1} T_{m+1} \pmod p$ and let $C$ be the number of $m < p - 1$ with
$3 T_m \equiv T_{m+1} \pmod p$; then this set has natural density
$$D_0 = \frac{B + pC}{(p-1)(p+1)},$$
and $D_0 \ge \frac{1}{p-1}$.

Source: Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*,
INTEGERS 26 (2026), Article A22, Proposition 7. -/
public theorem riordan_zero_density
    (p : ℕ) (hp : p.Prime) :
    ((∃ r < p, centralTrinomial 1 1 r ≡ 0 [ZMOD p]) →
      ({n | riordanNumber n ≡ 0 [ZMOD p]} : Set ℕ).HasDensity 1) ∧
    ((∀ r < p, ¬(centralTrinomial 1 1 r ≡ 0 [ZMOD p])) → 2 < p →
      let D₀ :=
        ((((Finset.range (p - 1)).filter (fun m =>
            3 * centralTrinomial 1 1 m ≡
              centralTrinomial 1 1 (p - 1) * centralTrinomial 1 1 (m + 1)
              [ZMOD p])).card : ℝ) +
          p * (((Finset.range (p - 1)).filter (fun m =>
            3 * centralTrinomial 1 1 m ≡ centralTrinomial 1 1 (m + 1)
              [ZMOD p])).card : ℝ)) /
          (((p - 1 : ℕ) : ℝ) * (p + 1 : ℝ))
      ({n | riordanNumber n ≡ 0 [ZMOD p]} : Set ℕ).HasDensity D₀ ∧
        1 / ((p - 1 : ℕ) : ℝ) ≤ D₀)
    := by
  constructor
  · intro hzero
    have hp2 : p ≠ 2 := by
      rintro rfl
      obtain ⟨r, hr, h⟩ := hzero
      interval_cases r
      · have ht : centralTrinomial 1 1 0 = 1 := by
          simpa using congrArg (fun l : List ℤ => l[0]!) centralTrinomial_one_one_values
        rw [ht] at h
        exact absurd h (by decide)
      · have ht : centralTrinomial 1 1 1 = 1 := by
          simpa using congrArg (fun l : List ℤ => l[1]!) centralTrinomial_one_one_values
        rw [ht] at h
        exact absurd h (by decide)
    exact riordan_density_one p hp hp2 hzero
  · intro hne hp2
    let : Fact p.Prime := ⟨hp⟩
    have hp3 : p ≠ 3 := by
      rintro rfl
      apply hne 2 (by norm_num)
      have ht : centralTrinomial 1 1 2 = 3 := by
        simpa using congrArg (fun l : List ℤ => l[2]!) centralTrinomial_one_one_values
      rw [ht]
      decide
    have hpgt3 : 3 < p := by omega
    have hthree : (3 : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff 3 p).not.mpr (by
      intro h
      exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h))
    have hdisc : ¬((1 : ℤ) ^ 2 - 4 * (1 : ℤ) ^ 2 ≡ 0 [ZMOD p]) := by
      rw [← ZMod.intCast_eq_intCast_iff]
      norm_num
      exact hthree
    have hτ : (centralTrinomial 1 1 (p - 1) : ZMod p) ^ 2 = 1 := by
      have h := (ZMod.intCast_eq_intCast_iff _ _ _).mpr
        (centralTrinomial_prime_minus_one_sq 1 1 p hp hdisc)
      simpa only [Int.cast_pow, Int.cast_one] using h
    have hB : ((Finset.range (p - 1)).filter (fun m =>
        3 * centralTrinomial 1 1 m ≡
          centralTrinomial 1 1 (p - 1) * centralTrinomial 1 1 (m + 1) [ZMOD p])).card =
        riordan_digitCount p (centralTrinomial 1 1 (p - 1) : ZMod p) := by
      rw [riordan_digitCount, Nat.count_eq_card_filter_range]
      congr 1
      apply Finset.filter_congr
      intro m _
      rw [← ZMod.intCast_eq_intCast_iff]
      simp only [Int.cast_mul, Int.cast_ofNat]
    have hC : ((Finset.range (p - 1)).filter (fun m =>
        3 * centralTrinomial 1 1 m ≡ centralTrinomial 1 1 (m + 1) [ZMOD p])).card =
        riordan_digitCount p 1 := by
      rw [riordan_digitCount, Nat.count_eq_card_filter_range]
      congr 1
      apply Finset.filter_congr
      intro m _
      rw [← ZMod.intCast_eq_intCast_iff]
      simp only [Int.cast_mul, Int.cast_ofNat, one_mul]
    have hd := riordan_density_formula p hp (by omega) hne hτ
    have hl := riordan_density_lower_bound p hp hpgt3 hτ
    have h := And.intro hd hl
    simpa only [← hB, ← hC] using h


end

end MetaMathlibExt
